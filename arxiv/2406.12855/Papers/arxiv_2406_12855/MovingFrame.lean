module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shou-Jyun Zou, "Moving frame and spin field
   representations of submanifolds in flat space", arXiv:2406.12855 (v1),
   https://arxiv.org/abs/2406.12855v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12855.Defs
public import Papers.arxiv_2406_12855.MovingFrameCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.NoncommRing
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis
import Papers.arxiv_2406_12855.SphereCurvature
import Papers.arxiv_2406_12855.SphereExample

/-!
# Spin Field Integrability and Gauss–Codazzi–Ricci Equations

This module formalizes the second half of Section 2.2 of Shou-Jyun Zou (2024), deriving the
Gauss, Codazzi, and Ricci integrability equations from the integrability condition
$\partial_\alpha \partial_\beta \psi = \partial_\beta \partial_\alpha \psi$ of the Killing spin
field equation $\partial_\alpha \psi = \Omega_\alpha \psi$, re-exports the Clifford coordinate
calculus and Cartan moving frame theorem from `Papers.arxiv_2406_12855.MovingFrameCalculus`, and
gives an unconditional curved witness on `sphereSpinField`.

## Main declarations

- `killingBivector_curvature_eq_zero`: vanishing of the bivector curvature 2-form
  $\partial_\alpha \Omega_\beta - \partial_\beta \Omega_\alpha - [\Omega_\alpha, \Omega_\beta]$
  from spin field integrability.
- `killingBivector_curvature_expansion`: bivector basis expansion of the curvature 2-form in
  terms of `gaussResidual`, `codazziResidual`, and `ricciResidual`.
- `gauss_codazzi_ricci_of_spinField_integrable`, `gauss_eq_of_spinField_integrable`,
  `codazzi_eq_of_spinField_integrable`, `ricci_eq_of_spinField_integrable`: spin field
  integrability implies the Gauss, Codazzi, and Ricci equations.
- `spinField_integrable_sphere_witness`: unconditional curved witness verifying both
  `deformedFrame_satisfies_movingFrame_eq` and `gauss_codazzi_ricci_of_spinField_integrable` on
  `sphereSpinField` with non-zero intrinsic curvature.

## Source correspondence

- `moving_frame_and_spin_field_representations_of_submainfolds.tex`,
  Section 2.1 (Gauss–Codazzi–Ricci equations) and Section 2.2 (integrability derivation of the
  Gauss, Codazzi, and Ricci equations), `arXiv:2406.12855v1`.

## Formalization notes

None in the results of Sections 2.1 and 2.2 formalized here.
-/

namespace Papers.arxiv_2406_12855

open scoped BigOperators
open CliffordAlgebra

public section

/-! ### Integrability of the Spin Field and Gauss–Codazzi–Ricci Equations -/

/-- Curvature 2-form identity from integrability $\partial_\alpha \partial_\beta \psi =
\partial_\beta \partial_\alpha \psi$: on an open neighborhood $U$ of $x$, the bivector
curvature operator $\partial_\alpha \Omega_\beta - \partial_\beta \Omega_\alpha -
[\Omega_\alpha, \Omega_\beta]$ vanishes at $x$. -/
theorem killingBivector_curvature_eq_zero
    {U : Set (Fin 4 → ℝ)} {ψ : (Fin 4 → ℝ) → Cl19}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hkilling : SatisfiesKillingSpinEq U ψ omega H A)
    (hnorm : reverse (ψ x) * ψ x = 1) {alpha beta : Fin 4}
    (hOmega_alpha : DifferentiableClAt (fun y ↦ killingBivector omega H A y alpha) x)
    (hOmega_beta : DifferentiableClAt (fun y ↦ killingBivector omega H A y beta) x)
    (hint : partialCl alpha (partialCl beta ψ) x = partialCl beta (partialCl alpha ψ) x) :
    partialCl alpha (fun y ↦ killingBivector omega H A y beta) x -
      partialCl beta (fun y ↦ killingBivector omega H A y alpha) x -
      (killingBivector omega H A x alpha * killingBivector omega H A x beta -
        killingBivector omega H A x beta * killingBivector omega H A x alpha) = 0 := by
  have hks := (satisfiesKillingSpinEq_iff U ψ omega H A).mp hkilling
  have hdiff_x : DifferentiableClAt ψ x := hks.1 x hx
  have hev_beta : (fun y ↦ multivectorCoords (partialCl beta ψ y)) =ᶠ[nhds x]
      (fun y ↦ multivectorCoords (killingBivector omega H A y beta * ψ y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy; rw [hks.2 y hy beta]
  have hev_alpha : (fun y ↦ multivectorCoords (partialCl alpha ψ y)) =ᶠ[nhds x]
      (fun y ↦ multivectorCoords (killingBivector omega H A y alpha * ψ y)) := by
    filter_upwards [hU.mem_nhds hx] with y hy; rw [hks.2 y hy alpha]
  have h1 : partialCl alpha (partialCl beta ψ) x =
      partialCl alpha (fun y ↦ killingBivector omega H A y beta) x * ψ x +
      killingBivector omega H A x beta * (killingBivector omega H A x alpha * ψ x) := by
    rw [partialCl_def, hev_beta.fderiv_eq, ← partialCl_def,
      partialCl_mul alpha hOmega_beta hdiff_x, hks.2 x hx alpha]
  have h2 : partialCl beta (partialCl alpha ψ) x =
      partialCl beta (fun y ↦ killingBivector omega H A y alpha) x * ψ x +
      killingBivector omega H A x alpha * (killingBivector omega H A x beta * ψ x) := by
    rw [partialCl_def, hev_alpha.fderiv_eq, ← partialCl_def,
      partialCl_mul beta hOmega_alpha hdiff_x, hks.2 x hx beta]
  have hcurv_mul : (partialCl alpha (fun y ↦ killingBivector omega H A y beta) x -
      partialCl beta (fun y ↦ killingBivector omega H A y alpha) x -
      (killingBivector omega H A x alpha * killingBivector omega H A x beta -
        killingBivector omega H A x beta * killingBivector omega H A x alpha)) * ψ x = 0 := by
    have hsub := sub_eq_zero.mpr hint; rw [h1, h2] at hsub
    have halg : (partialCl alpha (fun y ↦ killingBivector omega H A y beta) x -
        partialCl beta (fun y ↦ killingBivector omega H A y alpha) x -
        (killingBivector omega H A x alpha * killingBivector omega H A x beta -
          killingBivector omega H A x beta * killingBivector omega H A x alpha)) * ψ x =
        (partialCl alpha (fun y ↦ killingBivector omega H A y beta) x * ψ x +
          killingBivector omega H A x beta * (killingBivector omega H A x alpha * ψ x)) -
        (partialCl beta (fun y ↦ killingBivector omega H A y alpha) x * ψ x +
          killingBivector omega H A x alpha * (killingBivector omega H A x beta * ψ x)) := by
      noncomm_ring
    rw [halg, hsub]
  have hnorm' : ψ x * reverse (ψ x) = 1 := mul_reverse_eq_one_of_reverse_mul_eq_one hnorm
  calc partialCl alpha (fun y ↦ killingBivector omega H A y beta) x -
        partialCl beta (fun y ↦ killingBivector omega H A y alpha) x -
        (killingBivector omega H A x alpha * killingBivector omega H A x beta -
          killingBivector omega H A x beta * killingBivector omega H A x alpha)
      = ((partialCl alpha (fun y ↦ killingBivector omega H A y beta) x -
          partialCl beta (fun y ↦ killingBivector omega H A y alpha) x -
          (killingBivector omega H A x alpha * killingBivector omega H A x beta -
            killingBivector omega H A x beta * killingBivector omega H A x alpha)) * ψ x) *
          reverse (ψ x) := by rw [mul_assoc, hnorm', mul_one]
    _ = 0 := by rw [hcurv_mul, zero_mul]

private theorem bivector_comm (I J K L : Fin 10) (hIJ : I ≠ J) (hKL : K ≠ L) :
    (eHat I * eHat J) * (eHat K * eHat L) - (eHat K * eHat L) * (eHat I * eHat J) =
      if (I = K ∧ J = L) ∨ (J = K ∧ I = L) then 0 else
        (if J = K then (2 * eta J) • (eHat I * eHat L) else 0) +
        (if I = L then (2 * eta I) • (eHat J * eHat K) else 0) -
        (if I = K then (2 * eta I) • (eHat J * eHat L) else 0) -
        (if J = L then (2 * eta J) • (eHat I * eHat K) else 0) := by
  by_cases hsame : (I = K ∧ J = L) ∨ (J = K ∧ I = L)
  · simp only [hsame, ↓reduceIte]
    rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sub_self _
    · rw [eHat_mul_eHat_of_ne hIJ]; noncomm_ring
  · simp only [hsame, ↓reduceIte]
    have h1 : (eHat I * eHat J) * (eHat K * eHat L) - (eHat K * eHat L) * (eHat I * eHat J) =
        (eHat I * (eHat J * (eHat K * eHat L) - (eHat K * eHat L) * eHat J)) +
        ((eHat I * (eHat K * eHat L) - (eHat K * eHat L) * eHat I) * eHat J) := by noncomm_ring
    rw [h1, eHat_comm_eHat_mul_eHat hKL J, eHat_comm_eHat_mul_eHat hKL I]
    simp only [mul_sub, sub_mul, mul_ite, ite_mul, mul_zero, zero_mul, mul_smul_comm,
      smul_mul_assoc]
    by_cases hJK : J = K
    · subst hJK
      have hIL : I ≠ L := fun h ↦ hsame (Or.inr ⟨rfl, h⟩)
      have hIK : I ≠ J := hIJ
      have hJL : J ≠ L := hKL
      simp only [hIL, hIK, hJL, ↓reduceIte, add_zero, sub_zero]
    · by_cases hIL : I = L
      · subst hIL
        have hIK : I ≠ K := hKL.symm
        have hJL : J ≠ I := hIJ.symm
        simp only [hJK, hIK, hJL, ↓reduceIte, zero_add, sub_zero]
        rw [eHat_mul_eHat_of_ne hJK, smul_neg]; abel
      · by_cases hIK : I = K
        · subst hIK
          have hJL : J ≠ L := fun h ↦ hsame (Or.inl ⟨rfl, h⟩)
          simp only [hJK, hIL, hJL, ↓reduceIte, zero_add, add_zero, sub_zero]
          rw [eHat_mul_eHat_of_ne hJL, smul_neg]; abel
        · by_cases hJL : J = L
          · subst hJL
            simp only [hJK, hIL, hIK, ↓reduceIte, zero_add, sub_zero]
            rw [eHat_mul_eHat_of_ne hIK, smul_neg]; abel
          · simp only [hJK, hIL, hIK, hJL, ↓reduceIte, add_zero, sub_self]

private theorem two_smul_sum_bivector {ι : Type*} [Fintype ι] (emb : ι ↪ Fin 10)
    (c : ι → ι → ℝ) (hc : ∀ a, c a a = 0) :
    (2 : ℝ) • ∑ a : ι, ∑ b : ι, c a b • (eHat (emb a) * eHat (emb b)) =
      ∑ a : ι, ∑ b : ι, (c a b - c b a) • (eHat (emb a) * eHat (emb b)) := by
  rw [two_smul]; conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : a = b
  · subst hab; simp [hc a]
  · rw [eHat_mul_eHat_of_ne (fun h ↦ hab (emb.injective h.symm)), smul_neg,
      ← sub_eq_add_neg, ← sub_smul]

private theorem bivector_doubleSum_comm {α β γ δ : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (f : α → β → ℝ) (g : γ → δ → ℝ)
    (u : α → β → Cl19) (v : γ → δ → Cl19) :
    (∑ a : α, ∑ b : β, f a b • u a b) * (∑ c : γ, ∑ d : δ, g c d • v c d) -
    (∑ c : γ, ∑ d : δ, g c d • v c d) * (∑ a : α, ∑ b : β, f a b • u a b) =
    ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, (f a b * g c d) • (u a b * v c d - v c d * u a b) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  have hprod2 : (∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, (g c d * f a b) • (v c d * u a b)) =
      ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, (f a b * g c d) • (v c d * u a b) := by
    calc (∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, (g c d * f a b) • (v c d * u a b))
        = ∑ d : δ, ∑ c : γ, ∑ a : α, ∑ b : β, (g c d * f a b) • (v c d * u a b) :=
            Finset.sum_comm
      _ = ∑ d : δ, ∑ a : α, ∑ c : γ, ∑ b : β, (g c d * f a b) • (v c d * u a b) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : α, ∑ d : δ, ∑ c : γ, ∑ b : β, (g c d * f a b) • (v c d * u a b) :=
            Finset.sum_comm
      _ = ∑ a : α, ∑ d : δ, ∑ b : β, ∑ c : γ, (g c d * f a b) • (v c d * u a b) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : α, ∑ b : β, ∑ d : δ, ∑ c : γ, (g c d * f a b) • (v c d * u a b) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, (f a b * g c d) • (v c d * u a b) :=
            Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by
                rw [mul_comm]
  rw [hprod2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ ↦ by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun d _ ↦ (smul_sub _ _ _).symm

private theorem sum4_eq_23 {α β δ : Type*} [Fintype α] [Fintype β] [Fintype δ] [DecidableEq β]
    (f : α → β → δ → Cl19) :
    (∑ a : α, ∑ b : β, ∑ c : β, ∑ d : δ, if b = c then f a b d else 0) =
      ∑ a : α, ∑ d : δ, ∑ b : β, f a b d := by
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem sum4_eq_14 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]
    (f : α → β → γ → Cl19) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : α, if a = d then f a b c else 0) =
      ∑ a : α, ∑ c : γ, ∑ b : β, f a b c := by
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem sum4_eq_13 {α β δ : Type*} [Fintype α] [Fintype β] [Fintype δ] [DecidableEq α]
    (f : α → β → δ → Cl19) :
    (∑ a : α, ∑ b : β, ∑ c : α, ∑ d : δ, if a = c then f a b d else 0) =
      ∑ a : α, ∑ d : δ, ∑ b : β, f a b d := by
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem sum4_eq_24 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β]
    (f : α → β → γ → Cl19) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : β, if b = d then f a b c else 0) =
      ∑ a : α, ∑ c : γ, ∑ b : β, f a b c :=
  Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

private theorem bivectorBlock_comm {ι : Type*} [Fintype ι]
    (emb : ι ↪ Fin 10) (M₁ M₂ : ι → ι → ℝ)
    (hM₁ : ∀ a b, M₁ a b = -M₁ b a) (hM₂ : ∀ a b, M₂ a b = -M₂ b a) :
    ((1 / 4 : ℝ) • ∑ a : ι, ∑ b : ι, M₁ a b • (eHat (emb a) * eHat (emb b))) *
      ((1 / 4 : ℝ) • ∑ c : ι, ∑ d : ι, M₂ c d • (eHat (emb c) * eHat (emb d))) -
    ((1 / 4 : ℝ) • ∑ c : ι, ∑ d : ι, M₂ c d • (eHat (emb c) * eHat (emb d))) *
      ((1 / 4 : ℝ) • ∑ a : ι, ∑ b : ι, M₁ a b • (eHat (emb a) * eHat (emb b))) =
    (1 / 4 : ℝ) • ∑ a : ι, ∑ b : ι,
      (∑ c : ι, eta (emb c) * (M₁ a c * M₂ c b - M₂ a c * M₁ c b)) •
        (eHat (emb a) * eHat (emb b)) := by
  classical
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, bivector_doubleSum_comm]
  have hterm : ∀ a b c d : ι,
      (M₁ a b * M₂ c d) • ((eHat (emb a) * eHat (emb b)) * (eHat (emb c) * eHat (emb d)) -
        (eHat (emb c) * eHat (emb d)) * (eHat (emb a) * eHat (emb b))) =
      (if b = c then (if a = d then 0 else
        (2 * eta (emb b) * M₁ a b * M₂ b d) • (eHat (emb a) * eHat (emb d))) else 0) +
      (if a = d then (if b = c then 0 else
        (2 * eta (emb a) * M₁ a b * M₂ c a) • (eHat (emb b) * eHat (emb c))) else 0) +
      (if a = c then (if b = d then 0 else
        (2 * eta (emb a) * M₁ b a * M₂ a d) • (eHat (emb b) * eHat (emb d))) else 0) +
      (if b = d then (if a = c then 0 else
        (2 * eta (emb b) * M₁ a b * M₂ b c) • (eHat (emb a) * eHat (emb c))) else 0) := by
    intro a b c d
    by_cases hab : a = b
    · subst hab; have h0 : M₁ a a = 0 := by have := hM₁ a a; linarith
      simp [h0]
    · by_cases hcd : c = d
      · subst hcd; have h0 : M₂ c c = 0 := by have := hM₂ c c; linarith
        simp only [h0, mul_zero, zero_smul]
        by_cases hbc : b = c <;> by_cases hac : a = c <;> simp [hbc, hac, h0]
      · rw [bivector_comm (emb a) (emb b) (emb c) (emb d)
          (fun h ↦ hab (emb.injective h)) (fun h ↦ hcd (emb.injective h))]
        simp only [emb.injective.eq_iff]
        by_cases hsame : (a = c ∧ b = d) ∨ (b = c ∧ a = d)
        · simp only [hsame, ↓reduceIte, smul_zero]
          rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hab, Ne.symm hab]
        · simp only [hsame, ↓reduceIte, smul_add, smul_sub, smul_ite, smul_zero, smul_smul]
          by_cases hbc : b = c
          · subst hbc
            have had : a ≠ d := fun h ↦ hsame (Or.inr ⟨rfl, h⟩)
            have hac : a ≠ b := hab
            have hbd : b ≠ d := hcd
            simp only [had, hac, hbd, ↓reduceIte, add_zero, sub_zero]
            congr 1; ring
          · by_cases had : a = d
            · subst had
              have hac : a ≠ c := fun h ↦ hcd h.symm
              have hbd : b ≠ a := Ne.symm hab
              simp only [hbc, hac, hbd, ↓reduceIte, zero_add, add_zero, sub_zero]
              congr 1; ring
            · by_cases hac : a = c
              · subst hac
                have hbd : b ≠ d := fun h ↦ hsame (Or.inl ⟨rfl, h⟩)
                simp only [hbc, had, hbd, ↓reduceIte, zero_add, add_zero, sub_zero, zero_sub,
                  ← neg_smul]
                rw [hM₁ b a]; congr 1; ring
              · by_cases hbd : b = d
                · subst hbd
                  simp only [hbc, had, hac, ↓reduceIte, zero_add, add_zero, sub_zero, zero_sub]
                  rw [← neg_smul, hM₂ b c]; congr 1; ring
                · simp only [hbc, had, hac, hbd, ↓reduceIte, add_zero, sub_self]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum4_eq_23 (fun a b d ↦ if a = d then 0 else
      (2 * eta (emb b) * M₁ a b * M₂ b d) • (eHat (emb a) * eHat (emb d))),
    sum4_eq_14 (fun a b c ↦ if b = c then 0 else
      (2 * eta (emb a) * M₁ a b * M₂ c a) • (eHat (emb b) * eHat (emb c))),
    sum4_eq_13 (fun a b d ↦ if b = d then 0 else
      (2 * eta (emb a) * M₁ b a * M₂ a d) • (eHat (emb b) * eHat (emb d))),
    sum4_eq_24 (fun a b c ↦ if a = c then 0 else
      (2 * eta (emb b) * M₁ a b * M₂ b c) • (eHat (emb a) * eHat (emb c)))]
  have s2 : (∑ c : ι, ∑ a : ι, ∑ b : ι, if b = a then 0 else
      (2 * eta (emb c) * M₁ c b * M₂ a c) • (eHat (emb b) * eHat (emb a))) =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, if a = b then 0 else
        (2 * eta (emb c) * M₁ b c * M₂ a c) • (eHat (emb a) * eHat (emb b)) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, Ne.symm hab, ↓reduceIte]
      rw [eHat_mul_eHat_of_ne (fun h ↦ hab (emb.injective h.symm)), hM₁ c b]
      simp only [mul_neg, neg_mul, smul_neg, neg_smul, neg_neg]
  have s3 : (∑ c : ι, ∑ b : ι, ∑ a : ι, if a = b then 0 else
      (2 * eta (emb c) * M₁ a c * M₂ c b) • (eHat (emb a) * eHat (emb b))) =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, if a = b then 0 else
        (2 * eta (emb c) * M₁ a c * M₂ c b) • (eHat (emb a) * eHat (emb b)) := by
    rw [Finset.sum_comm]
    have hsw : ∀ b : ι, (∑ c : ι, ∑ a : ι, if a = b then 0 else
        (2 * eta (emb c) * M₁ a c * M₂ c b) • (eHat (emb a) * eHat (emb b))) =
        ∑ a : ι, ∑ c : ι, if a = b then 0 else
          (2 * eta (emb c) * M₁ a c * M₂ c b) • (eHat (emb a) * eHat (emb b)) :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hsw]; rw [Finset.sum_comm]
  have s4 : (∑ a : ι, ∑ c : ι, ∑ b : ι, if a = c then 0 else
      (2 * eta (emb b) * M₁ a b * M₂ b c) • (eHat (emb a) * eHat (emb c))) =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, if a = b then 0 else
        (2 * eta (emb c) * M₁ a c * M₂ c b) • (eHat (emb a) * eHat (emb b)) := rfl
  rw [s2, s3, s4]
  have hsum_add : ∀ s₁ s₂ s₃ s₄ : ι → ι → Cl19,
      ((∑ a : ι, ∑ b : ι, s₁ a b) + (∑ a : ι, ∑ b : ι, s₂ a b) +
        (∑ a : ι, ∑ b : ι, s₃ a b) + (∑ a : ι, ∑ b : ι, s₄ a b)) =
      ∑ a : ι, ∑ b : ι, (s₁ a b + s₂ a b + s₃ a b + s₄ a b) := by
    intro s₁ s₂ s₃ s₄
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [hsum_add]
  let C : ι → ι → ℝ := fun a b ↦
    if a = b then 0 else ∑ c : ι, eta (emb c) * (3 * M₁ a c * M₂ c b - M₂ a c * M₁ c b)
  have hmerge : ∑ a : ι, ∑ b : ι, (
      (∑ c : ι, if a = b then 0 else
        (2 * eta (emb c) * M₁ a c * M₂ c b) • (eHat (emb a) * eHat (emb b))) +
      (∑ c : ι, if a = b then 0 else
        (2 * eta (emb c) * M₁ b c * M₂ a c) • (eHat (emb a) * eHat (emb b))) +
      (∑ c : ι, if a = b then 0 else
        (2 * eta (emb c) * M₁ a c * M₂ c b) • (eHat (emb a) * eHat (emb b))) +
      (∑ c : ι, if a = b then 0 else
        (2 * eta (emb c) * M₁ a c * M₂ c b) • (eHat (emb a) * eHat (emb b)))) =
      (2 : ℝ) • ∑ a : ι, ∑ b : ι, C a b • (eHat (emb a) * eHat (emb b)) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a = b
    · subst hab; simp [C]
    · simp only [hab, ↓reduceIte, C, ← Finset.sum_add_distrib, Finset.sum_smul]
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← add_smul, ← add_smul, ← add_smul, smul_smul, hM₁ b c]; congr 1; ring
  have hCdiag : ∀ a, C a a = 0 := fun a ↦ ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  rw [hmerge, two_smul_sum_bivector emb C hCdiag, Finset.smul_sum]
  symm; rw [Finset.smul_sum]; symm
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.smul_sum]; symm; rw [Finset.smul_sum]; symm
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : a = b
  · subst hab; simp only [C, ↓reduceIte, sub_self, zero_smul, smul_zero]
    symm; apply smul_eq_zero_of_right; apply smul_eq_zero_of_left
    apply Finset.sum_eq_zero; intro c _
    rw [hM₁ a c, hM₂ c a]; ring
  · simp only [C, hab, Ne.symm hab, ↓reduceIte, smul_smul]
    congr 1; rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hM₁ b c, hM₂ c a, hM₂ b c, hM₁ c a]; ring

private theorem tt_tn_comm {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    (homega : ∀ x alpha mu nu, omega x alpha mu nu = -omega x alpha nu mu)
    (x : Fin 4 → ℝ) (alpha beta : Fin 4) :
    ((1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ sigma : Fin 4,
      omega x alpha mu sigma • (eHat (tangentIdx mu) * eHat (tangentIdx sigma))) *
    ((1 / 2 : ℝ) • ∑ tau : Fin 4, ∑ j : Fin 6,
      H x beta tau j • (eHat (tangentIdx tau) * eHat (normalIdx j))) -
    ((1 / 2 : ℝ) • ∑ tau : Fin 4, ∑ j : Fin 6,
      H x beta tau j • (eHat (tangentIdx tau) * eHat (normalIdx j))) *
    ((1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ sigma : Fin 4,
      omega x alpha mu sigma • (eHat (tangentIdx mu) * eHat (tangentIdx sigma))) =
    (1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ j : Fin 6,
      (∑ sigma : Fin 4, eta (tangentIdx sigma) * omega x alpha mu sigma * H x beta sigma j) •
        (eHat (tangentIdx mu) * eHat (normalIdx j)) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (1 / 2 : ℝ) (1 / 4 : ℝ), ← smul_sub,
    bivector_doubleSum_comm]
  have hterm : ∀ mu sigma tau : Fin 4, ∀ j : Fin 6,
      (omega x alpha mu sigma * H x beta tau j) •
        ((eHat (tangentIdx mu) * eHat (tangentIdx sigma)) *
          (eHat (tangentIdx tau) * eHat (normalIdx j)) -
        (eHat (tangentIdx tau) * eHat (normalIdx j)) *
          (eHat (tangentIdx mu) * eHat (tangentIdx sigma))) =
      (if sigma = tau then
        (2 * eta (tangentIdx sigma) * omega x alpha mu sigma * H x beta sigma j) •
          (eHat (tangentIdx mu) * eHat (normalIdx j)) else 0) +
      (if mu = tau then
        (2 * eta (tangentIdx mu) * omega x alpha sigma mu * H x beta mu j) •
          (eHat (tangentIdx sigma) * eHat (normalIdx j)) else 0) := by
    intro mu sigma tau j
    by_cases hms : mu = sigma
    · subst hms; have h0 : omega x alpha mu mu = 0 := by have := homega x alpha mu mu; linarith
      simp [h0]
    · rw [bivector_comm (tangentIdx mu) (tangentIdx sigma) (tangentIdx tau) (normalIdx j)
        (fun h ↦ hms (tangentIdx_injective h)) (tangentIdx_ne_normalIdx tau j)]
      simp only [tangentIdx_inj, tangentIdx_ne_normalIdx, and_false, or_self, ↓reduceIte,
        smul_add, smul_sub, smul_ite, smul_zero, smul_smul]
      by_cases hst : sigma = tau <;> by_cases hmt : mu = tau
      · exact absurd (hmt.trans hst.symm) hms
      · subst hst; simp only [hmt, ↓reduceIte, add_zero, sub_zero]
        congr 1; ring
      · subst hmt; simp only [hst, ↓reduceIte, zero_add, add_zero, zero_sub, sub_zero, ← neg_smul]
        rw [homega x alpha mu sigma]; congr 1; ring
      · simp [hst, hmt]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum4_eq_23 (fun mu sigma j ↦ (2 * eta (tangentIdx sigma) * omega x alpha mu sigma *
        H x beta sigma j) • (eHat (tangentIdx mu) * eHat (normalIdx j))),
    sum4_eq_13 (fun a b d ↦ (2 * eta (tangentIdx a) * omega x alpha b a *
        H x beta a d) • (eHat (tangentIdx b) * eHat (normalIdx d))),
    smul_add]
  have hswap : (∑ a : Fin 4, ∑ d : Fin 6, ∑ b : Fin 4,
      (2 * eta (tangentIdx a) * omega x alpha b a * H x beta a d) •
        (eHat (tangentIdx b) * eHat (normalIdx d))) =
      ∑ b : Fin 4, ∑ d : Fin 6, ∑ a : Fin 4,
        (2 * eta (tangentIdx a) * omega x alpha b a * H x beta a d) •
          (eHat (tangentIdx b) * eHat (normalIdx d)) := by
    calc (∑ a : Fin 4, ∑ d : Fin 6, ∑ b : Fin 4,
          (2 * eta (tangentIdx a) * omega x alpha b a * H x beta a d) •
            (eHat (tangentIdx b) * eHat (normalIdx d)))
        = ∑ d : Fin 6, ∑ a : Fin 4, ∑ b : Fin 4,
            (2 * eta (tangentIdx a) * omega x alpha b a * H x beta a d) •
              (eHat (tangentIdx b) * eHat (normalIdx d)) := Finset.sum_comm
      _ = ∑ d : Fin 6, ∑ b : Fin 4, ∑ a : Fin 4,
            (2 * eta (tangentIdx a) * omega x alpha b a * H x beta a d) •
              (eHat (tangentIdx b) * eHat (normalIdx d)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ b : Fin 4, ∑ d : Fin 6, ∑ a : Fin 4,
            (2 * eta (tangentIdx a) * omega x alpha b a * H x beta a d) •
              (eHat (tangentIdx b) * eHat (normalIdx d)) := Finset.sum_comm
  rw [hswap, ← two_smul ℝ, smul_smul]
  have h14 : (2 : ℝ) * (1 / 4 * (1 / 2)) = 1 / 4 := by norm_num
  rw [h14, Finset.smul_sum]; symm; rw [Finset.smul_sum]; symm
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  rw [Finset.smul_sum]; symm; rw [Finset.smul_sum]; symm
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.smul_sum, Finset.sum_smul]
  symm; rw [Finset.smul_sum]; symm
  refine Finset.sum_congr rfl fun sigma _ ↦ ?_
  rw [smul_smul, smul_smul]; congr 1; ring

private theorem tn_nn_comm {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hA : ∀ x alpha i j, A x alpha i j = -A x alpha j i)
    (x : Fin 4 → ℝ) (alpha beta : Fin 4) :
    ((1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ k : Fin 6,
      H x alpha mu k • (eHat (tangentIdx mu) * eHat (normalIdx k))) *
    ((1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
      A x beta i j • (eHat (normalIdx i) * eHat (normalIdx j))) -
    ((1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
      A x beta i j • (eHat (normalIdx i) * eHat (normalIdx j))) *
    ((1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ k : Fin 6,
      H x alpha mu k • (eHat (tangentIdx mu) * eHat (normalIdx k))) =
    (1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ j : Fin 6,
      (∑ k : Fin 6, H x alpha mu k * A x beta k j) •
        (eHat (tangentIdx mu) * eHat (normalIdx j)) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (1 / 4 : ℝ) (1 / 2 : ℝ), ← smul_sub,
    bivector_doubleSum_comm]
  have hterm : ∀ mu : Fin 4, ∀ k i j : Fin 6,
      (H x alpha mu k * A x beta i j) •
        ((eHat (tangentIdx mu) * eHat (normalIdx k)) * (eHat (normalIdx i) * eHat (normalIdx j)) -
        (eHat (normalIdx i) * eHat (normalIdx j)) * (eHat (tangentIdx mu) * eHat (normalIdx k))) =
      (if k = i then (2 * H x alpha mu k * A x beta k j) •
          (eHat (tangentIdx mu) * eHat (normalIdx j)) else 0) +
      (if k = j then (2 * H x alpha mu k * A x beta k i) •
          (eHat (tangentIdx mu) * eHat (normalIdx i)) else 0) := by
    intro mu k i j
    by_cases hij : i = j
    · subst hij; have h0 : A x beta i i = 0 := by have := hA x beta i i; linarith
      simp only [h0, mul_zero, zero_smul]
      by_cases hki : k = i
      · subst hki; simp [h0]
      · simp [hki]
    · rw [bivector_comm (tangentIdx mu) (normalIdx k) (normalIdx i) (normalIdx j)
        (tangentIdx_ne_normalIdx mu k) (fun h ↦ hij (normalIdx_injective h))]
      simp only [normalIdx_inj, tangentIdx_ne_normalIdx, eta_normalIdx, mul_one,
        and_false, false_and, or_self, ↓reduceIte, smul_add, smul_sub, smul_ite, smul_zero,
        smul_smul]
      by_cases hki : k = i <;> by_cases hkj : k = j
      · exact absurd (hki.symm.trans hkj) hij
      · subst hki; simp only [hkj, ↓reduceIte, add_zero, sub_zero]
        congr 1; ring
      · subst hkj; simp only [hki, ↓reduceIte, zero_add, add_zero, zero_sub, sub_zero]
        rw [← neg_smul, hA x beta i k]; congr 1; ring
      · simp [hki, hkj]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum4_eq_23 (fun mu k j ↦
      (2 * H x alpha mu k * A x beta k j) • (eHat (tangentIdx mu) * eHat (normalIdx j))),
    sum4_eq_24 (fun mu k i ↦
      (2 * H x alpha mu k * A x beta k i) • (eHat (tangentIdx mu) * eHat (normalIdx i))),
    smul_add, ← two_smul ℝ, smul_smul]
  have h14 : (2 : ℝ) * (1 / 2 * (1 / 4)) = 1 / 4 := by norm_num
  rw [h14, Finset.smul_sum]; symm; rw [Finset.smul_sum]; symm
  refine Finset.sum_congr rfl fun mu _ ↦ ?_
  rw [Finset.smul_sum]; symm; rw [Finset.smul_sum]; symm
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.smul_sum, Finset.sum_smul]
  symm; rw [Finset.smul_sum]; symm
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, smul_smul]; congr 1; ring

private theorem two_smul_sum_bivector_offDiag {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (emb : ι ↪ Fin 10) (f : κ → ι → ι → ℝ) :
    (∑ a : ι, ∑ b : ι, ∑ k : κ, if a = b then 0 else
      (-(2 * f k a b)) • (eHat (emb a) * eHat (emb b))) =
    ∑ a : ι, ∑ b : ι, (-(∑ k : κ, (f k a b - f k b a))) • (eHat (emb a) * eHat (emb b)) := by
  have h2 : (∑ a : ι, ∑ b : ι, ∑ k : κ, if a = b then 0 else
      (-(2 * f k a b)) • (eHat (emb a) * eHat (emb b))) =
      (2 : ℝ) • ∑ a : ι, ∑ b : ι, (if a = b then (0 : ℝ) else -(∑ k : κ, f k a b)) •
        (eHat (emb a) * eHat (emb b)) := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte, neg_smul, Finset.sum_neg_distrib, smul_neg, ← Finset.sum_smul,
        smul_smul]
      congr 1; rw [Finset.mul_sum]
  have h2b := two_smul_sum_bivector emb
    (fun a b ↦ if a = b then (0 : ℝ) else -(∑ k : κ, f k a b)) (fun _ ↦ by simp)
  rw [h2, h2b]; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hab : a = b
  · subst hab; simp
  · simp only [hab, Ne.symm hab, ↓reduceIte, Finset.sum_sub_distrib]
    exact congrArg (· • _) (by ring)

private theorem tn_tn_comm (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    (x : Fin 4 → ℝ) (alpha beta : Fin 4) :
    ((1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ i : Fin 6,
      H x alpha mu i • (eHat (tangentIdx mu) * eHat (normalIdx i))) *
    ((1 / 2 : ℝ) • ∑ nu : Fin 4, ∑ j : Fin 6,
      H x beta nu j • (eHat (tangentIdx nu) * eHat (normalIdx j))) -
    ((1 / 2 : ℝ) • ∑ nu : Fin 4, ∑ j : Fin 6,
      H x beta nu j • (eHat (tangentIdx nu) * eHat (normalIdx j))) *
    ((1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ i : Fin 6,
      H x alpha mu i • (eHat (tangentIdx mu) * eHat (normalIdx i))) =
    ((1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
      (-(∑ i : Fin 6, (H x alpha mu i * H x beta nu i - H x beta mu i * H x alpha nu i))) •
        (eHat (tangentIdx mu) * eHat (tangentIdx nu))) +
    ((1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
      (-(∑ mu : Fin 4, eta (tangentIdx mu) *
        (H x alpha mu i * H x beta mu j - H x beta mu i * H x alpha mu j))) •
        (eHat (normalIdx i) * eHat (normalIdx j))) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, bivector_doubleSum_comm]
  have hterm : ∀ mu : Fin 4, ∀ i : Fin 6, ∀ nu : Fin 4, ∀ j : Fin 6,
      (H x alpha mu i * H x beta nu j) •
        ((eHat (tangentIdx mu) * eHat (normalIdx i)) * (eHat (tangentIdx nu) * eHat (normalIdx j)) -
        (eHat (tangentIdx nu) * eHat (normalIdx j)) * (eHat (tangentIdx mu) * eHat (normalIdx i))) =
      (if i = j then (if mu = nu then 0 else (-(2 * H x alpha mu i * H x beta nu i)) •
          (eHat (tangentIdx mu) * eHat (tangentIdx nu))) else 0) +
      (if mu = nu then (if i = j then 0 else
        (-(2 * eta (tangentIdx mu) * H x alpha mu i * H x beta mu j)) •
          (eHat (normalIdx i) * eHat (normalIdx j))) else 0) := by
    intro mu i nu j
    by_cases hij : i = j <;> by_cases hmn : mu = nu
    · subst hij; subst hmn; simp
    · rw [bivector_comm (tangentIdx mu) (normalIdx i) (tangentIdx nu) (normalIdx j)
        (tangentIdx_ne_normalIdx mu i) (tangentIdx_ne_normalIdx nu j)]
      subst hij
      simp only [tangentIdx_inj, tangentIdx_ne_normalIdx, normalIdx_ne_tangentIdx,
        eta_normalIdx, mul_one, hmn, false_and, and_false, or_self, ↓reduceIte,
        add_zero, zero_sub, sub_zero, smul_neg, neg_smul, smul_smul]
      congr 1; ring
    · rw [bivector_comm (tangentIdx mu) (normalIdx i) (tangentIdx nu) (normalIdx j)
        (tangentIdx_ne_normalIdx mu i) (tangentIdx_ne_normalIdx nu j)]
      subst hmn
      simp only [normalIdx_inj, tangentIdx_ne_normalIdx, normalIdx_ne_tangentIdx,
        hij, and_false, or_self, ↓reduceIte, zero_add, add_zero, zero_sub, sub_zero,
        smul_neg, neg_smul, smul_smul]
      congr 1; ring
    · rw [bivector_comm (tangentIdx mu) (normalIdx i) (tangentIdx nu) (normalIdx j)
        (tangentIdx_ne_normalIdx mu i) (tangentIdx_ne_normalIdx nu j)]
      simp [tangentIdx_inj, normalIdx_inj, tangentIdx_ne_normalIdx, normalIdx_ne_tangentIdx,
        hij, hmn]
  simp_rw [hterm, Finset.sum_add_distrib]
  have s1 := two_smul_sum_bivector_offDiag ⟨tangentIdx, tangentIdx_injective⟩
    (fun i mu nu ↦ H x alpha mu i * H x beta nu i)
  have s2 := two_smul_sum_bivector_offDiag ⟨normalIdx, normalIdx_injective⟩
    (fun mu i j ↦ eta (tangentIdx mu) * H x alpha mu i * H x beta mu j)
  simp only [Function.Embedding.coeFn_mk] at s1 s2
  simp_rw [← mul_assoc] at s1 s2
  rw [sum4_eq_24 (fun mu i nu ↦ if mu = nu then 0 else
      (-(2 * H x alpha mu i * H x beta nu i)) • (eHat (tangentIdx mu) * eHat (tangentIdx nu))),
    sum4_eq_13 (fun mu i j ↦ if i = j then 0 else
      (-(2 * eta (tangentIdx mu) * H x alpha mu i * H x beta mu j)) •
        (eHat (normalIdx i) * eHat (normalIdx j))), s1]
  have hswap : (∑ a : Fin 4, ∑ d : Fin 6, ∑ b : Fin 6, if b = d then 0 else
      (-(2 * eta (tangentIdx a) * H x alpha a b * H x beta a d)) •
        (eHat (normalIdx b) * eHat (normalIdx d))) =
      ∑ b : Fin 6, ∑ d : Fin 6, ∑ a : Fin 4, if b = d then 0 else
        (-(2 * eta (tangentIdx a) * H x alpha a b * H x beta a d)) •
          (eHat (normalIdx b) * eHat (normalIdx d)) := by
    calc (∑ a : Fin 4, ∑ d : Fin 6, ∑ b : Fin 6, if b = d then 0 else
          (-(2 * eta (tangentIdx a) * H x alpha a b * H x beta a d)) •
            (eHat (normalIdx b) * eHat (normalIdx d)))
        = ∑ d : Fin 6, ∑ a : Fin 4, ∑ b : Fin 6, if b = d then 0 else
            (-(2 * eta (tangentIdx a) * H x alpha a b * H x beta a d)) •
              (eHat (normalIdx b) * eHat (normalIdx d)) := Finset.sum_comm
      _ = ∑ d : Fin 6, ∑ b : Fin 6, ∑ a : Fin 4, if b = d then 0 else
            (-(2 * eta (tangentIdx a) * H x alpha a b * H x beta a d)) •
              (eHat (normalIdx b) * eHat (normalIdx d)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ b : Fin 6, ∑ d : Fin 6, ∑ a : Fin 4, if b = d then 0 else
            (-(2 * eta (tangentIdx a) * H x alpha a b * H x beta a d)) •
              (eHat (normalIdx b) * eHat (normalIdx d)) := Finset.sum_comm
  rw [hswap, s2, smul_add]
  have h12 : (1 / 2 * (1 / 2) : ℝ) = 1 / 4 := by norm_num
  rw [h12]; congr 1
  · congr 1; refine Finset.sum_congr rfl fun mu _ ↦ Finset.sum_congr rfl fun nu _ ↦ ?_
    congr 1; congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  · congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; congr 1; refine Finset.sum_congr rfl fun mu _ ↦ by ring

private theorem add_doubleSum_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ℝ) (a b : ι → κ → ℝ) (v : ι → κ → Cl19) :
    (c • ∑ i : ι, ∑ j : κ, a i j • v i j) + (c • ∑ i : ι, ∑ j : κ, b i j • v i j) =
      c • ∑ i : ι, ∑ j : κ, (a i j + b i j) • v i j := by
  rw [← smul_add, ← Finset.sum_add_distrib]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ (add_smul _ _ _).symm

private theorem sub_sub_doubleSum_smul {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ℝ) (a b d : ι → κ → ℝ) (v : ι → κ → Cl19) :
    (c • ∑ i : ι, ∑ j : κ, a i j • v i j) - (c • ∑ i : ι, ∑ j : κ, b i j • v i j) -
    (c • ∑ i : ι, ∑ j : κ, d i j • v i j) =
      c • ∑ i : ι, ∑ j : κ, (a i j - b i j - d i j) • v i j := by
  rw [← smul_sub, ← smul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← sub_smul, ← sub_smul]

private theorem killingBivector_comm
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (homega : ∀ x alpha mu nu, omega x alpha mu nu = -omega x alpha nu mu)
    (hA : ∀ x alpha i j, A x alpha i j = -A x alpha j i) (x : Fin 4 → ℝ) (alpha beta : Fin 4) :
    killingBivector omega H A x alpha * killingBivector omega H A x beta -
      killingBivector omega H A x beta * killingBivector omega H A x alpha =
      ((1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
        ((∑ sigma : Fin 4, eta (tangentIdx sigma) *
          (omega x alpha mu sigma * omega x beta sigma nu -
            omega x beta mu sigma * omega x alpha sigma nu)) -
        (∑ i : Fin 6, (H x alpha mu i * H x beta nu i - H x beta mu i * H x alpha nu i))) •
          (eHat (tangentIdx mu) * eHat (tangentIdx nu))) +
      ((1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ j : Fin 6,
        ((∑ sigma : Fin 4, eta (tangentIdx sigma) *
          (omega x alpha mu sigma * H x beta sigma j -
            omega x beta mu sigma * H x alpha sigma j)) +
        (∑ k : Fin 6, (H x alpha mu k * A x beta k j - H x beta mu k * A x alpha k j))) •
          (eHat (tangentIdx mu) * eHat (normalIdx j))) +
      ((1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
        ((∑ k : Fin 6, (A x alpha i k * A x beta k j - A x beta i k * A x alpha k j)) -
        (∑ mu : Fin 4, eta (tangentIdx mu) *
          (H x alpha mu i * H x beta mu j - H x beta mu i * H x alpha mu j))) •
          (eHat (normalIdx i) * eHat (normalIdx j))) := by
  let TT : Fin 4 → Cl19 := fun gamma ↦ (1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
    omega x gamma mu nu • (eHat (tangentIdx mu) * eHat (tangentIdx nu))
  let TN : Fin 4 → Cl19 := fun gamma ↦ (1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ i : Fin 6,
    H x gamma mu i • (eHat (tangentIdx mu) * eHat (normalIdx i))
  let NN : Fin 4 → Cl19 := fun gamma ↦ (1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
    A x gamma i j • (eHat (normalIdx i) * eHat (normalIdx j))
  have hTT_NN : ∀ gamma delta : Fin 4, TT gamma * NN delta - NN delta * TT gamma = 0 := by
    intro gamma delta; dsimp only [TT, NN]
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, bivector_doubleSum_comm]
    apply smul_eq_zero_of_right
    refine Finset.sum_eq_zero fun mu _ ↦ Finset.sum_eq_zero fun nu _ ↦
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ smul_eq_zero_of_right _ ?_
    by_cases hmn : mu = nu
    · subst hmn; rw [eHat_mul_self, Algebra.commutes, sub_self]
    · by_cases hij : i = j
      · subst hij; rw [eHat_mul_self, ← Algebra.commutes, sub_self]
      · rw [bivector_comm (tangentIdx mu) (tangentIdx nu) (normalIdx i) (normalIdx j)
          (fun h ↦ hmn (tangentIdx_injective h)) (fun h ↦ hij (normalIdx_injective h))]
        simp [tangentIdx_ne_normalIdx]
  have hTT := bivectorBlock_comm ⟨tangentIdx, tangentIdx_injective⟩
    (omega x alpha) (omega x beta) (homega x alpha) (homega x beta)
  have hNN := bivectorBlock_comm ⟨normalIdx, normalIdx_injective⟩
    (A x alpha) (A x beta) (hA x alpha) (hA x beta)
  have hTN := tn_tn_comm H x alpha beta
  have hTT_TN : (TT alpha * TN beta - TN beta * TT alpha) -
      (TT beta * TN alpha - TN alpha * TT beta) =
      (1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ j : Fin 6,
        (∑ sigma : Fin 4, eta (tangentIdx sigma) *
          (omega x alpha mu sigma * H x beta sigma j - omega x beta mu sigma * H x alpha sigma j)) •
          (eHat (tangentIdx mu) * eHat (normalIdx j)) := by
    dsimp only [TT, TN]
    rw [tt_tn_comm homega x alpha beta, tt_tn_comm homega x beta alpha, ← smul_sub,
      ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_smul, ← Finset.sum_sub_distrib]
    exact congrArg (· • _) (Finset.sum_congr rfl fun sigma _ ↦ by ring)
  have hTN_NN : (TN alpha * NN beta - NN beta * TN alpha) -
      (TN beta * NN alpha - NN alpha * TN beta) =
      (1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ j : Fin 6,
        (∑ k : Fin 6, (H x alpha mu k * A x beta k j - H x beta mu k * A x alpha k j)) •
          (eHat (tangentIdx mu) * eHat (normalIdx j)) := by
    dsimp only [TN, NN]
    rw [tn_nn_comm hA x alpha beta, tn_nn_comm hA x beta alpha, ← smul_sub,
      ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun mu _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sub_smul, ← Finset.sum_sub_distrib]
  rw [killingBivector_def, killingBivector_def]
  have hc1 := hTT_NN alpha beta; have hc2 := hTT_NN beta alpha
  have hdecomp :
      (TT alpha + TN alpha + NN alpha) * (TT beta + TN beta + NN beta) -
        (TT beta + TN beta + NN beta) * (TT alpha + TN alpha + NN alpha) =
      (TT alpha * TT beta - TT beta * TT alpha) + (TN alpha * TN beta - TN beta * TN alpha) +
      ((TT alpha * TN beta - TN beta * TT alpha) - (TT beta * TN alpha - TN alpha * TT beta)) +
      ((TN alpha * NN beta - NN beta * TN alpha) - (TN beta * NN alpha - NN alpha * TN beta)) +
      (NN alpha * NN beta - NN beta * NN alpha) := by
    calc (TT alpha + TN alpha + NN alpha) * (TT beta + TN beta + NN beta) -
          (TT beta + TN beta + NN beta) * (TT alpha + TN alpha + NN alpha)
        = (TT alpha * TT beta - TT beta * TT alpha) + (TN alpha * TN beta - TN beta * TN alpha) +
          ((TT alpha * TN beta - TN beta * TT alpha) - (TT beta * TN alpha - TN alpha * TT beta)) +
          ((TN alpha * NN beta - NN beta * TN alpha) - (TN beta * NN alpha - NN alpha * TN beta)) +
          (NN alpha * NN beta - NN beta * NN alpha) +
          (TT alpha * NN beta - NN beta * TT alpha) -
          (TT beta * NN alpha - NN alpha * TT beta) := by noncomm_ring
      _ = _ := by rw [hc1, hc2, add_zero, sub_zero]
  simp only [Function.Embedding.coeFn_mk, eta_normalIdx, one_mul] at hTT hNN
  have h1 := add_doubleSum_smul (1 / 4 : ℝ)
    (fun mu nu ↦ ∑ sigma : Fin 4, eta (tangentIdx sigma) *
      (omega x alpha mu sigma * omega x beta sigma nu -
        omega x beta mu sigma * omega x alpha sigma nu))
    (fun mu nu ↦ -(∑ i : Fin 6, (H x alpha mu i * H x beta nu i - H x beta mu i * H x alpha nu i)))
    (fun mu nu ↦ eHat (tangentIdx mu) * eHat (tangentIdx nu))
  have h2 := add_doubleSum_smul (1 / 2 : ℝ)
    (fun mu j ↦ ∑ sigma : Fin 4, eta (tangentIdx sigma) *
      (omega x alpha mu sigma * H x beta sigma j - omega x beta mu sigma * H x alpha sigma j))
    (fun mu j ↦ ∑ k : Fin 6, (H x alpha mu k * A x beta k j - H x beta mu k * A x alpha k j))
    (fun mu j ↦ eHat (tangentIdx mu) * eHat (normalIdx j))
  have h3 := add_doubleSum_smul (1 / 4 : ℝ)
    (fun i j ↦ -(∑ mu : Fin 4, eta (tangentIdx mu) *
      (H x alpha mu i * H x beta mu j - H x beta mu i * H x alpha mu j)))
    (fun i j ↦ ∑ k : Fin 6, (A x alpha i k * A x beta k j - A x beta i k * A x alpha k j))
    (fun i j ↦ eHat (normalIdx i) * eHat (normalIdx j))
  simp only [← sub_eq_add_neg] at h1; simp only [neg_add_eq_sub] at h3
  have hassoc : ∀ a b c d e f : Cl19,
      ((((a + (b + c)) + d) + e) + f) = ((a + b) + (d + e)) + (c + f) := fun _ _ _ _ _ _ ↦ by abel
  rw [hdecomp, hTT, hTN, hTT_TN, hTN_NN, hNN, hassoc, ← h1, ← h2, ← h3]

/-- Explicit expansion of the bivector curvature operator
$\partial_\alpha \Omega_\beta - \partial_\beta \Omega_\alpha - [\Omega_\alpha, \Omega_\beta]$
in terms of `gaussResidual`, `codazziResidual`, and `ricciResidual`. -/
theorem killingBivector_curvature_expansion
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (homega : ∀ x alpha mu nu, omega x alpha mu nu = -omega x alpha nu mu)
    (hA : ∀ x alpha i j, A x alpha i j = -A x alpha j i) {x : Fin 4 → ℝ} (alpha beta : Fin 4)
    (hdiff_omega : ∀ gamma mu nu, DifferentiableAt ℝ (fun y ↦ omega y gamma mu nu) x)
    (hdiff_H : ∀ gamma mu i, DifferentiableAt ℝ (fun y ↦ H y gamma mu i) x)
    (hdiff_A : ∀ gamma i j, DifferentiableAt ℝ (fun y ↦ A y gamma i j) x) :
    partialCl alpha (fun y ↦ killingBivector omega H A y beta) x -
      partialCl beta (fun y ↦ killingBivector omega H A y alpha) x -
      (killingBivector omega H A x alpha * killingBivector omega H A x beta -
        killingBivector omega H A x beta * killingBivector omega H A x alpha) =
      ((1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
        gaussResidual omega H x alpha beta mu nu • (eHat (tangentIdx mu) * eHat (tangentIdx nu))) +
      ((1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ j : Fin 6,
        codazziResidual omega H A x alpha beta mu j • (eHat (tangentIdx mu) * eHat (normalIdx j))) +
      ((1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
        ricciResidual H A x alpha beta i j • (eHat (normalIdx i) * eHat (normalIdx j))) := by
  rw [partialCl_killingBivector alpha beta (hdiff_omega beta) (hdiff_H beta) (hdiff_A beta),
    partialCl_killingBivector beta alpha (hdiff_omega alpha) (hdiff_H alpha) (hdiff_A alpha),
    killingBivector_comm homega hA x alpha beta]
  have h1 := sub_sub_doubleSum_smul (1 / 4 : ℝ)
    (fun mu nu ↦ fderiv ℝ (fun y ↦ omega y beta mu nu) x (Pi.single alpha 1))
    (fun mu nu ↦ fderiv ℝ (fun y ↦ omega y alpha mu nu) x (Pi.single beta 1))
    (fun mu nu ↦ (∑ sigma : Fin 4, eta (tangentIdx sigma) *
      (omega x alpha mu sigma * omega x beta sigma nu -
        omega x beta mu sigma * omega x alpha sigma nu)) -
      (∑ i : Fin 6, (H x alpha mu i * H x beta nu i - H x beta mu i * H x alpha nu i)))
    (fun mu nu ↦ eHat (tangentIdx mu) * eHat (tangentIdx nu))
  have h2 := sub_sub_doubleSum_smul (1 / 2 : ℝ)
    (fun mu j ↦ fderiv ℝ (fun y ↦ H y beta mu j) x (Pi.single alpha 1))
    (fun mu j ↦ fderiv ℝ (fun y ↦ H y alpha mu j) x (Pi.single beta 1))
    (fun mu j ↦ (∑ sigma : Fin 4, eta (tangentIdx sigma) *
      (omega x alpha mu sigma * H x beta sigma j - omega x beta mu sigma * H x alpha sigma j)) +
      (∑ k : Fin 6, (H x alpha mu k * A x beta k j - H x beta mu k * A x alpha k j)))
    (fun mu j ↦ eHat (tangentIdx mu) * eHat (normalIdx j))
  have h3 := sub_sub_doubleSum_smul (1 / 4 : ℝ)
    (fun i j ↦ fderiv ℝ (fun y ↦ A y beta i j) x (Pi.single alpha 1))
    (fun i j ↦ fderiv ℝ (fun y ↦ A y alpha i j) x (Pi.single beta 1))
    (fun i j ↦ (∑ k : Fin 6, (A x alpha i k * A x beta k j - A x beta i k * A x alpha k j)) -
      (∑ mu : Fin 4, eta (tangentIdx mu) *
        (H x alpha mu i * H x beta mu j - H x beta mu i * H x alpha mu j)))
    (fun i j ↦ eHat (normalIdx i) * eHat (normalIdx j))
  simp only [gaussResidual_def, intrinsicCurvature_def, codazziResidual_def, ricciResidual_def,
    normalCurvature_def]
  have heq : (∀ a b c d : ℝ, a - b - (c - d) = a - b - c + d) ∧
      (∀ a b c d : ℝ, a - b - (c + d) = a - b - c - d) :=
    ⟨fun _ _ _ _ ↦ by ring, fun _ _ _ _ ↦ by ring⟩
  simp_rw [heq.1, heq.2] at h1 h2 h3
  have hassoc : ∀ a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ : Cl19,
      (a₁ + a₂ + a₃) - (b₁ + b₂ + b₃) - (c₁ + c₂ + c₃) =
        (a₁ - b₁ - c₁) + (a₂ - b₂ - c₂) + (a₃ - b₃ - c₃) := fun _ _ _ _ _ _ _ _ _ ↦ by abel
  rw [hassoc, ← h1, ← h2, ← h3]

private theorem isOrtho_stdBasis :
    let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    (QuadraticMap.associated minkowskiForm).IsOrthoᵢ (Pi.basisFun ℝ (Fin 10)) :=
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  fun _ _ hij ↦ by
    simpa only [Function.onFun, Pi.basisFun_apply] using
      QuadraticMap.associated_isOrtho.mpr (minkowskiForm_isOrtho_single hij)

private noncomputable def clBasis : Module.Basis (Finset (Fin 10)) ℝ Cl19 :=
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  basis minkowskiForm (Pi.basisFun ℝ (Fin 10))

private noncomputable def clCoord (s : Finset (Fin 10)) : Cl19 →ₗ[ℝ] ℝ :=
  (Finsupp.lapply s).comp clBasis.repr.toLinearMap

private theorem clBasis_pair {I J : Fin 10} (hIJ : I < J) : clBasis {I, J} = eHat I * eHat J := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hins : ({I, J} : Finset (Fin 10)) = insert I {J} := rfl
  unfold clBasis
  rw [hins,
    basis_insert_of_forall_lt isOrtho_stdBasis
      (fun k hk ↦ by simp only [Finset.mem_singleton] at hk; subst hk; exact hIJ),
    basis_singleton (Pi.basisFun ℝ (Fin 10)) J]
  simp [eHat_def]

private theorem pair_ne_pair_of_lt {I J P Q : Fin 10} (hIJ : I < J) (hPQ : P < Q)
    (hne : ¬(I = P ∧ J = Q)) : ({I, J} : Finset (Fin 10)) ≠ {P, Q} := by
  intro h
  have h1 : I ∈ ({P, Q} : Finset (Fin 10)) := h ▸ Finset.mem_insert_self I {J}
  have h2 : J ∈ ({P, Q} : Finset (Fin 10)) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self J)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact lt_irrefl _ hIJ
  · exact hne ⟨rfl, rfl⟩
  · exact lt_asymm hIJ hPQ
  · exact lt_irrefl _ hIJ

private theorem clCoord_eHat_mul_eHat {I J P Q : Fin 10} (hPQ : P < Q) :
    clCoord {P, Q} (eHat I * eHat J) =
      (if I = P ∧ J = Q then 1 else 0) - (if I = Q ∧ J = P then 1 else 0) := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hnePQ : P ≠ Q := ne_of_lt hPQ
  dsimp only [clCoord, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Finsupp.lapply_apply]
  rcases lt_trichotomy I J with hIJ | hIJ | hJI
  · have hneq : ¬(I = Q ∧ J = P) := fun ⟨h1, h2⟩ ↦ lt_asymm hIJ (h1 ▸ h2 ▸ hPQ)
    rw [← clBasis_pair hIJ, Module.Basis.repr_self_apply]
    simp only [hneq, ↓reduceIte, sub_zero]
    by_cases heq : I = P ∧ J = Q
    · rcases heq with ⟨rfl, rfl⟩; simp
    · simp [pair_ne_pair_of_lt hIJ hPQ heq, heq]
  · subst hIJ
    have hneq1 : ¬(I = P ∧ I = Q) := fun ⟨h1, h2⟩ ↦ hnePQ (h1.symm.trans h2)
    have hneq2 : ¬(I = Q ∧ I = P) := fun ⟨h1, h2⟩ ↦ hnePQ (h2.symm.trans h1)
    simp only [hneq1, hneq2, ↓reduceIte, sub_self, eHat_mul_self,
      Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hempty : (1 : Cl19) = clBasis ∅ := (basis_empty (Pi.basisFun ℝ (Fin 10))).symm
    rw [hempty, Module.Basis.repr_self_apply]
    have h0 : (∅ : Finset (Fin 10)) ≠ {P, Q} := by
      intro h; have := congrArg Finset.card h; simp [Finset.card_pair hnePQ] at this
    simp [h0]
  · have hneq : ¬(I = P ∧ J = Q) := fun ⟨h1, h2⟩ ↦ lt_asymm hJI (h1 ▸ h2 ▸ hPQ)
    rw [eHat_mul_eHat_of_ne (ne_of_gt hJI), ← clBasis_pair hJI, map_neg, Finsupp.neg_apply,
      Module.Basis.repr_self_apply]
    simp only [hneq, ↓reduceIte, zero_sub]
    by_cases heq : I = Q ∧ J = P
    · rcases heq with ⟨rfl, rfl⟩; simp
    · simp [pair_ne_pair_of_lt hJI hPQ (fun ⟨h1, h2⟩ ↦ heq ⟨h2, h1⟩), heq]

private theorem tangentIdx_lt_tangentIdx {mu nu : Fin 4} (h : mu < nu) :
    tangentIdx mu < tangentIdx nu := by simp only [Fin.lt_def, tangentIdx_val] at h ⊢; exact h

private theorem normalIdx_lt_normalIdx {i j : Fin 6} (h : i < j) :
    normalIdx i < normalIdx j := by simp only [Fin.lt_def, normalIdx_val] at h ⊢; omega

private theorem tangentIdx_lt_normalIdx (mu : Fin 4) (j : Fin 6) :
    tangentIdx mu < normalIdx j := by simp only [Fin.lt_def, tangentIdx_val, normalIdx_val]; omega

private theorem sum2_ite_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → β → ℝ) (a₀ : α) (b₀ : β) :
    (∑ a : α, ∑ b : β, if a = a₀ ∧ b = b₀ then f a b else 0) = f a₀ b₀ := by simp [ite_and]

private theorem sum2_clCoord_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (emb₁ : ι ↪ Fin 10) (emb₂ : κ ↪ Fin 10) (f : ι → κ → ℝ) {P Q : Fin 10} (hPQ : P < Q)
    (hne : ∀ a b, ¬(emb₁ a = P ∧ emb₂ b = Q) ∧ ¬(emb₁ a = Q ∧ emb₂ b = P)) :
    ∑ a : ι, ∑ b : κ, f a b * clCoord {P, Q} (eHat (emb₁ a) * eHat (emb₂ b)) = 0 :=
  Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
    rw [clCoord_eHat_mul_eHat hPQ]; simp [(hne a b).1, (hne a b).2]

private theorem antisymmBlock_coord_eq_zero {ι : Type*} [Fintype ι] [LinearOrder ι]
    (emb : ι ↪ Fin 10) (hemb : ∀ a b, a < b → emb a < emb b)
    (M : ι → ι → ℝ) (hM : ∀ a b, M a b = -M b a)
    (hproj : ∀ a₀ b₀, a₀ < b₀ → (1 / 4 : ℝ) * ∑ a : ι, ∑ b : ι,
      M a b * clCoord {emb a₀, emb b₀} (eHat (emb a) * eHat (emb b)) = 0) :
    ∀ a b, M a b = 0 := by
  have hlt : ∀ a₀ b₀, a₀ < b₀ → M a₀ b₀ = 0 := by
    intro a₀ b₀ hab
    have hPQ := hemb a₀ b₀ hab
    have hs : (∑ a : ι, ∑ b : ι, M a b * clCoord {emb a₀, emb b₀} (eHat (emb a) * eHat (emb b))) =
        2 * M a₀ b₀ := by
      simp_rw [clCoord_eHat_mul_eHat hPQ, emb.injective.eq_iff, mul_sub, mul_ite, mul_one, mul_zero]
      simp only [Finset.sum_sub_distrib, sum2_ite_eq]; rw [hM b₀ a₀]; ring
    have := hproj a₀ b₀ hab; rw [hs] at this; linarith
  intro a b
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact hlt a b hab
  · have := hM a a; linarith
  · rw [hM a b, hlt b a hba, neg_zero]

private theorem bivectorDecomposition_eq_zero
    {G : Fin 4 → Fin 4 → ℝ} {C : Fin 4 → Fin 6 → ℝ} {R : Fin 6 → Fin 6 → ℝ}
    (hG : ∀ mu nu, G mu nu = -G nu mu) (hR : ∀ i j, R i j = -R j i)
    (hsum :
      ((1 / 4 : ℝ) • ∑ mu : Fin 4, ∑ nu : Fin 4,
        G mu nu • (eHat (tangentIdx mu) * eHat (tangentIdx nu))) +
      ((1 / 2 : ℝ) • ∑ mu : Fin 4, ∑ j : Fin 6,
        C mu j • (eHat (tangentIdx mu) * eHat (normalIdx j))) +
      ((1 / 4 : ℝ) • ∑ i : Fin 6, ∑ j : Fin 6,
        R i j • (eHat (normalIdx i) * eHat (normalIdx j))) = 0) :
    (∀ mu nu, G mu nu = 0) ∧ (∀ mu j, C mu j = 0) ∧ (∀ i j, R i j = 0) := by
  let tEmb : Fin 4 ↪ Fin 10 := ⟨tangentIdx, tangentIdx_injective⟩
  let nEmb : Fin 6 ↪ Fin 10 := ⟨normalIdx, normalIdx_injective⟩
  refine ⟨?_, ?_, ?_⟩
  · refine antisymmBlock_coord_eq_zero tEmb (fun _ _ h ↦ tangentIdx_lt_tangentIdx h) G hG ?_
    intro mu₀ nu₀ hmn
    have hPQ := tangentIdx_lt_tangentIdx hmn
    have hcoord := congrArg (clCoord {tangentIdx mu₀, tangentIdx nu₀}) hsum
    simp only [map_add, map_smul, map_sum, smul_eq_mul, map_zero] at hcoord
    have hs2 := sum2_clCoord_eq_zero tEmb nEmb C hPQ fun _ _ ↦ by
      simp [tEmb, nEmb, normalIdx_ne_tangentIdx]
    have hs3 := sum2_clCoord_eq_zero nEmb nEmb R hPQ fun _ _ ↦ by
      simp [nEmb, normalIdx_ne_tangentIdx]
    simp only [tEmb, nEmb, Function.Embedding.coeFn_mk] at hs2 hs3 ⊢
    rw [hs2, hs3, mul_zero, mul_zero, add_zero, add_zero] at hcoord; exact hcoord
  · intro mu₀ j₀
    have hPQ := tangentIdx_lt_normalIdx mu₀ j₀
    have hcoord := congrArg (clCoord {tangentIdx mu₀, normalIdx j₀}) hsum
    simp only [map_add, map_smul, map_sum, smul_eq_mul, map_zero] at hcoord
    have hs1 := sum2_clCoord_eq_zero tEmb tEmb G hPQ fun _ _ ↦ by
      simp [tEmb, tangentIdx_ne_normalIdx]
    have hs2 : (∑ mu : Fin 4, ∑ j : Fin 6, C mu j * clCoord {tangentIdx mu₀, normalIdx j₀}
        (eHat (tangentIdx mu) * eHat (normalIdx j))) = C mu₀ j₀ := by
      simp_rw [clCoord_eHat_mul_eHat hPQ, tangentIdx_inj, normalIdx_inj,
        tangentIdx_ne_normalIdx, normalIdx_ne_tangentIdx, and_false, ite_false,
        sub_zero, mul_ite, mul_one, mul_zero, sum2_ite_eq]
    have hs3 := sum2_clCoord_eq_zero nEmb nEmb R hPQ fun _ _ ↦ by
      simp [nEmb, normalIdx_ne_tangentIdx]
    simp only [tEmb, nEmb, Function.Embedding.coeFn_mk] at hs1 hs3
    rw [hs1, hs2, hs3] at hcoord; linarith
  · refine antisymmBlock_coord_eq_zero nEmb (fun _ _ h ↦ normalIdx_lt_normalIdx h) R hR ?_
    intro i₀ j₀ hij
    have hPQ := normalIdx_lt_normalIdx hij
    have hcoord := congrArg (clCoord {normalIdx i₀, normalIdx j₀}) hsum
    simp only [map_add, map_smul, map_sum, smul_eq_mul, map_zero] at hcoord
    have hs1 := sum2_clCoord_eq_zero tEmb tEmb G hPQ fun _ _ ↦ by
      simp [tEmb, tangentIdx_ne_normalIdx]
    have hs2 := sum2_clCoord_eq_zero tEmb nEmb C hPQ fun _ _ ↦ by
      simp [tEmb, nEmb, tangentIdx_ne_normalIdx]
    simp only [tEmb, nEmb, Function.Embedding.coeFn_mk] at hs1 hs2 ⊢
    rw [hs1, hs2, mul_zero, mul_zero, zero_add, zero_add] at hcoord; exact hcoord

private theorem fderiv_neg_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (h : ∀ y, f y = -g y) (x v : E) : fderiv ℝ f x v = -(fderiv ℝ g x v) := by
  have hfun : f = fun y ↦ -g y := funext h
  rw [hfun, fderiv_fun_neg]; simp

private theorem sum_neg_of_neg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) = -(∑ i ∈ s, -f i) := by
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem gaussResidual_antisymm {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (homega : ∀ x alpha mu nu, omega x alpha mu nu = -omega x alpha nu mu)
    (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ) (x : Fin 4 → ℝ) (alpha beta mu nu : Fin 4) :
    gaussResidual omega H x alpha beta mu nu = -gaussResidual omega H x alpha beta nu mu := by
  simp only [gaussResidual_def, intrinsicCurvature_def,
    fderiv_neg_apply (fun y ↦ homega y beta mu nu) x (Pi.single alpha 1),
    fderiv_neg_apply (fun y ↦ homega y alpha mu nu) x (Pi.single beta 1)]
  rw [sum_neg_of_neg Finset.univ (fun sigma ↦ eta (tangentIdx sigma) *
      (omega x alpha mu sigma * omega x beta sigma nu -
        omega x beta mu sigma * omega x alpha sigma nu)),
    sum_neg_of_neg Finset.univ
      (fun i ↦ H x alpha mu i * H x beta nu i - H x beta mu i * H x alpha nu i)]
  have hs1 : (∑ sigma : Fin 4, -(eta (tangentIdx sigma) *
      (omega x alpha mu sigma * omega x beta sigma nu -
        omega x beta mu sigma * omega x alpha sigma nu))) =
      ∑ sigma : Fin 4, eta (tangentIdx sigma) *
        (omega x alpha nu sigma * omega x beta sigma mu -
          omega x beta nu sigma * omega x alpha sigma mu) :=
    Finset.sum_congr rfl fun sigma _ ↦ by
      rw [homega x alpha mu sigma, homega x beta sigma nu,
        homega x beta mu sigma, homega x alpha sigma nu]; ring
  have hs2 : (∑ i : Fin 6, -(H x alpha mu i * H x beta nu i - H x beta mu i * H x alpha nu i)) =
      ∑ i : Fin 6, (H x alpha nu i * H x beta mu i - H x beta nu i * H x alpha mu i) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hs1, hs2]; ring

private theorem ricciResidual_antisymm (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
    {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hA : ∀ x alpha i j, A x alpha i j = -A x alpha j i)
    (x : Fin 4 → ℝ) (alpha beta : Fin 4) (i j : Fin 6) :
    ricciResidual H A x alpha beta i j = -ricciResidual H A x alpha beta j i := by
  simp only [ricciResidual_def, normalCurvature_def,
    fderiv_neg_apply (fun y ↦ hA y beta i j) x (Pi.single alpha 1),
    fderiv_neg_apply (fun y ↦ hA y alpha i j) x (Pi.single beta 1)]
  rw [sum_neg_of_neg Finset.univ
      (fun k ↦ A x alpha i k * A x beta k j - A x beta i k * A x alpha k j),
    sum_neg_of_neg Finset.univ (fun mu ↦ eta (tangentIdx mu) *
      (H x alpha mu i * H x beta mu j - H x beta mu i * H x alpha mu j))]
  have hs1 : (∑ k : Fin 6, -(A x alpha i k * A x beta k j - A x beta i k * A x alpha k j)) =
      ∑ k : Fin 6, (A x alpha j k * A x beta k i - A x beta j k * A x alpha k i) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [hA x alpha i k, hA x beta k j, hA x beta i k, hA x alpha k j]; ring
  have hs2 : (∑ mu : Fin 4, -(eta (tangentIdx mu) *
      (H x alpha mu i * H x beta mu j - H x beta mu i * H x alpha mu j))) =
      ∑ mu : Fin 4, eta (tangentIdx mu) *
        (H x alpha mu j * H x beta mu i - H x beta mu j * H x alpha mu i) :=
    Finset.sum_congr rfl fun mu _ ↦ by ring
  rw [hs1, hs2]; ring

/-- Gauss, Codazzi, and Ricci equations simultaneously from spin field integrability
$\partial_\alpha \partial_\beta \psi = \partial_\beta \partial_\alpha \psi$. -/
theorem gauss_codazzi_ricci_of_spinField_integrable
    {U : Set (Fin 4 → ℝ)} {ψ : (Fin 4 → ℝ) → Cl19}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hkilling : SatisfiesKillingSpinEq U ψ omega H A)
    (hnorm : reverse (ψ x) * ψ x = 1)
    (homega : ∀ x alpha mu nu, omega x alpha mu nu = -omega x alpha nu mu)
    (hA : ∀ x alpha i j, A x alpha i j = -A x alpha j i) {alpha beta : Fin 4}
    (hdiff_omega : ∀ gamma mu nu, DifferentiableAt ℝ (fun y ↦ omega y gamma mu nu) x)
    (hdiff_H : ∀ gamma mu i, DifferentiableAt ℝ (fun y ↦ H y gamma mu i) x)
    (hdiff_A : ∀ gamma i j, DifferentiableAt ℝ (fun y ↦ A y gamma i j) x)
    (hint : partialCl alpha (partialCl beta ψ) x = partialCl beta (partialCl alpha ψ) x) :
    (∀ mu nu : Fin 4, gaussResidual omega H x alpha beta mu nu = 0) ∧
    (∀ (mu : Fin 4) (j : Fin 6), codazziResidual omega H A x alpha beta mu j = 0) ∧
    (∀ i j : Fin 6, ricciResidual H A x alpha beta i j = 0) := by
  have hcurv := killingBivector_curvature_eq_zero hU hx hkilling hnorm
    (differentiableClAt_killingBivector alpha (hdiff_omega alpha) (hdiff_H alpha) (hdiff_A alpha))
    (differentiableClAt_killingBivector beta (hdiff_omega beta) (hdiff_H beta) (hdiff_A beta)) hint
  rw [killingBivector_curvature_expansion homega hA alpha beta hdiff_omega hdiff_H hdiff_A] at hcurv
  exact bivectorDecomposition_eq_zero (gaussResidual_antisymm homega H x alpha beta)
    (ricciResidual_antisymm H hA x alpha beta) hcurv

/-- Gauss equation from spin field integrability:
$R_{\alpha\beta}{}^{\mu\nu} + \sum_i (H_\alpha{}^{\mu i} H_\beta{}^{\nu i} -
H_\beta{}^{\mu i} H_\alpha{}^{\nu i}) = 0$. -/
theorem gauss_eq_of_spinField_integrable
    {U : Set (Fin 4 → ℝ)} {ψ : (Fin 4 → ℝ) → Cl19}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hkilling : SatisfiesKillingSpinEq U ψ omega H A)
    (hnorm : reverse (ψ x) * ψ x = 1)
    (homega : ∀ x alpha mu nu, omega x alpha mu nu = -omega x alpha nu mu)
    (hA : ∀ x alpha i j, A x alpha i j = -A x alpha j i) {alpha beta : Fin 4}
    (hdiff_omega : ∀ gamma mu nu, DifferentiableAt ℝ (fun y ↦ omega y gamma mu nu) x)
    (hdiff_H : ∀ gamma mu i, DifferentiableAt ℝ (fun y ↦ H y gamma mu i) x)
    (hdiff_A : ∀ gamma i j, DifferentiableAt ℝ (fun y ↦ A y gamma i j) x)
    (hint : partialCl alpha (partialCl beta ψ) x = partialCl beta (partialCl alpha ψ) x)
    (mu nu : Fin 4) : gaussResidual omega H x alpha beta mu nu = 0 :=
  (gauss_codazzi_ricci_of_spinField_integrable hU hx hkilling hnorm homega hA
    hdiff_omega hdiff_H hdiff_A hint).1 mu nu

/-- Codazzi equation from spin field integrability:
$\partial_\alpha H_\beta{}^{\mu j} - \partial_\beta H_\alpha{}^{\mu j} -
\sum_\sigma \eta_{\sigma\sigma}(\omega_\alpha{}^{\mu\sigma} H_\beta{}^{\sigma j} -
\omega_\beta{}^{\mu\sigma} H_\alpha{}^{\sigma j}) -
\sum_k (H_\alpha{}^{\mu k} A_\beta{}^{kj} - H_\beta{}^{\mu k} A_\alpha{}^{kj}) = 0$. -/
theorem codazzi_eq_of_spinField_integrable
    {U : Set (Fin 4 → ℝ)} {ψ : (Fin 4 → ℝ) → Cl19}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hkilling : SatisfiesKillingSpinEq U ψ omega H A)
    (hnorm : reverse (ψ x) * ψ x = 1)
    (homega : ∀ x alpha mu nu, omega x alpha mu nu = -omega x alpha nu mu)
    (hA : ∀ x alpha i j, A x alpha i j = -A x alpha j i) {alpha beta : Fin 4}
    (hdiff_omega : ∀ gamma mu nu, DifferentiableAt ℝ (fun y ↦ omega y gamma mu nu) x)
    (hdiff_H : ∀ gamma mu i, DifferentiableAt ℝ (fun y ↦ H y gamma mu i) x)
    (hdiff_A : ∀ gamma i j, DifferentiableAt ℝ (fun y ↦ A y gamma i j) x)
    (hint : partialCl alpha (partialCl beta ψ) x = partialCl beta (partialCl alpha ψ) x)
    (mu : Fin 4) (j : Fin 6) : codazziResidual omega H A x alpha beta mu j = 0 :=
  (gauss_codazzi_ricci_of_spinField_integrable hU hx hkilling hnorm homega hA
    hdiff_omega hdiff_H hdiff_A hint).2.1 mu j

/-- Ricci equation from spin field integrability:
$F_{\alpha\beta}{}^{ij} + \sum_\mu \eta_{\mu\mu}(H_\alpha{}^{\mu i} H_\beta{}^{\mu j} -
H_\beta{}^{\mu i} H_\alpha{}^{\mu j}) = 0$. -/
theorem ricci_eq_of_spinField_integrable
    {U : Set (Fin 4 → ℝ)} {ψ : (Fin 4 → ℝ) → Cl19}
    {omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ}
    (hU : IsOpen U) {x : Fin 4 → ℝ} (hx : x ∈ U) (hkilling : SatisfiesKillingSpinEq U ψ omega H A)
    (hnorm : reverse (ψ x) * ψ x = 1)
    (homega : ∀ x alpha mu nu, omega x alpha mu nu = -omega x alpha nu mu)
    (hA : ∀ x alpha i j, A x alpha i j = -A x alpha j i) {alpha beta : Fin 4}
    (hdiff_omega : ∀ gamma mu nu, DifferentiableAt ℝ (fun y ↦ omega y gamma mu nu) x)
    (hdiff_H : ∀ gamma mu i, DifferentiableAt ℝ (fun y ↦ H y gamma mu i) x)
    (hdiff_A : ∀ gamma i j, DifferentiableAt ℝ (fun y ↦ A y gamma i j) x)
    (hint : partialCl alpha (partialCl beta ψ) x = partialCl beta (partialCl alpha ψ) x)
    (i j : Fin 6) : ricciResidual H A x alpha beta i j = 0 :=
  (gauss_codazzi_ricci_of_spinField_integrable hU hx hkilling hnorm homega hA
    hdiff_omega hdiff_H hdiff_A hint).2.2 i j

private lemma partialCl_comm_of_contDiffAt {ψ : (Fin 4 → ℝ) → Cl19} {x : Fin 4 → ℝ}
    (hψ : ContDiffAt ℝ 2 (fun y ↦ multivectorCoords (ψ y)) x) (alpha beta : Fin 4) :
    partialCl alpha (partialCl beta ψ) x = partialCl beta (partialCl alpha ψ) x := by
  have hnb : (fun y ↦ multivectorCoords (partialCl beta ψ y)) =ᶠ[nhds x]
      (fun y ↦ fderiv ℝ (fun z ↦ multivectorCoords (ψ z)) y (Pi.single beta 1)) :=
    Filter.Eventually.of_forall fun y ↦ by simp [partialCl_def]
  have hna : (fun y ↦ multivectorCoords (partialCl alpha ψ y)) =ᶠ[nhds x]
      (fun y ↦ fderiv ℝ (fun z ↦ multivectorCoords (ψ z)) y (Pi.single alpha 1)) :=
    Filter.Eventually.of_forall fun y ↦ by simp [partialCl_def]
  rw [partialCl_def, partialCl_def, hnb.fderiv_eq, hna.fderiv_eq]
  have hsymm : IsSymmSndFDerivAt ℝ (fun y ↦ multivectorCoords (ψ y)) x :=
    hψ.isSymmSndFDerivAt (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ multivectorCoords (ψ y))) x :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hpt (v : Fin 4 → ℝ) :
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ multivectorCoords (ψ z)) y v) x =
        (fderiv ℝ (fderiv ℝ (fun z ↦ multivectorCoords (ψ z))) x).flip v := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]; simp
  rw [hpt, hpt]
  exact congrArg multivectorCoords.symm (hsymm.eq (Pi.single alpha 1) (Pi.single beta 1))

private lemma contDiffAt_sphereSpinField_coords (x : Fin 4 → ℝ) :
    ContDiffAt ℝ 2 (fun y ↦ multivectorCoords (sphereSpinField y)) x := by
  have hcoord : (fun y : Fin 4 → ℝ ↦ 1 + spatialRadiusSq y) =
      fun y ↦ 1 + (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) := funext fun y ↦ by
    simp [spatialRadiusSq_def]
  have hden : ContDiffAt ℝ 2 (fun y : Fin 4 → ℝ ↦ 1 + spatialRadiusSq y) x := by
    rw [hcoord]
    exact contDiffAt_const.add
      ((((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1).contDiffAt.pow 2).add
        ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2).contDiffAt.pow 2)).add
        ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3).contDiffAt.pow 2))
  have hsqrt : ContDiffAt ℝ 2 (fun y : Fin 4 → ℝ ↦ Real.sqrt (1 + spatialRadiusSq y)) x :=
    (Real.contDiffAt_sqrt (one_add_spatialRadiusSq_ne_zero x)).comp x hden
  have hs_ne : Real.sqrt (1 + spatialRadiusSq x) ≠ 0 := sqrt_one_add_spatialRadiusSq_ne_zero x
  have hc0 : ContDiffAt ℝ 2 (fun y ↦ 1 / Real.sqrt (1 + spatialRadiusSq y)) x :=
    contDiffAt_const.div hsqrt hs_ne
  have hck (k : Fin 4) : ContDiffAt ℝ 2
      (fun y ↦ y k / Real.sqrt (1 + spatialRadiusSq y)) x :=
    (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) k).contDiffAt.div hsqrt hs_ne
  have hfun : (fun y ↦ multivectorCoords (sphereSpinField y)) = fun y ↦
      (1 / Real.sqrt (1 + spatialRadiusSq y)) • multivectorCoords (1 : Cl19) -
        (y 1 / Real.sqrt (1 + spatialRadiusSq y)) • multivectorCoords biv15 -
        (y 2 / Real.sqrt (1 + spatialRadiusSq y)) • multivectorCoords biv25 -
        (y 3 / Real.sqrt (1 + spatialRadiusSq y)) • multivectorCoords biv35 := by
    ext y s
    rw [sphereSpinField_def]
    simp [biv15_def, biv25_def, biv35_def, Algebra.algebraMap_eq_smul_one]
  rw [hfun]
  exact (((hc0.smul contDiffAt_const).sub ((hck 1).smul contDiffAt_const)).sub
    ((hck 2).smul contDiffAt_const)).sub ((hck 3).smul contDiffAt_const)

/-- Unconditional curved witness for `deformedFrame_satisfies_movingFrame_eq` and
`gauss_codazzi_ricci_of_spinField_integrable` on `sphereSpinField`: on `Set.univ` at
$x = (0, 1, 0, 0)$, all hypotheses hold jointly with non-zero connection `sphereConnection`,
extrinsic curvature `sphereExtrinsic`, and intrinsic curvature `intrinsicCurvature`. -/
theorem spinField_integrable_sphere_witness :
    ∃ (U : Set (Fin 4 → ℝ)) (ψ : (Fin 4 → ℝ) → Cl19)
      (omega : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
      (H : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 6 → ℝ)
      (A : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ)
      (x : Fin 4 → ℝ),
      IsOpen U ∧ x ∈ U ∧ IsSpinField U ψ ∧ SatisfiesKillingSpinEq U ψ omega H A ∧
      reverse (ψ x) * ψ x = 1 ∧
      (∀ y alpha mu nu, omega y alpha mu nu = -omega y alpha nu mu) ∧
      (∀ y alpha i j, A y alpha i j = -A y alpha j i) ∧
      (∀ gamma mu nu, DifferentiableAt ℝ (fun y ↦ omega y gamma mu nu) x) ∧
      (∀ gamma mu i, DifferentiableAt ℝ (fun y ↦ H y gamma mu i) x) ∧
      (∀ gamma i j, DifferentiableAt ℝ (fun y ↦ A y gamma i j) x) ∧
      (∀ alpha beta, partialCl alpha (partialCl beta ψ) x = partialCl beta (partialCl alpha ψ) x) ∧
      (∀ alpha I, fderiv ℝ (fun y ↦ deformedFrame ψ y I) x (Pi.single alpha 1) =
        ∑ J : Fin 10, fullConnection omega H A x alpha I J • deformedFrame ψ x J) ∧
      ((∀ alpha beta mu nu : Fin 4, gaussResidual omega H x alpha beta mu nu = 0) ∧
        (∀ alpha beta : Fin 4, ∀ mu : Fin 4, ∀ j : Fin 6,
          codazziResidual omega H A x alpha beta mu j = 0) ∧
        (∀ alpha beta : Fin 4, ∀ i j : Fin 6, ricciResidual H A x alpha beta i j = 0)) ∧
      omega x 2 2 1 ≠ 0 ∧ H x 1 1 1 ≠ 0 ∧ intrinsicCurvature omega x 1 2 1 2 ≠ 0 := by
  let x : Fin 4 → ℝ := Pi.single 1 1
  have homega : ∀ gamma mu nu, DifferentiableAt ℝ (fun y ↦ sphereConnection y gamma mu nu) x := by
    intro gamma mu nu
    by_cases h0 : gamma = 0 ∨ mu = 0 ∨ nu = 0
    · have hfn : (fun y ↦ sphereConnection y gamma mu nu) = fun _ ↦ 0 :=
        funext fun y ↦ by simp [sphereConnection_def, h0]
      rw [hfn]; exact differentiableAt_const 0
    · let c1 : ℝ := if gamma = mu then 2 else 0
      let c2 : ℝ := if gamma = nu then 2 else 0
      have hfn : (fun y ↦ sphereConnection y gamma mu nu) = fun y ↦
          c1 * (y nu / (1 + spatialRadiusSq y)) - c2 * (y mu / (1 + spatialRadiusSq y)) :=
        funext fun y ↦ by
          simp only [sphereConnection_def, h0, ↓reduceIte, c1, c2]
          split_ifs <;> ring
      rw [hfn]
      exact ((hasPartialDerivs_coord_div_denom nu).differentiableAt x |>.const_mul c1).sub
        ((hasPartialDerivs_coord_div_denom mu).differentiableAt x |>.const_mul c2)
  have hH : ∀ gamma mu i, DifferentiableAt ℝ (fun y ↦ sphereExtrinsic y gamma mu i) x := by
    intro gamma mu i
    by_cases hcond : i = 1 ∧ gamma = mu ∧ gamma ≠ 0
    · rcases hcond with ⟨rfl, rfl, hg0⟩
      have hfn : (fun y ↦ sphereExtrinsic y gamma gamma 1) =
          fun y ↦ (-2 : ℝ) * (1 / (1 + spatialRadiusSq y)) :=
        funext fun y ↦ by simp [sphereExtrinsic_def, hg0]; ring
      rw [hfn]; exact (hasPartialDerivs_inv_denom.differentiableAt x).const_mul (-2)
    · have hfn : (fun y ↦ sphereExtrinsic y gamma mu i) = fun _ ↦ 0 :=
        funext fun y ↦ by simp [sphereExtrinsic_def, hcond]
      rw [hfn]; exact differentiableAt_const 0
  have hA : ∀ (gamma : Fin 4) (i j : Fin 6),
      DifferentiableAt ℝ (fun y ↦ (0 : (Fin 4 → ℝ) → Fin 4 → Fin 6 → Fin 6 → ℝ) y gamma i j) x :=
    fun _ _ _ ↦ differentiableAt_const 0
  have hint : ∀ alpha beta : Fin 4,
      partialCl alpha (partialCl beta sphereSpinField) x =
        partialCl beta (partialCl alpha sphereSpinField) x :=
    fun alpha beta ↦ partialCl_comm_of_contDiffAt (contDiffAt_sphereSpinField_coords x) alpha beta
  have hframe : ∀ alpha I,
      fderiv ℝ (fun y ↦ deformedFrame sphereSpinField y I) x (Pi.single alpha 1) =
        ∑ J : Fin 10, fullConnection sphereConnection sphereExtrinsic 0 x alpha I J •
          deformedFrame sphereSpinField x J := fun alpha I ↦
    deformedFrame_satisfies_movingFrame_eq isSpinField_sphereSpinField
      sphereSpinField_solves_killingSpinEq sphereConnection_antisymm (fun _ _ _ _ ↦ by simp)
      (Set.mem_univ x) alpha I
  have hgcr : ∀ alpha beta : Fin 4,
      (∀ mu nu : Fin 4, gaussResidual sphereConnection sphereExtrinsic x alpha beta mu nu = 0) ∧
      (∀ (mu : Fin 4) (j : Fin 6),
        codazziResidual sphereConnection sphereExtrinsic 0 x alpha beta mu j = 0) ∧
      (∀ i j : Fin 6, ricciResidual sphereExtrinsic 0 x alpha beta i j = 0) :=
    fun alpha beta ↦ gauss_codazzi_ricci_of_spinField_integrable isOpen_univ (Set.mem_univ x)
      sphereSpinField_solves_killingSpinEq (reverse_sphereSpinField_mul_self x)
      sphereConnection_antisymm (fun _ _ _ _ ↦ by simp) homega hH hA (hint alpha beta)
  refine ⟨Set.univ, sphereSpinField, sphereConnection, sphereExtrinsic, 0, x,
    isOpen_univ, Set.mem_univ x, isSpinField_sphereSpinField, sphereSpinField_solves_killingSpinEq,
    reverse_sphereSpinField_mul_self x, sphereConnection_antisymm, (fun _ _ _ _ ↦ by simp),
    homega, hH, hA, hint, hframe,
    ⟨fun alpha beta ↦ (hgcr alpha beta).1, fun alpha beta ↦ (hgcr alpha beta).2.1,
      fun alpha beta ↦ (hgcr alpha beta).2.2⟩, ?_, ?_, ?_⟩
  · have hr : spatialRadiusSq x = 1 := by simp [spatialRadiusSq_def, x]
    simp [sphereConnection_def, hr, x]
  · have hr : spatialRadiusSq x = 1 := by simp [spatialRadiusSq_def, x]
    simp [sphereExtrinsic_def, hr]
  · rw [sphere_intrinsicCurvature_12]
    have hr : spatialRadiusSq x = 1 := by simp [spatialRadiusSq_def, x]
    rw [hr]; norm_num

end

end Papers.arxiv_2406_12855
