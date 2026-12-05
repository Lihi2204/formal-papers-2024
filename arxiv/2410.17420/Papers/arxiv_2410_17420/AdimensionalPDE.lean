module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Conte, Romina Travaglini, "A
   kinetic derivation of spatial distributed models for tumor-immune system interactions",
   arXiv:2410.17420 (v1), https://arxiv.org/abs/2410.17420, DOI:
   https://doi.org/10.1016/j.chaos.2025.116969. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17420.MacroscopicDerivation
public import Papers.arxiv_2410_17420.HomogeneousConservative
public import Papers.arxiv_2410_17420.HomogeneousProliferativeLin
public import Papers.arxiv_2410_17420.ProliferativeNonlinEquilibria

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Adimensional Spatially Distributed PDE Systems and Drift--Diffusion Splittings

Section 5 (`Manuscript.tex:838-953`) of Conte--Travaglini (2024):
- Adimensional macroscopic PDE systems `\eqref{Adim_Lin1}`, `\eqref{Adim_Cross}`,
  `\eqref{Adim_Lin2}`, and `\eqref{Adim_Nonlin}` on spatial domains `Ω ⊆ ℝⁿ`;
- Exact nondimensionalization equivalences from the dimensional macroscopic systems
  `\eqref{S1_Lin}`, `\eqref{CrosDif_macro}`, `\eqref{S2_Lin}`, and `\eqref{NonLin_macro}`
  under spatially homogeneous isotropic diffusion `𝔻ᵢ = 𝔻_{i,0} Iₙ` (`𝓓ᵢ = 𝔻_{i,0} (δ₁₄ n₄)⁻¹`)
  and uniform background populations `n₄, n₅`;
- Drift--diffusion splittings (`Manuscript.tex:885-887` and `Manuscript.tex:940-945`) for the
  nonlinear cross-diffusion and nonlinear self-diffusion operators, isolating the chemotactic
  drift coefficient `A C (𝓓₃ - 𝓓₂) / (C + A Y₁)²` and effective self-diffusivity;
- Test 1 and Test 2 Gaussian initial conditions (`\eqref{InCon_Tum}`, `Manuscript.tex:856-868,
  914-923`) on `Ω = [0, 2] × [0, 2]` and non-vacuity witnesses under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_17420

open MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace Laplacian Topology

/-! ### 1. Adimensional Spatially Distributed Macroscopic Systems -/

section AdimensionalSystems

/-- Adimensional three-population linear-diffusion system for the conservative immune scenario
(`\eqref{Adim_Lin1}`, `Manuscript.tex:841-847`). -/
structure IsAdimLin1Sol {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (D1 D2 D3 A B C : ℝ) (Y1 Y2 Y3 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  eq1 : ∀ τ ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ Y1 s x) τ - D1 * Δ (Y1 τ) x =
      -A * Y1 τ x * Y2 τ x + B * Y1 τ x * Y3 τ x + Y1 τ x
  eq2 : ∀ τ ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ Y2 s x) τ - D2 * Δ (Y2 τ) x =
      -A * Y1 τ x * Y2 τ x + C * Y3 τ x
  eq3 : ∀ τ ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ Y3 s x) τ - D3 * Δ (Y3 τ) x =
      -C * Y3 τ x + A * Y1 τ x * Y2 τ x

/-- Adimensional two-component nonlinear cross-diffusion system for the conservative immune
scenario (`\eqref{Adim_Cross}`, `Manuscript.tex:849-854`). -/
structure IsAdimCrossSol {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (D1 D2 D3 A B C : ℝ) (Y1 YN : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  eq1 : ∀ τ ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ Y1 s x) τ - D1 * Δ (Y1 τ) x =
      (A * Y1 τ x * YN τ x / (C + A * Y1 τ x)) * (B * Y1 τ x - C) + Y1 τ x
  eqN : ∀ τ ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ YN s x) τ -
      doubleDiv (fun y ↦ (((D2 * C + D3 * A * Y1 τ y) / (C + A * Y1 τ y)) * YN τ y) •
        (1 : Matrix (Fin n) (Fin n) ℝ)) x = 0

/-- Adimensional three-population linear-diffusion system for the proliferative immune scenario
(`\eqref{Adim_Lin2}`, `Manuscript.tex:899-905`). -/
structure IsAdimLin2Sol {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (D1 D2 D3 A B C D E F G H : ℝ) (Y1 Y2 Y3 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  eq1 : ∀ τ ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ Y1 s x) τ - D1 * Δ (Y1 τ) x =
      -A * Y1 τ x * Y2 τ x + B * Y1 τ x * Y3 τ x + Y1 τ x
  eq2 : ∀ τ ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ Y2 s x) τ - D2 * Δ (Y2 τ) x =
      -A * Y1 τ x * Y2 τ x + D * Y3 τ x - G * Y2 τ x + H
  eq3 : ∀ τ ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ Y3 s x) τ - D3 * Δ (Y3 τ) x =
      -C * Y3 τ x + E * Y2 τ x * Y3 τ x + F * Y2 τ x ^ 2

/-- Adimensional two-component nonlinear self-diffusion system for the proliferative immune
scenario (`\eqref{Adim_Nonlin}`, `Manuscript.tex:908-913`). -/
structure IsAdimNonlinSol {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (D1 D2 D3 A B D G H P : ℝ) (Y1 YN : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  eq1 : ∀ τ ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ Y1 s x) τ - D1 * Δ (Y1 τ) x =
      (Y1 τ x * YN τ x / (1 + P * YN τ x)) * (B * P * YN τ x - A) + Y1 τ x
  eqN : ∀ τ ∈ Ioi (0 : ℝ), ∀ x ∈ Ω,
    deriv (fun s ↦ YN s x) τ -
      doubleDiv (fun y ↦ (((D2 + D3 * P * YN τ y) / (1 + P * YN τ y)) * YN τ y) •
        (1 : Matrix (Fin n) (Fin n) ℝ)) x =
      (YN τ x / (1 + P * YN τ x)) * (-A * Y1 τ x + D * P * YN τ x - G) + H

end AdimensionalSystems

/-! ### 2. Exact Nondimensionalization from Macroscopic PDE Systems -/

section ScalingEquivalence

private lemma deriv_rescaled_density (f : ℝ → ℝ) (c n4 τ : ℝ) :
    deriv (fun s ↦ f (s / c) / n4) τ = (c * n4)⁻¹ * deriv f (τ / c) := by
  have h1 : deriv (fun s ↦ f (s / c)) τ = c⁻¹ * deriv f (τ / c) := by
    have heq : (fun s : ℝ ↦ f (s / c)) = fun s ↦ f (c⁻¹ * s) := by
      ext s; rw [div_eq_mul_inv, mul_comm]
    rw [heq, deriv_comp_mul_left c⁻¹ f τ, div_eq_mul_inv, mul_comm τ c⁻¹, smul_eq_mul]
  rw [deriv_div_const, h1, div_eq_mul_inv, mul_inv_rev]
  ring

private lemma laplacian_div_const {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 2 g) (n4 : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y ↦ g y / n4) x = Δ g x / n4 := by
  have hfn : (fun y ↦ g y / n4) = n4⁻¹ • g := by ext y; simp [div_eq_mul_inv, mul_comm]
  rw [hfn, InnerProductSpace.laplacian_smul n4⁻¹ hg.contDiffAt, smul_eq_mul, div_eq_mul_inv,
    mul_comm]

private lemma doubleDiv_const_smul_scalar_one {n : ℕ} (c : ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (x : EuclideanSpace ℝ (Fin n)) :
    doubleDiv (fun y ↦ (c * φ y) • (1 : Matrix (Fin n) (Fin n) ℝ)) x =
      c * doubleDiv (fun y ↦ φ y • (1 : Matrix (Fin n) (Fin n) ℝ)) x := by
  have h1 := doubleDiv_scalar_smul_one (contDiff_const (c := c)) hφ x
  have h2 := doubleDiv_scalar_smul_one (contDiff_const (c := (1 : ℝ))) hφ x
  have hg_zero : ∀ a : ℝ, fderivDivergence (fun y ↦ φ y • gradient (fun _ ↦ a) y) x = 0 := by
    intro a
    have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ φ y • gradient (fun _ ↦ a) y) = 0 := by
      ext y; simp
    rw [hfun]; simp [fderivDivergence_apply]
  rw [hg_zero c, add_zero] at h1
  rw [hg_zero 1, add_zero] at h2
  have h2' : doubleDiv (fun y ↦ φ y • (1 : Matrix (Fin n) (Fin n) ℝ)) x =
      fderivDivergence (fun y ↦ (1 : ℝ) • gradient φ y) x := by
    simpa only [one_mul] using h2
  have hgrad : DifferentiableAt ℝ (gradient φ) x := by
    have hgd : ContDiff ℝ 1 (gradient φ) := by
      have heq : gradient φ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘
          fderiv ℝ φ := by ext y v; rfl
      rw [heq]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ).symm.toContinuousLinearEquiv.contDiff.comp (hφ.fderiv_right le_rfl)
    exact hgd.differentiable one_ne_zero x
  have h3 : fderivDivergence (fun y ↦ c • gradient φ y) x =
      c * fderivDivergence (fun y ↦ (1 : ℝ) • gradient φ y) x := by
    simp only [fderivDivergence_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let pj := EuclideanSpace.proj (𝕜 := ℝ) j
    have hGp := pj.hasFDerivAt.comp x hgrad.hasFDerivAt
    have hG1 : HasFDerivAt (fun y ↦ (1 : ℝ) * pj (gradient φ y))
        (pj.comp (fderiv ℝ (gradient φ) x)) x := by
      simpa [Function.comp_def] using hGp
    have hGc : HasFDerivAt (fun y ↦ c * pj (gradient φ y))
        (c • pj.comp (fderiv ℝ (gradient φ) x)) x := by
      simpa [Function.comp_def] using hGp.const_mul c
    change (fderiv ℝ (fun y ↦ c * pj (gradient φ y)) x) (EuclideanSpace.single j 1) =
      c * (fderiv ℝ (fun y ↦ (1 : ℝ) * pj (gradient φ y)) x) (EuclideanSpace.single j 1)
    rw [hGc.fderiv, hG1.fderiv, smul_apply, smul_eq_mul]
  rw [h1, h2', h3]

private lemma rescaled_pde_lhs_eq {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (d δ14 n4 τ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hf : ContDiff ℝ 2 (f (τ / (δ14 * n4)))) (hdelta14 : 0 < δ14) (hn4 : 0 < n4) :
    deriv (fun s ↦ f (s / (δ14 * n4)) x / n4) τ -
      d / (δ14 * n4) * Δ (fun y ↦ f (τ / (δ14 * n4)) y / n4) x =
    (δ14 * n4 ^ 2)⁻¹ * (deriv (fun s ↦ f s x) (τ / (δ14 * n4)) -
      d * Δ (f (τ / (δ14 * n4))) x) := by
  have hd_ne : δ14 ≠ 0 := hdelta14.ne'
  have hn4_ne : n4 ≠ 0 := hn4.ne'
  rw [deriv_rescaled_density (fun s ↦ f s x) (δ14 * n4) n4 τ, laplacian_div_const hf]
  field_simp [hd_ne, hn4_ne]

private lemma rescaled_time_deriv_eq {n : ℕ} (N : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (δ14 n4 τ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s ↦ N (s / (δ14 * n4)) x / n4) τ =
      (δ14 * n4 ^ 2)⁻¹ * deriv (fun s ↦ N s x) (τ / (δ14 * n4)) := by
  rw [deriv_rescaled_density (fun s ↦ N s x) (δ14 * n4) n4 τ]
  ring

private lemma scale_rat3 (δ14 n4 d12 y1 y2 mu13 e13 y3 : ℝ)
    (hd : δ14 ≠ 0) (hn4 : n4 ≠ 0) :
    (δ14 * n4 ^ 2)⁻¹ * (-d12 * y1 * y2 + mu13 * e13 * y1 * y3 + δ14 * y1 * n4) =
      -(d12 / δ14) * (y1 / n4) * (y2 / n4) +
        (mu13 * e13 / δ14) * (y1 / n4) * (y3 / n4) + (y1 / n4) := by
  field_simp [hd, hn4]

private lemma scale_rat2_cons (δ14 n4 d21 y1 y2 d35 n5 y3 : ℝ)
    (hd : δ14 ≠ 0) (hn4 : n4 ≠ 0) :
    (δ14 * n4 ^ 2)⁻¹ * (-d21 * y1 * y2 + d35 * y3 * n5) =
      -(d21 / δ14) * (y1 / n4) * (y2 / n4) +
        (d35 * (n5 / n4) / δ14) * (y3 / n4) := by
  field_simp [hd, hn4]

private lemma scale_rat3_cons (δ14 n4 d12 y1 y2 d35 n5 y3 : ℝ)
    (hd : δ14 ≠ 0) (hn4 : n4 ≠ 0) :
    (δ14 * n4 ^ 2)⁻¹ * (-d35 * y3 * n5 + d12 * y1 * y2) =
      -(d35 * (n5 / n4) / δ14) * (y3 / n4) +
        (d12 / δ14) * (y1 / n4) * (y2 / n4) := by
  field_simp [hd, hn4]

private lemma scale_rat2_prol (δ14 n4 d21 y1 y2 gamma2 n5 y3 k2 n2s : ℝ)
    (hd : δ14 ≠ 0) (hn4 : n4 ≠ 0) :
    (δ14 * n4 ^ 2)⁻¹ * (-d21 * y1 * y2 + gamma2 * y3 * n5 - k2 * (y2 - n2s)) =
      -(d21 / δ14) * (y1 / n4) * (y2 / n4) +
        (gamma2 * (n5 / n4) / δ14) * (y3 / n4) -
        (k2 / (δ14 * n4)) * (y2 / n4) + (k2 * n2s / (δ14 * n4 ^ 2)) := by
  field_simp [hd, hn4]; ring

private lemma scale_rat3_prol3 (δ14 n4 d35 n5 y3 mu32 e32 y2 a322 : ℝ)
    (hd : δ14 ≠ 0) (hn4 : n4 ≠ 0) :
    (δ14 * n4 ^ 2)⁻¹ * (-d35 * y3 * n5 + y2 * (e32 * mu32 * y3 + a322 * y2)) =
      -(d35 * (n5 / n4) / δ14) * (y3 / n4) +
        (mu32 * e32 / δ14) * (y2 / n4) * (y3 / n4) +
        (a322 / δ14) * (y2 / n4) ^ 2 := by
  field_simp [hd, hn4]; ring

private lemma scale_rat_cross1 (δ14 n4 d12 y1 yN d35 n5 mu13 e13 : ℝ)
    (hd : δ14 ≠ 0) (hn4 : n4 ≠ 0) :
    (δ14 * n4 ^ 2)⁻¹ * (y1 * yN / (d35 * n5 + d12 * y1) *
        (d12 * e13 * mu13 * y1 - d12 * d35 * n5) + δ14 * y1 * n4) =
      ((d12 / δ14) * (y1 / n4) * (yN / n4) /
          (d35 * (n5 / n4) / δ14 + (d12 / δ14) * (y1 / n4))) *
        ((mu13 * e13 / δ14) * (y1 / n4) - d35 * (n5 / n4) / δ14) +
        (y1 / n4) := by
  by_cases h1 : d35 * n5 + d12 * y1 = 0
  · have h2 : d35 * (n5 / n4) / δ14 + d12 / δ14 * (y1 / n4) = 0 := by
      have : d35 * (n5 / n4) / δ14 + d12 / δ14 * (y1 / n4) =
          (d35 * n5 + d12 * y1) / (δ14 * n4) := by field_simp [hd, hn4]
      rw [this, h1, zero_div]
    rw [h1, h2]; simp only [div_zero, zero_mul, zero_add]; field_simp [hd, hn4]
  · have h2 : d35 * (n5 / n4) / δ14 + d12 / δ14 * (y1 / n4) ≠ 0 := by
      intro hq; apply h1
      have : d35 * n5 + d12 * y1 = (δ14 * n4) * (d35 * (n5 / n4) / δ14 + d12 / δ14 * (y1 / n4)) :=
        by field_simp [hd, hn4]
      rw [this, hq, mul_zero]
    field_simp [hd, hn4, h1, h2]

private lemma scale_rat_nonlin1 (δ14 n4 d12 y1 yN d35 n5 mu13 e13 mu32 m32 : ℝ)
    (hd : δ14 ≠ 0) (hn4 : n4 ≠ 0) (hn5 : n5 ≠ 0) (hd35 : d35 ≠ 0) :
    (δ14 * n4 ^ 2)⁻¹ * (y1 * yN / (d35 * n5 + mu32 * m32 * yN) *
        (e13 * m32 * mu13 * mu32 * yN - d12 * d35 * n5) +
        δ14 * y1 * n4) =
      ((y1 / n4) * (yN / n4) /
          (1 + (mu32 * m32 * n4 / (d35 * n5)) * (yN / n4))) *
        ((mu13 * e13 / δ14) * (mu32 * m32 * n4 / (d35 * n5)) * (yN / n4) - (d12 / δ14)) +
        (y1 / n4) := by
  by_cases h1 : d35 * n5 + mu32 * m32 * yN = 0
  · have h2 : 1 + mu32 * m32 * n4 / (d35 * n5) * (yN / n4) = 0 := by
      have : 1 + mu32 * m32 * n4 / (d35 * n5) * (yN / n4) =
          (d35 * n5 + mu32 * m32 * yN) / (d35 * n5) := by field_simp [hd35, hn5, hn4]
      rw [this, h1, zero_div]
    rw [h1, h2]; simp only [div_zero, zero_mul, zero_add]; field_simp [hd, hn4]
  · have h2 : 1 + mu32 * m32 * n4 / (d35 * n5) * (yN / n4) ≠ 0 := by
      intro hq; apply h1
      have : d35 * n5 + mu32 * m32 * yN =
          (d35 * n5) * (1 + mu32 * m32 * n4 / (d35 * n5) * (yN / n4)) := by
        field_simp [hd35, hn5, hn4]
      rw [this, hq, mul_zero]
    field_simp [hd, hn4, hn5, hd35, h1, h2]

private lemma scale_rat_nonlinN (δ14 n4 d12 y1 yN d35 gamma2 n5 k2 n2s mu32 m32 : ℝ)
    (hd : δ14 ≠ 0) (hn4 : n4 ≠ 0) (hn5 : n5 ≠ 0) (hd35 : d35 ≠ 0) :
    (δ14 * n4 ^ 2)⁻¹ * (yN / (d35 * n5 + yN * (mu32 * m32)) *
        (-d12 * d35 * n5 * y1 + mu32 * m32 * gamma2 * n5 * yN - k2 * d35 * n5) +
        k2 * n2s) =
      ((yN / n4) / (1 + (mu32 * m32 * n4 / (d35 * n5)) * (yN / n4))) *
        (-(d12 / δ14) * (y1 / n4) +
          (gamma2 * (n5 / n4) / δ14) * (mu32 * m32 * n4 / (d35 * n5)) * (yN / n4) -
          (k2 / (δ14 * n4))) +
        (k2 * n2s / (δ14 * n4 ^ 2)) := by
  by_cases h1 : d35 * n5 + yN * (mu32 * m32) = 0
  · have h2 : 1 + mu32 * m32 * n4 / (d35 * n5) * (yN / n4) = 0 := by
      have : 1 + mu32 * m32 * n4 / (d35 * n5) * (yN / n4) =
          (d35 * n5 + yN * (mu32 * m32)) / (d35 * n5) := by field_simp [hd35, hn5, hn4]
      rw [this, h1, zero_div]
    rw [h1, h2]; simp only [div_zero, zero_mul, zero_add]; field_simp [hd, hn4]
  · have h2 : 1 + mu32 * m32 * n4 / (d35 * n5) * (yN / n4) ≠ 0 := by
      intro hq; apply h1
      have : d35 * n5 + yN * (mu32 * m32) =
          (d35 * n5) * (1 + mu32 * m32 * n4 / (d35 * n5) * (yN / n4)) := by
        field_simp [hd35, hn5, hn4]
      rw [this, hq, mul_zero]
    field_simp [hd, hn4, hn5, hd35, h1, h2]

/-- Nondimensionalization of `IsMacroLin1Sol` (`\eqref{S1_Lin}`) with isotropic homogeneous
diffusivities `𝔻ᵢ = dᵢ Iₙ` and uniform background densities `n₄, n₅` yields `IsAdimLin1Sol`
(`\eqref{Adim_Lin1}`, `Manuscript.tex:840-855`). -/
theorem isAdimLin1Sol_of_isMacroLin1Sol {V : Type*} [MeasurableSpace V] {n : ℕ}
    (μV : Measure V) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {P : ConservativeKineticParams μV} {n4 n5 : ℝ} (hn4 : 0 < n4)
    (hdelta14 : 0 < P.mu14 * avgCreatedColl μV P.eps14)
    (hd12 : P.d12 = P.d21)
    {d1 d2 d3 : ℝ} {n1 n2 n3 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsMacroLin1Sol μV Ω
      (fun _ ↦ d1 • (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ ↦ d2 • (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ ↦ d3 • (1 : Matrix (Fin n) (Fin n) ℝ)) P (fun _ ↦ n4) (fun _ ↦ n5) n1 n2 n3)
    (hn1_reg : ∀ t ∈ Ioi (0 : ℝ), ContDiff ℝ 2 (n1 t))
    (hn2_reg : ∀ t ∈ Ioi (0 : ℝ), ContDiff ℝ 2 (n2 t))
    (hn3_reg : ∀ t ∈ Ioi (0 : ℝ), ContDiff ℝ 2 (n3 t)) :
    let δ14 := P.mu14 * avgCreatedColl μV P.eps14
    let Y1 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ x ↦ n1 (τ / (δ14 * n4)) x / n4
    let Y2 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ x ↦ n2 (τ / (δ14 * n4)) x / n4
    let Y3 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ x ↦ n3 (τ / (δ14 * n4)) x / n4
    IsAdimLin1Sol Ω (d1 / (δ14 * n4)) (d2 / (δ14 * n4)) (d3 / (δ14 * n4))
      (P.d12 / δ14) (P.mu13 * avgCreatedColl μV P.eps13 / δ14)
      (P.d35 * (n5 / n4) / δ14) Y1 Y2 Y3 := by
  intro δ14 Y1 Y2 Y3
  have hc : 0 < δ14 * n4 := mul_pos hdelta14 hn4
  have hd_ne : δ14 ≠ 0 := hdelta14.ne'
  have hn4_ne : n4 ≠ 0 := hn4.ne'
  refine ⟨fun τ hτ x hx ↦ ?_, fun τ hτ x hx ↦ ?_, fun τ hτ x hx ↦ ?_⟩
  · have ht : τ / (δ14 * n4) ∈ Ioi (0 : ℝ) := div_pos hτ hc
    have heq := hsol.eq1 _ ht x hx
    rw [doubleDiv_const_smul_one d1 (hn1_reg _ ht) x] at heq
    dsimp only [Y1, Y2, Y3]
    rw [rescaled_pde_lhs_eq d1 δ14 n4 τ x (hn1_reg _ ht) hdelta14 hn4, heq]
    exact scale_rat3 δ14 n4 P.d12 (n1 (τ / (δ14 * n4)) x) (n2 (τ / (δ14 * n4)) x)
      P.mu13 (avgCreatedColl μV P.eps13) (n3 (τ / (δ14 * n4)) x) hd_ne hn4_ne
  · have ht : τ / (δ14 * n4) ∈ Ioi (0 : ℝ) := div_pos hτ hc
    have heq := hsol.eq2 _ ht x hx
    rw [doubleDiv_const_smul_one d2 (hn2_reg _ ht) x] at heq
    dsimp only [Y1, Y2, Y3]
    rw [rescaled_pde_lhs_eq d2 δ14 n4 τ x (hn2_reg _ ht) hdelta14 hn4, heq, hd12, P.cons_235]
    exact scale_rat2_cons δ14 n4 P.d21 (n1 (τ / (δ14 * n4)) x) (n2 (τ / (δ14 * n4)) x)
      P.d35 n5 (n3 (τ / (δ14 * n4)) x) hd_ne hn4_ne
  · have ht : τ / (δ14 * n4) ∈ Ioi (0 : ℝ) := div_pos hτ hc
    have heq := hsol.eq3 _ ht x hx
    rw [doubleDiv_const_smul_one d3 (hn3_reg _ ht) x] at heq
    dsimp only [Y1, Y2, Y3]
    rw [rescaled_pde_lhs_eq d3 δ14 n4 τ x (hn3_reg _ ht) hdelta14 hn4, heq, P.cons_312, ← hd12]
    exact scale_rat3_cons δ14 n4 P.d12 (n1 (τ / (δ14 * n4)) x) (n2 (τ / (δ14 * n4)) x)
      P.d35 n5 (n3 (τ / (δ14 * n4)) x) hd_ne hn4_ne

/-- Nondimensionalization of `IsMacroCrossSol` (`\eqref{CrosDif_macro}`) yields `IsAdimCrossSol`
(`\eqref{Adim_Cross}`, `Manuscript.tex:848-855`). -/
theorem isAdimCrossSol_of_isMacroCrossSol {V : Type*} [MeasurableSpace V] {n : ℕ}
    (μV : Measure V) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {P : ConservativeKineticParams μV} {n4 n5 : ℝ} (hn4 : 0 < n4)
    (hdelta14 : 0 < P.mu14 * avgCreatedColl μV P.eps14) (hd12 : P.d12 = P.d21)
    {d1 d2 d3 : ℝ} {n1 N : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsMacroCrossSol μV Ω
      (fun _ ↦ d1 • (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ ↦ d2 • (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ ↦ d3 • (1 : Matrix (Fin n) (Fin n) ℝ)) P (fun _ ↦ n4) (fun _ ↦ n5) n1 N)
    (hn1_reg : ∀ t ∈ Ioi (0 : ℝ), ContDiff ℝ 2 (n1 t))
    (hφ_reg : ∀ t ∈ Ioi (0 : ℝ),
      ContDiff ℝ 2 (fun y ↦ ((d2 * P.d35 * n5 + d3 * P.d21 * n1 t y) /
        (P.d35 * n5 + P.d21 * n1 t y)) * N t y)) :
    let δ14 := P.mu14 * avgCreatedColl μV P.eps14
    let Y1 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ x ↦ n1 (τ / (δ14 * n4)) x / n4
    let YN : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ x ↦ N (τ / (δ14 * n4)) x / n4
    IsAdimCrossSol Ω (d1 / (δ14 * n4)) (d2 / (δ14 * n4)) (d3 / (δ14 * n4))
      (P.d12 / δ14) (P.mu13 * avgCreatedColl μV P.eps13 / δ14)
      (P.d35 * (n5 / n4) / δ14) Y1 YN := by
  intro δ14 Y1 YN
  have hc : 0 < δ14 * n4 := mul_pos hdelta14 hn4
  have hd_ne : δ14 ≠ 0 := hdelta14.ne'
  have hn4_ne : n4 ≠ 0 := hn4.ne'
  refine ⟨fun τ hτ x hx ↦ ?_, fun τ hτ x hx ↦ ?_⟩
  · have ht : τ / (δ14 * n4) ∈ Ioi (0 : ℝ) := div_pos hτ hc
    have heq := hsol.eq1 _ ht x hx
    rw [doubleDiv_const_smul_one d1 (hn1_reg _ ht) x] at heq
    dsimp only [Y1, YN]
    rw [rescaled_pde_lhs_eq d1 δ14 n4 τ x (hn1_reg _ ht) hdelta14 hn4, heq, hd12]
    convert scale_rat_cross1 δ14 n4 P.d21 (n1 (τ / (δ14 * n4)) x) (N (τ / (δ14 * n4)) x)
      P.d35 n5 P.mu13 (avgCreatedColl μV P.eps13) hd_ne hn4_ne using 2
    ring
  · have ht : τ / (δ14 * n4) ∈ Ioi (0 : ℝ) := div_pos hτ hc
    have heq := hsol.eqN _ ht x hx
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      ((d2 * P.d35 * n5 + d3 * P.d21 * n1 (τ / (δ14 * n4)) y) /
        (P.d35 * n5 + P.d21 * n1 (τ / (δ14 * n4)) y)) * N (τ / (δ14 * n4)) y
    have hmat_eq : (fun y ↦ N (τ / (δ14 * n4)) y • crossEffectiveDiff
          (fun _ ↦ d2 • (1 : Matrix (Fin n) (Fin n) ℝ))
          (fun _ ↦ d3 • (1 : Matrix (Fin n) (Fin n) ℝ))
          P.d21 P.d35 (n1 (τ / (δ14 * n4))) (fun _ ↦ n5) y) =
        fun y ↦ φ y • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext y i j
      simp only [crossEffectiveDiff_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, φ]
      by_cases h0 : P.d35 * n5 + P.d21 * n1 (τ / (δ14 * n4)) y = 0
      · simp [h0]
      · field_simp [h0]
    have hadim_eq : (fun y ↦ (((d2 / (δ14 * n4) * (P.d35 * (n5 / n4) / δ14) +
          d3 / (δ14 * n4) * (P.d12 / δ14) * Y1 τ y) /
          (P.d35 * (n5 / n4) / δ14 + P.d12 / δ14 * Y1 τ y)) * YN τ y) •
          (1 : Matrix (Fin n) (Fin n) ℝ)) =
        fun y ↦ ((δ14 * n4 ^ 2)⁻¹ * φ y) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext y i j; simp only [Matrix.smul_apply, smul_eq_mul, Y1, YN, φ, hd12]
      by_cases h0 : P.d35 * n5 + P.d21 * n1 (τ / (δ14 * n4)) y = 0
      · have h0' : P.d35 * (n5 / n4) / δ14 + P.d21 / δ14 * (n1 (τ / (δ14 * n4)) y / n4) = 0 := by
          calc P.d35 * (n5 / n4) / δ14 + P.d21 / δ14 * (n1 (τ / (δ14 * n4)) y / n4)
              = (P.d35 * n5 + P.d21 * n1 (τ / (δ14 * n4)) y) / (δ14 * n4) := by
                  field_simp [hd_ne, hn4_ne]
            _ = 0 := by rw [h0, zero_div]
        simp [h0, h0']
      · have h0' : P.d35 * (n5 / n4) / δ14 + P.d21 / δ14 * (n1 (τ / (δ14 * n4)) y / n4) ≠ 0 := by
          intro hq; apply h0
          calc P.d35 * n5 + P.d21 * n1 (τ / (δ14 * n4)) y
              = (δ14 * n4) * (P.d35 * (n5 / n4) / δ14 +
                  P.d21 / δ14 * (n1 (τ / (δ14 * n4)) y / n4)) := by
                field_simp [hd_ne, hn4_ne]
            _ = 0 := by rw [hq, mul_zero]
        field_simp [hd_ne, hn4_ne, h0, h0']
    rw [hmat_eq] at heq
    rw [hadim_eq, doubleDiv_const_smul_scalar_one (δ14 * n4 ^ 2)⁻¹ (hφ_reg _ ht) x]
    dsimp only [YN]; rw [rescaled_time_deriv_eq N δ14 n4 τ x]
    have heq' : deriv (fun s ↦ N s x) (τ / (δ14 * n4)) =
        doubleDiv (fun y ↦ φ y • (1 : Matrix (Fin n) (Fin n) ℝ)) x := sub_eq_zero.mp heq
    rw [heq', sub_self]

/-- Nondimensionalization of `IsMacroLin2Sol` (`\eqref{S2_Lin}`) yields `IsAdimLin2Sol`
(`\eqref{Adim_Lin2}`, `Manuscript.tex:898-905`). -/
theorem isAdimLin2Sol_of_isMacroLin2Sol {V : Type*} [MeasurableSpace V] {n : ℕ}
    (μV : Measure V) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {P : ProliferativeKineticParams μV (EuclideanSpace ℝ (Fin n))} {n4 n5 : ℝ} (hn4 : 0 < n4)
    (hdelta14 : 0 < P.mu14 * avgCreatedColl μV P.eps14)
    (hd12 : P.d12 = P.d21)
    {d1 d2 d3 n2Star0 : ℝ} {n1 n2 n3 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsMacroLin2Sol μV Ω
      (fun _ ↦ d1 • (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ ↦ d2 • (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ ↦ d3 • (1 : Matrix (Fin n) (Fin n) ℝ))
      P (fun _ ↦ n4) (fun _ ↦ n5) (fun _ _ ↦ n2Star0) n1 n2 n3)
    (hn1_reg : ∀ t ∈ Ioi (0 : ℝ), ContDiff ℝ 2 (n1 t))
    (hn2_reg : ∀ t ∈ Ioi (0 : ℝ), ContDiff ℝ 2 (n2 t))
    (hn3_reg : ∀ t ∈ Ioi (0 : ℝ), ContDiff ℝ 2 (n3 t)) :
    let δ14 := P.mu14 * avgCreatedColl μV P.eps14
    let Y1 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ x ↦ n1 (τ / (δ14 * n4)) x / n4
    let Y2 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ x ↦ n2 (τ / (δ14 * n4)) x / n4
    let Y3 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ x ↦ n3 (τ / (δ14 * n4)) x / n4
    IsAdimLin2Sol Ω (d1 / (δ14 * n4)) (d2 / (δ14 * n4)) (d3 / (δ14 * n4))
      (P.d12 / δ14) (P.mu13 * avgCreatedColl μV P.eps13 / δ14)
      (P.d35 * (n5 / n4) / δ14) (P.alpha235 * avgCreatedInter μV P.nu235 * (n5 / n4) / δ14)
      (P.mu32 * avgCreatedColl μV P.eps32 / δ14)
      (P.alpha322 * avgCreatedInter μV P.nu322 / δ14)
      (P.kappa2 / (δ14 * n4)) (P.kappa2 * n2Star0 / (δ14 * n4 ^ 2)) Y1 Y2 Y3 := by
  intro δ14 Y1 Y2 Y3
  have hc : 0 < δ14 * n4 := mul_pos hdelta14 hn4
  have hd_ne : δ14 ≠ 0 := hdelta14.ne'
  have hn4_ne : n4 ≠ 0 := hn4.ne'
  refine ⟨fun τ hτ x hx ↦ ?_, fun τ hτ x hx ↦ ?_, fun τ hτ x hx ↦ ?_⟩
  · have ht : τ / (δ14 * n4) ∈ Ioi (0 : ℝ) := div_pos hτ hc
    have heq := hsol.eq1 _ ht x hx
    rw [doubleDiv_const_smul_one d1 (hn1_reg _ ht) x] at heq
    dsimp only [Y1, Y2, Y3]
    rw [rescaled_pde_lhs_eq d1 δ14 n4 τ x (hn1_reg _ ht) hdelta14 hn4, heq]
    exact scale_rat3 δ14 n4 P.d12 (n1 (τ / (δ14 * n4)) x) (n2 (τ / (δ14 * n4)) x)
      P.mu13 (avgCreatedColl μV P.eps13) (n3 (τ / (δ14 * n4)) x) hd_ne hn4_ne
  · have ht : τ / (δ14 * n4) ∈ Ioi (0 : ℝ) := div_pos hτ hc
    have heq := hsol.eq2 _ ht x hx
    rw [doubleDiv_const_smul_one d2 (hn2_reg _ ht) x] at heq
    dsimp only [Y1, Y2, Y3]
    rw [rescaled_pde_lhs_eq d2 δ14 n4 τ x (hn2_reg _ ht) hdelta14 hn4, heq, hd12]
    exact scale_rat2_prol δ14 n4 P.d21 (n1 (τ / (δ14 * n4)) x) (n2 (τ / (δ14 * n4)) x)
      (P.alpha235 * avgCreatedInter μV P.nu235) n5 (n3 (τ / (δ14 * n4)) x)
      P.kappa2 n2Star0 hd_ne hn4_ne
  · have ht : τ / (δ14 * n4) ∈ Ioi (0 : ℝ) := div_pos hτ hc
    have heq := hsol.eq3 _ ht x hx
    rw [doubleDiv_const_smul_one d3 (hn3_reg _ ht) x] at heq
    dsimp only [Y1, Y2, Y3]
    rw [rescaled_pde_lhs_eq d3 δ14 n4 τ x (hn3_reg _ ht) hdelta14 hn4, heq]
    exact scale_rat3_prol3 δ14 n4 P.d35 n5
      (n3 (τ / (δ14 * n4)) x) P.mu32 (avgCreatedColl μV P.eps32) (n2 (τ / (δ14 * n4)) x)
      (P.alpha322 * avgCreatedInter μV P.nu322) hd_ne hn4_ne

/-- Nondimensionalization of `IsMacroNonlinSol` (`\eqref{NonLin_macro}`) yields `IsAdimNonlinSol`
(`\eqref{Adim_Nonlin}`, `Manuscript.tex:906-914`). -/
theorem isAdimNonlinSol_of_isMacroNonlinSol {V : Type*} [MeasurableSpace V] {n : ℕ}
    (μV : Measure V) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {P : ProliferativeKineticParams μV (EuclideanSpace ℝ (Fin n))} {n4 n5 : ℝ}
    (hn4 : 0 < n4) (hn5 : 0 < n5) (hd35 : 0 < P.d35)
    (hdelta14 : 0 < P.mu14 * avgCreatedColl μV P.eps14)
    (hd12 : P.d12 = P.d21)
    {d1 d2 d3 n2Star0 : ℝ} {n1 N : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsMacroNonlinSol μV Ω
      (fun _ ↦ d1 • (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ ↦ d2 • (1 : Matrix (Fin n) (Fin n) ℝ))
      (fun _ ↦ d3 • (1 : Matrix (Fin n) (Fin n) ℝ))
      P (fun _ ↦ n4) (fun _ ↦ n5) (fun _ _ ↦ n2Star0) n1 N)
    (hn1_reg : ∀ t ∈ Ioi (0 : ℝ), ContDiff ℝ 2 (n1 t))
    (hφ_reg : ∀ t ∈ Ioi (0 : ℝ),
      ContDiff ℝ 2 (fun y ↦ ((d2 * P.d35 * n5 +
        d3 * (P.mu32 * avgCreatedColl μV P.eps32) * N t y) /
        (P.d35 * n5 + P.mu32 * avgCreatedColl μV P.eps32 * N t y)) * N t y)) :
    let δ14 := P.mu14 * avgCreatedColl μV P.eps14
    let Y1 : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ x ↦ n1 (τ / (δ14 * n4)) x / n4
    let YN : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun τ x ↦ N (τ / (δ14 * n4)) x / n4
    IsAdimNonlinSol Ω (d1 / (δ14 * n4)) (d2 / (δ14 * n4)) (d3 / (δ14 * n4))
      (P.d12 / δ14) (P.mu13 * avgCreatedColl μV P.eps13 / δ14)
      (P.alpha235 * avgCreatedInter μV P.nu235 * (n5 / n4) / δ14) (P.kappa2 / (δ14 * n4))
      (P.kappa2 * n2Star0 / (δ14 * n4 ^ 2))
      (P.mu32 * avgCreatedColl μV P.eps32 * n4 / (P.d35 * n5)) Y1 YN := by
  intro δ14 Y1 YN
  have hc : 0 < δ14 * n4 := mul_pos hdelta14 hn4
  have hd_ne : δ14 ≠ 0 := hdelta14.ne'
  have hn4_ne : n4 ≠ 0 := hn4.ne'
  have hn5_ne : n5 ≠ 0 := hn5.ne'
  have hd35_ne : P.d35 ≠ 0 := hd35.ne'
  refine ⟨fun τ hτ x hx ↦ ?_, fun τ hτ x hx ↦ ?_⟩
  · have ht : τ / (δ14 * n4) ∈ Ioi (0 : ℝ) := div_pos hτ hc
    have heq := hsol.eq1 _ ht x hx
    rw [doubleDiv_const_smul_one d1 (hn1_reg _ ht) x] at heq
    dsimp only [Y1, YN]
    rw [rescaled_pde_lhs_eq d1 δ14 n4 τ x (hn1_reg _ ht) hdelta14 hn4, heq]
    exact scale_rat_nonlin1 δ14 n4 P.d12 (n1 (τ / (δ14 * n4)) x) (N (τ / (δ14 * n4)) x)
      P.d35 n5 P.mu13 (avgCreatedColl μV P.eps13) P.mu32 (avgCreatedColl μV P.eps32)
      hd_ne hn4_ne hn5_ne hd35_ne
  · have ht : τ / (δ14 * n4) ∈ Ioi (0 : ℝ) := div_pos hτ hc
    have heq := hsol.eqN _ ht x hx
    let m32 := avgCreatedColl μV P.eps32
    let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
      ((d2 * P.d35 * n5 + d3 * (P.mu32 * m32) * N (τ / (δ14 * n4)) y) /
        (P.d35 * n5 + P.mu32 * m32 * N (τ / (δ14 * n4)) y)) * N (τ / (δ14 * n4)) y
    have hmat_eq : (fun y ↦ N (τ / (δ14 * n4)) y • selfEffectiveDiff
          (fun _ ↦ d2 • (1 : Matrix (Fin n) (Fin n) ℝ))
          (fun _ ↦ d3 • (1 : Matrix (Fin n) (Fin n) ℝ))
          P.d35 P.mu32 m32 (N (τ / (δ14 * n4))) (fun _ ↦ n5) y) =
        fun y ↦ φ y • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext y i j
      simp only [selfEffectiveDiff_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, φ]
      by_cases h0 : P.d35 * n5 + P.mu32 * m32 * N (τ / (δ14 * n4)) y = 0
      · simp [h0]
      · field_simp [h0]
    have hadim_eq : (fun y ↦ (((d2 / (δ14 * n4) +
          d3 / (δ14 * n4) * (P.mu32 * m32 * n4 / (P.d35 * n5)) * YN τ y) /
          (1 + (P.mu32 * m32 * n4 / (P.d35 * n5)) * YN τ y)) * YN τ y) •
          (1 : Matrix (Fin n) (Fin n) ℝ)) =
        fun y ↦ ((δ14 * n4 ^ 2)⁻¹ * φ y) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext y i j; simp only [Matrix.smul_apply, smul_eq_mul, YN, φ]
      by_cases h0 : P.d35 * n5 + P.mu32 * m32 * N (τ / (δ14 * n4)) y = 0
      · have h0' : 1 + P.mu32 * m32 * n4 / (P.d35 * n5) * (N (τ / (δ14 * n4)) y / n4) = 0 := by
          calc 1 + P.mu32 * m32 * n4 / (P.d35 * n5) * (N (τ / (δ14 * n4)) y / n4)
              = (P.d35 * n5 + P.mu32 * m32 * N (τ / (δ14 * n4)) y) / (P.d35 * n5) := by
                  field_simp [hd35_ne, hn5_ne, hn4_ne]
            _ = 0 := by rw [h0, zero_div]
        simp [h0, h0']
      · have h0' : 1 + P.mu32 * m32 * n4 / (P.d35 * n5) * (N (τ / (δ14 * n4)) y / n4) ≠ 0 := by
          intro hq; apply h0
          calc P.d35 * n5 + P.mu32 * m32 * N (τ / (δ14 * n4)) y
              = (P.d35 * n5) * (1 + P.mu32 * m32 * n4 / (P.d35 * n5) *
                  (N (τ / (δ14 * n4)) y / n4)) := by
                field_simp [hd35_ne, hn5_ne, hn4_ne]
            _ = 0 := by rw [hq, mul_zero]
        field_simp [hd_ne, hn4_ne, hn5_ne, hd35_ne, h0, h0']
    rw [hmat_eq] at heq
    rw [hadim_eq, doubleDiv_const_smul_scalar_one (δ14 * n4 ^ 2)⁻¹ (hφ_reg _ ht) x]
    dsimp only [Y1, YN]; rw [rescaled_time_deriv_eq N δ14 n4 τ x, ← mul_sub, heq, hd12]
    have hprod : P.mu32 * avgCreatedColl μV P.eps32 * P.alpha235 * avgCreatedInter μV P.nu235 =
        P.mu32 * avgCreatedColl μV P.eps32 * (P.alpha235 * avgCreatedInter μV P.nu235) := by ring
    rw [hprod]
    exact scale_rat_nonlinN δ14 n4 P.d21 (n1 (τ / (δ14 * n4)) x) (N (τ / (δ14 * n4)) x)
      P.d35 (P.alpha235 * avgCreatedInter μV P.nu235) n5 P.kappa2 n2Star0 P.mu32
      (avgCreatedColl μV P.eps32) hd_ne hn4_ne hn5_ne hd35_ne

end ScalingEquivalence

/-! ### 3. Nonlinear Cross-Diffusion and Self-Diffusion Drift--Diffusion Splittings -/

section DriftDiffusionSplittings

/-- Drift--diffusion splitting for the adimensional nonlinear cross-diffusion operator
(`Manuscript.tex:885-887`):
`∇∇ : [((𝓓₂ C + 𝓓₃ A Y₁)/(C + A Y₁)) Y_N Iₙ] = ∇·[((𝓓₂ C + 𝓓₃ A Y₁)/(C + A Y₁)) ∇Y_N] +
∇·[Y_N ∇((𝓓₂ C + 𝓓₃ A Y₁)/(C + A Y₁))]`. -/
theorem adimCross_doubleDiv_split {n : ℕ} (D2 D3 A C : ℝ)
    {Y1 YN : EuclideanSpace ℝ (Fin n) → ℝ}
    (hY1 : ContDiff ℝ 2 Y1) (hYN : ContDiff ℝ 2 YN)
    (hden : ∀ y, C + A * Y1 y ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    let α : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (D2 * C + D3 * A * Y1 y) / (C + A * Y1 y)
    doubleDiv (fun y ↦ (α y * YN y) • (1 : Matrix (Fin n) (Fin n) ℝ)) x =
      fderivDivergence (fun y ↦ α y • gradient YN y) x +
        fderivDivergence (fun y ↦ YN y • gradient α y) x := by
  intro α
  have hα : ContDiff ℝ 2 α :=
    ((contDiff_const.add (contDiff_const.mul hY1)).div
      (contDiff_const.add (contDiff_const.mul hY1)) hden)
  exact doubleDiv_scalar_smul_one hα hYN x

private lemma gradient_linear_quotient {n : ℕ} (a b c d : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : DifferentiableAt ℝ u x) (hden : c + d * u x ≠ 0) :
    gradient (fun y ↦ (a + b * u y) / (c + d * u y)) x =
      ((b * c - a * d) / (c + d * u x) ^ 2) • gradient u x := by
  have hnum : HasFDerivAt (fun y ↦ a + b * u y) (b • fderiv ℝ u x) x :=
    ((hasFDerivAt_const a x).add (hu.hasFDerivAt.const_mul b)).congr_fderiv (by ext; simp)
  have hden_fd : HasFDerivAt (fun y ↦ c + d * u y) (d • fderiv ℝ u x) x :=
    ((hasFDerivAt_const c x).add (hu.hasFDerivAt.const_mul d)).congr_fderiv (by ext; simp)
  have hinv : HasFDerivAt (fun y ↦ (c + d * u y)⁻¹)
      (-((c + d * u x) ^ 2)⁻¹ • (d • fderiv ℝ u x)) x :=
    (hasDerivAt_inv hden).comp_hasFDerivAt x hden_fd
  have hquot : HasFDerivAt (fun y ↦ (a + b * u y) / (c + d * u y))
      (((b * c - a * d) / (c + d * u x) ^ 2) • fderiv ℝ u x) x := by
    have hmul := hnum.mul hinv
    refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
    · exact (div_eq_mul_inv _ _).symm
    · ext v
      simp only [add_apply, smul_apply, smul_eq_mul]
      field_simp [hden]; ring
  change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (fderiv ℝ (fun y ↦ (a + b * u y) / (c + d * u y)) x) =
    ((b * c - a * d) / (c + d * u x) ^ 2) •
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u x)
  rw [hquot.fderiv, map_smul]

/-- Explicit gradient of the effective cross-diffusivity (`Manuscript.tex:886`):
`∇((𝓓₂ C + 𝓓₃ A Y₁)/(C + A Y₁))(x) = (A C (𝓓₃ - 𝓓₂) / (C + A Y₁(x))²) ∇Y₁(x)`.
When `𝓓₂ > 𝓓₃`, the drift velocity `(A C (𝓓₃ - 𝓓₂) / (C + A Y₁)²) ∇Y₁` points in the
direction of `∇Y₁`, driving chemotactic accumulation of immune cells toward the tumor. -/
theorem gradient_crossDiffusivity {n : ℕ} (D2 D3 A C : ℝ)
    {Y1 : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hY1 : DifferentiableAt ℝ Y1 x) (hden : C + A * Y1 x ≠ 0) :
    gradient (fun y ↦ (D2 * C + D3 * A * Y1 y) / (C + A * Y1 y)) x =
      (A * C * (D3 - D2) / (C + A * Y1 x) ^ 2) • gradient Y1 x := by
  have h := gradient_linear_quotient (D2 * C) (D3 * A) C A hY1 hden
  have hcoef : (D3 * A * C - D2 * C * A) / (C + A * Y1 x) ^ 2 =
      A * C * (D3 - D2) / (C + A * Y1 x) ^ 2 := by ring
  rwa [hcoef] at h

/-- Drift--diffusion splitting for the adimensional nonlinear self-diffusion operator
(`Manuscript.tex:940-945`):
`∇∇ : [((𝓓₂ + 𝓓₃ P Y_N)/(1 + P Y_N)) Y_N Iₙ] = ∇·[((𝓓₂ + 𝓓₃ P Y_N)/(1 + P Y_N)) ∇Y_N] +
∇·[Y_N ∇((𝓓₂ + 𝓓₃ P Y_N)/(1 + P Y_N))]`. -/
theorem adimNonlin_doubleDiv_split {n : ℕ} (D2 D3 P : ℝ)
    {YN : EuclideanSpace ℝ (Fin n) → ℝ} (hYN : ContDiff ℝ 2 YN)
    (hden : ∀ y, 1 + P * YN y ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    let β : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (D2 + D3 * P * YN y) / (1 + P * YN y)
    doubleDiv (fun y ↦ (β y * YN y) • (1 : Matrix (Fin n) (Fin n) ℝ)) x =
      fderivDivergence (fun y ↦ β y • gradient YN y) x +
        fderivDivergence (fun y ↦ YN y • gradient β y) x := by
  intro β
  have hβ : ContDiff ℝ 2 β :=
    ((contDiff_const.add (contDiff_const.mul hYN)).div
      (contDiff_const.add (contDiff_const.mul hYN)) hden)
  exact doubleDiv_scalar_smul_one hβ hYN x

/-- Explicit gradient of the self-diffusivity (`Manuscript.tex:942`):
`∇((𝓓₂ + 𝓓₃ P Y_N)/(1 + P Y_N))(x) = (P (𝓓₃ - 𝓓₂) / (1 + P Y_N(x))²) ∇Y_N(x)`. -/
theorem gradient_selfDiffusivity {n : ℕ} (D2 D3 P : ℝ)
    {YN : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hYN : DifferentiableAt ℝ YN x) (hden : 1 + P * YN x ≠ 0) :
    gradient (fun y ↦ (D2 + D3 * P * YN y) / (1 + P * YN y)) x =
      (P * (D3 - D2) / (1 + P * YN x) ^ 2) • gradient YN x := by
  have h := gradient_linear_quotient D2 (D3 * P) 1 P hYN hden
  have hcoef : (D3 * P * 1 - D2 * P) / (1 + P * YN x) ^ 2 =
      P * (D3 - D2) / (1 + P * YN x) ^ 2 := by ring
  rwa [hcoef] at h

/-- Combined nonlinear self-diffusivity coefficient in the flux
`((𝓓₂ + 𝓓₃ P Y_N)/(1 + P Y_N) + Y_N P (𝓓₃ - 𝓓₂)/(1 + P Y_N)²) ∇Y_N`:
equals `(𝓓₂ + 2 𝓓₃ P Y_N + 𝓓₃ P² Y_N²) / (1 + P Y_N)²` (`Manuscript.tex:942-946`). -/
theorem effective_selfDiffusivity_coeff {D2 D3 P YN : ℝ} (hden : 1 + P * YN ≠ 0) :
    (D2 + D3 * P * YN) / (1 + P * YN) + YN * (P * (D3 - D2) / (1 + P * YN) ^ 2) =
      (D2 + 2 * D3 * P * YN + D3 * P ^ 2 * YN ^ 2) / (1 + P * YN) ^ 2 := by
  field_simp [hden]; ring

end DriftDiffusionSplittings

/-! ### 4. Test 1 & Test 2 Spatial Domain, Gaussian Initial Data, and Non-Vacuity Witnesses -/

section TestConfigurationsAndWitnesses

/-- Spatial simulation domain `Ω = [0, 2] × [0, 2] ⊂ ℝ²` (`Manuscript.tex:839`). -/
def testDomain2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2}
theorem testDomain2D_def : testDomain2D =
    {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2} := by rfl
@[simp] theorem mem_testDomain2D_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ testDomain2D ↔ 0 ≤ x 0 ∧ x 0 ≤ 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 := by rfl

/-- Two-dimensional isotropic Gaussian aggregate `ρ exp(-((x - x₀)² + (y - y₀)²) / σ²)`. -/
def gaussian2D (ρ x₀ y₀ σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ρ * Real.exp (-((x 0 - x₀) ^ 2 + (x 1 - y₀) ^ 2) / σ ^ 2)
theorem gaussian2D_def (ρ x₀ y₀ σ : ℝ) : gaussian2D ρ x₀ y₀ σ = fun x ↦
    ρ * Real.exp (-((x 0 - x₀) ^ 2 + (x 1 - y₀) ^ 2) / σ ^ 2) := by rfl
@[simp] theorem gaussian2D_apply (ρ x₀ y₀ σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gaussian2D ρ x₀ y₀ σ x = ρ * Real.exp (-((x 0 - x₀) ^ 2 + (x 1 - y₀) ^ 2) / σ ^ 2) := by rfl

theorem gaussian2D_pos {ρ x₀ y₀ σ : ℝ} (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < gaussian2D ρ x₀ y₀ σ x :=
  mul_pos hρ (Real.exp_pos _)

theorem gaussian2D_center {ρ x₀ y₀ σ : ℝ} (x : EuclideanSpace ℝ (Fin 2))
    (hx0 : x 0 = x₀) (hy0 : x 1 = y₀) :
    gaussian2D ρ x₀ y₀ σ x = ρ := by
  simp [hx0, hy0]

theorem contDiff_gaussian2D (ρ x₀ y₀ σ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) (gaussian2D ρ x₀ y₀ σ) := by
  have hc0 : ContDiff ℝ (⊤ : ℕ∞ω) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc1 : ContDiff ℝ (⊤ : ℕ∞ω) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hsq : ContDiff ℝ (⊤ : ℕ∞ω) (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((x 0 - x₀) ^ 2 + (x 1 - y₀) ^ 2)) :=
    ((hc0.sub contDiff_const).pow 2).add ((hc1.sub contDiff_const).pow 2)
  have hexp : ContDiff ℝ (⊤ : ℕ∞ω) (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (-((x 0 - x₀) ^ 2 + (x 1 - y₀) ^ 2) / σ ^ 2)) :=
    hsq.neg.div_const (σ ^ 2)
  simpa [gaussian2D_def] using contDiff_const.mul hexp.exp

/-- Initial tumor density `Y₁,₀` (`\eqref{InCon_Tum}`, `Manuscript.tex:856-858`):
Gaussian centered at `(1, 1)` with `σ = 0.1` and amplitude `1`. -/
def testTumorInit : EuclideanSpace ℝ (Fin 2) → ℝ := gaussian2D 1 1 1 (1 / 10)
theorem testTumorInit_def : testTumorInit = gaussian2D 1 1 1 (1 / 10) := by rfl
@[simp] theorem testTumorInit_apply (x : EuclideanSpace ℝ (Fin 2)) :
    testTumorInit x = gaussian2D 1 1 1 (1 / 10) x := by rfl

/-- Test 1 initial active immune density `Y₂,₀ ≡ 0` (`Manuscript.tex:862`). -/
def test1ActiveInit : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
/-- Test 1 initial passive immune density `Y₃,₀` (`Manuscript.tex:862`):
Gaussian centered at `(0.8, 0.8)` with `σ = 0.2` and amplitude `ρ = 10`. -/
def test1PassiveInit : EuclideanSpace ℝ (Fin 2) → ℝ := gaussian2D 10 (4 / 5) (4 / 5) (1 / 5)
/-- Test 1 initial total immune density `Y_N,₀` (`Manuscript.tex:867`). -/
def test1TotalImmuneInit : EuclideanSpace ℝ (Fin 2) → ℝ := gaussian2D 10 (4 / 5) (4 / 5) (1 / 5)

/-- Test 2 initial active immune density `Y₂,₀` (`Manuscript.tex:917`):
Gaussian centered at `(0.8, 0.8)` with `σ = 0.2` and amplitude `1`. -/
def test2ActiveInit : EuclideanSpace ℝ (Fin 2) → ℝ := gaussian2D 1 (4 / 5) (4 / 5) (1 / 5)
/-- Test 2 initial passive immune density `Y₃,₀ ≡ 0` (`Manuscript.tex:917`). -/
def test2PassiveInit : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
/-- Test 2 initial total immune density `Y_N,₀` (`Manuscript.tex:922`). -/
def test2TotalImmuneInit : EuclideanSpace ℝ (Fin 2) → ℝ := gaussian2D 1 (4 / 5) (4 / 5) (1 / 5)

/-- Exact consistency of Test 1 and Test 2 initial conditions on `Ω = [0, 2] × [0, 2]`. -/
theorem test_initial_conditions_properties :
    (∀ x, 0 < testTumorInit x) ∧
    (∀ x, test1ActiveInit x + test1PassiveInit x = test1TotalImmuneInit x) ∧
    (∀ x, 0 < test1TotalImmuneInit x) ∧
    (∀ x, test2ActiveInit x + test2PassiveInit x = test2TotalImmuneInit x) ∧
    (∀ x, 0 < test2TotalImmuneInit x) ∧
    WithLp.toLp 2 ![1, 1] ∈ testDomain2D ∧
    WithLp.toLp 2 ![4 / 5, 4 / 5] ∈ testDomain2D := by
  refine ⟨fun x ↦ gaussian2D_pos zero_lt_one x,
    fun x ↦ by simp [test1ActiveInit, test1PassiveInit, test1TotalImmuneInit],
    fun x ↦ gaussian2D_pos (by norm_num) x,
    fun x ↦ by simp [test2ActiveInit, test2PassiveInit, test2TotalImmuneInit],
    fun x ↦ gaussian2D_pos zero_lt_one x, ?_, ?_⟩
  · simp [mem_testDomain2D_iff]
  · simp [mem_testDomain2D_iff]; norm_num

/-- Test 1 numerical parameters (`Manuscript.tex:873, 879, 893`):
`A = 50, B = 0.5, C = 1, 𝓓₁ = 10⁻⁶, 𝓓₂ = 0.05, 𝓓₃ = 0.0002` (`𝓓₃ < 𝓓₂`). -/
theorem test1_parameters_witness :
    let A : ℝ := 50
    let B : ℝ := 1 / 2
    let C : ℝ := 1
    let D1 : ℝ := 1 / 1000000
    let D2 : ℝ := 1 / 20
    let D3 : ℝ := 1 / 5000
    0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D1 ∧ 0 < D2 ∧ 0 < D3 ∧ D3 < D2 ∧
      ∀ Y1 : ℝ, 0 ≤ Y1 → A * C * (D3 - D2) / (C + A * Y1) ^ 2 < 0 := by
  intro A B C D1 D2 D3
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, fun Y1 hY1 ↦ ?_⟩
  have hden : 0 < (C + A * Y1) ^ 2 := sq_pos_of_pos (by dsimp [A, C]; linarith)
  exact div_neg_of_neg_of_pos (by dsimp [A, C, D2, D3]; norm_num) hden

/-- Test 2 numerical parameters (`Manuscript.tex:929, 935`):
`A = G = 50, B = D = 1, C = 7, E = F = 35, H = 1.5, P = 5, 𝓓₁ = 10⁻⁶, 𝓓₂ = 0.01, 𝓓₃ = 0.0002`. -/
theorem test2_parameters_witness :
    let A : ℝ := 50
    let B : ℝ := 1
    let C : ℝ := 7
    let D : ℝ := 1
    let E : ℝ := 35
    let F : ℝ := 35
    let G : ℝ := 50
    let H : ℝ := 3 / 2
    let P : ℝ := E / C
    let D1 : ℝ := 1 / 1000000
    let D2 : ℝ := 1 / 100
    let D3 : ℝ := 1 / 5000
    A = G ∧ B = D ∧ E = F ∧ 0 < H ∧ P = 5 ∧ 0 < D1 ∧ 0 < D2 ∧ 0 < D3 ∧ D3 < D2 := by
  norm_num

private lemma const_doubleDiv_zero (d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    doubleDiv (fun _ : EuclideanSpace ℝ (Fin 2) ↦ d • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x = 0 := by
  simp [doubleDiv_apply, matrixDiv_apply, fderivDivergence_apply]

private lemma const_laplacian_zero (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) x = 0 := by
  have h1 := doubleDiv_const_smul_one 1 (contDiff_const (c := c)) x
  have h2 := const_doubleDiv_zero c x
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ c • ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) =
      fun _ ↦ c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by ext; simp
  rw [heq, h2, one_mul] at h1
  exact h1.symm

/-- Non-vacuity witness: spatially uniform positive equilibrium for `IsAdimLin1Sol` on
`testDomain2D = [0, 2] × [0, 2]` with `𝓓₂ ≠ 𝓓₃`. -/
theorem exists_positive_isAdimLin1Sol :
    ∃ (D1 D2 D3 A B C : ℝ) (Y1 Y2 Y3 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsAdimLin1Sol testDomain2D D1 D2 D3 A B C Y1 Y2 Y3 ∧
      0 < D1 ∧ 0 < D2 ∧ 0 < D3 ∧ D2 ≠ D3 ∧ 0 < A ∧ 0 < B ∧ 0 < C ∧
      ∀ τ x, 0 < Y1 τ x ∧ 0 < Y2 τ x ∧ 0 < Y3 τ x := by
  refine ⟨1, 2, 3, 2, 1, 2, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1,
    ⟨fun τ _ x _ ↦ ?_, fun τ _ x _ ↦ ?_, fun τ _ x _ ↦ ?_⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ _ ↦ ⟨zero_lt_one, zero_lt_one, zero_lt_one⟩⟩ <;>
    · rw [deriv_const, const_laplacian_zero]; norm_num

/-- Non-vacuity witness: spatially uniform positive equilibrium for `IsAdimCrossSol` on
`testDomain2D = [0, 2] × [0, 2]` with `𝓓₂ ≠ 𝓓₃`. -/
theorem exists_positive_isAdimCrossSol :
    ∃ (D1 D2 D3 A B C : ℝ) (Y1 YN : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsAdimCrossSol testDomain2D D1 D2 D3 A B C Y1 YN ∧
      0 < D1 ∧ 0 < D2 ∧ 0 < D3 ∧ D2 ≠ D3 ∧ 0 < A ∧ 0 < B ∧ 0 < C ∧
      ∀ τ x, 0 < Y1 τ x ∧ 0 < YN τ x := by
  refine ⟨1, 2, 3, 2, 1, 2, fun _ _ ↦ 1, fun _ _ ↦ 2,
    ⟨fun τ _ x _ ↦ ?_, fun τ _ x _ ↦ ?_⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ _ ↦ ⟨zero_lt_one, zero_lt_two⟩⟩
  · rw [deriv_const, const_laplacian_zero]; norm_num
  · rw [deriv_const, show (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (((2 : ℝ) * 2 + 3 * 2 * 1) / (2 + 2 * 1) * 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        fun _ ↦ ((5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) by ext; norm_num,
      const_doubleDiv_zero]; norm_num

/-- Non-vacuity witness: spatially uniform positive equilibrium for `IsAdimLin2Sol` on
`testDomain2D = [0, 2] × [0, 2]` with `𝓓₂ ≠ 𝓓₃` and `E = F`. -/
theorem exists_positive_isAdimLin2Sol :
    ∃ (D1 D2 D3 A B C D E F G H : ℝ) (Y1 Y2 Y3 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsAdimLin2Sol testDomain2D D1 D2 D3 A B C D E F G H Y1 Y2 Y3 ∧
      0 < D1 ∧ 0 < D2 ∧ 0 < D3 ∧ D2 ≠ D3 ∧ E = F ∧
      0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < D ∧ 0 < E ∧ 0 < G ∧ 0 < H ∧
      ∀ τ x, 0 < Y1 τ x ∧ 0 < Y2 τ x ∧ 0 < Y3 τ x := by
  refine ⟨1, 2, 3, 2, 1, 2, 1, 1, 1, 2, 3, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1,
    ⟨fun τ _ x _ ↦ ?_, fun τ _ x _ ↦ ?_, fun τ _ x _ ↦ ?_⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ _ ↦ ⟨zero_lt_one, zero_lt_one, zero_lt_one⟩⟩ <;>
    · rw [deriv_const, const_laplacian_zero]; norm_num

/-- Non-vacuity witness: spatially uniform positive equilibrium for `IsAdimNonlinSol` on
`testDomain2D = [0, 2] × [0, 2]` with `𝓓₂ ≠ 𝓓₃`. -/
theorem exists_positive_isAdimNonlinSol :
    ∃ (D1 D2 D3 A B D G H P : ℝ) (Y1 YN : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      IsAdimNonlinSol testDomain2D D1 D2 D3 A B D G H P Y1 YN ∧
      0 < D1 ∧ 0 < D2 ∧ 0 < D3 ∧ D2 ≠ D3 ∧
      0 < A ∧ 0 < B ∧ 0 < D ∧ 0 < G ∧ 0 < H ∧ 0 < P ∧
      ∀ τ x, 0 < Y1 τ x ∧ 0 < YN τ x := by
  refine ⟨1, 2, 3, 7 / 2, 1, 1, 2, 7 / 3, 1, fun _ _ ↦ 1, fun _ _ ↦ 2,
    ⟨fun τ _ x _ ↦ ?_, fun τ _ x _ ↦ ?_⟩,
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ _ ↦ ⟨zero_lt_one, zero_lt_two⟩⟩
  · rw [deriv_const, const_laplacian_zero]; norm_num
  · rw [deriv_const, show (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (((2 : ℝ) + 3 * 1 * 2) / (1 + 1 * 2) * 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        fun _ ↦ ((16 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) by ext; norm_num,
      const_doubleDiv_zero]; norm_num

end TestConfigurationsAndWitnesses

end Papers.arxiv_2410_17420
