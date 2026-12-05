module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared L. Aurentz, Vassilis Kalantzis,
   Yousef Saad, "Cucheb: A GPU implementation of the filtered Lanczos procedure",
   arXiv:2409.15053, https://arxiv.org/abs/2409.15053, DOI:
   https://doi.org/10.1016/j.cpc.2017.06.016. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Lp

/-!
# Kohn–Sham Operators, Hartree Potentials, and Self-Consistent Field Updates

Formalizes the three-dimensional position-space Kohn–Sham density functional theory operators,
occupied-orbital electronic charge density, Hartree–Poisson equation with decay at infinity,
canonical Poisson solver functional, and self-consistent field (SCF) density-to-potential iteration
motivating large-scale eigenvalue filtering in Section 1 of Jared L. Aurentz, Vassilis Kalantzis,
and Yousef Saad, *Cucheb: a GPU implementation of the filtered Lanczos procedure*
(`arXiv:2409.15053v1`).

All differential operators act directly on functions over `EuclideanSpace ℝ (Fin 3)` via Mathlib's
coordinate-free $O(3)$-invariant Laplacian `Δ`, with complex-valued wavefunctions
`Fin n_occ → EuclideanSpace ℝ (Fin 3) → ℂ` and Lebesgue measure `MeasureTheory.volume`. Regularity
(`ContDiff ℝ 2`) and square-integrability (`MeasureTheory.MemLp _ 2 MeasureTheory.volume`) are
bundled into `IsHartreePotential` and `IsKohnShamEigenstate`, ruling out totalized-derivative
artifacts such as discontinuous indicator spikes (`not_isKohnShamEigenstate_singleton_indicator`).
Both the linear Kohn–Sham eigenproblem and the coupled Hartree–Poisson self-consistent Kohn–Sham
equations are witnessed under standard Lean axioms by smooth square-integrable three-dimensional
profiles (`isKohnShamEigenstate_gaussian_harmonic` and `isSelfConsistentKohnShamState_plummer`).

## Main declarations

* **Occupied-orbital charge density**:
  - `Papers.arxiv_2409_15053.chargeDensity`, `Papers.arxiv_2409_15053.chargeDensity_def`,
    `Papers.arxiv_2409_15053.chargeDensity_zero_orbitals`,
    `Papers.arxiv_2409_15053.chargeDensity_zero`,
    `Papers.arxiv_2409_15053.chargeDensity_nonneg`,
    `Papers.arxiv_2409_15053.chargeDensity_eq_zero_iff`.
  - `Papers.arxiv_2409_15053.chargeDensity_unitary_mix`: unitary orbital-mixing invariance of
    $\rho(r)$ under $U \in \mathrm{U}(n_{\mathrm{occ}})$.
  - `Papers.arxiv_2409_15053.integrable_chargeDensity`,
    `Papers.arxiv_2409_15053.integrable_chargeDensity_of_memLp`,
    `Papers.arxiv_2409_15053.integral_chargeDensity_of_normalized`: $L^2$-normalized occupied
    orbitals integrate to total valence electron charge
    $\int_{\mathbb{R}^3} \rho(r)\,dr = 2 n_{\mathrm{occ}}$.
* **Hartree–Poisson equation, uniqueness & Plummer potential**:
  - `Papers.arxiv_2409_15053.IsHartreePotential`,
    `Papers.arxiv_2409_15053.isHartreePotential_def`,
    `Papers.arxiv_2409_15053.isHartreePotential_iff`,
    `Papers.arxiv_2409_15053.isHartreePotential_zero`,
    `Papers.arxiv_2409_15053.IsHartreePotential.unique`.
  - `Papers.arxiv_2409_15053.hartreeSolver`, `Papers.arxiv_2409_15053.hartreeSolver_def`,
    `Papers.arxiv_2409_15053.isHartreePotential_hartreeSolver`,
    `Papers.arxiv_2409_15053.hartreeSolver_eq_of_isHartreePotential`,
    `Papers.arxiv_2409_15053.hartreeSolver_of_not_exists`,
    `Papers.arxiv_2409_15053.hartreeSolver_zero`.
  - `Papers.arxiv_2409_15053.plummerPotential`, `Papers.arxiv_2409_15053.plummerPotential_def`,
    `Papers.arxiv_2409_15053.plummerPotential_pos`,
    `Papers.arxiv_2409_15053.plummerPotential_contDiff`,
    `Papers.arxiv_2409_15053.tendsto_plummerPotential_cocompact`,
    `Papers.arxiv_2409_15053.plummerOrbital`, `Papers.arxiv_2409_15053.plummerOrbital_apply`,
    `Papers.arxiv_2409_15053.chargeDensity_plummerOrbital`,
    `Papers.arxiv_2409_15053.chargeDensity_plummerOrbital_pos`,
    `Papers.arxiv_2409_15053.laplacian_plummerPotential_eq`,
    `Papers.arxiv_2409_15053.laplacian_plummerPotential`,
    `Papers.arxiv_2409_15053.isHartreePotential_plummer`,
    `Papers.arxiv_2409_15053.hartreeSolver_chargeDensity_plummerOrbital`.
* **Kohn–Sham nonlinear eigenproblem & self-consistent field step**:
  - `Papers.arxiv_2409_15053.totalEffectivePotential`,
    `Papers.arxiv_2409_15053.totalEffectivePotential_def`,
    `Papers.arxiv_2409_15053.totalEffectivePotential_apply`,
    `Papers.arxiv_2409_15053.totalEffectivePotential_local`.
  - `Papers.arxiv_2409_15053.kohnShamHamiltonianApply`,
    `Papers.arxiv_2409_15053.kohnShamHamiltonianApply_def`,
    `Papers.arxiv_2409_15053.kohnShamHamiltonianApply_zero`,
    `Papers.arxiv_2409_15053.kohnShamHamiltonianApply_smul`,
    `Papers.arxiv_2409_15053.kohnShamHamiltonianApply_add`,
    `Papers.arxiv_2409_15053.kohnShamHamiltonianApply_ofReal`.
  - `Papers.arxiv_2409_15053.IsKohnShamEigenstate`,
    `Papers.arxiv_2409_15053.isKohnShamEigenstate_def`,
    `Papers.arxiv_2409_15053.isKohnShamEigenstate_iff`,
    `Papers.arxiv_2409_15053.not_isKohnShamEigenstate_zero`,
    `Papers.arxiv_2409_15053.not_isKohnShamEigenstate_singleton_indicator`,
    `Papers.arxiv_2409_15053.IsKohnShamEigenstate.smul`,
    `Papers.arxiv_2409_15053.IsKohnShamEigenstate.eigenvalue_unique`.
  - `Papers.arxiv_2409_15053.IsSelfConsistentKohnShamState`,
    `Papers.arxiv_2409_15053.isSelfConsistentKohnShamState_def`,
    `Papers.arxiv_2409_15053.isSelfConsistentKohnShamState_iff`,
    `Papers.arxiv_2409_15053.IsSelfConsistentKohnShamState.integrable_chargeDensity`,
    `Papers.arxiv_2409_15053.scfPotentialUpdate`,
    `Papers.arxiv_2409_15053.scfPotentialUpdate_def`,
    `Papers.arxiv_2409_15053.scfPotentialUpdate_apply`,
    `Papers.arxiv_2409_15053.scfPotentialUpdate_unitary_mix`,
    `Papers.arxiv_2409_15053.isSelfConsistentKohnShamState_of_scfPotentialUpdate_eq`.
* **Smooth square-integrable three-dimensional witnesses**:
  - `Papers.arxiv_2409_15053.gaussianKohnShamOrbital`,
    `Papers.arxiv_2409_15053.gaussianKohnShamOrbital_apply`,
    `Papers.arxiv_2409_15053.gaussianKohnShamOrbital_contDiff`,
    `Papers.arxiv_2409_15053.gaussianKohnShamOrbital_memLp`,
    `Papers.arxiv_2409_15053.laplacian_gaussianKohnShamOrbital`,
    `Papers.arxiv_2409_15053.isKohnShamEigenstate_gaussian_harmonic`.
  - `Papers.arxiv_2409_15053.plummerOrbital_contDiff`,
    `Papers.arxiv_2409_15053.plummerOrbital_memLp`,
    `Papers.arxiv_2409_15053.laplacian_plummerOrbital`,
    `Papers.arxiv_2409_15053.plummerIonicPotential`,
    `Papers.arxiv_2409_15053.plummerIonicPotential_def`,
    `Papers.arxiv_2409_15053.plummerXCFunctional`,
    `Papers.arxiv_2409_15053.plummerXCFunctional_apply`,
    `Papers.arxiv_2409_15053.isKohnShamEigenstate_plummer`,
    `Papers.arxiv_2409_15053.isSelfConsistentKohnShamState_plummer`.

## Source correspondence

* `intro_paper.tex`, Section 1 (`lines 152–196`):
  - Eq. (2) (`lines 166–170`): `chargeDensity`, `chargeDensity_nonneg`,
    `chargeDensity_unitary_mix`, `integrable_chargeDensity_of_memLp`,
    `integral_chargeDensity_of_normalized`.
  - Hartree–Poisson equation $\nabla^2 V_H(r) = -4\pi \rho(r)$ with decay boundary conditions
    (`lines 158–175`): `IsHartreePotential`, `IsHartreePotential.unique`, `hartreeSolver`,
    `plummerPotential`, `plummerOrbital`, `isHartreePotential_plummer`.
  - Eq. (1) and self-consistent potential iteration (`lines 157–188`):
    `totalEffectivePotential`, `totalEffectivePotential_local`, `kohnShamHamiltonianApply`,
    `IsKohnShamEigenstate`, `not_isKohnShamEigenstate_singleton_indicator`,
    `IsSelfConsistentKohnShamState`, `scfPotentialUpdate`,
    `isKohnShamEigenstate_gaussian_harmonic`, `isSelfConsistentKohnShamState_plummer`.
-/

@[expose] public section

open InnerProductSpace Laplacian
open scoped BigOperators

namespace Papers.arxiv_2409_15053

/-! ### 1. Occupied-orbital charge density -/

/-- Spin-paired occupied-orbital electronic charge density
$\rho(r) = 2 \sum_{i=0}^{n_{\mathrm{occ}}-1} |\Psi_i(r)|^2$ on $\mathbb{R}^3$. -/
noncomputable def chargeDensity {n_occ : ℕ}
    (Ψ : Fin n_occ → EuclideanSpace ℝ (Fin 3) → ℂ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * ∑ i : Fin n_occ, ‖Ψ i r‖ ^ 2

/-- Definitional unfolding of `chargeDensity`. -/
theorem chargeDensity_def {n_occ : ℕ}
    (Ψ : Fin n_occ → EuclideanSpace ℝ (Fin 3) → ℂ) (r : EuclideanSpace ℝ (Fin 3)) :
    chargeDensity Ψ r = 2 * ∑ i : Fin n_occ, ‖Ψ i r‖ ^ 2 := rfl

/-- With zero occupied orbitals, the electronic charge density vanishes identically. -/
@[simp, grind =]
theorem chargeDensity_zero_orbitals
    (Ψ : Fin 0 → EuclideanSpace ℝ (Fin 3) → ℂ) (r : EuclideanSpace ℝ (Fin 3)) :
    chargeDensity Ψ r = 0 := by
  simp [chargeDensity]

/-- The zero orbital tuple generates zero electronic charge density everywhere. -/
theorem chargeDensity_zero (n_occ : ℕ) (r : EuclideanSpace ℝ (Fin 3)) :
    chargeDensity (0 : Fin n_occ → EuclideanSpace ℝ (Fin 3) → ℂ) r = 0 := by
  simp [chargeDensity]

/-- The electronic charge density $\rho(r)$ is everywhere nonnegative. -/
theorem chargeDensity_nonneg {n_occ : ℕ}
    (Ψ : Fin n_occ → EuclideanSpace ℝ (Fin 3) → ℂ) (r : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ chargeDensity Ψ r := by
  unfold chargeDensity
  positivity

/-- The charge density vanishes at $r$ if and only if every occupied orbital vanishes at $r$. -/
theorem chargeDensity_eq_zero_iff {n_occ : ℕ}
    (Ψ : Fin n_occ → EuclideanSpace ℝ (Fin 3) → ℂ) (r : EuclideanSpace ℝ (Fin 3)) :
    chargeDensity Ψ r = 0 ↔ ∀ i, Ψ i r = 0 := by
  unfold chargeDensity
  rw [mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ‖Ψ i r‖)]
  simp

/-- Unitary mixing of the occupied orbitals $\Psi \mapsto U \Psi$ leaves the electronic charge
density $\rho(r)$ invariant at every point $r \in \mathbb{R}^3$. -/
theorem chargeDensity_unitary_mix {n_occ : ℕ}
    (U : Matrix (Fin n_occ) (Fin n_occ) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n_occ) ℂ)
    (Ψ : Fin n_occ → EuclideanSpace ℝ (Fin 3) → ℂ) (r : EuclideanSpace ℝ (Fin 3)) :
    chargeDensity (fun i r' ↦ ∑ j, U i j * Ψ j r') r = chargeDensity Ψ r := by
  unfold chargeDensity
  congr 1
  have hstar_mul : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = star w * w := fun w ↦ by
    simpa [Complex.star_def, sq, mul_comm] using (Complex.mul_conj' w).symm
  have hterm : ∀ i : Fin n_occ, ((‖∑ j : Fin n_occ, U i j * Ψ j r‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : Fin n_occ, ∑ k : Fin n_occ, (star (U i j) * U i k) * (star (Ψ j r) * Ψ k r) := by
    intro i
    rw [hstar_mul, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_mul']
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  calc
    ∑ i : Fin n_occ, ((‖∑ j : Fin n_occ, U i j * Ψ j r‖ ^ 2 : ℝ) : ℂ)
      = ∑ i : Fin n_occ, ∑ j : Fin n_occ, ∑ k : Fin n_occ,
          (star (U i j) * U i k) * (star (Ψ j r) * Ψ k r) :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = ∑ j : Fin n_occ, ∑ k : Fin n_occ,
          (∑ i : Fin n_occ, star (U i j) * U i k) * (star (Ψ j r) * Ψ k r) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j : Fin n_occ, ∑ k : Fin n_occ, ((star U * U) j k) * (star (Ψ j r) * Ψ k r) := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_apply]
      rfl
    _ = ∑ j : Fin n_occ, ((‖Ψ j r‖ ^ 2 : ℝ) : ℂ) := by
      rw [Matrix.mem_unitaryGroup_iff'.mp hU]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j]
      · simp [hstar_mul]
      · intro k _ hkj
        simp [hkj.symm]
      · simp

/-- If each squared orbital modulus $|\Psi_i|^2$ is integrable with respect to Lebesgue volume on
$\mathbb{R}^3$, then the electronic charge density $\rho$ is integrable on $\mathbb{R}^3$. -/
theorem integrable_chargeDensity {n_occ : ℕ}
    (Ψ : Fin n_occ → EuclideanSpace ℝ (Fin 3) → ℂ)
    (hInt : ∀ i, MeasureTheory.Integrable (fun r ↦ ‖Ψ i r‖ ^ 2) MeasureTheory.volume) :
    MeasureTheory.Integrable (chargeDensity Ψ) MeasureTheory.volume :=
  (MeasureTheory.integrable_finsetSum Finset.univ (fun i _ ↦ hInt i)).const_mul 2

/-- If every occupied orbital belongs to $L^2(\mathbb{R}^3)$, then the electronic charge density
$\rho$ belongs to $L^1(\mathbb{R}^3)$. -/
theorem integrable_chargeDensity_of_memLp {n_occ : ℕ}
    {Ψ : Fin n_occ → EuclideanSpace ℝ (Fin 3) → ℂ}
    (hLp : ∀ i, MeasureTheory.MemLp (Ψ i) 2 MeasureTheory.volume) :
    MeasureTheory.Integrable (chargeDensity Ψ) MeasureTheory.volume :=
  integrable_chargeDensity Ψ fun i ↦ (hLp i).integrable_norm_pow (by norm_num)

/-- If each occupied orbital $\Psi_i$ is $L^2$-normalized
($\int_{\mathbb{R}^3} |\Psi_i(r)|^2\,dr = 1$), then the integrated charge density over
$\mathbb{R}^3$ equals $2 n_{\mathrm{occ}}$, matching the total valence electron count of
$n_{\mathrm{occ}}$ spin-paired orbitals. -/
theorem integral_chargeDensity_of_normalized {n_occ : ℕ}
    (Ψ : Fin n_occ → EuclideanSpace ℝ (Fin 3) → ℂ)
    (hInt : ∀ i, MeasureTheory.Integrable (fun r ↦ ‖Ψ i r‖ ^ 2) MeasureTheory.volume)
    (hNorm : ∀ i, (∫ r, ‖Ψ i r‖ ^ 2) = 1) :
    (∫ r, chargeDensity Ψ r) = 2 * (n_occ : ℝ) := by
  unfold chargeDensity
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hInt i)]
  simp [hNorm]

/-! ### 2. Hartree–Poisson equation, uniqueness, and Plummer witness -/

private lemma laplacian_ofReal {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ 2 f) (r : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun x ↦ (f x : ℂ)) r = (Δ f r : ℂ) :=
  hf.contDiffAt.laplacian_CLM_comp_left (l := Complex.ofRealCLM)

private lemma laplacian_one_add_norm_sq_rpow (p : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((1 + ‖x‖ ^ 2) ^ p : ℝ)) r =
      2 * p * ((2 * p + 1) * ‖r‖ ^ 2 + 3) * (1 + ‖r‖ ^ 2) ^ (p - 2) := by
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ 1 + ‖y‖ ^ 2
  let F : ℝ → ℝ := fun u ↦ u ^ p
  have hqr : 0 < q r := by dsimp [q]; positivity
  have hq : ContDiffAt ℝ 2 q r := contDiffAt_const.add (contDiff_norm_sq ℝ).contDiffAt
  have hF : ContDiffAt ℝ 2 F (q r) := contDiffAt_id.rpow_const_of_ne hqr.ne'
  have hgrad : gradient q r = (2 : ℝ) • r := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    convert ((hasStrictFDerivAt_norm_sq r).hasFDerivAt).const_add (1 : ℝ) using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hlap_q : Δ q r = 6 := by
    change Δ ((fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) +
      (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2)) r = 6
    rw [contDiffAt_const.laplacian_add (contDiff_norm_sq ℝ).contDiffAt, laplacian_const,
      Pi.zero_apply, zero_add, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
    norm_num
  have hd1 : ∀ u : ℝ, deriv F u = p * u ^ (p - 1) := fun u ↦
    Real.deriv_rpow_const (x := u) (p := p)
  have hd2 : deriv (deriv F) (q r) = p * (p - 1) * (q r) ^ (p - 2) := by
    rw [funext hd1, deriv_const_mul_field p,
      Real.deriv_rpow_const (x := q r) (p := p - 1)]
    ring_nf
  have hchain := hF.laplacian_comp hq
  change Δ (F ∘ q) r = _
  rw [hchain, hd1 (q r), hd2, hgrad, hlap_q, norm_smul, Real.norm_eq_abs]
  have hsplit : (q r) ^ (p - 1) = q r * (q r) ^ (p - 2) := by
    rw [show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hqr, Real.rpow_one]
  rw [hsplit]
  dsimp [q]
  norm_num
  ring

/-- Classical Hartree potential $V_H : \mathbb{R}^3 \to \mathbb{R}$ associated with a charge density
$\rho : \mathbb{R}^3 \to \mathbb{R}$: $V_H$ is $C^2$ on $\mathbb{R}^3$, vanishes at spatial
infinity, and satisfies the Poisson equation $\Delta V_H(r) = -4\pi \rho(r)$ everywhere on
$\mathbb{R}^3$. -/
def IsHartreePotential (ρ V_H : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ContDiff ℝ 2 V_H ∧
    Filter.Tendsto V_H (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (nhds 0) ∧
    ∀ r, Δ V_H r = -4 * Real.pi * ρ r

/-- Definitional unfolding of `IsHartreePotential`. -/
theorem isHartreePotential_def (ρ V_H : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsHartreePotential ρ V_H =
      (ContDiff ℝ 2 V_H ∧
        Filter.Tendsto V_H (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (nhds 0) ∧
        ∀ r, Δ V_H r = -4 * Real.pi * ρ r) := rfl

@[simp, grind =]
theorem isHartreePotential_iff (ρ V_H : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsHartreePotential ρ V_H ↔
      ContDiff ℝ 2 V_H ∧
        Filter.Tendsto V_H (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (nhds 0) ∧
        ∀ r, Δ V_H r = -4 * Real.pi * ρ r := Iff.rfl

/-- The zero potential is a Hartree potential for the identically zero charge density. -/
theorem isHartreePotential_zero : IsHartreePotential 0 0 :=
  ⟨contDiff_const, tendsto_const_nhds, fun r ↦ by
    change Δ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ)) r = -4 * Real.pi * 0
    simp⟩

/-- Uniqueness of the Hartree potential: any two $C^2$ solutions to $\Delta V_H = -4\pi \rho$ on
$\mathbb{R}^3$ that vanish at spatial infinity coincide everywhere. -/
theorem IsHartreePotential.unique {ρ V₁ V₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h₁ : IsHartreePotential ρ V₁) (h₂ : IsHartreePotential ρ V₂) : V₁ = V₂ := by
  have hw_cd : ContDiff ℝ 2 (V₁ - V₂) := h₁.1.sub h₂.1
  have hw_harm : HarmonicOnNhd (V₁ - V₂) Set.univ := fun x _ ↦ by
    refine ⟨hw_cd.contDiffAt, Filter.Eventually.of_forall fun y ↦ ?_⟩
    rw [h₁.1.contDiffAt.laplacian_sub h₂.1.contDiffAt, h₁.2.2 y, h₂.2.2 y, sub_self]
    rfl
  have hw_tendsto : Filter.Tendsto (V₁ - V₂)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (nhds 0) := by
    change Filter.Tendsto (fun x ↦ V₁ x - V₂ x)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (nhds 0)
    simpa only [sub_self] using h₁.2.1.sub h₂.2.1
  exact sub_eq_zero.mp (hw_harm.eq_zero_of_tendsto_cocompact hw_tendsto)

/-- Canonical Hartree–Poisson solver functional mapping any electronic charge density $\rho$
admitting a classical Hartree potential to its unique $C^2$ vanishing-at-infinity solution, and
defaulting to $0$ otherwise. -/
noncomputable def hartreeSolver (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    EuclideanSpace ℝ (Fin 3) → ℝ :=
  @dite _ (∃ V, IsHartreePotential ρ V) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- Definitional unfolding of `hartreeSolver`. -/
theorem hartreeSolver_def (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    hartreeSolver ρ =
      @dite _ (∃ V, IsHartreePotential ρ V) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := rfl

/-- Whenever $\rho$ admits a Hartree potential, `hartreeSolver ρ` satisfies `IsHartreePotential`. -/
theorem isHartreePotential_hartreeSolver {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : ∃ V, IsHartreePotential ρ V) :
    IsHartreePotential ρ (hartreeSolver ρ) := by
  simp only [hartreeSolver_def, h, ↓reduceDIte]
  exact h.choose_spec

/-- By Poisson uniqueness, `hartreeSolver ρ` equals any Hartree potential $V$ of $\rho$. -/
theorem hartreeSolver_eq_of_isHartreePotential {ρ V : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hV : IsHartreePotential ρ V) :
    hartreeSolver ρ = V :=
  (isHartreePotential_hartreeSolver ⟨V, hV⟩).unique hV

/-- When $\rho$ admits no classical Hartree potential, `hartreeSolver ρ` evaluates to `0`. -/
theorem hartreeSolver_of_not_exists {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h : ¬ ∃ V, IsHartreePotential ρ V) :
    hartreeSolver ρ = 0 := by
  simp only [hartreeSolver_def, h, ↓reduceDIte]

@[simp, grind =]
theorem hartreeSolver_zero : hartreeSolver 0 = 0 :=
  hartreeSolver_eq_of_isHartreePotential isHartreePotential_zero

/-- Smooth three-dimensional Plummer electrostatic potential
$V_{\mathrm{Plummer}}(r) = (1 + \|r\|^2)^{-1/2}$ on $\mathbb{R}^3$. -/
noncomputable def plummerPotential (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 + ‖r‖ ^ 2) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `plummerPotential`. -/
theorem plummerPotential_def (r : EuclideanSpace ℝ (Fin 3)) :
    plummerPotential r = (1 + ‖r‖ ^ 2) ^ (-(1 / 2 : ℝ)) := rfl

/-- The Plummer potential is strictly positive at every point $r \in \mathbb{R}^3$. -/
theorem plummerPotential_pos (r : EuclideanSpace ℝ (Fin 3)) : 0 < plummerPotential r :=
  Real.rpow_pos_of_pos (by positivity) _

/-- The Plummer potential is $C^2$-smooth on $\mathbb{R}^3$. -/
theorem plummerPotential_contDiff : ContDiff ℝ 2 plummerPotential :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun _ ↦ by positivity

/-- The Plummer potential vanishes at spatial infinity on $\mathbb{R}^3$. -/
theorem tendsto_plummerPotential_cocompact :
    Filter.Tendsto plummerPotential
      (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) (nhds 0) := by
  have hnorm : Filter.Tendsto (fun r : EuclideanSpace ℝ (Fin 3) ↦ 1 + ‖r‖ ^ 2)
      (Filter.cocompact (EuclideanSpace ℝ (Fin 3))) Filter.atTop :=
    Filter.tendsto_atTop_mono (fun r ↦ by dsimp only [Function.comp_apply]; linarith)
      ((Filter.tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)
  exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hnorm

/-- Single-orbital three-dimensional Plummer wavefunction
$\Psi_0(r) = \sqrt{\frac{3}{8\pi}} (1 + \|r\|^2)^{-5/4}$ generating the Plummer charge density. -/
noncomputable def plummerOrbital : Fin 1 → EuclideanSpace ℝ (Fin 3) → ℂ :=
  fun _ r ↦ ((Real.sqrt (3 / (8 * Real.pi)) * (1 + ‖r‖ ^ 2) ^ (-(5 / 4 : ℝ)) : ℝ) : ℂ)

@[simp, grind =]
theorem plummerOrbital_apply (i : Fin 1) (r : EuclideanSpace ℝ (Fin 3)) :
    plummerOrbital i r =
      ((Real.sqrt (3 / (8 * Real.pi)) * (1 + ‖r‖ ^ 2) ^ (-(5 / 4 : ℝ)) : ℝ) : ℂ) := rfl

/-- Explicit algebraic formula for the electronic charge density of `plummerOrbital`:
$\rho_{\mathrm{Plummer}}(r) = \frac{3}{4\pi} (1 + \|r\|^2)^{-5/2}$. -/
theorem chargeDensity_plummerOrbital (r : EuclideanSpace ℝ (Fin 3)) :
    chargeDensity plummerOrbital r =
      (3 / (4 * Real.pi)) * (1 + ‖r‖ ^ 2) ^ (-(5 / 2 : ℝ)) := by
  have hbase : 0 < 1 + ‖r‖ ^ 2 := by positivity
  have hcoef_nonneg : 0 ≤ 3 / (8 * Real.pi) := by positivity
  have hrpow_nonneg : 0 ≤ (1 + ‖r‖ ^ 2) ^ (-(5 / 4 : ℝ)) :=
    le_of_lt (Real.rpow_pos_of_pos hbase _)
  unfold chargeDensity plummerOrbital
  rw [Fin.sum_univ_one, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hrpow_nonneg), mul_pow,
    Real.sq_sqrt hcoef_nonneg, ← Real.rpow_natCast ((1 + ‖r‖ ^ 2) ^ (-(5 / 4 : ℝ))) 2,
    ← Real.rpow_mul hbase.le]
  norm_num
  ring

/-- The charge density of `plummerOrbital` is strictly positive everywhere on $\mathbb{R}^3$. -/
theorem chargeDensity_plummerOrbital_pos (r : EuclideanSpace ℝ (Fin 3)) :
    0 < chargeDensity plummerOrbital r := by
  rw [chargeDensity_plummerOrbital]
  have hbase : 0 < (1 + ‖r‖ ^ 2) ^ (-(5 / 2 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  positivity

/-- Closed-form three-dimensional Laplacian of the Plummer potential:
$\Delta (1 + \|r\|^2)^{-1/2} = -3 (1 + \|r\|^2)^{-5/2}$ everywhere on $\mathbb{R}^3$. -/
theorem laplacian_plummerPotential_eq (r : EuclideanSpace ℝ (Fin 3)) :
    Δ plummerPotential r = -3 * (1 + ‖r‖ ^ 2) ^ (-(5 / 2 : ℝ)) := by
  change Δ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) : ℝ)) r = _
  rw [laplacian_one_add_norm_sq_rpow (-(1 / 2 : ℝ)) r]
  norm_num

/-- Pointwise Poisson equation for `plummerPotential` against the electronic charge density of
`plummerOrbital`: $\Delta V_{\mathrm{Plummer}}(r) = -4\pi \rho_{\mathrm{Plummer}}(r)$. -/
theorem laplacian_plummerPotential (r : EuclideanSpace ℝ (Fin 3)) :
    Δ plummerPotential r = -4 * Real.pi * chargeDensity plummerOrbital r := by
  rw [laplacian_plummerPotential_eq, chargeDensity_plummerOrbital]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- `plummerPotential` is the classical three-dimensional Hartree potential for the strictly
positive charge density generated by `plummerOrbital`. -/
theorem isHartreePotential_plummer :
    IsHartreePotential (chargeDensity plummerOrbital) plummerPotential :=
  ⟨plummerPotential_contDiff, tendsto_plummerPotential_cocompact, laplacian_plummerPotential⟩

@[simp, grind =]
theorem hartreeSolver_chargeDensity_plummerOrbital :
    hartreeSolver (chargeDensity plummerOrbital) = plummerPotential :=
  hartreeSolver_eq_of_isHartreePotential isHartreePotential_plummer

/-! ### 3. Kohn–Sham nonlinear eigenproblem & self-consistent field step -/

/-- Total Kohn–Sham effective potential
$V_{\mathrm{total}}[\rho](r) = V_{\mathrm{ion}}(r) + V_H[\rho](r) + V_{\mathrm{XC}}[\rho](r)$
combining the external ionic potential with the Hartree and exchange-correlation functionals. -/
def totalEffectivePotential
    (V_ion : EuclideanSpace ℝ (Fin 3) → ℝ)
    (V_H V_XC : (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  V_ion r + V_H ρ r + V_XC ρ r

/-- Definitional unfolding of `totalEffectivePotential`. -/
theorem totalEffectivePotential_def
    (V_ion : EuclideanSpace ℝ (Fin 3) → ℝ)
    (V_H V_XC : (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    totalEffectivePotential V_ion V_H V_XC ρ r = V_ion r + V_H ρ r + V_XC ρ r := rfl

@[simp, grind =]
theorem totalEffectivePotential_apply
    (V_ion : EuclideanSpace ℝ (Fin 3) → ℝ)
    (V_H V_XC : (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    totalEffectivePotential V_ion V_H V_XC ρ r = V_ion r + V_H ρ r + V_XC ρ r := rfl

/-- Specialization of `totalEffectivePotential` to pointwise local-density potentials
$V_H(\rho(r), r)$ and $V_{\mathrm{XC}}(\rho(r), r)$. -/
theorem totalEffectivePotential_local
    (V_ion : EuclideanSpace ℝ (Fin 3) → ℝ) (v_H v_XC : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    totalEffectivePotential V_ion (fun ρ' r' ↦ v_H (ρ' r') r')
      (fun ρ' r' ↦ v_XC (ρ' r') r') ρ r = V_ion r + v_H (ρ r) r + v_XC (ρ r) r := rfl

/-- Pointwise action of the single-particle Kohn–Sham Hamiltonian
$H_{V_{\mathrm{eff}}} \psi(r) = -\frac{1}{2} \Delta \psi(r) + V_{\mathrm{eff}}(r) \psi(r)$. -/
noncomputable def kohnShamHamiltonianApply
    (V_eff : EuclideanSpace ℝ (Fin 3) → ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  -(Δ ψ r / 2) + (V_eff r : ℂ) * ψ r

/-- Definitional unfolding of `kohnShamHamiltonianApply`. -/
theorem kohnShamHamiltonianApply_def
    (V_eff : EuclideanSpace ℝ (Fin 3) → ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → ℂ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    kohnShamHamiltonianApply V_eff ψ r =
      -(Δ ψ r / 2) + (V_eff r : ℂ) * ψ r := rfl

/-- The Kohn–Sham Hamiltonian maps the zero wavefunction to zero. -/
@[simp, grind =]
theorem kohnShamHamiltonianApply_zero
    (V_eff : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    kohnShamHamiltonianApply V_eff 0 r = 0 := by
  unfold kohnShamHamiltonianApply
  change -(Δ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℂ)) r / 2) + (V_eff r : ℂ) * 0 = 0
  simp

/-- Complex scalar homogeneity of `kohnShamHamiltonianApply` on $C^2$ wavefunctions for a fixed
effective potential. -/
theorem kohnShamHamiltonianApply_smul
    (V_eff : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ℂ)
    {ψ : EuclideanSpace ℝ (Fin 3) → ℂ} (hψ : ContDiff ℝ 2 ψ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    kohnShamHamiltonianApply V_eff (c • ψ) r = c • kohnShamHamiltonianApply V_eff ψ r := by
  unfold kohnShamHamiltonianApply
  rw [laplacian_smul c hψ.contDiffAt]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Additivity of `kohnShamHamiltonianApply` on $C^2$ wavefunctions for a fixed effective
potential. -/
theorem kohnShamHamiltonianApply_add
    (V_eff : EuclideanSpace ℝ (Fin 3) → ℝ) {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hψ₁ : ContDiff ℝ 2 ψ₁) (hψ₂ : ContDiff ℝ 2 ψ₂) (r : EuclideanSpace ℝ (Fin 3)) :
    kohnShamHamiltonianApply V_eff (ψ₁ + ψ₂) r =
      kohnShamHamiltonianApply V_eff ψ₁ r + kohnShamHamiltonianApply V_eff ψ₂ r := by
  unfold kohnShamHamiltonianApply
  rw [hψ₁.contDiffAt.laplacian_add hψ₂.contDiffAt]
  simp only [Pi.add_apply]
  ring

/-- Action of `kohnShamHamiltonianApply` on a $C^2$ real-valued wavefunction embedded into
$\mathbb{C}$. -/
theorem kohnShamHamiltonianApply_ofReal
    (V_eff : EuclideanSpace ℝ (Fin 3) → ℝ) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ 2 f) (r : EuclideanSpace ℝ (Fin 3)) :
    kohnShamHamiltonianApply V_eff (fun r' ↦ (f r' : ℂ)) r =
      ((-(Δ f r / 2) + V_eff r * f r : ℝ) : ℂ) := by
  unfold kohnShamHamiltonianApply
  rw [laplacian_ofReal hf r]
  push_cast
  ring

/-- Classical single-particle Kohn–Sham eigenstate in $L^2(\mathbb{R}^3)$: $\psi$ is $C^2$-smooth,
belongs to $L^2(\mathbb{R}^3)$, is not identically zero, and satisfies
$\left[-\frac{1}{2}\Delta + V_{\mathrm{eff}}(r)\right] \psi(r) = E \psi(r)$ for all
$r \in \mathbb{R}^3$. -/
def IsKohnShamEigenstate
    (V_eff : EuclideanSpace ℝ (Fin 3) → ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (E : ℝ) : Prop :=
  ContDiff ℝ 2 ψ ∧
    MeasureTheory.MemLp ψ 2 MeasureTheory.volume ∧
    (∃ r, ψ r ≠ 0) ∧
    ∀ r, kohnShamHamiltonianApply V_eff ψ r = (E : ℂ) * ψ r

/-- Definitional unfolding of `IsKohnShamEigenstate`. -/
theorem isKohnShamEigenstate_def
    (V_eff : EuclideanSpace ℝ (Fin 3) → ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (E : ℝ) :
    IsKohnShamEigenstate V_eff ψ E =
      (ContDiff ℝ 2 ψ ∧
        MeasureTheory.MemLp ψ 2 MeasureTheory.volume ∧
        (∃ r, ψ r ≠ 0) ∧
        ∀ r, kohnShamHamiltonianApply V_eff ψ r = (E : ℂ) * ψ r) := rfl

@[simp, grind =]
theorem isKohnShamEigenstate_iff
    (V_eff : EuclideanSpace ℝ (Fin 3) → ℝ) (ψ : EuclideanSpace ℝ (Fin 3) → ℂ) (E : ℝ) :
    IsKohnShamEigenstate V_eff ψ E ↔
      ContDiff ℝ 2 ψ ∧
        MeasureTheory.MemLp ψ 2 MeasureTheory.volume ∧
        (∃ r, ψ r ≠ 0) ∧
        ∀ r, kohnShamHamiltonianApply V_eff ψ r = (E : ℂ) * ψ r := Iff.rfl

/-- The identically zero wavefunction is never a Kohn–Sham eigenstate. -/
theorem not_isKohnShamEigenstate_zero (V_eff : EuclideanSpace ℝ (Fin 3) → ℝ) (E : ℝ) :
    ¬ IsKohnShamEigenstate V_eff 0 E := by
  simp [IsKohnShamEigenstate]

/-- Discontinuous single-point indicator spikes do not satisfy `IsKohnShamEigenstate`, confirming
that the $C^2$ regularity guard rules out totalized-derivative artifacts. -/
theorem not_isKohnShamEigenstate_singleton_indicator
    (V_eff : EuclideanSpace ℝ (Fin 3) → ℝ) (E : ℝ) :
    ¬ IsKohnShamEigenstate V_eff
        ((Set.singleton (0 : EuclideanSpace ℝ (Fin 3))).indicator 1) E := by
  intro h
  let δ : EuclideanSpace ℝ (Fin 3) → ℂ :=
    (Set.singleton (0 : EuclideanSpace ℝ (Fin 3))).indicator 1
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := by
    have hnorm : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (ι := Fin 3) (𝕜 := ℝ)).1 0
    exact norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  have hcont : Continuous fun t : ℝ ↦ δ (t • e₀) :=
    h.1.continuous.comp (continuous_id.smul continuous_const)
  have hδ0 : δ ((0 : ℝ) • e₀) = 1 := by
    rw [zero_smul]
    exact Set.indicator_of_mem (Set.mem_singleton 0) 1
  have hlim1 : Filter.Tendsto (fun t : ℝ ↦ δ (t • e₀)) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    rw [← hδ0]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev0 : (fun t : ℝ ↦ δ (t • e₀)) =ᶠ[nhdsWithin 0 {0}ᶜ] fun _ ↦ (0 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hne : t • e₀ ≠ 0 := smul_ne_zero (Set.mem_compl_singleton_iff.mp ht) he₀
    exact Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne) 1
  have hlim0 : Filter.Tendsto (fun t : ℝ ↦ δ (t • e₀)) (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    tendsto_const_nhds.congr' hev0.symm
  exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)

/-- Nonzero complex scalar multiples of a Kohn–Sham eigenstate remain eigenstates with the same
eigenvalue. -/
theorem IsKohnShamEigenstate.smul
    {V_eff : EuclideanSpace ℝ (Fin 3) → ℝ} {ψ : EuclideanSpace ℝ (Fin 3) → ℂ} {E : ℝ}
    (hψ : IsKohnShamEigenstate V_eff ψ E) {c : ℂ} (hc : c ≠ 0) :
    IsKohnShamEigenstate V_eff (c • ψ) E := by
  rcases hψ with ⟨hcd, hlp, ⟨r₀, hr₀⟩, heig⟩
  refine ⟨hcd.const_smul c, hlp.const_smul c, ⟨r₀, mul_ne_zero hc hr₀⟩, fun r ↦ ?_⟩
  rw [kohnShamHamiltonianApply_smul V_eff c hcd r, heig r]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- A Kohn–Sham eigenstate determines its real Kohn–Sham eigenvalue uniquely. -/
theorem IsKohnShamEigenstate.eigenvalue_unique
    {V_eff : EuclideanSpace ℝ (Fin 3) → ℝ} {ψ : EuclideanSpace ℝ (Fin 3) → ℂ} {E₁ E₂ : ℝ}
    (h₁ : IsKohnShamEigenstate V_eff ψ E₁) (h₂ : IsKohnShamEigenstate V_eff ψ E₂) :
    E₁ = E₂ := by
  rcases h₁ with ⟨_, _, ⟨r₀, hr₀⟩, heig₁⟩
  have hEq : (E₁ : ℂ) * ψ r₀ = (E₂ : ℂ) * ψ r₀ := by rw [← heig₁ r₀, h₂.2.2.2 r₀]
  exact Complex.ofReal_injective (mul_right_cancel₀ hr₀ hEq)

/-- Self-consistent occupied Kohn–Sham state $(\Psi, E)$: the Hartree functional evaluated on the
occupied-orbital charge density $\rho = \mathrm{chargeDensity}\,\Psi$ satisfies the classical
Hartree–Poisson problem `IsHartreePotential`, and every occupied orbital $\Psi_i$ is a Kohn–Sham
eigenstate with eigenvalue $E_i$ in the resulting total effective potential. -/
def IsSelfConsistentKohnShamState {n_occ : ℕ}
    (V_ion : EuclideanSpace ℝ (Fin 3) → ℝ)
    (V_H V_XC : (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ψ : Fin n_occ → EuclideanSpace ℝ (Fin 3) → ℂ) (E : Fin n_occ → ℝ) : Prop :=
  IsHartreePotential (chargeDensity Ψ) (V_H (chargeDensity Ψ)) ∧
    ∀ i : Fin n_occ,
      IsKohnShamEigenstate (totalEffectivePotential V_ion V_H V_XC (chargeDensity Ψ)) (Ψ i) (E i)

/-- Definitional unfolding of `IsSelfConsistentKohnShamState`. -/
theorem isSelfConsistentKohnShamState_def {n_occ : ℕ}
    (V_ion : EuclideanSpace ℝ (Fin 3) → ℝ)
    (V_H V_XC : (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ψ : Fin n_occ → EuclideanSpace ℝ (Fin 3) → ℂ) (E : Fin n_occ → ℝ) :
    IsSelfConsistentKohnShamState V_ion V_H V_XC Ψ E =
      (IsHartreePotential (chargeDensity Ψ) (V_H (chargeDensity Ψ)) ∧
        ∀ i : Fin n_occ,
          IsKohnShamEigenstate (totalEffectivePotential V_ion V_H V_XC (chargeDensity Ψ))
            (Ψ i) (E i)) := rfl

@[simp, grind =]
theorem isSelfConsistentKohnShamState_iff {n_occ : ℕ}
    (V_ion : EuclideanSpace ℝ (Fin 3) → ℝ)
    (V_H V_XC : (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ψ : Fin n_occ → EuclideanSpace ℝ (Fin 3) → ℂ) (E : Fin n_occ → ℝ) :
    IsSelfConsistentKohnShamState V_ion V_H V_XC Ψ E ↔
      IsHartreePotential (chargeDensity Ψ) (V_H (chargeDensity Ψ)) ∧
        ∀ i : Fin n_occ,
          IsKohnShamEigenstate (totalEffectivePotential V_ion V_H V_XC (chargeDensity Ψ))
            (Ψ i) (E i) := Iff.rfl

/-- Every self-consistent Kohn–Sham state has an $L^1(\mathbb{R}^3)$-integrable electronic charge
density. -/
theorem IsSelfConsistentKohnShamState.integrable_chargeDensity {n_occ : ℕ}
    {V_ion : EuclideanSpace ℝ (Fin 3) → ℝ}
    {V_H V_XC : (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ψ : Fin n_occ → EuclideanSpace ℝ (Fin 3) → ℂ} {E : Fin n_occ → ℝ}
    (h : IsSelfConsistentKohnShamState V_ion V_H V_XC Ψ E) :
    MeasureTheory.Integrable (chargeDensity Ψ) MeasureTheory.volume :=
  integrable_chargeDensity_of_memLp fun i ↦ (h.2 i).2.1

/-- One self-consistent field (SCF) density-to-potential update mapping an occupied orbital tuple
$\Psi$ to its updated total effective potential
$V_{\mathrm{total}}[\rho_\Psi] = V_{\mathrm{ion}} + V_H[\rho_\Psi] + V_{\mathrm{XC}}[\rho_\Psi]$. -/
noncomputable def scfPotentialUpdate {n_occ : ℕ}
    (V_ion : EuclideanSpace ℝ (Fin 3) → ℝ)
    (V_H V_XC : (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ψ : Fin n_occ → EuclideanSpace ℝ (Fin 3) → ℂ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  totalEffectivePotential V_ion V_H V_XC (chargeDensity Ψ)

/-- Definitional unfolding of `scfPotentialUpdate`. -/
theorem scfPotentialUpdate_def {n_occ : ℕ}
    (V_ion : EuclideanSpace ℝ (Fin 3) → ℝ)
    (V_H V_XC : (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ψ : Fin n_occ → EuclideanSpace ℝ (Fin 3) → ℂ) :
    scfPotentialUpdate V_ion V_H V_XC Ψ =
      totalEffectivePotential V_ion V_H V_XC (chargeDensity Ψ) := rfl

@[simp, grind =]
theorem scfPotentialUpdate_apply {n_occ : ℕ}
    (V_ion : EuclideanSpace ℝ (Fin 3) → ℝ)
    (V_H V_XC : (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ψ : Fin n_occ → EuclideanSpace ℝ (Fin 3) → ℂ) (r : EuclideanSpace ℝ (Fin 3)) :
    scfPotentialUpdate V_ion V_H V_XC Ψ r =
      V_ion r + V_H (chargeDensity Ψ) r + V_XC (chargeDensity Ψ) r := rfl

/-- Unitary orbital mixing leaves the SCF updated potential invariant. -/
theorem scfPotentialUpdate_unitary_mix {n_occ : ℕ}
    (V_ion : EuclideanSpace ℝ (Fin 3) → ℝ)
    (V_H V_XC : (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (U : Matrix (Fin n_occ) (Fin n_occ) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n_occ) ℂ)
    (Ψ : Fin n_occ → EuclideanSpace ℝ (Fin 3) → ℂ) :
    scfPotentialUpdate V_ion V_H V_XC (fun i r ↦ ∑ j, U i j * Ψ j r) =
      scfPotentialUpdate V_ion V_H V_XC Ψ := by
  have hρ : chargeDensity (fun i r ↦ ∑ j, U i j * Ψ j r) = chargeDensity Ψ :=
    funext fun r ↦ chargeDensity_unitary_mix U hU Ψ r
  simp [scfPotentialUpdate_def, hρ]

/-- Fixed-point convergence criterion for SCF iterations: if $V_H[\rho_\Psi]$ solves the
Hartree–Poisson problem for $\rho_\Psi$, $\Psi$ solves the linear Kohn–Sham eigenproblem in a trial
potential $V_{\mathrm{trial}}$, and the updated potential `scfPotentialUpdate` equals
$V_{\mathrm{trial}}$, then $(\Psi, E)$ is a self-consistent Kohn–Sham state. -/
theorem isSelfConsistentKohnShamState_of_scfPotentialUpdate_eq {n_occ : ℕ}
    {V_ion V_trial : EuclideanSpace ℝ (Fin 3) → ℝ}
    {V_H V_XC : (EuclideanSpace ℝ (Fin 3) → ℝ) → EuclideanSpace ℝ (Fin 3) → ℝ}
    {Ψ : Fin n_occ → EuclideanSpace ℝ (Fin 3) → ℂ} {E : Fin n_occ → ℝ}
    (hHartree : IsHartreePotential (chargeDensity Ψ) (V_H (chargeDensity Ψ)))
    (hEig : ∀ i, IsKohnShamEigenstate V_trial (Ψ i) (E i))
    (hConv : scfPotentialUpdate V_ion V_H V_XC Ψ = V_trial) :
    IsSelfConsistentKohnShamState V_ion V_H V_XC Ψ E := by
  refine ⟨hHartree, fun i ↦ ?_⟩
  rw [← scfPotentialUpdate_def, hConv]
  exact hEig i

/-! ### 4. Smooth square-integrable three-dimensional Kohn–Sham witnesses -/

/-- Single-orbital three-dimensional isotropic Gaussian wavefunction
$\Psi_0(r) = \exp(-\|r\|^2 / 2)$ on $\mathbb{R}^3$. -/
noncomputable def gaussianKohnShamOrbital : Fin 1 → EuclideanSpace ℝ (Fin 3) → ℂ :=
  fun _ r ↦ (Real.exp (-‖r‖ ^ 2 / 2) : ℂ)

@[simp, grind =]
theorem gaussianKohnShamOrbital_apply (i : Fin 1) (r : EuclideanSpace ℝ (Fin 3)) :
    gaussianKohnShamOrbital i r = (Real.exp (-‖r‖ ^ 2 / 2) : ℂ) := rfl

/-- The three-dimensional Gaussian orbital is $C^2$-smooth on $\mathbb{R}^3$. -/
theorem gaussianKohnShamOrbital_contDiff (i : Fin 1) :
    ContDiff ℝ 2 (gaussianKohnShamOrbital i) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (((contDiff_norm_sq ℝ).neg).div_const 2))

/-- The three-dimensional Gaussian orbital belongs to $L^2(\mathbb{R}^3)$. -/
theorem gaussianKohnShamOrbital_memLp (i : Fin 1) :
    MeasureTheory.MemLp (gaussianKohnShamOrbital i) 2 MeasureTheory.volume := by
  have hmaj : MeasureTheory.MemLp
      (fun r : EuclideanSpace ℝ (Fin 3) ↦ 16 * (1 + ‖r‖ ^ 2) ^ (-4 / 2 : ℝ)) 2
      MeasureTheory.volume :=
    (TauCeti.memLp_rpow_neg_one_add_norm_sq MeasureTheory.volume (s := 4)
      (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul 16
  have hreal : MeasureTheory.MemLp
      (fun r : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖r‖ ^ 2 / 2)) 2 MeasureTheory.volume := by
    refine hmaj.mono' ((Real.continuous_exp.comp
      (((continuous_norm.pow 2).neg).div_const 2)).aestronglyMeasurable) (.of_forall fun r ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hbase : 0 < 1 + ‖r‖ ^ 2 := by positivity
    have hexp : (1 + ‖r‖ ^ 2) ^ 2 / 16 ≤ Real.exp (‖r‖ ^ 2 / 2) := by
      have h1 : (1 + ‖r‖ ^ 2) / 4 ≤ Real.exp (‖r‖ ^ 2 / 4) :=
        (by linarith : (1 + ‖r‖ ^ 2) / 4 ≤ ‖r‖ ^ 2 / 4 + 1).trans (Real.add_one_le_exp _)
      calc (1 + ‖r‖ ^ 2) ^ 2 / 16
          = ((1 + ‖r‖ ^ 2) / 4) ^ 2 := by ring
        _ ≤ (Real.exp (‖r‖ ^ 2 / 4)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = Real.exp (‖r‖ ^ 2 / 2) := by rw [sq, ← Real.exp_add]; ring_nf
    have hinv : Real.exp (-‖r‖ ^ 2 / 2) = (Real.exp (‖r‖ ^ 2 / 2))⁻¹ := by
      rw [neg_div, Real.exp_neg]
    have hrpow : 16 * (1 + ‖r‖ ^ 2) ^ (-4 / 2 : ℝ) = ((1 + ‖r‖ ^ 2) ^ 2 / 16)⁻¹ := by
      rw [show (-4 / 2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hbase.le, Real.rpow_two]
      field_simp [hbase.ne']
    rw [hinv, hrpow]
    exact inv_anti₀ (by positivity) hexp
  exact hreal.ofReal

/-- Closed-form three-dimensional Laplacian of the Gaussian Kohn–Sham orbital:
$\Delta \exp(-\|r\|^2 / 2) = (\|r\|^2 - 3)\exp(-\|r\|^2 / 2)$ everywhere on $\mathbb{R}^3$. -/
theorem laplacian_gaussianKohnShamOrbital (r : EuclideanSpace ℝ (Fin 3)) :
    Δ (gaussianKohnShamOrbital 0) r =
      ((‖r‖ ^ 2 - 3 : ℝ) : ℂ) * gaussianKohnShamOrbital 0 r := by
  let ρ : ℝ → ℝ := fun t ↦ Real.exp (-t / 2)
  have hρ : ContDiff ℝ 2 ρ :=
    Real.contDiff_exp.comp ((contDiff_id.neg).div_const 2)
  have hd1 : ∀ t : ℝ, deriv ρ t = -(1 / 2 : ℝ) * Real.exp (-t / 2) := fun t ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ -x / 2) (-(1 / 2 : ℝ)) t := by
      simpa [neg_div] using ((hasDerivAt_id t).neg).div_const (2 : ℝ)
    simpa [ρ, mul_comm] using hlin.exp.deriv
  have hd2 : ∀ t : ℝ, deriv (deriv ρ) t = (1 / 4 : ℝ) * Real.exp (-t / 2) := fun t ↦ by
    rw [funext hd1]
    have hlin : HasDerivAt (fun x : ℝ ↦ -x / 2) (-(1 / 2 : ℝ)) t := by
      simpa [neg_div] using ((hasDerivAt_id t).neg).div_const (2 : ℝ)
    have hd := (hlin.exp.const_mul (-(1 / 2 : ℝ))).deriv
    convert hd using 1
    ring
  have hreal_cd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) ↦ ρ (‖x‖ ^ 2)) :=
    hρ.comp (contDiff_norm_sq ℝ)
  unfold gaussianKohnShamOrbital
  change Δ (fun x : EuclideanSpace ℝ (Fin 3) ↦ (ρ (‖x‖ ^ 2) : ℂ)) r = _
  rw [laplacian_ofReal hreal_cd r, hρ.laplacian_comp_norm_sq r, hd1, hd2,
    finrank_euclideanSpace_fin]
  dsimp [ρ]
  push_cast
  ring

/-- The three-dimensional Gaussian orbital $\exp(-\|r\|^2 / 2)$ is a smooth $L^2(\mathbb{R}^3)$
Kohn–Sham eigenstate of the isotropic harmonic potential $V_{\mathrm{eff}}(r) = \frac{1}{2}\|r\|^2$
with ground-state eigenvalue $E_0 = 3 / 2$. -/
theorem isKohnShamEigenstate_gaussian_harmonic :
    IsKohnShamEigenstate (fun r ↦ ‖r‖ ^ 2 / 2) (gaussianKohnShamOrbital 0) (3 / 2) := by
  refine ⟨gaussianKohnShamOrbital_contDiff 0, gaussianKohnShamOrbital_memLp 0,
    ⟨0, by simp⟩, fun r ↦ ?_⟩
  unfold kohnShamHamiltonianApply
  rw [laplacian_gaussianKohnShamOrbital r]
  push_cast
  ring

/-- The Plummer orbital is $C^2$-smooth on $\mathbb{R}^3$. -/
theorem plummerOrbital_contDiff (i : Fin 1) : ContDiff ℝ 2 (plummerOrbital i) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    ((contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun _ ↦ by positivity))

/-- The Plummer orbital belongs to $L^2(\mathbb{R}^3)$. -/
theorem plummerOrbital_memLp (i : Fin 1) :
    MeasureTheory.MemLp (plummerOrbital i) 2 MeasureTheory.volume := by
  have hbase : MeasureTheory.MemLp
      (fun r : EuclideanSpace ℝ (Fin 3) ↦ (1 + ‖r‖ ^ 2) ^ (-(5 / 4 : ℝ))) 2
      MeasureTheory.volume := by
    simpa [show (-(5 / 2 : ℝ) / 2) = -(5 / 4 : ℝ) by norm_num] using
      TauCeti.memLp_rpow_neg_one_add_norm_sq MeasureTheory.volume (s := 5 / 2)
        (by rw [finrank_euclideanSpace_fin]; norm_num)
  exact (hbase.const_mul (Real.sqrt (3 / (8 * Real.pi)))).ofReal

/-- Closed-form three-dimensional Laplacian of `plummerOrbital`:
$\Delta \Psi_{\mathrm{Plummer}}(r) = \frac{15(\|r\|^2 - 2)}{4(1 + \|r\|^2)^2}
\Psi_{\mathrm{Plummer}}(r)$ everywhere on $\mathbb{R}^3$. -/
theorem laplacian_plummerOrbital (r : EuclideanSpace ℝ (Fin 3)) :
    Δ (plummerOrbital 0) r =
      (((15 * (‖r‖ ^ 2 - 2)) / (4 * (1 + ‖r‖ ^ 2) ^ 2) : ℝ) : ℂ) * plummerOrbital 0 r := by
  let c : ℝ := Real.sqrt (3 / (8 * Real.pi))
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (-(5 / 4 : ℝ))
  have hg_cd : ContDiff ℝ 2 g :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun _ ↦ by positivity
  have hcg_cd : ContDiff ℝ 2 (c • g) := hg_cd.const_smul c
  unfold plummerOrbital
  change Δ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((c • g) x : ℂ)) r =
    (((15 * (‖r‖ ^ 2 - 2)) / (4 * (1 + ‖r‖ ^ 2) ^ 2) : ℝ) : ℂ) * ((c * g r : ℝ) : ℂ)
  rw [laplacian_ofReal hcg_cd r, laplacian_smul c hg_cd.contDiffAt, smul_eq_mul]
  have hlap : Δ g r = (15 * (‖r‖ ^ 2 - 2)) / (4 * (1 + ‖r‖ ^ 2) ^ 2) * g r := by
    dsimp [g]
    rw [laplacian_one_add_norm_sq_rpow (-(5 / 4 : ℝ)) r]
    have hpos : 0 < 1 + ‖r‖ ^ 2 := by positivity
    have hsplit : (1 + ‖r‖ ^ 2) ^ (-(5 / 4 : ℝ) - 2) =
        (1 + ‖r‖ ^ 2) ^ (-(5 / 4 : ℝ)) / (1 + ‖r‖ ^ 2) ^ 2 := by
      rw [Real.rpow_sub hpos, Real.rpow_two]
    rw [hsplit]
    field_simp [hpos.ne']
    ring
  rw [hlap, ← Complex.ofReal_mul]
  congr 1
  ring

/-- Smooth attractive external core ionic potential
$V_{\mathrm{ion}}(r) = -\frac{15}{8(1 + \|r\|^2)}$ for the three-dimensional Plummer Kohn–Sham
system. -/
noncomputable def plummerIonicPotential (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -15 / (8 * (1 + ‖r‖ ^ 2))

/-- Definitional unfolding of `plummerIonicPotential`. -/
theorem plummerIonicPotential_def (r : EuclideanSpace ℝ (Fin 3)) :
    plummerIonicPotential r = -15 / (8 * (1 + ‖r‖ ^ 2)) := rfl

/-- Local polytropic exchange-correlation density functional
$V_{\mathrm{XC}}[\rho](r) = -1 - s + \frac{15}{4} s^2 - \frac{45}{8} s^4$ with
$s = \left(\frac{4\pi}{3}\rho(r)\right)^{1/5}$ depending solely on the local density value
$\rho(r)$. -/
noncomputable def plummerXCFunctional
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -1 - ((4 * Real.pi / 3) * ρ r) ^ (1 / 5 : ℝ) +
    (15 / 4) * (((4 * Real.pi / 3) * ρ r) ^ (1 / 5 : ℝ)) ^ 2 -
    (45 / 8) * (((4 * Real.pi / 3) * ρ r) ^ (1 / 5 : ℝ)) ^ 4

@[simp, grind =]
theorem plummerXCFunctional_apply
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    plummerXCFunctional ρ r =
      -1 - ((4 * Real.pi / 3) * ρ r) ^ (1 / 5 : ℝ) +
        (15 / 4) * (((4 * Real.pi / 3) * ρ r) ^ (1 / 5 : ℝ)) ^ 2 -
        (45 / 8) * (((4 * Real.pi / 3) * ρ r) ^ (1 / 5 : ℝ)) ^ 4 := rfl

/-- In the self-consistent Plummer effective potential, `plummerOrbital 0` is a smooth
$L^2(\mathbb{R}^3)$ Kohn–Sham bound state with eigenvalue $E_0 = -1$. -/
theorem isKohnShamEigenstate_plummer :
    IsKohnShamEigenstate
      (totalEffectivePotential plummerIonicPotential hartreeSolver plummerXCFunctional
        (chargeDensity plummerOrbital))
      (plummerOrbital 0) (-1) := by
  have hne : plummerOrbital 0 0 ≠ 0 := by
    rw [plummerOrbital_apply, Complex.ofReal_ne_zero]
    have hcoef : 0 < Real.sqrt (3 / (8 * Real.pi)) := Real.sqrt_pos.mpr (by positivity)
    have hrpow : 0 < (1 + ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2) ^ (-(5 / 4 : ℝ)) :=
      Real.rpow_pos_of_pos (by positivity) _
    positivity
  refine ⟨plummerOrbital_contDiff 0, plummerOrbital_memLp 0, ⟨0, hne⟩, fun r ↦ ?_⟩
  have hpos : 0 < 1 + ‖r‖ ^ 2 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs : ((4 * Real.pi / 3) * chargeDensity plummerOrbital r) ^ (1 / 5 : ℝ) =
      (1 + ‖r‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [chargeDensity_plummerOrbital r]
    have hmul : (4 * Real.pi / 3) * (3 / (4 * Real.pi) * (1 + ‖r‖ ^ 2) ^ (-(5 / 2 : ℝ))) =
        (1 + ‖r‖ ^ 2) ^ (-(5 / 2 : ℝ)) := by
      field_simp [hpi]
    rw [hmul, ← Real.rpow_mul hpos.le]
    norm_num
  have hs2 : ((1 + ‖r‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 + ‖r‖ ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    norm_num
    exact Real.rpow_neg_one (1 + ‖r‖ ^ 2)
  have hs4 : ((1 + ‖r‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 4 = ((1 + ‖r‖ ^ 2) ^ 2)⁻¹ := by
    calc ((1 + ‖r‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 4
        = (((1 + ‖r‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2) ^ 2 := by ring
      _ = ((1 + ‖r‖ ^ 2)⁻¹) ^ 2 := by rw [hs2]
      _ = ((1 + ‖r‖ ^ 2) ^ 2)⁻¹ := inv_pow _ 2
  have hvtot : totalEffectivePotential plummerIonicPotential hartreeSolver plummerXCFunctional
      (chargeDensity plummerOrbital) r =
      -1 + (15 * (‖r‖ ^ 2 - 2)) / (8 * (1 + ‖r‖ ^ 2) ^ 2) := by
    rw [totalEffectivePotential_apply, plummerIonicPotential_def,
      hartreeSolver_chargeDensity_plummerOrbital, plummerPotential_def,
      plummerXCFunctional_apply, hs, hs2, hs4]
    field_simp [hpos.ne']
    ring
  have hposC : (1 + (‖r‖ : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos.ne'
  unfold kohnShamHamiltonianApply
  rw [laplacian_plummerOrbital r, hvtot]
  push_cast
  field_simp [hposC]
  ring

/-- Joint three-dimensional self-consistent Kohn–Sham and Hartree–Poisson ground-state witness:
under `plummerIonicPotential`, the global Poisson solver `hartreeSolver`, and the local density
functional `plummerXCFunctional`, the smooth $L^2(\mathbb{R}^3)$ orbital `plummerOrbital` satisfies
both the classical Hartree–Poisson problem and the nonlinear Kohn–Sham eigenproblem at eigenvalue
$E_0 = -1$. -/
theorem isSelfConsistentKohnShamState_plummer :
    IsSelfConsistentKohnShamState plummerIonicPotential hartreeSolver plummerXCFunctional
      plummerOrbital (fun _ ↦ -1) := by
  refine ⟨?_, fun i ↦ Subsingleton.elim i 0 ▸ isKohnShamEigenstate_plummer⟩
  rw [hartreeSolver_chargeDensity_plummerOrbital]
  exact isHartreePotential_plummer

end Papers.arxiv_2409_15053
