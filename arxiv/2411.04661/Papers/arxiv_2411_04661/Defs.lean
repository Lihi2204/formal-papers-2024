module

/- Source paper attribution (adapted work):
Title: A novel splitting strategy to accelerate solving generalized eigenvalue problem from
  Kohn--Sham density functional theory
Authors: Yang Kuang, Guanghui Hu
Source: arXiv:2411.04661 (2024-11-07), https://arxiv.org/abs/2411.04661v1
Copyright: Copyright (c) 2024 Yang Kuang, Guanghui Hu
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Analysis.PDE.CoulombEigenfunction.Defs
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

/-!
# Core Kohn--Sham, Multipole Boundary, and Hydrogen Radial Definitions

This module formalizes the foundational continuous objects of Yang Kuang and Guanghui Hu
(`arXiv:2411.04661v1`) for Kohn--Sham density functional theory on $\mathbb{R}^3$ and bounded
computational domains $\Omega \subset \mathbb{R}^3$:

1. **Occupied orbital count** (`occOrbitalCount`): $N_{\mathrm{occ}} = N_{\mathrm{ele}}/2$ for even
   $N_{\mathrm{ele}}$ and $(N_{\mathrm{ele}}+1)/2$ for odd $N_{\mathrm{ele}}$.
2. **External Coulomb potential** (`externalCoulombPotential`): nuclear attraction
   $V_{\mathrm{ext}}(\mathbf{r}) = -\sum_I Z_I / \|\mathbf{R}_I - \mathbf{r}\|$, linked to the
   single-particle specialization of `CoulombEigenfunction.coulombPotential`.
3. **Electron density** (`electronDensity`): occupation-weighted orbital sum
   $\rho(\mathbf{r}) = \sum_{l=1}^p f_l \psi_l(\mathbf{r})^2$ and core-valence group splitting.
4. **Hartree potential** (`hartreePotential`): electrostatic repulsion integral
   $V_{\mathrm{Har}}(\mathbf{r}) = \int_{\mathbb{R}^3} \rho(\mathbf{r}')/\|\mathbf{r}-\mathbf{r}'\|$
   and its exact convolution identity with `TauCeti.newtonianKernel 3`.
5. **Kohn--Sham weak bilinear forms** (`ksMatrixCoeff`, `ksEnergyForm`, `ksEnergyFormH1`,
   `ksEnergyFormH1L`, `ksEnergyFormH1L0`): both raw set-integral and Sobolev $H^1(\Omega)$ /
   $H^1_0(\Omega)$ weak forms built on `TauCeti.PDE.energyFormH1`.
6. **Multipole boundary expansion and charge center** (`multipoleMonopole`, `multipoleDipole`,
   `multipoleQuadrupole`, `multipoleBoundaryApprox`, `chargeCenter`): monopole, dipole, and
   quadrupole moments on $\Omega$, the resulting boundary approximation for the Hartree Poisson
   problem, and vanishing of the dipole moment at the charge center when $\int_\Omega \rho \neq 0$.
7. **Hydrogen 1D radial orbitals** (`radialHydrogen1s`, `radialHydrogen2sPaper`,
   `radialHydrogen2sNorm`, `radialHydrogen2p`): explicit formulas, smoothness, and derivative
   profiles illustrating core-versus-valence regularity near the nucleus.

## Main declarations

* `occOrbitalCount`, `occOrbitalCount_eq_div`, `occOrbitalCount_pos`,
  `two_mul_occOrbitalCount_ge`.
* `externalCoulombPotential`, `externalCoulombPotential_eq_coulombPotential_one`,
  `contDiffOn_externalCoulombPotential`, `locallyIntegrable_externalCoulombPotential`.
* `electronDensity`, `electronDensity_nonneg`, `electronDensity_add_split`,
  `integral_electronDensity_eq_sum`.
* `hartreePotential`, `hartreePotential_eq_newtonianKernel_integral`.
* `ksMatrixCoeff`, `uniformlyEllipticOn_ksMatrixCoeff`, `ksEnergyForm`, `ksEnergyFormH1`,
  `ksEnergyFormH1_eq_setIntegral`, `ksEnergyFormH1L`, `ksEnergyFormH1L0`.
* `multipoleMonopole`, `multipoleDipole`, `multipoleQuadrupole`, `multipoleBoundaryApprox`,
  `chargeCenter`, `multipoleDipole_chargeCenter`, `multipoleBoundaryApprox_chargeCenter`.
* `radialHydrogen1s`, `radialHydrogen2sPaper`, `radialHydrogen2sNorm`, `radialHydrogen2p`,
  and their smoothness and derivative formulas.

## Source correspondence

* Introduction (`eq:ks`, external potential): `occOrbitalCount`, `externalCoulombPotential`.
* Section 2.1 (`eq:KS`, `eq:Hamiltonian`, `eq:har`, `eq:poisson`, multipole formulas):
  `electronDensity`, `hartreePotential`, `multipoleMonopole`, `multipoleDipole`,
  `multipoleQuadrupole`, `multipoleBoundaryApprox`, `chargeCenter`.
* Section 2.2 (`eq:matA`, `eq:matS`): `ksMatrixCoeff`, `ksEnergyForm`, `ksEnergyFormH1`,
  `ksEnergyFormH1L`, `ksEnergyFormH1L0`.
* Section 3.1 (`subsec:split`, `tab:split-mole`): `radialHydrogen1s`, `radialHydrogen2sPaper`,
  `radialHydrogen2sNorm`, `radialHydrogen2p`.

## Formalization Notes

* In Section 3.1 (`subsec:split`) of `arXiv:2411.04661v1`, the displayed formula
  $\psi_{2s}(r) = \frac{r}{2} e^{-r/2}(1 - \frac{1}{2}r)$ carries prefactor $1/2$ rather than
  $1/\sqrt{2}$, giving $\int_0^\infty \psi_{2s}(r)^2\,\mathrm{d}r = 1/2$ instead of $1$. Both the
  literal source expression `radialHydrogen2sPaper` and the unit-normalized radial orbital
  `radialHydrogen2sNorm` are defined below and linked via `radialHydrogen2sNorm_eq_sqrt_two_mul`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2411_04661

open InnerProductSpace MeasureTheory Matrix Set TopologicalSpace
open scoped ContDiff ENNReal RealInnerProductSpace

/-! ### 1. Occupied Orbital Count -/

/-- Number of doubly/singly occupied spatial Kohn--Sham orbitals $N_{\mathrm{occ}}$ for a system of
`nEle` electrons: `nEle / 2` when `nEle` is even and `(nEle + 1) / 2` when `nEle` is odd. -/
def occOrbitalCount (nEle : ℕ) : ℕ :=
  if nEle % 2 = 0 then nEle / 2 else (nEle + 1) / 2

/-- Unfolding equation for `occOrbitalCount`. -/
theorem occOrbitalCount_def (nEle : ℕ) :
    occOrbitalCount nEle = if nEle % 2 = 0 then nEle / 2 else (nEle + 1) / 2 :=
  rfl

/-- Closed-form floor-division expression `(nEle + 1) / 2` for `occOrbitalCount`. -/
theorem occOrbitalCount_eq_div (nEle : ℕ) : occOrbitalCount nEle = (nEle + 1) / 2 := by
  rw [occOrbitalCount_def]
  split_ifs <;> omega

@[simp, grind =]
theorem occOrbitalCount_zero : occOrbitalCount 0 = 0 := by
  rw [occOrbitalCount_eq_div]

@[simp, grind =]
theorem occOrbitalCount_one : occOrbitalCount 1 = 1 := by
  rw [occOrbitalCount_eq_div]

@[simp, grind =]
theorem occOrbitalCount_two_mul (m : ℕ) : occOrbitalCount (2 * m) = m := by
  rw [occOrbitalCount_eq_div]
  omega

@[simp, grind =]
theorem occOrbitalCount_two_mul_add_one (m : ℕ) : occOrbitalCount (2 * m + 1) = m + 1 := by
  rw [occOrbitalCount_eq_div]
  omega

/-- A system with at least one electron has strictly positive occupied orbital count. -/
theorem occOrbitalCount_pos {nEle : ℕ} (h : 0 < nEle) : 0 < occOrbitalCount nEle := by
  rw [occOrbitalCount_eq_div]
  omega

/-- The occupied orbital count vanishes if and only if there are zero electrons. -/
theorem occOrbitalCount_eq_zero_iff {nEle : ℕ} : occOrbitalCount nEle = 0 ↔ nEle = 0 := by
  rw [occOrbitalCount_eq_div]
  omega

/-- Up to two electrons per spatial orbital accommodate all `nEle` electrons. -/
theorem two_mul_occOrbitalCount_ge (nEle : ℕ) : nEle ≤ 2 * occOrbitalCount nEle := by
  rw [occOrbitalCount_eq_div]
  omega

/-- Twice the occupied orbital count exceeds `nEle` by at most one. -/
theorem two_mul_occOrbitalCount_le (nEle : ℕ) : 2 * occOrbitalCount nEle ≤ nEle + 1 := by
  rw [occOrbitalCount_eq_div]
  omega

/-- For an even electron count, twice `occOrbitalCount` equals `nEle` exactly. -/
theorem two_mul_occOrbitalCount_eq_of_even {nEle : ℕ} (h : Even nEle) :
    2 * occOrbitalCount nEle = nEle := by
  rcases h with ⟨m, rfl⟩
  rw [← two_mul, occOrbitalCount_two_mul]

/-- `occOrbitalCount` is monotone with respect to electron number. -/
theorem occOrbitalCount_mono : Monotone occOrbitalCount := fun a b hab ↦ by
  rw [occOrbitalCount_eq_div, occOrbitalCount_eq_div]
  omega

/-! ### 2. External Coulomb Potential -/

/-- External nuclear-electron Coulomb potential
$V_{\mathrm{ext}}(\mathbf{r}) = -\sum_{I=1}^M Z_I / \|\mathbf{R}_I - \mathbf{r}\|$ generated by `M`
nuclei at positions `R` with charges `Z`. -/
def externalCoulombPotential {M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -∑ I : Fin M, Z I / ‖R I - r‖

/-- Function-level unfolding equation for `externalCoulombPotential`. -/
theorem externalCoulombPotential_def {M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) :
    externalCoulombPotential R Z = fun r ↦ -∑ I : Fin M, Z I / ‖R I - r‖ :=
  rfl

@[simp, grind =]
theorem externalCoulombPotential_apply {M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    externalCoulombPotential R Z r = -∑ I : Fin M, Z I / ‖R I - r‖ :=
  rfl

/-- `externalCoulombPotential` coincides with the `N = 1` specialization of
`CoulombEigenfunction.coulombPotential` (for one electron, the electron-electron repulsion sum is
empty). -/
theorem externalCoulombPotential_eq_coulombPotential_one {M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    externalCoulombPotential R Z r =
      CoulombEigenfunction.coulombPotential R Z (WithLp.toLp 2 fun _ : Fin 1 ↦ r) := by
  rw [externalCoulombPotential_apply, CoulombEigenfunction.coulombPotential_def]
  simp only [Fin.sum_univ_one, lt_self_iff_false, ↓reduceIte, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  change Z I / ‖R I - r‖ = Z I / ‖r - R I‖
  rw [norm_sub_rev]

/-- For nonnegative nuclear charges, the external Coulomb potential is nonpositive everywhere. -/
theorem externalCoulombPotential_nonpos {M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    {Z : Fin M → ℝ} (hZ : ∀ I, 0 ≤ Z I) (r : EuclideanSpace ℝ (Fin 3)) :
    externalCoulombPotential R Z r ≤ 0 := by
  rw [externalCoulombPotential_apply, Left.neg_nonpos_iff]
  exact Finset.sum_nonneg fun I _ ↦ div_nonneg (hZ I) (norm_nonneg _)

/-- Away from a nucleus of strictly positive charge, a system of nonnegative nuclear charges
produces a strictly negative external Coulomb potential. -/
theorem externalCoulombPotential_neg {M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    {Z : Fin M → ℝ} (hZ : ∀ I, 0 ≤ Z I) {I₀ : Fin M} (hZ₀ : 0 < Z I₀)
    {r : EuclideanSpace ℝ (Fin 3)} (hr : r ≠ R I₀) :
    externalCoulombPotential R Z r < 0 := by
  rw [externalCoulombPotential_apply, Left.neg_neg_iff]
  refine Finset.sum_pos' (fun I _ ↦ div_nonneg (hZ I) (norm_nonneg _)) ⟨I₀, Finset.mem_univ I₀, ?_⟩
  exact div_pos hZ₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hr.symm))

/-- The external Coulomb potential is smooth (`C^∞`) away from all nuclear positions. -/
theorem contDiffOn_externalCoulombPotential {M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) :
    ContDiffOn ℝ ⊤ (externalCoulombPotential R Z) {r | ∀ I, r ≠ R I} := by
  let ιLin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] CoulombEigenfunction.Config 1 :=
    { toFun := fun r ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ r
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ι : EuclideanSpace ℝ (Fin 3) →L[ℝ] CoulombEigenfunction.Config 1 :=
    ⟨ιLin, ιLin.continuous_of_finiteDimensional⟩
  have hfun : externalCoulombPotential R Z = CoulombEigenfunction.coulombPotential R Z ∘ ι := by
    ext r
    exact externalCoulombPotential_eq_coulombPotential_one R Z r
  rw [hfun]
  refine (CoulombEigenfunction.contDiffOn_coulombPotential 1 R Z).comp ι.contDiff.contDiffOn ?_
  intro r hr
  rw [CoulombEigenfunction.mem_regularSet]
  exact ⟨fun _ I ↦ hr I, fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk⟩

/-- The external Coulomb potential is locally integrable on $\mathbb{R}^3$ with respect to Lebesgue
measure. -/
theorem locallyIntegrable_externalCoulombPotential {M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) :
    LocallyIntegrable (externalCoulombPotential R Z) volume := by
  rw [externalCoulombPotential_def]
  refine LocallyIntegrable.neg (locallyIntegrable_finsetSum Finset.univ fun I _ ↦ ?_)
  have hinv := (CoulombEigenfunction.locallyIntegrable_inv_norm_sub (R I)).smul (Z I)
  refine hinv.congr (Filter.Eventually.of_forall fun r ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [norm_sub_rev, mul_one_div]

/-! ### 3. Electron Density -/

/-- Electron density $\rho(\mathbf{r}) = \sum_{l=1}^p f_l \psi_l(\mathbf{r})^2$ built from `p`
real-valued Kohn--Sham orbitals `ψ` with occupation numbers `f`. -/
def electronDensity (p : ℕ) (f : Fin p → ℝ) (ψ : Fin p → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ l : Fin p, f l * (ψ l r) ^ 2

/-- Function-level unfolding equation for `electronDensity`. -/
theorem electronDensity_def (p : ℕ) (f : Fin p → ℝ)
    (ψ : Fin p → EuclideanSpace ℝ (Fin 3) → ℝ) :
    electronDensity p f ψ = fun r ↦ ∑ l : Fin p, f l * (ψ l r) ^ 2 :=
  rfl

@[simp, grind =]
theorem electronDensity_apply (p : ℕ) (f : Fin p → ℝ)
    (ψ : Fin p → EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    electronDensity p f ψ r = ∑ l : Fin p, f l * (ψ l r) ^ 2 :=
  rfl

/-- When all orbital occupation numbers are nonnegative, the electron density is nonnegative
everywhere. -/
theorem electronDensity_nonneg {p : ℕ} {f : Fin p → ℝ} (hf : ∀ l, 0 ≤ f l)
    (ψ : Fin p → EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ electronDensity p f ψ r := by
  rw [electronDensity_apply]
  exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hf l) (sq_nonneg _)

/-- Splitting `p₁ + p₂` orbitals into a first group of size `p₁` (e.g. core orbitals) and a second
group of size `p₂` (e.g. valence orbitals) decomposes `electronDensity` additively. -/
theorem electronDensity_add_split (p₁ p₂ : ℕ) (f : Fin (p₁ + p₂) → ℝ)
    (ψ : Fin (p₁ + p₂) → EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    electronDensity (p₁ + p₂) f ψ r =
      electronDensity p₁ (fun l ↦ f (Fin.castAdd p₂ l)) (fun l ↦ ψ (Fin.castAdd p₂ l)) r +
        electronDensity p₂ (fun l ↦ f (Fin.natAdd p₁ l)) (fun l ↦ ψ (Fin.natAdd p₁ l)) r := by
  simp only [electronDensity_apply]
  exact Fin.sum_univ_add _

/-- Integrating `electronDensity` over $\mathbb{R}^3$ for $L^2$-normalized orbitals yields the total
occupation number $\sum_l f_l$. -/
theorem integral_electronDensity_eq_sum {p : ℕ} (f : Fin p → ℝ)
    {ψ : Fin p → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hint : ∀ l, Integrable (fun r ↦ (ψ l r) ^ 2) volume)
    (hnorm : ∀ l, ∫ r, (ψ l r) ^ 2 = 1) :
    ∫ r, electronDensity p f ψ r = ∑ l : Fin p, f l := by
  simp only [electronDensity_apply]
  rw [integral_finsetSum Finset.univ fun l _ ↦ (hint l).const_mul (f l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, hnorm l, mul_one]

/-! ### 4. Hartree Potential -/

/-- Hartree electrostatic potential
$V_{\mathrm{Har}}([\rho]; \mathbf{r}) =
\int_{\mathbb{R}^3} \rho(\mathbf{r}') / \|\mathbf{r} - \mathbf{r}'\| \,\mathrm{d}\mathbf{r}'$. -/
def hartreePotential (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ r' : EuclideanSpace ℝ (Fin 3), ρ r' / ‖r - r'‖

/-- Unfolding equation for `hartreePotential`. -/
theorem hartreePotential_def (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    hartreePotential ρ r = ∫ r' : EuclideanSpace ℝ (Fin 3), ρ r' / ‖r - r'‖ :=
  rfl

@[simp, grind =]
theorem hartreePotential_zero : hartreePotential 0 = 0 := by
  ext r
  simp [hartreePotential_def]

@[simp, grind =]
theorem hartreePotential_smul (c : ℝ) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    hartreePotential (c • ρ) r = c * hartreePotential ρ r := by
  simp only [hartreePotential_def, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  exact integral_const_mul c _

@[simp, grind =]
theorem hartreePotential_neg (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    hartreePotential (-ρ) r = -hartreePotential ρ r := by
  simpa using hartreePotential_smul (-1) ρ r

/-- Additivity of `hartreePotential` at `r` when both Coulomb integrands are integrable. -/
theorem hartreePotential_add {ρ₁ ρ₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)}
    (h₁ : Integrable (fun r' ↦ ρ₁ r' / ‖r - r'‖) volume)
    (h₂ : Integrable (fun r' ↦ ρ₂ r' / ‖r - r'‖) volume) :
    hartreePotential (ρ₁ + ρ₂) r = hartreePotential ρ₁ r + hartreePotential ρ₂ r := by
  simp only [hartreePotential_def, Pi.add_apply, add_div]
  exact integral_add h₁ h₂

/-- A nonnegative charge density generates a nonnegative Hartree potential everywhere. -/
theorem hartreePotential_nonneg {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (hρ : ∀ r', 0 ≤ ρ r')
    (r : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ hartreePotential ρ r := by
  rw [hartreePotential_def]
  exact integral_nonneg fun r' ↦ div_nonneg (hρ r') (norm_nonneg _)

/-- Exact representation of `hartreePotential` via the three-dimensional Newtonian kernel
`TauCeti.newtonianKernel 3`:
$V_{\mathrm{Har}}(\mathbf{r}) = 4\pi \int G_3(\mathbf{r} - \mathbf{r}') \rho(\mathbf{r}')$,
corresponding to the Poisson equation $-\Delta \phi = 4\pi \rho$. Both integrands vanish at the
diagonal `r' = r` under totalized division/kernel conventions. -/
theorem hartreePotential_eq_newtonianKernel_integral (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    hartreePotential ρ r =
      4 * Real.pi * ∫ r' : EuclideanSpace ℝ (Fin 3),
        TauCeti.newtonianKernel 3 (r - r') * ρ r' := by
  rw [hartreePotential_def, ← integral_const_mul]
  refine congrArg (integral volume) (funext fun r' ↦ ?_)
  by_cases h : r - r' = 0
  · simp [h]
  · have hnorm : ‖r - r'‖ ≠ 0 := norm_ne_zero_iff.mpr h
    rw [TauCeti.newtonianKernel_three]
    field_simp [Real.pi_ne_zero, hnorm]

/-! ### 5. Kohn--Sham Weak Bilinear Forms -/

/-- Principal kinetic diffusion matrix $\frac{1}{2} I_3$ of the Kohn--Sham operator
$-\frac{1}{2}\Delta + V$. -/
def ksMatrixCoeff : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Unfolding equation for `ksMatrixCoeff`. -/
theorem ksMatrixCoeff_def :
    ksMatrixCoeff = (1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  rfl

@[simp]
theorem isSymm_ksMatrixCoeff : ksMatrixCoeff.IsSymm := by
  rw [ksMatrixCoeff_def]
  exact Matrix.isSymm_one.smul (1 / 2 : ℝ)

/-- The constant kinetic coefficient `ksMatrixCoeff` is uniformly elliptic on any domain
$\Omega \subset \mathbb{R}^3$ with sharp lower and upper ellipticity constant $1/2$. -/
theorem uniformlyEllipticOn_ksMatrixCoeff (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    TauCeti.PDE.UniformlyEllipticOn Ω (fun _ ↦ ksMatrixCoeff) (1 / 2) (1 / 2) := by
  rw [TauCeti.PDE.uniformlyEllipticOn_iff]
  refine ⟨by norm_num, le_rfl, fun _ _ ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · rw [ksMatrixCoeff_def, Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.one_mulVec, smul_eq_mul]
    have h1 : ⟪ξ, ξ⟫_ℝ = ξ.ofLp ⬝ᵥ ξ.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    linarith [real_inner_self_eq_norm_sq ξ]
  · rw [ksMatrixCoeff_def, Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      abs_real_inner_le_norm η ξ

/-- Raw set-integral Kohn--Sham bilinear form
$\int_\Omega \left(\frac{1}{2}\langle \nabla u, \nabla v\rangle + V u v\right)$
for scalar functions `u, v : ℝ³ → ℝ` and effective potential `V` on `Ω`. Setting `V = 0` recovers
the stiffness form of the Hartree Poisson discretization. -/
def ksEnergyForm (V : EuclideanSpace ℝ (Fin 3) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u v : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ r in Ω, ((1 / 2 : ℝ) * ⟪gradient u r, gradient v r⟫_ℝ + V r * u r * v r)

/-- Unfolding equation for `ksEnergyForm`. -/
theorem ksEnergyForm_def (V : EuclideanSpace ℝ (Fin 3) → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u v : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ksEnergyForm V Ω u v =
      ∫ r in Ω, ((1 / 2 : ℝ) * ⟪gradient u r, gradient v r⟫_ℝ + V r * u r * v r) :=
  rfl

@[simp, grind =]
theorem ksEnergyForm_zero_left (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (v : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ksEnergyForm V Ω 0 v = 0 := by
  simp [ksEnergyForm_def]

@[simp, grind =]
theorem ksEnergyForm_zero_right (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ksEnergyForm V Ω u 0 = 0 := by
  simp [ksEnergyForm_def]

/-- Symmetry of the raw Kohn--Sham bilinear form `ksEnergyForm`. -/
theorem ksEnergyForm_comm (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (u v : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ksEnergyForm V Ω u v = ksEnergyForm V Ω v u := by
  simp only [ksEnergyForm_def]
  refine congrArg (integral (volume.restrict Ω)) (funext fun r ↦ ?_)
  rw [real_inner_comm]
  ring

/-- With zero effective potential, `ksEnergyForm` reduces to the half-Dirichlet stiffness integral
$\int_\Omega \frac{1}{2}\langle \nabla u, \nabla v\rangle\,\mathrm{d}\mathbf{r}$. -/
theorem ksEnergyForm_zero_potential (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (u v : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ksEnergyForm 0 Ω u v = ∫ r in Ω, (1 / 2 : ℝ) * ⟪gradient u r, gradient v r⟫_ℝ := by
  simp [ksEnergyForm_def]

/-- Sobolev $H^1(\Omega)$ Kohn--Sham weak bilinear form on an open domain
$\Omega \subset \mathbb{R}^3$ and effective potential `V` (such as
$V_{\mathrm{ext}} + \phi + V_{\mathrm{xc}}$), defined directly via `TauCeti.PDE.energyFormH1` with
principal coefficient `ksMatrixCoeff` and zero drift. -/
def ksEnergyFormH1 (Ω : Opens (EuclideanSpace ℝ (Fin 3))) (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (u v : TauCeti.W1p volume Ω 2) : ℝ :=
  TauCeti.PDE.energyFormH1 (fun _ ↦ ksMatrixCoeff) 0 V u v

/-- Unfolding equation for `ksEnergyFormH1`. -/
theorem ksEnergyFormH1_def (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (u v : TauCeti.W1p volume Ω 2) :
    ksEnergyFormH1 Ω V u v = TauCeti.PDE.energyFormH1 (fun _ ↦ ksMatrixCoeff) 0 V u v :=
  rfl

/-- Explicit set-integral formula for `ksEnergyFormH1` in terms of weak Sobolev gradients and
values:
$\int_\Omega \left(\frac{1}{2}\langle \nabla u, \nabla v\rangle + V u v\right)$. -/
theorem ksEnergyFormH1_eq_setIntegral (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (u v : TauCeti.W1p volume Ω 2) :
    ksEnergyFormH1 Ω V u v =
      ∫ r in Ω, ((1 / 2 : ℝ) * ⟪TauCeti.W1p.gradient u r, TauCeti.W1p.gradient v r⟫_ℝ +
        V r * TauCeti.W1p.value u r * TauCeti.W1p.value v r) := by
  rw [ksEnergyFormH1_def, TauCeti.PDE.energyFormH1_def]
  refine congrArg (integral (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))
    (funext fun r ↦ ?_)
  rw [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply, TauCeti.PDE.jetField_apply,
    ksMatrixCoeff_def, TauCeti.PDE.matrixBilinearForm_smul_apply,
    TauCeti.PDE.matrixBilinearForm_apply, Matrix.one_mulVec, Pi.zero_apply,
    TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply]
  have hdot : (TauCeti.W1p.gradient v r).ofLp ⬝ᵥ (TauCeti.W1p.gradient u r).ofLp =
      ⟪TauCeti.W1p.gradient u r, TauCeti.W1p.gradient v r⟫_ℝ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct]
  rw [inner_zero_left, zero_mul, add_zero, hdot]

@[simp, grind =]
theorem ksEnergyFormH1_zero_left (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (v : TauCeti.W1p volume Ω 2) :
    ksEnergyFormH1 Ω V 0 v = 0 := by
  simp [ksEnergyFormH1_def]

@[simp, grind =]
theorem ksEnergyFormH1_zero_right (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (u : TauCeti.W1p volume Ω 2) :
    ksEnergyFormH1 Ω V u 0 = 0 := by
  simp [ksEnergyFormH1_def]

@[simp, grind =]
theorem ksEnergyFormH1_smul_left (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ℝ) (u v : TauCeti.W1p volume Ω 2) :
    ksEnergyFormH1 Ω V (c • u) v = c * ksEnergyFormH1 Ω V u v := by
  simp [ksEnergyFormH1_def]

@[simp, grind =]
theorem ksEnergyFormH1_smul_right (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ℝ) (u v : TauCeti.W1p volume Ω 2) :
    ksEnergyFormH1 Ω V u (c • v) = c * ksEnergyFormH1 Ω V u v := by
  simp [ksEnergyFormH1_def]

/-- Symmetry of the Sobolev Kohn--Sham energy form `ksEnergyFormH1`. -/
theorem ksEnergyFormH1_comm (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (V : EuclideanSpace ℝ (Fin 3) → ℝ) (u v : TauCeti.W1p volume Ω 2) :
    ksEnergyFormH1 Ω V u v = ksEnergyFormH1 Ω V v u :=
  TauCeti.PDE.energyFormH1_comm_of_isSymm_ae (Filter.Eventually.of_forall fun _ ↦
    isSymm_ksMatrixCoeff) u v

/-- An essentially bounded effective potential `V` on `Ω` induces an essentially bounded pointwise
Kohn--Sham jet bilinear form field on `Ω`. -/
theorem memLp_ksEnergyIntegrand (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} (hV : MemLp V ⊤ (volume.restrict Ω)) :
    MemLp (fun r ↦ TauCeti.PDE.energyIntegrand ksMatrixCoeff 0 (V r)) ⊤
      (volume.restrict Ω) := by
  let γ : ℝ := (eLpNorm V ⊤ (volume.restrict Ω)).toReal
  have hγ : 0 ≤ γ := ENNReal.toReal_nonneg
  have hV_ae : ∀ᵐ r ∂volume.restrict Ω, ‖V r‖ ≤ γ := by
    filter_upwards [ae_le_eLpNormEssSup (f := V) (μ := volume.restrict Ω)] with r hr
    rw [← eLpNorm_exponent_top hV.aestronglyMeasurable] at hr
    simpa [γ, Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs] using
      ENNReal.toReal_mono hV.eLpNorm_lt_top.ne hr
  refine memLp_top_of_bound
    (TauCeti.PDE.aestronglyMeasurable_energyIntegrand aestronglyMeasurable_const
      aestronglyMeasurable_const hV.aestronglyMeasurable) ((1 / 2 : ℝ) + 0 + γ) ?_
  have hell := uniformlyEllipticOn_ksMatrixCoeff (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))
  filter_upwards [hV_ae] with r hr
  refine (TauCeti.PDE.energyIntegrand ksMatrixCoeff 0 (V r)).opNorm_le_bound₂ (by positivity)
    fun U W ↦ ?_
  exact TauCeti.PDE.norm_energyIntegrand_apply_le_of_bounds (by norm_num)
    (hell.upper_bound (Set.mem_univ r)) (by simp) hr U W

/-- Bundled continuous bilinear Kohn--Sham energy form on $H^1(\Omega)$ when the effective potential
`V` is essentially bounded on `Ω`. -/
def ksEnergyFormH1L (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {V : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hV : MemLp V ⊤ (volume.restrict Ω)) :
    TauCeti.W1p volume Ω 2 →L[ℝ] TauCeti.W1p volume Ω 2 →L[ℝ] ℝ :=
  TauCeti.PDE.energyFormH1L (memLp_ksEnergyIntegrand Ω hV)

@[simp, grind =]
theorem ksEnergyFormH1L_apply (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} (hV : MemLp V ⊤ (volume.restrict Ω))
    (u v : TauCeti.W1p volume Ω 2) :
    ksEnergyFormH1L Ω hV u v = ksEnergyFormH1 Ω V u v :=
  TauCeti.PDE.energyFormH1L_apply (memLp_ksEnergyIntegrand Ω hV) u v

/-- Bundled continuous bilinear Kohn--Sham energy form on $H^1_0(\Omega)$ (homogeneous Dirichlet
boundary conditions) when `V` is essentially bounded on `Ω`. -/
def ksEnergyFormH1L0 (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {V : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hV : MemLp V ⊤ (volume.restrict Ω)) :
    TauCeti.W1p0 volume Ω 2 →L[ℝ] TauCeti.W1p0 volume Ω 2 →L[ℝ] ℝ :=
  TauCeti.PDE.energyFormH1L0 (memLp_ksEnergyIntegrand Ω hV)

@[simp, grind =]
theorem ksEnergyFormH1L0_apply (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} (hV : MemLp V ⊤ (volume.restrict Ω))
    (u v : TauCeti.W1p0 volume Ω 2) :
    ksEnergyFormH1L0 Ω hV u v =
      ksEnergyFormH1 Ω V (u : TauCeti.W1p volume Ω 2) (v : TauCeti.W1p volume Ω 2) :=
  TauCeti.PDE.energyFormH1L0_apply (memLp_ksEnergyIntegrand Ω hV) u v

/-- Symmetry of the bundled $H^1_0(\Omega)$ Kohn--Sham form `ksEnergyFormH1L0`. -/
theorem ksEnergyFormH1L0_comm (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    {V : EuclideanSpace ℝ (Fin 3) → ℝ} (hV : MemLp V ⊤ (volume.restrict Ω))
    (u v : TauCeti.W1p0 volume Ω 2) :
    ksEnergyFormH1L0 Ω hV u v = ksEnergyFormH1L0 Ω hV v u :=
  TauCeti.PDE.energyFormH1L0_comm (memLp_ksEnergyIntegrand Ω hV)
    (fun w z ↦ ksEnergyFormH1_comm Ω V w z) u v

/-! ### 6. Multipole Expansion and Charge Center -/

/-- Monopole moment (total charge) $\int_\Omega \rho(\mathbf{r}')\,\mathrm{d}\mathbf{r}'$ on a
domain $\Omega \subset \mathbb{R}^3$. -/
def multipoleMonopole (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ r' in Ω, ρ r'

/-- Unfolding equation for `multipoleMonopole`. -/
theorem multipoleMonopole_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    multipoleMonopole Ω ρ = ∫ r' in Ω, ρ r' :=
  rfl

@[simp, grind =]
theorem multipoleMonopole_zero (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    multipoleMonopole Ω 0 = 0 := by
  simp [multipoleMonopole_def]

@[simp, grind =]
theorem multipoleMonopole_smul (Ω : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    multipoleMonopole Ω (c • ρ) = c * multipoleMonopole Ω ρ := by
  simp only [multipoleMonopole_def, Pi.smul_apply, smul_eq_mul]
  exact integral_const_mul c _

/-- Dipole moment vector $\mathbf{p} \in \mathbb{R}^3$ centered at `r₀`, with components
$p_i = \int_\Omega \rho(\mathbf{r}')(r'^i - r_0^i)\,\mathrm{d}\mathbf{r}'$. -/
def multipoleDipole (Ω : Set (EuclideanSpace ℝ (Fin 3))) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ ∫ r' in Ω, ρ r' * (r' i - r₀ i)

/-- Unfolding equation for `multipoleDipole`. -/
theorem multipoleDipole_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    multipoleDipole Ω ρ r₀ =
      WithLp.toLp 2 fun i : Fin 3 ↦ ∫ r' in Ω, ρ r' * (r' i - r₀ i) :=
  rfl

@[simp, grind =]
theorem multipoleDipole_apply (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    multipoleDipole Ω ρ r₀ i = ∫ r' in Ω, ρ r' * (r' i - r₀ i) :=
  rfl

@[simp, grind =]
theorem multipoleDipole_zero (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (r₀ : EuclideanSpace ℝ (Fin 3)) :
    multipoleDipole Ω 0 r₀ = 0 := by
  ext i
  simp

@[simp, grind =]
theorem multipoleDipole_smul (Ω : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    multipoleDipole Ω (c • ρ) r₀ = c • multipoleDipole Ω ρ r₀ := by
  ext i
  simp only [multipoleDipole_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, WithLp.ofLp_smul]
  exact integral_const_mul c _

/-- Second-order quadrupole moment matrix $q \in \mathbb{R}^{3 \times 3}$ centered at `r₀`, with
entries
$q_{ij} = \int_\Omega \frac{1}{2}\rho(\mathbf{r}')(r'^i - r_0^i)(r'^j - r_0^j)$. -/
def multipoleQuadrupole (Ω : Set (EuclideanSpace ℝ (Fin 3))) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r₀ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ∫ r' in Ω, (1 / 2 : ℝ) * ρ r' * (r' i - r₀ i) * (r' j - r₀ j)

/-- Unfolding equation for `multipoleQuadrupole`. -/
theorem multipoleQuadrupole_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    multipoleQuadrupole Ω ρ r₀ =
      Matrix.of fun i j ↦ ∫ r' in Ω, (1 / 2 : ℝ) * ρ r' * (r' i - r₀ i) * (r' j - r₀ j) :=
  rfl

@[simp, grind =]
theorem multipoleQuadrupole_apply (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    multipoleQuadrupole Ω ρ r₀ i j =
      ∫ r' in Ω, (1 / 2 : ℝ) * ρ r' * (r' i - r₀ i) * (r' j - r₀ j) :=
  rfl

@[simp, grind =]
theorem multipoleQuadrupole_zero (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (r₀ : EuclideanSpace ℝ (Fin 3)) :
    multipoleQuadrupole Ω 0 r₀ = 0 := by
  ext i j
  simp

@[simp, grind =]
theorem multipoleQuadrupole_smul (Ω : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    multipoleQuadrupole Ω (c • ρ) r₀ = c • multipoleQuadrupole Ω ρ r₀ := by
  ext i j
  simp only [multipoleQuadrupole_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  rw [← integral_const_mul]
  exact congrArg (integral (volume.restrict Ω)) (funext fun _ ↦ by ring)

@[simp]
theorem isSymm_multipoleQuadrupole (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (r₀ : EuclideanSpace ℝ (Fin 3)) :
    (multipoleQuadrupole Ω ρ r₀).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, multipoleQuadrupole_apply]
  exact congrArg (integral (volume.restrict Ω)) (funext fun _ ↦ by ring)

/-- Second-order multipole boundary approximation for the Hartree potential centered at `r₀`:
$$\phi_{\partial\Omega}(\mathbf{r}) \approx \frac{1}{\|\mathbf{r}-\mathbf{r}_0\|}\int_\Omega \rho
  + \sum_{i=1}^3 p_i \frac{r^i - r_0^i}{\|\mathbf{r}-\mathbf{r}_0\|^3}
  + \sum_{i,j=1}^3 q_{ij} \frac{3(r^i - r_0^i)(r^j - r_0^j)
    - \delta_{ij}\|\mathbf{r}-\mathbf{r}_0\|^2}{\|\mathbf{r}-\mathbf{r}_0\|^5}.$$ -/
def multipoleBoundaryApprox (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (r₀ r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  multipoleMonopole Ω ρ / ‖r - r₀‖ +
    (∑ i : Fin 3, multipoleDipole Ω ρ r₀ i * ((r i - r₀ i) / ‖r - r₀‖ ^ 3)) +
    ∑ i : Fin 3, ∑ j : Fin 3, multipoleQuadrupole Ω ρ r₀ i j *
      ((3 * (r i - r₀ i) * (r j - r₀ j) -
        (if i = j then (1 : ℝ) else 0) * ‖r - r₀‖ ^ 2) / ‖r - r₀‖ ^ 5)

/-- Unfolding equation for `multipoleBoundaryApprox`. -/
theorem multipoleBoundaryApprox_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (r₀ r : EuclideanSpace ℝ (Fin 3)) :
    multipoleBoundaryApprox Ω ρ r₀ r =
      multipoleMonopole Ω ρ / ‖r - r₀‖ +
        (∑ i : Fin 3, multipoleDipole Ω ρ r₀ i * ((r i - r₀ i) / ‖r - r₀‖ ^ 3)) +
        ∑ i : Fin 3, ∑ j : Fin 3, multipoleQuadrupole Ω ρ r₀ i j *
          ((3 * (r i - r₀ i) * (r j - r₀ j) -
            (if i = j then (1 : ℝ) else 0) * ‖r - r₀‖ ^ 2) / ‖r - r₀‖ ^ 5) :=
  rfl

@[simp, grind =]
theorem multipoleBoundaryApprox_zero (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (r₀ r : EuclideanSpace ℝ (Fin 3)) :
    multipoleBoundaryApprox Ω 0 r₀ r = 0 := by
  simp [multipoleBoundaryApprox_def]

@[simp, grind =]
theorem multipoleBoundaryApprox_smul (Ω : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) (r₀ r : EuclideanSpace ℝ (Fin 3)) :
    multipoleBoundaryApprox Ω (c • ρ) r₀ r = c * multipoleBoundaryApprox Ω ρ r₀ r := by
  simp only [multipoleBoundaryApprox_def, multipoleMonopole_smul, multipoleDipole_smul,
    multipoleQuadrupole_smul, WithLp.ofLp_smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    mul_div_assoc]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  ring

/-- Center of charge
$\mathbf{r}'' = \left(\int_\Omega \rho\right)^{-1} \int_\Omega \rho(\mathbf{r})\,\mathbf{r}$
on a domain $\Omega \subset \mathbb{R}^3$. -/
def chargeCenter (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (∫ r in Ω, ρ r)⁻¹ • ∫ r in Ω, ρ r • r

/-- Unfolding equation for `chargeCenter`. -/
theorem chargeCenter_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (ρ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    chargeCenter Ω ρ = (∫ r in Ω, ρ r)⁻¹ • ∫ r in Ω, ρ r • r :=
  rfl

@[simp, grind =]
theorem chargeCenter_zero (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    chargeCenter Ω 0 = 0 := by
  simp [chargeCenter_def]

/-- When total charge on `Ω` is nonzero, scaling `chargeCenter Ω ρ` by `multipoleMonopole Ω ρ`
recovers the first moment $\int_\Omega \rho(\mathbf{r})\,\mathbf{r}\,\mathrm{d}\mathbf{r}$. -/
theorem multipoleMonopole_smul_chargeCenter {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} (hρ : ∫ r in Ω, ρ r ≠ 0) :
    multipoleMonopole Ω ρ • chargeCenter Ω ρ = ∫ r in Ω, ρ r • r := by
  rw [multipoleMonopole_def, chargeCenter_def, smul_smul, mul_inv_cancel₀ hρ, one_smul]

/-- Coordinate formula for `chargeCenter Ω ρ` when the first-moment integrand `r ↦ ρ r • r` is
integrable on `Ω`. -/
theorem chargeCenter_apply_of_integrableOn {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hmom : IntegrableOn (fun r ↦ ρ r • r) Ω volume) (i : Fin 3) :
    chargeCenter Ω ρ i = (∫ r in Ω, ρ r * r i) / ∫ r in Ω, ρ r := by
  let proj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i
  have hproj : (∫ r in Ω, ρ r • r) i = ∫ r in Ω, ρ r * r i := by
    simpa [proj] using (proj.integral_comp_comm hmom).symm
  rw [chargeCenter_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hproj, inv_mul_eq_div]

/-- Choosing the expansion center to be `chargeCenter Ω ρ` annihilates the dipole moment
($p_i = 0$ for all $i \in \{1, 2, 3\}$) whenever $\rho$ and $\mathbf{r}\rho(\mathbf{r})$ are
integrable on $\Omega$ and $\int_\Omega \rho(\mathbf{r})\,\mathrm{d}\mathbf{r} \neq 0$. -/
theorem multipoleDipole_chargeCenter {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ_int : IntegrableOn ρ Ω volume)
    (hmom : IntegrableOn (fun r ↦ ρ r • r) Ω volume)
    (hρ_ne : ∫ r in Ω, ρ r ≠ 0) :
    multipoleDipole Ω ρ (chargeCenter Ω ρ) = 0 := by
  ext i
  rw [multipoleDipole_apply, WithLp.ofLp_zero, Pi.zero_apply]
  let proj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i
  have hri : Integrable (fun r : EuclideanSpace ℝ (Fin 3) ↦ ρ r * r i) (volume.restrict Ω) := by
    simpa [proj] using proj.integrable_comp hmom
  have hsub : (fun r : EuclideanSpace ℝ (Fin 3) ↦ ρ r * (r i - chargeCenter Ω ρ i)) =
      fun r ↦ ρ r * r i - chargeCenter Ω ρ i * ρ r := funext fun r ↦ by ring
  rw [hsub, integral_sub hri (hρ_int.const_mul (chargeCenter Ω ρ i)),
    integral_const_mul, chargeCenter_apply_of_integrableOn hmom i, div_mul_cancel₀ _ hρ_ne,
    sub_self]

/-- Centered at `chargeCenter Ω ρ`, the dipole term vanishes from `multipoleBoundaryApprox`,
leaving only the monopole and quadrupole contributions. -/
theorem multipoleBoundaryApprox_chargeCenter {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ_int : IntegrableOn ρ Ω volume)
    (hmom : IntegrableOn (fun r ↦ ρ r • r) Ω volume)
    (hρ_ne : ∫ r in Ω, ρ r ≠ 0) (r : EuclideanSpace ℝ (Fin 3)) :
    multipoleBoundaryApprox Ω ρ (chargeCenter Ω ρ) r =
      multipoleMonopole Ω ρ / ‖r - chargeCenter Ω ρ‖ +
        ∑ i : Fin 3, ∑ j : Fin 3, multipoleQuadrupole Ω ρ (chargeCenter Ω ρ) i j *
          ((3 * (r i - chargeCenter Ω ρ i) * (r j - chargeCenter Ω ρ j) -
            (if i = j then (1 : ℝ) else 0) * ‖r - chargeCenter Ω ρ‖ ^ 2) /
              ‖r - chargeCenter Ω ρ‖ ^ 5) := by
  rw [multipoleBoundaryApprox_def, multipoleDipole_chargeCenter hρ_int hmom hρ_ne]
  simp

/-! ### 7. Hydrogen 1D Radial Benchmark Orbitals -/

/-- Normalized hydrogen $1s$ reduced radial wavefunction $\psi_{1s}(r) = 2 r e^{-r}$. -/
def radialHydrogen1s (r : ℝ) : ℝ :=
  2 * r * Real.exp (-r)

/-- Unfolding equation for `radialHydrogen1s`. -/
theorem radialHydrogen1s_def (r : ℝ) : radialHydrogen1s r = 2 * r * Real.exp (-r) :=
  rfl

/-- Hydrogen $2s$ reduced radial expression $\frac{r}{2} e^{-r/2}(1 - \frac{1}{2}r)$ as printed in
Section 3.1 (`subsec:split`) of `arXiv:2411.04661v1` (whose $L^2(0,\infty)$ norm squared equals
$1/2$). -/
def radialHydrogen2sPaper (r : ℝ) : ℝ :=
  (r / 2) * Real.exp (-r / 2) * (1 - r / 2)

/-- Unfolding equation for `radialHydrogen2sPaper`. -/
theorem radialHydrogen2sPaper_def (r : ℝ) :
    radialHydrogen2sPaper r = (r / 2) * Real.exp (-r / 2) * (1 - r / 2) :=
  rfl

/-- Unit-$L^2(0,\infty)$-normalized hydrogen $2s$ reduced radial wavefunction
$\psi_{2s,\mathrm{norm}}(r) = \frac{r}{\sqrt{2}} e^{-r/2}(1 - \frac{1}{2}r)$. -/
def radialHydrogen2sNorm (r : ℝ) : ℝ :=
  (r / Real.sqrt 2) * Real.exp (-r / 2) * (1 - r / 2)

/-- Unfolding equation for `radialHydrogen2sNorm`. -/
theorem radialHydrogen2sNorm_def (r : ℝ) :
    radialHydrogen2sNorm r = (r / Real.sqrt 2) * Real.exp (-r / 2) * (1 - r / 2) :=
  rfl

/-- Normalized hydrogen $2p$ reduced radial wavefunction
$\psi_{2p}(r) = \frac{r^2}{2\sqrt{6}} e^{-r/2}$. -/
def radialHydrogen2p (r : ℝ) : ℝ :=
  (r ^ 2 / (2 * Real.sqrt 6)) * Real.exp (-r / 2)

/-- Unfolding equation for `radialHydrogen2p`. -/
theorem radialHydrogen2p_def (r : ℝ) :
    radialHydrogen2p r = (r ^ 2 / (2 * Real.sqrt 6)) * Real.exp (-r / 2) :=
  rfl

@[simp, grind =]
theorem radialHydrogen1s_zero : radialHydrogen1s 0 = 0 := by
  simp [radialHydrogen1s_def]

@[simp, grind =]
theorem radialHydrogen2sPaper_zero : radialHydrogen2sPaper 0 = 0 := by
  simp [radialHydrogen2sPaper_def]

@[simp, grind =]
theorem radialHydrogen2sPaper_two : radialHydrogen2sPaper 2 = 0 := by
  simp [radialHydrogen2sPaper_def]

@[simp, grind =]
theorem radialHydrogen2sNorm_zero : radialHydrogen2sNorm 0 = 0 := by
  simp [radialHydrogen2sNorm_def]

@[simp, grind =]
theorem radialHydrogen2sNorm_two : radialHydrogen2sNorm 2 = 0 := by
  simp [radialHydrogen2sNorm_def]

@[simp, grind =]
theorem radialHydrogen2p_zero : radialHydrogen2p 0 = 0 := by
  simp [radialHydrogen2p_def]

/-- Exact $\sqrt{2}$ scaling factor relating `radialHydrogen2sNorm` to `radialHydrogen2sPaper`. -/
theorem radialHydrogen2sNorm_eq_sqrt_two_mul (r : ℝ) :
    radialHydrogen2sNorm r = Real.sqrt 2 * radialHydrogen2sPaper r := by
  rw [radialHydrogen2sNorm_def, radialHydrogen2sPaper_def]
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp [h2]
  rw [hsq]

/-- `radialHydrogen1s` is smooth (`C^∞`) on $\mathbb{R}$. -/
theorem contDiff_radialHydrogen1s : ContDiff ℝ ⊤ radialHydrogen1s := by
  rw [show radialHydrogen1s = fun r ↦ 2 * r * Real.exp (-r) from rfl]
  exact (contDiff_const.mul contDiff_id).mul contDiff_id.neg.exp

/-- `radialHydrogen2sPaper` is smooth (`C^∞`) on $\mathbb{R}$. -/
theorem contDiff_radialHydrogen2sPaper : ContDiff ℝ ⊤ radialHydrogen2sPaper := by
  rw [show radialHydrogen2sPaper = fun r ↦ (r / 2) * Real.exp (-r / 2) * (1 - r / 2) from rfl]
  exact ((contDiff_id.div_const 2).mul (contDiff_id.neg.div_const 2).exp).mul
    (contDiff_const.sub (contDiff_id.div_const 2))

/-- `radialHydrogen2sNorm` is smooth (`C^∞`) on $\mathbb{R}$. -/
theorem contDiff_radialHydrogen2sNorm : ContDiff ℝ ⊤ radialHydrogen2sNorm := by
  rw [show radialHydrogen2sNorm = fun r ↦ (r / Real.sqrt 2) * Real.exp (-r / 2) * (1 - r / 2) from
    rfl]
  exact ((contDiff_id.div_const (Real.sqrt 2)).mul (contDiff_id.neg.div_const 2).exp).mul
    (contDiff_const.sub (contDiff_id.div_const 2))

/-- `radialHydrogen2p` is smooth (`C^∞`) on $\mathbb{R}$. -/
theorem contDiff_radialHydrogen2p : ContDiff ℝ ⊤ radialHydrogen2p := by
  rw [show radialHydrogen2p = fun r ↦ (r ^ 2 / (2 * Real.sqrt 6)) * Real.exp (-r / 2) from rfl]
  exact ((contDiff_id.pow 2).div_const (2 * Real.sqrt 6)).mul (contDiff_id.neg.div_const 2).exp

/-- `radialHydrogen1s` is differentiable on $\mathbb{R}$. -/
theorem differentiable_radialHydrogen1s : Differentiable ℝ radialHydrogen1s :=
  contDiff_radialHydrogen1s.differentiable (by simp)

/-- `radialHydrogen2sPaper` is differentiable on $\mathbb{R}$. -/
theorem differentiable_radialHydrogen2sPaper : Differentiable ℝ radialHydrogen2sPaper :=
  contDiff_radialHydrogen2sPaper.differentiable (by simp)

/-- `radialHydrogen2sNorm` is differentiable on $\mathbb{R}$. -/
theorem differentiable_radialHydrogen2sNorm : Differentiable ℝ radialHydrogen2sNorm :=
  contDiff_radialHydrogen2sNorm.differentiable (by simp)

/-- `radialHydrogen2p` is differentiable on $\mathbb{R}$. -/
theorem differentiable_radialHydrogen2p : Differentiable ℝ radialHydrogen2p :=
  contDiff_radialHydrogen2p.differentiable (by simp)

/-- Explicit first derivative of `radialHydrogen1s`:
$\psi_{1s}'(r) = 2(1 - r)e^{-r}$. -/
theorem deriv_radialHydrogen1s (r : ℝ) :
    deriv radialHydrogen1s r = 2 * (1 - r) * Real.exp (-r) := by
  have hd : HasDerivAt radialHydrogen1s (2 * (1 - r) * Real.exp (-r)) r := by
    rw [show radialHydrogen1s = fun x ↦ (2 * x) * Real.exp (-x) from rfl]
    refine (((hasDerivAt_id r).const_mul 2).mul (hasDerivAt_id r).neg.exp).congr_deriv ?_
    dsimp only [id_eq, Pi.neg_apply]
    ring
  exact hd.deriv

/-- Explicit first derivative of `radialHydrogen2sPaper`:
$\psi_{2s}'(r) = \frac{1}{8}(r^2 - 6r + 4)e^{-r/2}$. -/
theorem deriv_radialHydrogen2sPaper (r : ℝ) :
    deriv radialHydrogen2sPaper r = ((r ^ 2 - 6 * r + 4) / 8) * Real.exp (-r / 2) := by
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x / 2)) (-(1 / 2 : ℝ) * Real.exp (-r / 2)) r := by
    refine (((hasDerivAt_id r).neg.div_const 2).exp).congr_deriv ?_
    dsimp only [id_eq, Pi.neg_apply]
    ring
  have hpoly : HasDerivAt (fun x : ℝ ↦ (x / 2) * (1 - x / 2)) ((1 - r) / 2) r := by
    refine (((hasDerivAt_id r).div_const 2).mul
      ((hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).div_const 2))).congr_deriv ?_
    dsimp only [id_eq, Pi.sub_apply]
    ring
  have hd : HasDerivAt radialHydrogen2sPaper
      (((r ^ 2 - 6 * r + 4) / 8) * Real.exp (-r / 2)) r := by
    rw [show radialHydrogen2sPaper = fun x ↦ ((x / 2) * (1 - x / 2)) * Real.exp (-x / 2) from
      funext fun _ ↦ by rw [radialHydrogen2sPaper_def]; ring]
    exact (hpoly.mul hexp).congr_deriv (by ring)
  exact hd.deriv

/-- Explicit first derivative of `radialHydrogen2sNorm`:
$\psi_{2s,\mathrm{norm}}'(r) = \frac{r^2 - 6r + 4}{4\sqrt{2}} e^{-r/2}$. -/
theorem deriv_radialHydrogen2sNorm (r : ℝ) :
    deriv radialHydrogen2sNorm r =
      ((r ^ 2 - 6 * r + 4) / (4 * Real.sqrt 2)) * Real.exp (-r / 2) := by
  rw [show radialHydrogen2sNorm = fun x ↦ Real.sqrt 2 * radialHydrogen2sPaper x from
    funext radialHydrogen2sNorm_eq_sqrt_two_mul,
    deriv_const_mul _ (differentiable_radialHydrogen2sPaper r), deriv_radialHydrogen2sPaper]
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp [h2]
  rw [hsq]
  ring

/-- Explicit first derivative of `radialHydrogen2p`:
$\psi_{2p}'(r) = \frac{r(4 - r)}{4\sqrt{6}} e^{-r/2}$. -/
theorem deriv_radialHydrogen2p (r : ℝ) :
    deriv radialHydrogen2p r =
      (r * (4 - r) / (4 * Real.sqrt 6)) * Real.exp (-r / 2) := by
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x / 2)) (-(1 / 2 : ℝ) * Real.exp (-r / 2)) r := by
    refine (((hasDerivAt_id r).neg.div_const 2).exp).congr_deriv ?_
    dsimp only [id_eq, Pi.neg_apply]
    ring
  have hpoly : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * Real.sqrt 6)) (r / Real.sqrt 6) r := by
    refine (((hasDerivAt_pow 2 r).div_const (2 * Real.sqrt 6))).congr_deriv ?_
    have h6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    norm_num
    field_simp [h6]
  have hd : HasDerivAt radialHydrogen2p
      ((r * (4 - r) / (4 * Real.sqrt 6)) * Real.exp (-r / 2)) r := by
    rw [show radialHydrogen2p = fun x ↦ (x ^ 2 / (2 * Real.sqrt 6)) * Real.exp (-x / 2) from rfl]
    refine (hpoly.mul hexp).congr_deriv ?_
    have h6 : Real.sqrt 6 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [h6]
    ring
  exact hd.deriv

@[simp]
theorem deriv_radialHydrogen1s_zero : deriv radialHydrogen1s 0 = 2 := by
  rw [deriv_radialHydrogen1s]
  norm_num

@[simp]
theorem deriv_radialHydrogen2sPaper_zero : deriv radialHydrogen2sPaper 0 = 1 / 2 := by
  rw [deriv_radialHydrogen2sPaper]
  norm_num

@[simp]
theorem deriv_radialHydrogen2sNorm_zero : deriv radialHydrogen2sNorm 0 = (Real.sqrt 2)⁻¹ := by
  rw [deriv_radialHydrogen2sNorm]
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  field_simp [h2]
  norm_num

@[simp]
theorem deriv_radialHydrogen2p_zero : deriv radialHydrogen2p 0 = 0 := by
  rw [deriv_radialHydrogen2p]
  norm_num

end Papers.arxiv_2411_04661
