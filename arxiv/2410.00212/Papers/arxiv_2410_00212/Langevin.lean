module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Monmarché, Renato Spacek, Gabriel
   Stoltz, "Transient subtraction: A control variate method for computing transport
   coefficients", arXiv:2410.00212v2, https://arxiv.org/abs/2410.00212v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00212.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Langevin Dynamics and Lennard--Jones Applications

This module formalizes the underdamped Langevin phase-space $L^2(\mu_\beta)$-adjoint
operators, explicit first- and second-order initial-condition perturbation fields
$\varphi_1$ and $\varphi_2$, the one-dimensional periodic test observable, and the
Lennard--Jones pairwise and shifted-force potentials, colored-drift mobility forcing, and
transverse shear-viscosity observable from Monmarché, Spacek, and Stoltz (`arXiv:2410.00212`).
All results are proved under standard Lean axioms.

## Main declarations

* `langevinConjugateResponse`, `partialQStar`, `partialPStar`, `langevinDivergenceStar`:
  conjugate response $S(q,p) = \beta F(q)^{\mathsf{T}} M^{-1} p$ and phase-space
  $L^2(\mu_\beta)$-adjoint differential operators for underdamped Langevin dynamics.
* `langevinFirstOrderField`, `langevinFirstOrderMap`, `langevin_firstOrder_solves_pde`:
  verification that $\varphi_1(q,p) = (0, F(q))$ solves $\nabla^* \varphi_1 = S$.
* `langevinSecondOrderField`, `langevinSecondOrderMap`, `langevin_secondOrder_solves_pde`,
  `langevin_secondOrder_divergenceStar_eq`: verification that
  $\varphi_2(q,p) = (0, -\frac{1}{2} S(q,p) F(q))$ solves the second-order adjoint PDE
  $\nabla^* \varphi_2 = -\frac{1}{2} (\nabla^*)^2 : \varphi_1 \otimes \varphi_1$.
* `langevin1DObservable`, `langevin1D_observable_zeroMean`, `langevin1D_maps_formula`:
  zero-mean property of $R(q,p) = (\cos q - \sin q)\mathrm{e}^{\beta V(q)}$ on $[-\pi, \pi]$
  and explicit one-dimensional perturbation maps for $F = 1$ and $M^{-1} = 1$.
* `lennardJonesPotential`, `lennardJonesPotential_hasDerivAt`,
  `lennardJonesPotential_deriv_eq_zero_at_min`, `lennardJonesShiftedForce`,
  `lennardJonesShiftedForce_self`: 12-6 Lennard--Jones potential, its radial derivative,
  stationarity at $r = 2^{1/6}\sigma$, and truncated shifted-force cutoff potential.
* `mobilityColoredForce`, `mobilityColoredForce_norm_sq`, `shearViscosityObservable`,
  `shearViscosityObservable_eq`: normalized colored-drift force for mobility and imaginary
  empirical Fourier mode observable for shear viscosity.

## Source correspondence

* Section 4.1 (`subsec:num_lang`, `main.tex:871-958`): `langevinConjugateResponse`,
  `partialQStar`, `partialPStar`, `langevinDivergenceStar`, `langevinFirstOrderField`,
  `langevinFirstOrderMap`, `langevin_firstOrder_solves_pde`, `langevinSecondOrderField`,
  `langevinSecondOrderMap`, `langevin_secondOrder_solves_pde`,
  `langevin_secondOrder_divergenceStar_eq`.
* Section 4.2 (`subsec:num_1D`, `main.tex:960-995`): `langevin1DObservable`,
  `langevin1D_observable_zeroMean`, `langevin1D_maps_formula`.
* Section 4.3 (`subsec:num_LJ`, `main.tex:1004-1192`): `lennardJonesPotential`,
  `lennardJonesTotalPotential`, `lennardJonesPotential_hasDerivAt`,
  `lennardJonesPotential_deriv_eq_zero_at_min`, `lennardJonesShiftedForce`,
  `lennardJonesShiftedForce_self`, `mobilityColoredForce`, `mobilityColoredForce_norm_sq`,
  `shearTransverseForce`, `shearFourierCoeff`, `shearViscosityObservable`,
  `shearViscosityObservable_eq`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2410_00212

section UnderdampedLangevin

variable {d : ℕ}

/-- Conjugate response function $S(q, p) = \beta F(q)^{\mathsf{T}} M^{-1} p$ associated with
an external position-dependent forcing field $F : \mathbb{R}^d \to \mathbb{R}^d$, inverse mass
matrix $M^{-1}$, and inverse temperature $\beta$. -/
noncomputable def langevinConjugateResponse (β : ℝ) (MInv : Matrix (Fin d) (Fin d) ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (q p : Fin d → ℝ) : ℝ :=
  β * ∑ i : Fin d, F q i * (MInv.mulVec p i)

/-- Unfolding theorem for `langevinConjugateResponse`. -/
theorem langevinConjugateResponse_def {β : ℝ} {MInv : Matrix (Fin d) (Fin d) ℝ}
    {F : (Fin d → ℝ) → (Fin d → ℝ)} {q p : Fin d → ℝ} :
    langevinConjugateResponse β MInv F q p =
      β * ∑ i : Fin d, F q i * (MInv.mulVec p i) := by
  unfold langevinConjugateResponse
  rfl

/-- Formal $L^2(\mu_\beta)$-adjoint partial differential operator in the $i$-th position
coordinate: $\partial_{q_i}^* \varphi = -\partial_{q_i} \varphi + \beta (\partial_{q_i} V)
\varphi$. -/
noncomputable def partialQStar (β : ℝ) (V : (Fin d → ℝ) → ℝ) (i : Fin d)
    (φ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) : ℝ :=
  -deriv (fun s => φ (Function.update q i s) p) (q i) +
    β * deriv (fun s => V (Function.update q i s)) (q i) * φ q p

/-- Unfolding theorem for `partialQStar`. -/
theorem partialQStar_def {β : ℝ} {V : (Fin d → ℝ) → ℝ} {i : Fin d}
    {φ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {q p : Fin d → ℝ} :
    partialQStar β V i φ q p =
      -deriv (fun s => φ (Function.update q i s) p) (q i) +
        β * deriv (fun s => V (Function.update q i s)) (q i) * φ q p := by
  unfold partialQStar
  rfl

/-- Formal $L^2(\mu_\beta)$-adjoint partial differential operator in the $i$-th momentum
coordinate: $\partial_{p_i}^* \varphi = -\partial_{p_i} \varphi + \beta (M^{-1} p)_i \varphi$. -/
noncomputable def partialPStar (β : ℝ) (MInv : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (φ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (q p : Fin d → ℝ) : ℝ :=
  -deriv (fun s => φ q (Function.update p i s)) (p i) +
    β * (MInv.mulVec p i) * φ q p

/-- Unfolding theorem for `partialPStar`. -/
theorem partialPStar_def {β : ℝ} {MInv : Matrix (Fin d) (Fin d) ℝ} {i : Fin d}
    {φ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {q p : Fin d → ℝ} :
    partialPStar β MInv i φ q p =
      -deriv (fun s => φ q (Function.update p i s)) (p i) +
        β * (MInv.mulVec p i) * φ q p := by
  unfold partialPStar
  rfl

/-- Phase-space $L^2(\mu_\beta)$-adjoint divergence operator
$\nabla^*(\varphi_q, \varphi_p)(q, p) = \sum_{i=1}^d \partial_{q_i}^* \varphi_{q,i}(q, p) +
\sum_{i=1}^d \partial_{p_i}^* \varphi_{p,i}(q, p)$ for underdamped Langevin dynamics. -/
noncomputable def langevinDivergenceStar (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (MInv : Matrix (Fin d) (Fin d) ℝ)
    (φ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ))
    (q p : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, partialQStar β V i (fun q' p' => (φ q' p').1 i) q p) +
    (∑ i : Fin d, partialPStar β MInv i (fun q' p' => (φ q' p').2 i) q p)

/-- Unfolding theorem for `langevinDivergenceStar`. -/
theorem langevinDivergenceStar_def {β : ℝ} {V : (Fin d → ℝ) → ℝ}
    {MInv : Matrix (Fin d) (Fin d) ℝ}
    {φ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ)}
    {q p : Fin d → ℝ} :
    langevinDivergenceStar β V MInv φ q p =
      (∑ i : Fin d, partialQStar β V i (fun q' p' => (φ q' p').1 i) q p) +
        (∑ i : Fin d, partialPStar β MInv i (fun q' p' => (φ q' p').2 i) q p) := by
  unfold langevinDivergenceStar
  rfl

/-- First-order initial-condition perturbation vector field $\varphi_1(q, p) = (0, F(q))$ for
underdamped Langevin dynamics. -/
def langevinFirstOrderField (F : (Fin d → ℝ) → (Fin d → ℝ))
    (q _p : Fin d → ℝ) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (0, F q)

/-- Unfolding theorem for `langevinFirstOrderField`. -/
theorem langevinFirstOrderField_def {F : (Fin d → ℝ) → (Fin d → ℝ)} {q p : Fin d → ℝ} :
    langevinFirstOrderField F q p = (0, F q) := by
  unfold langevinFirstOrderField
  rfl

/-- First-order initial-condition perturbation transformation
$\Phi_\eta^1(q, p) = (q, p + \eta F(q))$ generated by $\varphi_1(q, p) = (0, F(q))$. -/
def langevinFirstOrderMap (F : (Fin d → ℝ) → (Fin d → ℝ))
    (η : ℝ) (q p : Fin d → ℝ) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (q, p + η • F q)

/-- Unfolding theorem for `langevinFirstOrderMap`. -/
theorem langevinFirstOrderMap_def {F : (Fin d → ℝ) → (Fin d → ℝ)}
    {η : ℝ} {q p : Fin d → ℝ} :
    langevinFirstOrderMap F η q p = (q, p + η • F q) := by
  unfold langevinFirstOrderMap
  rfl

/-- Exact verification of the first-order adjoint PDE: $\varphi_1(q, p) = (0, F(q))$ satisfies
$\nabla^* \varphi_1(q, p) = \beta F(q)^{\mathsf{T}} M^{-1} p = S(q, p)$ for every
$(q, p) \in \mathbb{R}^d \times \mathbb{R}^d$. -/
theorem langevin_firstOrder_solves_pde (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (MInv : Matrix (Fin d) (Fin d) ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (q p : Fin d → ℝ) :
    langevinDivergenceStar β V MInv (langevinFirstOrderField F) q p =
      langevinConjugateResponse β MInv F q p := by
  simp only [langevinDivergenceStar_def, partialQStar_def, partialPStar_def,
    langevinFirstOrderField_def, langevinConjugateResponse_def, Pi.zero_apply, deriv_const',
    neg_zero, mul_zero, add_zero, Finset.sum_const_zero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Second-order initial-condition perturbation vector field
$\varphi_2(q, p) = (0, -\frac{1}{2} S(q, p) F(q))$ for underdamped Langevin dynamics. -/
noncomputable def langevinSecondOrderField (β : ℝ) (MInv : Matrix (Fin d) (Fin d) ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (q p : Fin d → ℝ) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (0, fun i => -(1 / 2 : ℝ) * langevinConjugateResponse β MInv F q p * F q i)

/-- Unfolding theorem for `langevinSecondOrderField`. -/
theorem langevinSecondOrderField_def {β : ℝ} {MInv : Matrix (Fin d) (Fin d) ℝ}
    {F : (Fin d → ℝ) → (Fin d → ℝ)} {q p : Fin d → ℝ} :
    langevinSecondOrderField β MInv F q p =
      (0, fun i => -(1 / 2 : ℝ) * langevinConjugateResponse β MInv F q p * F q i) := by
  unfold langevinSecondOrderField
  rfl

/-- Second-order initial-condition perturbation transformation
$\Phi_\eta^2(q, p) = (q, p + \eta F(q) - \frac{\eta^2}{2} S(q, p) F(q))$ generated by
$\varphi_1$ and $\varphi_2$. -/
noncomputable def langevinSecondOrderMap (β : ℝ) (MInv : Matrix (Fin d) (Fin d) ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (η : ℝ) (q p : Fin d → ℝ) : (Fin d → ℝ) × (Fin d → ℝ) :=
  (q, p + η • F q + (η ^ 2) • (langevinSecondOrderField β MInv F q p).2)

/-- Unfolding theorem for `langevinSecondOrderMap`. -/
theorem langevinSecondOrderMap_def {β : ℝ} {MInv : Matrix (Fin d) (Fin d) ℝ}
    {F : (Fin d → ℝ) → (Fin d → ℝ)} {η : ℝ} {q p : Fin d → ℝ} :
    langevinSecondOrderMap β MInv F η q p =
      (q, p + η • F q + (η ^ 2) • (langevinSecondOrderField β MInv F q p).2) := by
  unfold langevinSecondOrderMap
  rfl

private lemma hasDerivAt_mulVec_update (M : Matrix (Fin d) (Fin d) ℝ)
    (p : Fin d → ℝ) (i j : Fin d) (x : ℝ) :
    HasDerivAt (fun s => M.mulVec (Function.update p i s) j) (M j i) x := by
  have hsum :
      HasDerivAt (fun s => ∑ k : Fin d, M j k * Function.update p i s k)
        (∑ k : Fin d, if k = i then M j i else 0) x := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    by_cases hk : k = i
    · subst hk
      simpa [Function.update_self] using (hasDerivAt_id x).const_mul (M j k)
    · simp only [Function.update_of_ne hk, hk, ↓reduceIte]
      exact hasDerivAt_const x (M j k * p k)
  simpa [Matrix.mulVec, dotProduct, Finset.sum_ite_eq'] using hsum

private lemma hasDerivAt_conjugateResponse_update (β : ℝ) (MInv : Matrix (Fin d) (Fin d) ℝ)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (q p : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun s => langevinConjugateResponse β MInv F q (Function.update p i s))
      (β * ∑ j : Fin d, F q j * MInv j i) (p i) := by
  have hsum :
      HasDerivAt
        (fun s => β * ∑ j : Fin d, F q j * MInv.mulVec (Function.update p i s) j)
        (β * ∑ j : Fin d, F q j * MInv j i) (p i) :=
    HasDerivAt.const_mul β (HasDerivAt.fun_sum fun j _ =>
      (hasDerivAt_mulVec_update MInv p i j (p i)).const_mul (F q j))
  simpa only [langevinConjugateResponse_def] using hsum

private lemma langevinSecondOrder_lhs_eq (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (MInv : Matrix (Fin d) (Fin d) ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (q p : Fin d → ℝ) :
    langevinDivergenceStar β V MInv (langevinSecondOrderField β MInv F) q p =
      (1 / 2 : ℝ) * β * ∑ i : Fin d, ∑ j : Fin d, F q i * F q j * MInv j i -
        (1 / 2 : ℝ) * (langevinConjugateResponse β MInv F q p) ^ 2 := by
  simp only [langevinDivergenceStar_def, partialQStar_def, partialPStar_def,
    langevinSecondOrderField_def, Pi.zero_apply, deriv_const', neg_zero, mul_zero,
    add_zero, Finset.sum_const_zero, zero_add]
  have hterm : ∀ i : Fin d,
      -deriv (fun s => -(1 / 2 : ℝ) *
          langevinConjugateResponse β MInv F q (Function.update p i s) * F q i) (p i) +
        β * MInv.mulVec p i *
          (-(1 / 2 : ℝ) * langevinConjugateResponse β MInv F q p * F q i) =
        (1 / 2 : ℝ) * β * (∑ j : Fin d, F q i * F q j * MInv j i) -
          (1 / 2 : ℝ) * (β * (F q i * MInv.mulVec p i)) *
            langevinConjugateResponse β MInv F q p := by
    intro i
    have hd := ((hasDerivAt_conjugateResponse_update β MInv F q p i).const_mul
      (-(1 / 2 : ℝ))).mul_const (F q i)
    rw [hd.deriv]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      ring
    · ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, langevinConjugateResponse_def]
  have hsum :
      (∑ i : Fin d, (1 / 2 : ℝ) * (β * (F q i * MInv.mulVec p i))) =
        (1 / 2 : ℝ) * (β * ∑ i : Fin d, F q i * MInv.mulVec p i) := by
    simp only [← Finset.mul_sum]
  rw [hsum]
  ring

/-- Exact verification of the second-order adjoint PDE: $\varphi_2(q, p) = (0, -\frac{1}{2}
S(q, p) F(q))$ satisfies $\nabla^* \varphi_2(q, p) = -\frac{1}{2} \sum_{i,j=1}^d
\partial_{p_i}^* \partial_{p_j}^* (F_i(q) F_j(q))$ for all $(q, p)$. -/
theorem langevin_secondOrder_solves_pde (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (MInv : Matrix (Fin d) (Fin d) ℝ) (F : (Fin d → ℝ) → (Fin d → ℝ))
    (q p : Fin d → ℝ) :
    langevinDivergenceStar β V MInv (langevinSecondOrderField β MInv F) q p =
      -(1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        partialPStar β MInv i
          (fun q' p' => partialPStar β MInv j (fun _ _ => F q' i * F q' j) q' p') q p := by
  have hR :
      -(1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          partialPStar β MInv i
            (fun q' p' => partialPStar β MInv j (fun _ _ => F q' i * F q' j) q' p') q p =
        (1 / 2 : ℝ) * β * ∑ i : Fin d, ∑ j : Fin d, F q i * F q j * MInv j i -
          (1 / 2 : ℝ) * (langevinConjugateResponse β MInv F q p) ^ 2 := by
    simp only [partialPStar_def, deriv_const', neg_zero, zero_add]
    have hinner : ∀ i j : Fin d,
        -deriv (fun s => β * MInv.mulVec (Function.update p i s) j * (F q i * F q j)) (p i) +
          β * MInv.mulVec p i * (β * MInv.mulVec p j * (F q i * F q j)) =
          -β * (F q i * F q j * MInv j i) +
            (β * (F q i * MInv.mulVec p i)) * (β * (F q j * MInv.mulVec p j)) := by
      intro i j
      have hd := ((hasDerivAt_mulVec_update MInv p i j (p i)).const_mul β).mul_const
        (F q i * F q j)
      rw [hd.deriv]
      ring
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      langevinConjugateResponse_def]
    simp only [mul_assoc, ← Finset.mul_sum]
    ring
  rw [langevinSecondOrder_lhs_eq, hR]

/-- Symmetric-mass simplification of the second-order adjoint operator: when $M^{-1}$ is
symmetric, $\nabla^* \varphi_2(q, p) = -\frac{1}{2} S(q, p)^2 + \frac{1}{2} \beta
F(q)^{\mathsf{T}} M^{-1} F(q)$. -/
theorem langevin_secondOrder_divergenceStar_eq (β : ℝ) (V : (Fin d → ℝ) → ℝ)
    (MInv : Matrix (Fin d) (Fin d) ℝ) (hM : MInv.IsSymm)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (q p : Fin d → ℝ) :
    langevinDivergenceStar β V MInv (langevinSecondOrderField β MInv F) q p =
      -(1 / 2 : ℝ) * (langevinConjugateResponse β MInv F q p) ^ 2 +
        (1 / 2 : ℝ) * β * ∑ i : Fin d, F q i * (MInv.mulVec (F q) i) := by
  have hquad :
      (∑ i : Fin d, ∑ j : Fin d, F q i * F q j * MInv j i) =
        ∑ i : Fin d, F q i * (MInv.mulVec (F q) i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hij : MInv j i = MInv i j := congrFun (congrFun hM i) j
    rw [hij]
    ring
  rw [langevinSecondOrder_lhs_eq, hquad]
  ring

end UnderdampedLangevin

section OneDimLangevin

/-- One-dimensional test observable $R(q, p) = (\cos q - \sin q)\mathrm{e}^{\beta V(q)}$ on
$2\pi\mathbb{T} \times \mathbb{R}$, chosen to avoid odd/even symmetries in linear response. -/
noncomputable def langevin1DObservable (β : ℝ) (V : ℝ → ℝ) (q _p : ℝ) : ℝ :=
  (Real.cos q - Real.sin q) * Real.exp (β * V q)

/-- Unfolding theorem for `langevin1DObservable`. -/
theorem langevin1DObservable_def {β : ℝ} {V : ℝ → ℝ} {q p : ℝ} :
    langevin1DObservable β V q p = (Real.cos q - Real.sin q) * Real.exp (β * V q) := by
  unfold langevin1DObservable
  rfl

/-- Zero-mean property of `langevin1DObservable` against the Boltzmann weight
$\mathrm{e}^{-\beta V(q)}$ on $[-\pi, \pi]$:
$\int_{-\pi}^{\pi} R(q, p)\mathrm{e}^{-\beta V(q)} \, dq = 0$. -/
theorem langevin1D_observable_zeroMean (β : ℝ) (V : ℝ → ℝ) (p : ℝ) :
    ∫ q in (-Real.pi)..Real.pi, langevin1DObservable β V q p * Real.exp (-β * V q) = 0 := by
  have hfun :
      (fun q => langevin1DObservable β V q p * Real.exp (-β * V q)) =
        fun q => Real.cos q - Real.sin q := by
    ext q
    simp only [langevin1DObservable_def, mul_assoc, ← Real.exp_add]
    have hzero : β * V q + -β * V q = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one]
  rw [hfun]
  have hderiv : ∀ q ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun x => Real.sin x + Real.cos x) (Real.cos q - Real.sin q) q := by
    intro q _
    simpa [sub_eq_add_neg] using (Real.hasDerivAt_sin q).fun_add (Real.hasDerivAt_cos q)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.sub Real.continuous_sin).intervalIntegrable _ _)]
  simp

/-- Explicit coordinate formulas for the first- and second-order perturbation maps in
dimension $d = 1$ with unit inverse mass $M^{-1} = 1$ and constant unit force $F = 1$:
$\Phi_\eta^1(q, p) = (q, p + \eta)$ and
$\Phi_\eta^2(q, p) = (q, p + \eta - \eta^2 \frac{\beta}{2} p)$. -/
theorem langevin1D_maps_formula (β η : ℝ) (q p : Fin 1 → ℝ) :
    langevinFirstOrderMap (fun _ => (1 : Fin 1 → ℝ)) η q p = (q, fun _ => p 0 + η) ∧
      langevinSecondOrderMap β (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ => (1 : Fin 1 → ℝ)) η q p =
        (q, fun _ => p 0 + η - η ^ 2 * (β / 2) * p 0) := by
  refine ⟨?_, ?_⟩
  · ext i
    · rfl
    · fin_cases i
      simp [langevinFirstOrderMap_def]
  · ext i
    · rfl
    · fin_cases i
      simp only [langevinSecondOrderMap_def, langevinSecondOrderField_def,
        langevinConjugateResponse_def, Fin.sum_univ_one, Fin.zero_eta, Pi.add_apply,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, Matrix.one_mulVec]
      ring

end OneDimLangevin

section LennardJones

/-- Standard 12-6 pairwise Lennard--Jones interaction potential
$v(r) = 4\varepsilon\bigl((\sigma/r)^{12} - (\sigma/r)^6\bigr)$ with well depth $\varepsilon$
and length scale $\sigma$. -/
noncomputable def lennardJonesPotential (ε σ r : ℝ) : ℝ :=
  4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6)

/-- Unfolding theorem for `lennardJonesPotential`. -/
theorem lennardJonesPotential_def {ε σ r : ℝ} :
    lennardJonesPotential ε σ r = 4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6) := by
  unfold lennardJonesPotential
  rfl

/-- Total pairwise 12-6 Lennard--Jones potential energy
$V(q) = \sum_{1 \le i < j \le N} v(\|q_i - q_j\|)$ for an $N$-particle configuration in
$\mathbb{R}^3$. -/
noncomputable def lennardJonesTotalPotential {N : ℕ} (ε σ : ℝ)
    (q : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, lennardJonesPotential ε σ ‖q i - q j‖

/-- Unfolding theorem for `lennardJonesTotalPotential`. -/
theorem lennardJonesTotalPotential_def {N : ℕ} {ε σ : ℝ}
    {q : Fin N → EuclideanSpace ℝ (Fin 3)} :
    lennardJonesTotalPotential ε σ q =
      ∑ i : Fin N, ∑ j ∈ Finset.Ioi i, lennardJonesPotential ε σ ‖q i - q j‖ := by
  unfold lennardJonesTotalPotential
  rfl

/-- Radial derivative of the 12-6 Lennard--Jones potential for $r \ne 0$:
$v'(r) = 4\varepsilon\bigl(-12 \sigma^{12} r^{-13} + 6 \sigma^6 r^{-7}\bigr)$. -/
theorem lennardJonesPotential_hasDerivAt (ε σ r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (lennardJonesPotential ε σ)
      (4 * ε * (-12 * σ ^ 12 * r ^ (-13 : ℤ) + 6 * σ ^ 6 * r ^ (-7 : ℤ))) r := by
  have h12 : HasDerivAt (fun x : ℝ => x ^ (-12 : ℤ)) (((-12 : ℤ) : ℝ) * r ^ (-12 - 1 : ℤ)) r :=
    hasDerivAt_zpow (-12) r (Or.inl hr)
  have h6 : HasDerivAt (fun x : ℝ => x ^ (-6 : ℤ)) (((-6 : ℤ) : ℝ) * r ^ (-6 - 1 : ℤ)) r :=
    hasDerivAt_zpow (-6) r (Or.inl hr)
  have hcomb :
      HasDerivAt (fun x : ℝ => 4 * ε * (σ ^ 12 * x ^ (-12 : ℤ) - σ ^ 6 * x ^ (-6 : ℤ)))
        (4 * ε * (σ ^ 12 * (((-12 : ℤ) : ℝ) * r ^ (-12 - 1 : ℤ)) -
          σ ^ 6 * (((-6 : ℤ) : ℝ) * r ^ (-6 - 1 : ℤ)))) r :=
    ((h12.const_mul (σ ^ 12)).sub (h6.const_mul (σ ^ 6))).const_mul (4 * ε)
  have heq :
      (fun x : ℝ => 4 * ε * (σ ^ 12 * x ^ (-12 : ℤ) - σ ^ 6 * x ^ (-6 : ℤ))) =
        lennardJonesPotential ε σ := by
    ext x
    simp only [lennardJonesPotential_def, div_eq_mul_inv, mul_pow]
    have hx12 : (x⁻¹) ^ (12 : ℕ) = x ^ (-12 : ℤ) := by
      rw [show (-12 : ℤ) = -((12 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, inv_pow]
    have hx6 : (x⁻¹) ^ (6 : ℕ) = x ^ (-6 : ℤ) := by
      rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, inv_pow]
    rw [hx12, hx6]
  rw [heq] at hcomb
  refine hcomb.congr_deriv ?_
  have hexp13 : (-12 - 1 : ℤ) = (-13 : ℤ) := by norm_num
  have hexp7 : (-6 - 1 : ℤ) = (-7 : ℤ) := by norm_num
  rw [hexp13, hexp7]
  push_cast
  ring

/-- Formula for `deriv (lennardJonesPotential ε σ) r` when $r \ne 0$. -/
theorem lennardJonesPotential_deriv (ε σ r : ℝ) (hr : r ≠ 0) :
    deriv (lennardJonesPotential ε σ) r =
      4 * ε * (-12 * σ ^ 12 * r ^ (-13 : ℤ) + 6 * σ ^ 6 * r ^ (-7 : ℤ)) :=
  (lennardJonesPotential_hasDerivAt ε σ r hr).deriv

/-- Equilibrium separation of the 12-6 Lennard--Jones potential: for $\sigma > 0$,
$v'(2^{1/6}\sigma) = 0$. -/
theorem lennardJonesPotential_deriv_eq_zero_at_min (ε σ : ℝ) (hσ : 0 < σ) :
    deriv (lennardJonesPotential ε σ) ((2 : ℝ) ^ ((1 / 6 : ℝ)) * σ) = 0 := by
  set c : ℝ := (2 : ℝ) ^ ((1 / 6 : ℝ))
  set r : ℝ := c * σ
  have hc_pos : 0 < c := Real.rpow_pos_of_pos zero_lt_two _
  have hr_pos : 0 < r := mul_pos hc_pos hσ
  have hr : r ≠ 0 := hr_pos.ne'
  rw [lennardJonesPotential_deriv ε σ r hr]
  have hc6 : c ^ (6 : ℕ) = 2 := by
    dsimp [c]
    rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hr6 : r ^ (6 : ℕ) = 2 * σ ^ 6 := by
    dsimp [r]
    rw [mul_pow, hc6]
  have hrm6 : r ^ (-6 : ℤ) = (2 * σ ^ 6)⁻¹ := by
    rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, hr6]
  have hrm13 : r ^ (-13 : ℤ) = r ^ (-6 : ℤ) * r ^ (-7 : ℤ) := by
    rw [← zpow_add₀ hr]
    norm_num
  rw [hrm13, hrm6]
  have hσ6 : σ ^ (6 : ℕ) ≠ 0 := pow_ne_zero 6 hσ.ne'
  have hcancel : σ ^ 6 * (2 * σ ^ 6)⁻¹ = 1 / 2 := by
    field_simp [hσ6]
  calc
    4 * ε * (-12 * σ ^ 12 * ((2 * σ ^ 6)⁻¹ * r ^ (-7 : ℤ)) + 6 * σ ^ 6 * r ^ (-7 : ℤ))
      = 4 * ε * ((-12 * (σ ^ 6 * (2 * σ ^ 6)⁻¹) + 6) * (σ ^ 6 * r ^ (-7 : ℤ))) := by ring
    _ = 4 * ε * ((-12 * (1 / 2) + 6) * (σ ^ 6 * r ^ (-7 : ℤ))) := by rw [hcancel]
    _ = 0 := by norm_num

/-- Truncated shifted-force Lennard--Jones potential
$v_{\mathrm{SF}}(r) = \bigl[v(r) - v(r_{\mathrm{c}}) - (r - r_{\mathrm{c}})v'(r_{\mathrm{c}})\bigr]
\mathbf{1}_{r \le r_{\mathrm{c}}}$ with cutoff radius $r_{\mathrm{c}}$. -/
noncomputable def lennardJonesShiftedForce (ε σ rc r : ℝ) : ℝ :=
  if r ≤ rc then
    lennardJonesPotential ε σ r - lennardJonesPotential ε σ rc -
      (r - rc) * deriv (lennardJonesPotential ε σ) rc
  else 0

/-- Unfolding theorem for `lennardJonesShiftedForce`. -/
theorem lennardJonesShiftedForce_def {ε σ rc r : ℝ} :
    lennardJonesShiftedForce ε σ rc r =
      if r ≤ rc then
        lennardJonesPotential ε σ r - lennardJonesPotential ε σ rc -
          (r - rc) * deriv (lennardJonesPotential ε σ) rc
      else 0 := by
  unfold lennardJonesShiftedForce
  rfl

/-- Continuity at the cutoff radius: $v_{\mathrm{SF}}(r_{\mathrm{c}}) = 0$. -/
theorem lennardJonesShiftedForce_self (ε σ rc : ℝ) :
    lennardJonesShiftedForce ε σ rc rc = 0 := by
  simp [lennardJonesShiftedForce_def]

/-- $x$-component of the normalized colored-drift external force
$F_{i,x} = (-1)^{i+1} / \sqrt{N}$ ($0$-indexed as $(-1)^{n+1} / \sqrt{N}$) used in the
Lennard--Jones mobility computation. -/
noncomputable def mobilityColoredForce (N : ℕ) (i : Fin N) : ℝ :=
  ((-1 : ℝ) ^ ((i : ℕ) + 1)) / Real.sqrt (N : ℝ)

/-- Unfolding theorem for `mobilityColoredForce`. -/
theorem mobilityColoredForce_def {N : ℕ} {i : Fin N} :
    mobilityColoredForce N i = ((-1 : ℝ) ^ ((i : ℕ) + 1)) / Real.sqrt (N : ℝ) := by
  unfold mobilityColoredForce
  rfl

/-- Unit Euclidean norm squared of the colored-drift force for any positive particle count
$N > 0$: $\sum_{i=1}^N F_{i,x}^2 = 1$. -/
theorem mobilityColoredForce_norm_sq (N : ℕ) (hN : 0 < N) :
    ∑ i : Fin N, (mobilityColoredForce N i) ^ 2 = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm : ∀ i : Fin N, (mobilityColoredForce N i) ^ 2 = 1 / (N : ℝ) := by
    intro i
    simp only [mobilityColoredForce_def, div_pow, Real.sq_sqrt hN_pos.le]
    have hsign : ((-1 : ℝ) ^ ((i : ℕ) + 1)) ^ 2 = 1 := by
      rw [← pow_mul]
      exact (Even.neg_one_pow ⟨(i : ℕ) + 1, mul_two _⟩)
    rw [hsign]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hN_pos.ne']

/-- Sinusoidal transverse shear-forcing profile $f(y) = \sin(2\pi y / L_y)$ acting on the
$x$-momenta as a function of the $y$-coordinate. -/
noncomputable def shearTransverseForce (Ly y : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * y / Ly)

/-- Unfolding theorem for `shearTransverseForce`. -/
theorem shearTransverseForce_def {Ly y : ℝ} :
    shearTransverseForce Ly y = Real.sin (2 * Real.pi * y / Ly) := by
  unfold shearTransverseForce
  rfl

/-- First empirical Fourier coefficient
$U_1 = \frac{1}{N} \sum_{n=1}^N (M^{-1} p)_{n,x} \exp(2\mathrm{i}\pi q_{n,y} / L_y)$ for the
transverse shear-viscosity computation. -/
noncomputable def shearFourierCoeff {N : ℕ} (Ly : ℝ) (qy vx : Fin N → ℝ) : ℂ :=
  (1 / (N : ℂ)) *
    ∑ n : Fin N, (vx n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (qy n : ℂ) / (Ly : ℂ))

/-- Unfolding theorem for `shearFourierCoeff`. -/
theorem shearFourierCoeff_def {N : ℕ} {Ly : ℝ} {qy vx : Fin N → ℝ} :
    shearFourierCoeff Ly qy vx =
      (1 / (N : ℂ)) *
        ∑ n : Fin N,
          (vx n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (qy n : ℂ) / (Ly : ℂ)) := by
  unfold shearFourierCoeff
  rfl

/-- Shear-viscosity observable $R(q, p) = \mathrm{Im}(U_1)$ defined as the imaginary part
of the first empirical Fourier mode $U_1$. -/
noncomputable def shearViscosityObservable {N : ℕ} (Ly : ℝ) (qy vx : Fin N → ℝ) : ℝ :=
  Complex.im (shearFourierCoeff Ly qy vx)

/-- Unfolding theorem for `shearViscosityObservable`. -/
theorem shearViscosityObservable_def {N : ℕ} {Ly : ℝ} {qy vx : Fin N → ℝ} :
    shearViscosityObservable Ly qy vx = Complex.im (shearFourierCoeff Ly qy vx) := by
  unfold shearViscosityObservable
  rfl

/-- Explicit real trigonometric formula for the shear-viscosity observable:
$\mathrm{Im}\bigl(\frac{1}{N}\sum_{n=1}^N v_{n,x}
\mathrm{e}^{2\mathrm{i}\pi q_{n,y}/L_y}\bigr) = \frac{1}{N}\sum_{n=1}^N v_{n,x}
\sin(2\pi q_{n,y}/L_y)$. -/
theorem shearViscosityObservable_eq {N : ℕ} (Ly : ℝ) (qy vx : Fin N → ℝ) :
    Complex.im ((1 / (N : ℂ)) *
      ∑ n : Fin N, (vx n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (qy n : ℂ) / (Ly : ℂ))) =
      (1 / (N : ℝ)) * ∑ n : Fin N, vx n * Real.sin (2 * Real.pi * qy n / Ly) := by
  have hcast : (1 / (N : ℂ)) = (((1 / (N : ℝ) : ℝ) : ℂ)) := by
    simp
  rw [hcast, Complex.im_ofReal_mul, Complex.im_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (qy n : ℂ) / (Ly : ℂ) =
        (((2 * Real.pi * qy n / Ly : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

end LennardJones

end Papers.arxiv_2410_00212
