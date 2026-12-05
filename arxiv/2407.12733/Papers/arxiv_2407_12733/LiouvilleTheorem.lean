module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunima Bhattacharya, Micah Warren, Daniel
   Weser, "A Liouville type theorem for ancient Lagrangian mean curvature flows",
   arXiv:2407.12733, https://arxiv.org/abs/2407.12733, DOI:
   https://doi.org/10.1080/03605302.2024.2439351. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12733.HessianBound
public import Papers.arxiv_2407_12733.ParabolicBlowdown

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.EReal.Operations
import Mathlib.Order.LiminfLimsup

/-!
# Ancient Liouville Theorem for Potential Lagrangian Mean Curvature Flow

This module completes the formalization of Theorem 1.1 and Section 5 (*Proof of the Liouville
Theorem*) of Arunima Bhattacharya, Micah Warren, and Daniel Weser, *A Liouville type theorem for
ancient Lagrangian mean curvature flows* (`arXiv:2407.12733`,
`arxiv.tex`, lines 173–185 and 599–640), proved under standard
Lean axioms:

1. **Global uniform Hessian bound from antiquity quadratic growth**
   (`global_hessian_bound_of_ancient_antiquity_limsup`,
   `global_hessian_bound_of_ancient_antiquity_limsup_of_convexOn`): combining the blowdown
   normalization `exists_scale_shiftedBlowdown_abs_le_one` with the oscillation-to-Hessian
   estimate `lagrangian_hessian_bound_of_oscillation` at every space-time point
   $(t_0, x_0) \in (-\infty, T_0] \times \mathbb{R}^n$ yields $0 \le D^2_x u(t_0, x_0) \le C(n) I_n$
   and $|D^2_x u(t_0, x_0)_{ij}| \le C(n)$ across all dimensions $n \ge 0$.
2. **Main Liouville theorem (Theorem 1.1)** (`ancient_lagrangian_mcf_liouville`,
   `ancient_lagrangian_mcf_liouville_of_posSemidef`, `ancient_lagrangian_mcf_liouville_unique`,
   `ancient_lagrangian_mcf_liouville_eternal`, `ancient_lagrangian_mcf_liouville_of_real_sup`):
   every entire convex ancient solution of $\partial_t u = \Theta(D^2_x u) - \Theta_0$ satisfying
   $$\limsup_{t \to -\infty} \sup_{x \in \mathbb{R}^n}
     \frac{|u(t, x)|}{\lVert x \rVert^2 + R_0} < \frac{1}{(6\sqrt{n} + 2)^2}$$
   for some $R_0 > 0$ is a stationary quadratic polynomial
   $u(t, x) = c + \langle b, x \rangle + \frac{1}{2}\langle A x, x \rangle$ with unique
   symmetric positive-semidefinite Hessian $A$ satisfying $\Theta(A) = \Theta_0$.
3. **Active non-vacuity and sharpness witnesses on `Fin 2`**
   (`convexOn_univ_lagrangianQuadraticPotential`, `ancient_lagrangian_mcf_liouville_fin2_witness`,
   `ancient_lagrangian_mcf_liouville_sharpness_fin2`): verifying joint satisfiability of Theorem 1.1
   on a strictly convex anisotropic quadratic solution and demonstrating sharpness of the antiquity
   growth constant, antiquity boundedness for stationarity, and the evolution equation.

## Main declarations

- **Global Hessian estimates**: `global_hessian_bound_of_ancient_antiquity_limsup`,
  `global_hessian_bound_of_ancient_antiquity_limsup_of_convexOn`.
- **Theorem 1.1 & variants**: `ancient_lagrangian_mcf_liouville`,
  `ancient_lagrangian_mcf_liouville_of_posSemidef`, `ancient_lagrangian_mcf_liouville_unique`,
  `ancient_lagrangian_mcf_liouville_eternal`, `ancient_lagrangian_mcf_liouville_of_real_sup`.
- **Convexity bridge & witnesses**: `convexOn_univ_lagrangianQuadraticPotential`,
  `ancient_lagrangian_mcf_liouville_fin2_witness`,
  `ancient_lagrangian_mcf_liouville_sharpness_fin2`.

## Source correspondence

Corresponds to Theorem 1.1 (`lines 174–182`) and Section 5 (`lines 599–640`) of
`arxiv.tex`:
- Global uniform Hessian bound (`lines 601–636`):
  `global_hessian_bound_of_ancient_antiquity_limsup`,
  `global_hessian_bound_of_ancient_antiquity_limsup_of_convexOn`.
- Theorem 1.1 (`lines 174–182, 637–640`): `ancient_lagrangian_mcf_liouville`,
  `ancient_lagrangian_mcf_liouville_of_posSemidef`, `ancient_lagrangian_mcf_liouville_unique`,
  `ancient_lagrangian_mcf_liouville_eternal`, `ancient_lagrangian_mcf_liouville_of_real_sup`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_12733

open CurvatureFlow Filter Function Matrix Metric Set Topology TauCeti
open scoped ContDiff MatrixOrder RealInnerProductSpace

/-! ### Global uniform Hessian bound from antiquity quadratic growth -/

section GlobalHessianBound

private lemma hermitian_eigenvalues_eq_of_eq {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (heq : M₁ = M₂) (h1 : M₁.IsHermitian) (h2 : M₂.IsHermitian) (i : Fin n) :
    h1.eigenvalues i = h2.eigenvalues i := by
  subst heq; rfl

/-- **Global uniform Hessian bound from antiquity quadratic growth (`PosSemidef` form)**:
for any $n \in \mathbb{N}$ (including $n = 0$), if $u$ is a smooth ancient solution of
$\partial_t u = \Theta(D^2_x u) - \Theta_0$ on $(-\infty, T_0] \times \mathbb{R}^n$ with
positive-semidefinite spatial Hessian satisfying
$$\limsup_{t \to -\infty} \sup_{x \in \mathbb{R}^n}
  \frac{|u(t, x)|}{\lVert x \rVert^2 + R_0} < \frac{1}{(6\sqrt{n} + 2)^2}$$
for some $R_0 > 0$, then at every space-time point $(t_0, x_0)$ with $t_0 \le T_0$,
$0 \le D^2_x u(t_0, x_0) \le C(n) I_n$ and $|D^2_x u(t_0, x_0)_{ij}| \le C(n)$, where
$C(n) = `lagrangianHessianBoundConst` n$. -/
theorem global_hessian_bound_of_ancient_antiquity_limsup {n : ℕ} {Θ₀ T₀ R₀ : ℝ}
    (hR₀ : 0 < R₀) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsAncientLagrangianPotentialFlow Θ₀ T₀ u)
    (hu_psd : ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
      (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef)
    (hgrowth : Filter.limsup
      (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin n),
        ((|u t x| / (‖x‖ ^ 2 + R₀) : ℝ) : EReal))
      Filter.atBot < ((1 / (6 * Real.sqrt (n : ℝ) + 2) ^ 2 : ℝ) : EReal)) :
    ∀ t₀ ≤ T₀, ∀ x₀ : EuclideanSpace ℝ (Fin n),
      (TauCeti.PDE.spatialHessianMatrix u t₀ x₀).PosSemidef ∧
      (∀ (hH : (TauCeti.PDE.spatialHessianMatrix u t₀ x₀).IsHermitian) (i : Fin n),
        hH.eigenvalues i ≤ lagrangianHessianBoundConst n) ∧
      TauCeti.PDE.spatialHessianMatrix u t₀ x₀ ≤
        lagrangianHessianBoundConst n • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      (∀ i j : Fin n, |TauCeti.PDE.spatialHessianMatrix u t₀ x₀ i j| ≤
        lagrangianHessianBoundConst n) := by
  intro t₀ ht₀ x₀
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨hu_psd t₀ ht₀ x₀, fun _ i ↦ i.elim0, ?_, fun i ↦ i.elim0⟩
    rw [Subsingleton.elim (TauCeti.PDE.spatialHessianMatrix u t₀ x₀) 0,
      Subsingleton.elim (lagrangianHessianBoundConst 0 • (1 : Matrix (Fin 0) (Fin 0) ℝ)) 0]
  · obtain ⟨lam, hlam, _, hbd⟩ :=
      exists_scale_shiftedBlowdown_abs_le_one hn hR₀ hgrowth t₀ x₀
    let uHat := lagrangianShiftedBlowdown n u t₀ x₀ lam
    have hosc := lagrangian_hessian_bound_of_oscillation hn Θ₀ (u := uHat)
      (fun s hs y _ ↦ contDiffAt_lagrangianShiftedBlowdown hu ht₀ hs x₀ y)
      (fun s hs y _ ↦ posSemidef_spatialHessianMatrix_lagrangianShiftedBlowdown hu_psd ht₀ hs x₀ y)
      (fun s hs y _ ↦
        deriv_lagrangianShiftedBlowdown_eq_angle hlam hu ht₀ ⟨hs.1.le, hs.2.le⟩ x₀ y)
      hbd
    have hEq : TauCeti.PDE.spatialHessianMatrix uHat (1 / (n : ℝ)) 0 =
        TauCeti.PDE.spatialHessianMatrix u t₀ x₀ :=
      spatialHessianMatrix_lagrangianShiftedBlowdown_top n u t₀ x₀ hlam.ne'
    refine ⟨hEq ▸ hosc.1, fun hH i ↦ ?_, hEq ▸ hosc.2.2.1, fun i j ↦ hEq ▸ hosc.2.2.2 i j⟩
    have hH' : (TauCeti.PDE.spatialHessianMatrix uHat (1 / (n : ℝ)) 0).IsHermitian := hEq.symm ▸ hH
    rw [← hermitian_eigenvalues_eq_of_eq hEq hH' hH i]
    exact hosc.2.1 hH' i

/-- **Global uniform Hessian bound from antiquity quadratic growth (`ConvexOn` form)**:
for any $n \in \mathbb{N}$, if $u$ is a smooth spatially convex ancient solution of
$\partial_t u = \Theta(D^2_x u) - \Theta_0$ on $(-\infty, T_0] \times \mathbb{R}^n$ satisfying the
antiquity growth condition for some $R_0 > 0$, then $0 \le D^2_x u(t_0, x_0) \le C(n) I_n$ and
$|D^2_x u(t_0, x_0)_{ij}| \le C(n)$ for all $t_0 \le T_0$ and $x_0 \in \mathbb{R}^n$. -/
theorem global_hessian_bound_of_ancient_antiquity_limsup_of_convexOn {n : ℕ} {Θ₀ T₀ R₀ : ℝ}
    (hR₀ : 0 < R₀) {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsAncientLagrangianPotentialFlow Θ₀ T₀ u)
    (hu_conv : ∀ t ≤ T₀, ConvexOn ℝ Set.univ (u t))
    (hgrowth : Filter.limsup
      (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin n),
        ((|u t x| / (‖x‖ ^ 2 + R₀) : ℝ) : EReal))
      Filter.atBot < ((1 / (6 * Real.sqrt (n : ℝ) + 2) ^ 2 : ℝ) : EReal)) :
    ∀ t₀ ≤ T₀, ∀ x₀ : EuclideanSpace ℝ (Fin n),
      (TauCeti.PDE.spatialHessianMatrix u t₀ x₀).PosSemidef ∧
      (∀ (hH : (TauCeti.PDE.spatialHessianMatrix u t₀ x₀).IsHermitian) (i : Fin n),
        hH.eigenvalues i ≤ lagrangianHessianBoundConst n) ∧
      TauCeti.PDE.spatialHessianMatrix u t₀ x₀ ≤
        lagrangianHessianBoundConst n • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      (∀ i j : Fin n, |TauCeti.PDE.spatialHessianMatrix u t₀ x₀ i j| ≤
        lagrangianHessianBoundConst n) := by
  have hu_sm := (isAncientLagrangianPotentialFlow_iff.mp hu).1
  refine global_hessian_bound_of_ancient_antiquity_limsup hR₀ hu (fun t ht x ↦ ?_) hgrowth
  have hcd2 : ContDiffAt ℝ 2 (u t) x :=
    ((hu_sm t ht x).comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  exact spatialHessianMatrix_posSemidef_of_convexOn (hu_conv t ht) Filter.univ_mem hcd2

end GlobalHessianBound

/-! ### Main Liouville theorem (Theorem 1.1) and variants -/

section MainLiouvilleTheorem

/-- **Theorem 1.1 (`PosSemidef` form)**: every smooth ancient solution
`IsAncientLagrangianPotentialFlow Θ₀ T₀ u` with everywhere positive-semidefinite spatial Hessian
satisfying
$$\limsup_{t \to -\infty} \sup_{x \in \mathbb{R}^n}
  \frac{|u(t, x)|}{\lVert x \rVert^2 + R_0} < \frac{1}{(6\sqrt{n} + 2)^2}$$
for some $R_0 > 0$ is a stationary quadratic polynomial
$u(t, x) = c + \langle b, x \rangle + \frac{1}{2}\langle A x, x \rangle$ with symmetric
positive-semidefinite Hessian $A$ satisfying $\Theta(A) = \Theta_0$. -/
theorem ancient_lagrangian_mcf_liouville_of_posSemidef {n : ℕ} {Θ₀ T₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsAncientLagrangianPotentialFlow Θ₀ T₀ u)
    (hu_psd : ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
      (TauCeti.PDE.spatialHessianMatrix u t x).PosSemidef)
    (hgrowth : ∃ R₀ : ℝ, 0 < R₀ ∧ Filter.limsup
      (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin n),
        ((|u t x| / (‖x‖ ^ 2 + R₀) : ℝ) : EReal))
      Filter.atBot < ((1 / (6 * Real.sqrt (n : ℝ) + 2) ^ 2 : ℝ) : EReal)) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      A.IsSymm ∧ A.PosSemidef ∧ lagrangianHessianAngle A = Θ₀ ∧
      (∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
        TauCeti.PDE.spatialHessianMatrix u t x = A) ∧
      ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
        u t x = c + ⟪b, x⟫ + (2⁻¹ : ℝ) * TauCeti.PDE.quadForm A x ∧
          u t x = lagrangianQuadraticPotential A b c Θ₀ t x := by
  obtain ⟨R₀, hR₀, hg⟩ := hgrowth
  have hglobal := global_hessian_bound_of_ancient_antiquity_limsup hR₀ hu hu_psd hg
  have hden_pos : 0 < (1 / (6 * Real.sqrt (n : ℝ) + 2) ^ 2 : ℝ) := by positivity
  exact quadratic_polynomial_of_ancient_hessian_bound_and_limsup
    (lagrangianHessianBoundConst_pos n).le hR₀ hden_pos hu hu_psd
    (fun t ht x ↦ (hglobal t ht x).2.2.2) hg

/-- **Theorem 1.1 (Liouville theorem for ancient potential Lagrangian MCF)**: let $u$ be an entire
smooth convex ancient solution to $\partial_t u = \Theta(D^2_x u) - \Theta_0$ on
$(-\infty, T_0] \times \mathbb{R}^n$ satisfying
$$\limsup_{t \to -\infty} \sup_{x \in \mathbb{R}^n}
  \frac{|u(t, x)|}{\lVert x \rVert^2 + R_0} < \frac{1}{(6\sqrt{n} + 2)^2}$$
for some $R_0 > 0$. Then $u$ is a stationary quadratic polynomial
$u(t, x) = c + \langle b, x \rangle + \frac{1}{2}\langle A x, x \rangle$ with symmetric
positive-semidefinite Hessian $A$ satisfying $\Theta(A) = \Theta_0$. -/
theorem ancient_lagrangian_mcf_liouville {n : ℕ} {Θ₀ T₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsAncientLagrangianPotentialFlow Θ₀ T₀ u)
    (hu_conv : ∀ t ≤ T₀, ConvexOn ℝ Set.univ (u t))
    (hgrowth : ∃ R₀ : ℝ, 0 < R₀ ∧ Filter.limsup
      (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin n),
        ((|u t x| / (‖x‖ ^ 2 + R₀) : ℝ) : EReal))
      Filter.atBot < ((1 / (6 * Real.sqrt (n : ℝ) + 2) ^ 2 : ℝ) : EReal)) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      A.IsSymm ∧ A.PosSemidef ∧ lagrangianHessianAngle A = Θ₀ ∧
      (∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
        TauCeti.PDE.spatialHessianMatrix u t x = A) ∧
      ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
        u t x = c + ⟪b, x⟫ + (2⁻¹ : ℝ) * TauCeti.PDE.quadForm A x ∧
          u t x = lagrangianQuadraticPotential A b c Θ₀ t x := by
  have hu_sm := (isAncientLagrangianPotentialFlow_iff.mp hu).1
  refine ancient_lagrangian_mcf_liouville_of_posSemidef hu (fun t ht x ↦ ?_) hgrowth
  have hcd2 : ContDiffAt ℝ 2 (u t) x :=
    ((hu_sm t ht x).comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  exact spatialHessianMatrix_posSemidef_of_convexOn (hu_conv t ht) Filter.univ_mem hcd2

/-- **Unique quadratic polynomial representation** in Theorem 1.1: the symmetric
positive-semidefinite triple `(A, b, c)` representing `u` on $(-\infty, T_0] \times \mathbb{R}^n$
is uniquely determined. -/
theorem ancient_lagrangian_mcf_liouville_unique {n : ℕ} {Θ₀ T₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsAncientLagrangianPotentialFlow Θ₀ T₀ u)
    (hu_conv : ∀ t ≤ T₀, ConvexOn ℝ Set.univ (u t))
    (hgrowth : ∃ R₀ : ℝ, 0 < R₀ ∧ Filter.limsup
      (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin n),
        ((|u t x| / (‖x‖ ^ 2 + R₀) : ℝ) : EReal))
      Filter.atBot < ((1 / (6 * Real.sqrt (n : ℝ) + 2) ^ 2 : ℝ) : EReal)) :
    ∃! p : Matrix (Fin n) (Fin n) ℝ × EuclideanSpace ℝ (Fin n) × ℝ,
      p.1.IsSymm ∧ p.1.PosSemidef ∧ lagrangianHessianAngle p.1 = Θ₀ ∧
      ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
        u t x = p.2.2 + ⟪p.2.1, x⟫ + (2⁻¹ : ℝ) * TauCeti.PDE.quadForm p.1 x ∧
          u t x = lagrangianQuadraticPotential p.1 p.2.1 p.2.2 Θ₀ t x := by
  obtain ⟨A, b, c, hA_symm, hA_psd, hA_ang, _, hu_eq⟩ :=
    ancient_lagrangian_mcf_liouville hu hu_conv hgrowth
  refine ⟨(A, b, c), ⟨hA_symm, hA_psd, hA_ang, hu_eq⟩, ?_⟩
  rintro ⟨A', b', c'⟩ ⟨hA'_symm, _, _, hu_eq'⟩
  obtain ⟨rfl, rfl, rfl⟩ := eq_of_lagrangianQuadraticPotential_eq_on_Iic hA'_symm hA_symm
    fun t ht x ↦ (hu_eq' t ht x).2.symm.trans (hu_eq t ht x).2
  rfl

/-- **Eternal variant of Theorem 1.1**: if $u$ is a globally smooth spatially convex solution of
$\partial_t u = \Theta(D^2_x u) - \Theta_0$ on all of $\mathbb{R} \times \mathbb{R}^n$ satisfying
the antiquity quadratic growth condition, then $u$ is a single stationary quadratic polynomial on
all of $\mathbb{R} \times \mathbb{R}^n$. -/
theorem ancient_lagrangian_mcf_liouville_eternal {n : ℕ} {Θ₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_sm : ContDiff ℝ ∞ (Function.uncurry u))
    (hu_conv : ∀ t : ℝ, ConvexOn ℝ Set.univ (u t))
    (hu_pde : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
      deriv (fun s ↦ u s x) t =
        lagrangianHessianAngle (TauCeti.PDE.spatialHessianMatrix u t x) - Θ₀)
    (hgrowth : ∃ R₀ : ℝ, 0 < R₀ ∧ Filter.limsup
      (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin n),
        ((|u t x| / (‖x‖ ^ 2 + R₀) : ℝ) : EReal))
      Filter.atBot < ((1 / (6 * Real.sqrt (n : ℝ) + 2) ^ 2 : ℝ) : EReal)) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      A.IsSymm ∧ A.PosSemidef ∧ lagrangianHessianAngle A = Θ₀ ∧
      (∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
        TauCeti.PDE.spatialHessianMatrix u t x = A) ∧
      ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin n),
        u t x = c + ⟪b, x⟫ + (2⁻¹ : ℝ) * TauCeti.PDE.quadForm A x ∧
          u t x = lagrangianQuadraticPotential A b c Θ₀ t x := by
  have hu_flow : ∀ T₀ : ℝ, IsAncientLagrangianPotentialFlow Θ₀ T₀ u := fun T₀ ↦
    isAncientLagrangianPotentialFlow_iff.mpr
      ⟨fun _ _ _ ↦ hu_sm.contDiffAt, fun t _ x ↦ hu_pde t x⟩
  obtain ⟨A, b, c, hA_symm, hA_psd, hA_ang, hA_hess0, hu_eq0⟩ :=
    ancient_lagrangian_mcf_liouville (hu_flow 0) (fun t _ ↦ hu_conv t) hgrowth
  refine ⟨A, b, c, hA_symm, hA_psd, hA_ang, fun t x ↦ ?_, fun t x ↦ ?_⟩
  · obtain ⟨A', b', c', hA'_symm, _, _, hA_hesst, hu_eqt⟩ :=
      ancient_lagrangian_mcf_liouville (hu_flow (max t 0)) (fun s _ ↦ hu_conv s) hgrowth
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_lagrangianQuadraticPotential_eq_on_Iic hA'_symm hA_symm
      fun s hs y ↦ (hu_eqt s (hs.trans (le_max_right t 0)) y).2.symm.trans (hu_eq0 s hs y).2
    exact hA_hesst t (le_max_left t 0) x
  · obtain ⟨A', b', c', hA'_symm, _, _, _, hu_eqt⟩ :=
      ancient_lagrangian_mcf_liouville (hu_flow (max t 0)) (fun s _ ↦ hu_conv s) hgrowth
    obtain ⟨rfl, rfl, rfl⟩ := eq_of_lagrangianQuadraticPotential_eq_on_Iic hA'_symm hA_symm
      fun s hs y ↦ (hu_eqt s (hs.trans (le_max_right t 0)) y).2.symm.trans (hu_eq0 s hs y).2
    exact hu_eqt t (le_max_left t 0) x

/-- **Real-valued `limsup` formulation of Theorem 1.1**: when the spatial ratios
$|u(t, x)| / (\lVert x \rVert^2 + R_0)$ are bounded above for all sufficiently negative times
and the resulting real-valued `Filter.limsup` is bounded above and strictly less than
$(6\sqrt{n} + 2)^{-2}$, `u` satisfies the `EReal` antiquity growth hypothesis and is therefore a
stationary quadratic polynomial. -/
theorem ancient_lagrangian_mcf_liouville_of_real_sup {n : ℕ} {Θ₀ T₀ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsAncientLagrangianPotentialFlow Θ₀ T₀ u)
    (hu_conv : ∀ t ≤ T₀, ConvexOn ℝ Set.univ (u t))
    (hgrowth : ∃ R₀ : ℝ, 0 < R₀ ∧
      (∀ᶠ t in Filter.atBot,
        BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin n) ↦ |u t x| / (‖x‖ ^ 2 + R₀))) ∧
      Filter.IsBoundedUnder (· ≤ ·) Filter.atBot
        (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin n), |u t x| / (‖x‖ ^ 2 + R₀)) ∧
      Filter.limsup
        (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin n), |u t x| / (‖x‖ ^ 2 + R₀))
        Filter.atBot < 1 / (6 * Real.sqrt (n : ℝ) + 2) ^ 2) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ),
      A.IsSymm ∧ A.PosSemidef ∧ lagrangianHessianAngle A = Θ₀ ∧
      (∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
        TauCeti.PDE.spatialHessianMatrix u t x = A) ∧
      ∀ t ≤ T₀, ∀ x : EuclideanSpace ℝ (Fin n),
        u t x = c + ⟪b, x⟫ + (2⁻¹ : ℝ) * TauCeti.PDE.quadForm A x ∧
          u t x = lagrangianQuadraticPotential A b c Θ₀ t x := by
  obtain ⟨R₀, hR₀, hbdd_x, hbdd_t, hlim⟩ := hgrowth
  rw [Filter.limsup_eq] at hlim
  obtain ⟨b₀, hb₀⟩ := hbdd_t
  obtain ⟨θ, hθ_mem, hθ_lt⟩ := exists_lt_of_csInf_lt ⟨b₀, hb₀⟩ hlim
  have hθ_ev : ∀ᶠ t in Filter.atBot,
      ⨆ x : EuclideanSpace ℝ (Fin n), |u t x| / (‖x‖ ^ 2 + R₀) ≤ θ := hθ_mem
  have hlimsup_ereal : Filter.limsup
      (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin n),
        ((|u t x| / (‖x‖ ^ 2 + R₀) : ℝ) : EReal))
      Filter.atBot ≤ (θ : EReal) := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hbdd_x, hθ_ev] with t hx_bdd ht_le
    refine iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr ?_
    exact (le_ciSup hx_bdd x).trans ht_le
  exact ancient_lagrangian_mcf_liouville hu hu_conv
    ⟨R₀, hR₀, hlimsup_ereal.trans_lt (EReal.coe_lt_coe_iff.mpr hθ_lt)⟩

end MainLiouvilleTheorem

/-! ### Convexity of quadratic potentials and `Fin 2` witnesses -/

section Witnesses

/-- Every quadratic translating potential `lagrangianQuadraticPotential A b c Θ₀ t` with
symmetric positive-semidefinite matrix `A` is globally convex on `Set.univ`. -/
theorem convexOn_univ_lagrangianQuadraticPotential {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (b : EuclideanSpace ℝ (Fin n)) (c Θ₀ t : ℝ) :
    ConvexOn ℝ Set.univ (lagrangianQuadraticPotential A b c Θ₀ t) := by
  have hA_symm : A.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA.isHermitian
  refine ⟨convex_univ, fun x _ y _ a b₁ ha hb₁ hab ↦ ?_⟩
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ∑ i : Fin n, ∑ j : Fin n, A i j * z i * z j
  let B : ℝ := ∑ i : Fin n, ∑ j : Fin n, A i j * x i * y j
  have hB_swap : (∑ i : Fin n, ∑ j : Fin n, A i j * y i * x j) = B := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hA_symm.apply j i]; ring
  have hq_comb : q (a • x + b₁ • y) = a ^ 2 * q x + 2 * a * b₁ * B + b₁ ^ 2 * q y := by
    dsimp only [q, B]
    have hsplit : (∑ i : Fin n, ∑ j : Fin n,
          A i j * (a * x i + b₁ * y i) * (a * x j + b₁ * y j)) =
        (∑ i : Fin n, ∑ j : Fin n, a ^ 2 * (A i j * x i * x j)) +
          (∑ i : Fin n, ∑ j : Fin n, a * b₁ * (A i j * x i * y j)) +
          (∑ i : Fin n, ∑ j : Fin n, a * b₁ * (A i j * y i * x j)) +
          (∑ i : Fin n, ∑ j : Fin n, b₁ ^ 2 * (A i j * y i * y j)) := by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hsplit ⊢
    rw [hsplit]
    simp_rw [← Finset.mul_sum]
    rw [hB_swap]; ring
  have hq_sub : q (x - y) = q x - 2 * B + q y := by
    dsimp only [q, B]
    have hsplit : (∑ i : Fin n, ∑ j : Fin n, A i j * (x i - y i) * (x j - y j)) =
        (∑ i : Fin n, ∑ j : Fin n, A i j * x i * x j) -
          (∑ i : Fin n, ∑ j : Fin n, A i j * x i * y j) -
          (∑ i : Fin n, ∑ j : Fin n, A i j * y i * x j) +
          (∑ i : Fin n, ∑ j : Fin n, A i j * y i * y j) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [PiLp.sub_apply] at hsplit ⊢
    rw [hsplit, hB_swap]; ring
  have hq_nn : 0 ≤ q (x - y) := by
    have hpsd := hA.dotProduct_mulVec_nonneg (x - y).ofLp
    have heq : star (x - y).ofLp ⬝ᵥ (A *ᵥ (x - y).ofLp) = q (x - y) := by
      simp only [q, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    exact heq ▸ hpsd
  have hquad_ineq : q (a • x + b₁ • y) ≤ a * q x + b₁ * q y := by
    have ha_eq : a - a ^ 2 = a * b₁ := by nlinarith
    have hb_eq : b₁ - b₁ ^ 2 = a * b₁ := by nlinarith
    have hdiff : a * q x + b₁ * q y - q (a • x + b₁ • y) = (a * b₁) * q (x - y) := by
      rw [hq_comb, hq_sub]
      calc a * q x + b₁ * q y - (a ^ 2 * q x + 2 * a * b₁ * B + b₁ ^ 2 * q y)
          = (a - a ^ 2) * q x - 2 * (a * b₁) * B + (b₁ - b₁ ^ 2) * q y := by ring
        _ = (a * b₁) * (q x - 2 * B + q y) := by rw [ha_eq, hb_eq]; ring
    linarith [mul_nonneg (mul_nonneg ha hb₁) hq_nn]
  simp only [lagrangianQuadraticPotential_apply, smul_eq_mul, inner_add_right, inner_smul_right]
  have hc_id : a * (c + (lagrangianHessianAngle A - Θ₀) * t) +
      b₁ * (c + (lagrangianHessianAngle A - Θ₀) * t) =
      c + (lagrangianHessianAngle A - Θ₀) * t := by
    calc a * (c + (lagrangianHessianAngle A - Θ₀) * t) +
          b₁ * (c + (lagrangianHessianAngle A - Θ₀) * t)
        = (a + b₁) * (c + (lagrangianHessianAngle A - Θ₀) * t) := by ring
      _ = c + (lagrangianHessianAngle A - Θ₀) * t := by rw [hab, one_mul]
  change c + (a * ⟪b, x⟫ + b₁ * ⟪b, y⟫) + (2⁻¹ : ℝ) * q (a • x + b₁ • y) +
      (lagrangianHessianAngle A - Θ₀) * t ≤
    a * (c + ⟪b, x⟫ + (2⁻¹ : ℝ) * q x + (lagrangianHessianAngle A - Θ₀) * t) +
      b₁ * (c + ⟪b, y⟫ + (2⁻¹ : ℝ) * q y + (lagrangianHessianAngle A - Θ₀) * t)
  linarith

/-- **Active non-vacuity witness on `Fin 2`**: the anisotropic strictly convex stationary
quadratic potential with $A = \mathrm{diag}(\frac{1}{500}, \frac{1}{250})$,
$b = \frac{1}{500} e_0$, $c = \frac{1}{1000}$, and $\Theta_0 = \Theta(A)$ on
$\mathbb{R} \times \mathbb{R}^2$ actively satisfies every hypothesis of Theorem 1.1
(`ancient_lagrangian_mcf_liouville`, `ancient_lagrangian_mcf_liouville_unique`, and
`global_hessian_bound_of_ancient_antiquity_limsup_of_convexOn`) and uniquely recovers
`(A, b, c)`. -/
theorem ancient_lagrangian_mcf_liouville_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 500, 1 / 250]
    let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 500)
    let Θ₀ : ℝ := lagrangianHessianAngle A
    let u := lagrangianQuadraticPotential A b (1 / 1000) Θ₀
    A.PosDef ∧
    IsAncientLagrangianPotentialFlow Θ₀ 0 u ∧
    (∀ t : ℝ, ConvexOn ℝ Set.univ (u t)) ∧
    Filter.limsup
      (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin 2), ((|u t x| / (‖x‖ ^ 2 + 1) : ℝ) : EReal))
      Filter.atBot < ((1 / (6 * Real.sqrt (2 : ℝ) + 2) ^ 2 : ℝ) : EReal) ∧
    (∀ t₀ ≤ (0 : ℝ), ∀ x₀ : EuclideanSpace ℝ (Fin 2),
      TauCeti.PDE.spatialHessianMatrix u t₀ x₀ ≤
        lagrangianHessianBoundConst 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    ∃! p : Matrix (Fin 2) (Fin 2) ℝ × EuclideanSpace ℝ (Fin 2) × ℝ,
      p.1.IsSymm ∧ p.1.PosSemidef ∧ lagrangianHessianAngle p.1 = Θ₀ ∧
      ∀ t ≤ (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 2),
        u t x = p.2.2 + ⟪p.2.1, x⟫ + (2⁻¹ : ℝ) * TauCeti.PDE.quadForm p.1 x ∧
          u t x = lagrangianQuadraticPotential p.1 p.2.1 p.2.2 Θ₀ t x := by
  intro A b Θ₀ u
  obtain ⟨hA_pd, hu_flow, _, _, hgrowth, _, _⟩ := lagrangianBlowdown_fin2_witness
  have hconv : ∀ t : ℝ, ConvexOn ℝ Set.univ (u t) := fun t ↦
    convexOn_univ_lagrangianQuadraticPotential hA_pd.posSemidef b (1 / 1000) Θ₀ t
  have hglobal := global_hessian_bound_of_ancient_antiquity_limsup_of_convexOn (n := 2) zero_lt_one
    hu_flow (fun t _ ↦ hconv t) (by simpa only [Nat.cast_ofNat] using hgrowth)
  have huniq := ancient_lagrangian_mcf_liouville_unique hu_flow (fun t _ ↦ hconv t)
    ⟨1, zero_lt_one, by simpa only [Nat.cast_ofNat] using hgrowth⟩
  exact ⟨hA_pd, hu_flow, hconv, hgrowth, fun t₀ ht₀ x₀ ↦ (hglobal t₀ ht₀ x₀).2.2.1, huniq⟩

/-- **Sharpness witnesses on `Fin 2`** for Theorem 1.1 and the global $C(n)$ Hessian bound:
1. Omitting the antiquity quadratic growth threshold `(6√n + 2)^{-2}` breaks the uniform $C(n)$
   Hessian bound (while remaining a stationary smooth strictly convex ancient solution).
2. Omitting the antiquity growth condition entirely allows non-stationary smooth strictly convex
   ancient solutions of $\partial_t u = \Theta(D^2_x u)$ whose $\Theta(A) \neq \Theta_0$.
3. Omitting the Lagrangian potential flow equation allows globally $C^\infty$ convex functions
   with linear growth (hence zero antiquity quadratic `limsup`) that are not quadratic
   polynomials. -/
theorem ancient_lagrangian_mcf_liouville_sharpness_fin2 :
    (let A₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      (lagrangianHessianBoundConst 2 + 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
     let u₁ := lagrangianQuadraticPotential A₁ 0 0 (lagrangianHessianAngle A₁)
     IsAncientLagrangianPotentialFlow (lagrangianHessianAngle A₁) 0 u₁ ∧
     (∀ t : ℝ, ConvexOn ℝ Set.univ (u₁ t)) ∧
     ¬ TauCeti.PDE.spatialHessianMatrix u₁ 0 0 ≤
       lagrangianHessianBoundConst 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (let u₂ := lagrangianQuadraticPotential (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 0
     IsAncientLagrangianPotentialFlow 0 0 u₂ ∧
     (∀ t : ℝ, ConvexOn ℝ Set.univ (u₂ t)) ∧
     ¬ ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
       ∀ t ≤ (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 2),
         u₂ t x = c + ⟪b, x⟫ + (2⁻¹ : ℝ) * TauCeti.PDE.quadForm A x) ∧
    (∃ u₃ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ (Function.uncurry u₃) ∧
      (∀ t : ℝ, ConvexOn ℝ Set.univ (u₃ t)) ∧
      (∃ R₀ : ℝ, 0 < R₀ ∧ Filter.limsup
        (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin 2),
          ((|u₃ t x| / (‖x‖ ^ 2 + R₀) : ℝ) : EReal))
        Filter.atBot < ((1 / (6 * Real.sqrt (2 : ℝ) + 2) ^ 2 : ℝ) : EReal)) ∧
      ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)) (c Θ₀ : ℝ),
        A.IsSymm →
        ¬ ∀ t ≤ (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin 2),
          u₃ t x = lagrangianQuadraticPotential A b c Θ₀ t x) := by
  refine ⟨?_, ?_, ?_⟩
  · let c₁ : ℝ := lagrangianHessianBoundConst 2 + 1
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := c₁ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let u₁ := lagrangianQuadraticPotential A₁ 0 0 (lagrangianHessianAngle A₁)
    have hA₁_symm : A₁.IsSymm := Matrix.isSymm_one.smul c₁
    have hA₁_psd : A₁.PosSemidef :=
      Matrix.PosSemidef.one.smul (by linarith [lagrangianHessianBoundConst_pos 2])
    refine ⟨isAncientLagrangianPotentialFlow_lagrangianQuadraticPotential hA₁_symm 0 0 _ 0,
      fun t ↦ convexOn_univ_lagrangianQuadraticPotential hA₁_psd 0 0 _ t, fun hle ↦ ?_⟩
    rw [spatialHessianMatrix_lagrangianQuadraticPotential hA₁_symm] at hle
    have hdiff := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg (Pi.single 0 (1 : ℝ))
    simp [A₁, c₁, dotProduct, Matrix.mulVec, Pi.single_apply] at hdiff
    linarith
  · let u₂ := lagrangianQuadraticPotential (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 0
    refine ⟨isAncientLagrangianPotentialFlow_lagrangianQuadraticPotential Matrix.isSymm_one 0 0 0 0,
      fun t ↦ convexOn_univ_lagrangianQuadraticPotential Matrix.PosSemidef.one 0 0 0 t, ?_⟩
    rintro ⟨A, b, c, hu₂_eq⟩
    have h0 := hu₂_eq 0 le_rfl 0
    have h1 := hu₂_eq (-1) (by norm_num) 0
    simp only [lagrangianQuadraticPotential_apply, inner_zero_right, PiLp.zero_apply, mul_zero,
      add_zero, zero_add, sub_zero, Finset.sum_const_zero, lagrangianHessianAngle_one,
      Fintype.card_fin] at h0 h1
    push_cast at h1
    linarith [Real.pi_pos]
  · let φ : ℝ → ℝ := fun s ↦ s * Real.arctan s - (2⁻¹ : ℝ) * Real.log (1 + s ^ 2)
    let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let u₃ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ φ (π₀ x)
    have hφ_cd : ContDiff ℝ ∞ φ :=
      (contDiff_id.mul Real.contDiff_arctan).sub
        (contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).log fun s ↦ by positivity))
    have hu₃_cd : ContDiff ℝ ∞ (Function.uncurry u₃) :=
      hφ_cd.comp (π₀.contDiff.comp contDiff_snd)
    have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (Real.arctan s) s := fun s ↦ by
      have h1 := (hasDerivAt_id s).mul (Real.hasDerivAt_arctan' s)
      have h2 := (((hasDerivAt_pow 2 s).const_add 1).log (by positivity)).const_mul (2⁻¹ : ℝ)
      refine (h1.sub h2).congr_deriv ?_
      dsimp only [id]; field_simp; ring
    have hfderiv_u₃ : ∀ t : ℝ, fderiv ℝ (u₃ t) = fun y ↦ Real.arctan (π₀ y) • π₀ := fun t ↦ by
      ext y v
      have hd : HasFDerivAt (u₃ t) (Real.arctan (π₀ y) • π₀) y :=
        ((hφ_deriv (π₀ y)).hasFDerivAt.comp y π₀.hasFDerivAt).congr_fderiv
          (by ext w; simp [mul_comm])
      rw [hd.fderiv]
    have hu₃_hess : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
        TauCeti.PDE.hessianMatrix (u₃ t) x = Matrix.diagonal ![(1 + (x 0) ^ 2)⁻¹, 0] := fun t x ↦ by
      have ha : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.arctan (π₀ y))
          ((1 + (x 0) ^ 2)⁻¹ • π₀) x :=
        ((Real.hasDerivAt_arctan' (π₀ x)).hasFDerivAt.comp x π₀.hasFDerivAt).congr_fderiv
          (by ext w; simp [π₀, EuclideanSpace.proj, mul_comm])
      ext i j
      rw [TauCeti.PDE.hessianMatrix_apply, hfderiv_u₃ t, (ha.smul_const π₀).fderiv]
      fin_cases i <;> fin_cases j <;> simp [π₀, EuclideanSpace.proj, EuclideanSpace.single]
    have hconv_u₃ : ∀ t : ℝ, ConvexOn ℝ Set.univ (u₃ t) := fun t ↦ by
      have hball : ∀ r : ℝ, ConvexOn ℝ (Metric.closedBall 0 r) (u₃ t) := fun r ↦ by
        refine convexOn_closedBall_of_hessianMatrix_posSemidef
          ((hu₃_cd.continuous.comp ((continuous_const (y := t)).prodMk continuous_id)).continuousOn)
          fun y _ ↦ ⟨(hu₃_cd.contDiffAt.comp y
            ((contDiffAt_const (c := t)).prodMk contDiffAt_id)).of_le (by simp), ?_⟩
        rw [hu₃_hess t y]
        refine Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_
        fin_cases i
        · exact inv_nonneg.mpr (by positivity)
        · exact le_rfl
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      let r : ℝ := max ‖x‖ ‖y‖
      exact (hball r).2 (mem_closedBall_zero_iff.mpr (le_max_left _ _))
        (mem_closedBall_zero_iff.mpr (le_max_right _ _)) ha hb hab
    have hφ_abs : ∀ s : ℝ, |φ s| ≤ 3 * |s| := fun s ↦ by
      have hlog_nn : 0 ≤ (2⁻¹ : ℝ) * Real.log (1 + s ^ 2) :=
        mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [sq_nonneg s]))
      have hlog_le : (2⁻¹ : ℝ) * Real.log (1 + s ^ 2) ≤ |s| := by
        let r : ℝ := Real.sqrt (1 + s ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
        have hlog_eq : Real.log (1 + s ^ 2) = 2 * Real.log r := by
          have hr2 : r * r = 1 + s ^ 2 := Real.mul_self_sqrt (by positivity)
          rw [← hr2, Real.log_mul hr_pos.ne' hr_pos.ne', two_mul]
        have hr_le : r ≤ 1 + |s| := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          nlinarith [sq_abs s, abs_nonneg s]
        linarith [Real.log_le_sub_one_of_pos hr_pos]
      have harctan_le : |s * Real.arctan s| ≤ (Real.pi / 2) * |s| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan s).le, (Real.arctan_lt_pi_div_two s).le⟩)
          (abs_nonneg s)
      have htri := abs_sub (s * Real.arctan s) ((2⁻¹ : ℝ) * Real.log (1 + s ^ 2))
      rw [abs_of_nonneg hlog_nn] at htri
      change |s * Real.arctan s - (2⁻¹ : ℝ) * Real.log (1 + s ^ 2)| ≤ 3 * |s|
      nlinarith [Real.pi_lt_d2, abs_nonneg s]
    have hgrowth_u₃ : Filter.limsup
        (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin 2),
          ((|u₃ t x| / (‖x‖ ^ 2 + 1000000) : ℝ) : EReal))
        Filter.atBot < ((1 / (6 * Real.sqrt (2 : ℝ) + 2) ^ 2 : ℝ) : EReal) := by
      have hpt : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
          |u₃ t x| / (‖x‖ ^ 2 + 1000000) ≤ (3 / 2000 : ℝ) := fun t x ↦ by
        have hx0 : |π₀ x| ≤ ‖x‖ := by
          simpa [π₀, EuclideanSpace.proj, Real.norm_eq_abs] using PiLp.norm_apply_le x 0
        have hsq : 2000 * ‖x‖ ≤ ‖x‖ ^ 2 + 1000000 := by nlinarith [sq_nonneg (‖x‖ - 1000)]
        have habs : |u₃ t x| ≤ (3 / 2000 : ℝ) * (‖x‖ ^ 2 + 1000000) := by
          have h1 := (hφ_abs (π₀ x)).trans (mul_le_mul_of_nonneg_left hx0 (by norm_num))
          linarith
        exact (div_le_iff₀ (by positivity)).mpr habs
      have hlim_le : Filter.limsup
          (fun t : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin 2),
            ((|u₃ t x| / (‖x‖ ^ 2 + 1000000) : ℝ) : EReal))
          Filter.atBot ≤ ((3 / 2000 : ℝ) : EReal) :=
        Filter.limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun t ↦
          iSup_le fun x ↦ EReal.coe_le_coe_iff.mpr (hpt t x))
      have hsqrt2_lt : Real.sqrt (2 : ℝ) < 3 / 2 :=
        (Real.sqrt_lt' (by positivity)).mpr (by norm_num)
      have hconst_lt : ((3 / 2000 : ℝ) : EReal) <
          ((1 / (6 * Real.sqrt (2 : ℝ) + 2) ^ 2 : ℝ) : EReal) := by
        rw [EReal.coe_lt_coe_iff]
        have hsq_lt : (6 * Real.sqrt (2 : ℝ) + 2) ^ 2 < 2000 / 3 := by
          have hpos : 0 ≤ 6 * Real.sqrt (2 : ℝ) + 2 := by positivity
          nlinarith
        linarith [one_div_lt_one_div_of_lt (by positivity) hsq_lt,
          show (1 : ℝ) / (2000 / 3) = 3 / 2000 by norm_num]
      exact hlim_le.trans_lt hconst_lt
    refine ⟨u₃, hu₃_cd, hconv_u₃, ⟨1000000, by norm_num, hgrowth_u₃⟩, ?_⟩
    intro A b c Θ₀ hA heq
    have hfun : u₃ 0 = lagrangianQuadraticPotential A b c Θ₀ 0 := funext (heq 0 le_rfl)
    have hH : ∀ x : EuclideanSpace ℝ (Fin 2), TauCeti.PDE.hessianMatrix (u₃ 0) x = A := fun x ↦ by
      rw [hfun, hessianMatrix_lagrangianQuadraticPotential hA]
    have h00 := congrFun (congrFun ((hH 0).trans (hH (EuclideanSpace.single 0 1)).symm) 0) 0
    rw [hu₃_hess 0, hu₃_hess 0] at h00
    simp [EuclideanSpace.single] at h00

end Witnesses

end Papers.arxiv_2407_12733
end
