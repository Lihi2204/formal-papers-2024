module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir S. Gerdjikov, Georgi G. Grahovski,
   "On affine Toda field theories related to ${\bf D}_r$ algebras and their real Hamiltonian
   forms", arXiv:2401.18027 (v2), https://arxiv.org/abs/2401.18027, DOI:
   https://doi.org/10.1088/1742-6596/2719/1/012004. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2401_18027.Basic
public import TauCeti.Geometry.Symplectic.Prod.Basic

import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Complexification of ATFT and Real Hamiltonian Forms

Formalizes Section 3 (`\label{ssec:rHF}`, lines 224–320 of `main.tex`): complexification of the
ATFT phase space and Hamiltonian (`\eqref{eq:qp-c}`–`\eqref{eq:ome_0}`), canonical involutions
$\mathcal{C}$ and $\tilde{\mathcal{C}} = \mathcal{C} \circ *$ (`\eqref{eq:Cc}`, `\eqref{eq:M-c}`),
the dual root-space involution $\mathcal{C}^\#$ (`\eqref{eq:*1}`), eigenspace decompositions
$\mathbb{E} = \mathbb{E}_+ \oplus \mathbb{E}_-$ (`\eqref{eq:*3}`), averaged and anti-averaged
roots $\beta_j, \gamma_j$ (`\eqref{eq:*2}`, `\eqref{eq:*4}`), and the general reduced RHF
Hamiltonian density and its restriction to $\mathbb{E}_+$.

## Main declarations

- `Papers.arxiv_2401_18027.complexifiedScaledHamiltonianDensity`,
  `Papers.arxiv_2401_18027.complexifiedScaledHamiltonianDensity_eq`: complexified ATFT
  Hamiltonian density $\mathcal{H}_{\mathrm{ATFT}}^{\mathbb{C}}$ (`\eqref{eq:H_0}`).
- `Papers.arxiv_2401_18027.complexifiedSymplecticForm`: complexified symplectic form
  $\omega^{\mathbb{C}}$ (`\eqref{eq:ome_0}`) via `TauCeti.SymplecticForm.twistedProd`.
- `Papers.arxiv_2401_18027.poissonBracket_coordQ0_coordP0`,
  `Papers.arxiv_2401_18027.poissonBracket_coordQ1_coordP1`: complexified canonical Poisson
  brackets (`\eqref{eq:qp-pb}`).
- `Papers.arxiv_2401_18027.IsInRHFSubspace`: fixed-point subspace
  $\mathcal{M}_+^{\mathbb{C}} = \mathcal{M}_0 \oplus i\mathcal{M}_1$ of $\tilde{\mathcal{C}} =
  \mathcal{C} \circ *$ (`\eqref{eq:M-c}`).
- `Papers.arxiv_2401_18027.rhfAvgRoot`, `Papers.arxiv_2401_18027.rhfAntiAvgRoot`: averaged
  roots $\beta_j = \frac{1}{2}(\alpha_j + \mathcal{C}^\#(\alpha_j))$ (`\eqref{eq:*2}`) and
  anti-averaged roots $\gamma_j = \frac{1}{2}(\alpha_j - \mathcal{C}^\#(\alpha_j))$
  (`\eqref{eq:*4}`).
- `Papers.arxiv_2401_18027.complexifiedHamiltonianDensity_on_rhfSubspace`,
  `Papers.arxiv_2401_18027.complexifiedHamiltonianDensity_restrict_plus`: general reduced RHF
  Hamiltonian density on $\mathcal{M}_+^{\mathbb{C}}$ and its restriction to $\mathbb{E}_+$.

## Source correspondence

- `main.tex` lines 224–320.
-/

public section

namespace Papers.arxiv_2401_18027

open scoped RealInnerProductSpace

/-! ### Complexified ATFT Hamiltonian Density and Symplectic Structure -/

/-- Complexified ATFT Hamiltonian density with exponent factor $c \in \mathbb{R}$, defined as the
real part of the analytically continued ATFT Hamiltonian (`\eqref{eq:H_0}`):
$$\mathcal{H}_{\mathrm{ATFT}}^{\mathbb{C}, c}((\mathbf{q}^0, \mathbf{p}^0),
(\mathbf{q}^1, \mathbf{p}^1)) = \mathrm{Re}\left(
\frac{1}{2}\left(\langle \mathbf{p}^0, \mathbf{p}^0\rangle - \langle \mathbf{p}^1,
\mathbf{p}^1\rangle + 2 i \langle \mathbf{p}^0, \mathbf{p}^1\rangle\right) +
\sum_{k} n_k e^{-c(\langle \alpha_k, \mathbf{q}^0\rangle +
i \langle \alpha_k, \mathbf{q}^1\rangle)}\right).$$ -/
noncomputable def complexifiedScaledHamiltonianDensity {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : ℝ) (α : ι → V) (n : ι → ℝ) (z : (V × V) × (V × V)) : ℝ :=
  (((1 / 2 : ℂ) *
      ((⟪z.1.2, z.1.2⟫ : ℂ) - (⟪z.2.2, z.2.2⟫ : ℂ) +
        2 * Complex.I * (⟪z.1.2, z.2.2⟫ : ℂ))) +
    ∑ k : ι, (n k : ℂ) *
      Complex.exp (-(c : ℂ) * ((⟪α k, z.1.1⟫ : ℂ) + Complex.I * (⟪α k, z.2.1⟫ : ℂ)))).re

private theorem re_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ k ∈ s, f k).re = ∑ k ∈ s, (f k).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Closed-form real expansion of `complexifiedScaledHamiltonianDensity` (`\eqref{eq:H_0}`):
$$\mathcal{H}_{\mathrm{ATFT}}^{\mathbb{C}, c}((\mathbf{q}^0, \mathbf{p}^0),
(\mathbf{q}^1, \mathbf{p}^1)) =
\frac{1}{2}\langle \mathbf{p}^0, \mathbf{p}^0\rangle -
\frac{1}{2}\langle \mathbf{p}^1, \mathbf{p}^1\rangle +
\sum_{k} n_k e^{-c\langle \alpha_k, \mathbf{q}^0\rangle}
\cos(c\langle \alpha_k, \mathbf{q}^1\rangle).$$ -/
theorem complexifiedScaledHamiltonianDensity_eq {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : ℝ) (α : ι → V) (n : ι → ℝ) (q0 p0 q1 p1 : V) :
    complexifiedScaledHamiltonianDensity c α n ((q0, p0), (q1, p1)) =
      (1 / 2 : ℝ) * ⟪p0, p0⟫ - (1 / 2 : ℝ) * ⟪p1, p1⟫ +
        ∑ k : ι, n k * Real.exp (-c * ⟪α k, q0⟫) * Real.cos (c * ⟪α k, q1⟫) := by
  unfold complexifiedScaledHamiltonianDensity
  have hkin :
      (((1 / 2 : ℂ) *
        ((⟪p0, p0⟫ : ℂ) - (⟪p1, p1⟫ : ℂ) +
          2 * Complex.I * (⟪p0, p1⟫ : ℂ)))).re =
        (1 / 2 : ℝ) * ⟪p0, p0⟫ - (1 / 2 : ℝ) * ⟪p1, p1⟫ := by
    have hhalf_re : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
    have hhalf_im : ((1 / 2 : ℂ)).im = 0 := by norm_num
    simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, hhalf_re, hhalf_im]
    ring
  rw [Complex.add_re, hkin, re_finset_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp_arg :
      -(c : ℂ) * ((⟪α k, q0⟫ : ℂ) + Complex.I * (⟪α k, q1⟫ : ℂ)) =
        ((-c * ⟪α k, q0⟫ : ℝ) : ℂ) + ((-c * ⟪α k, q1⟫ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hexp_arg, Complex.exp_add_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_re, Complex.exp_ofReal_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  have hcos : Real.cos (-c * ⟪α k, q1⟫) = Real.cos (c * ⟪α k, q1⟫) := by
    rw [show -c * ⟪α k, q1⟫ = -(c * ⟪α k, q1⟫) by ring, Real.cos_neg]
  rw [hcos]
  ring

/-- Complexified ATFT Hamiltonian density with exponent factor $c = 1$ (`\eqref{eq:H_0}`). -/
noncomputable def complexifiedUnitHamiltonianDensity {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α : ι → V) (n : ι → ℝ) (z : (V × V) × (V × V)) : ℝ :=
  complexifiedScaledHamiltonianDensity 1 α n z

/-- Expansion of `complexifiedUnitHamiltonianDensity` (`\eqref{eq:H_0}`). -/
theorem complexifiedUnitHamiltonianDensity_eq {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α : ι → V) (n : ι → ℝ) (q0 p0 q1 p1 : V) :
    complexifiedUnitHamiltonianDensity α n ((q0, p0), (q1, p1)) =
      (1 / 2 : ℝ) * ⟪p0, p0⟫ - (1 / 2 : ℝ) * ⟪p1, p1⟫ +
        ∑ k : ι, n k * Real.exp (-⟪α k, q0⟫) * Real.cos (⟪α k, q1⟫) := by
  unfold complexifiedUnitHamiltonianDensity
  rw [complexifiedScaledHamiltonianDensity_eq]
  simp

/-- Complexified ATFT Hamiltonian density with exponent factor $c = 2$ (matching Section 4). -/
noncomputable def complexifiedHamiltonianDensity {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α : ι → V) (n : ι → ℝ) (z : (V × V) × (V × V)) : ℝ :=
  complexifiedScaledHamiltonianDensity 2 α n z

/-- Expansion of `complexifiedHamiltonianDensity` ($c = 2$). -/
theorem complexifiedHamiltonianDensity_eq {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α : ι → V) (n : ι → ℝ) (q0 p0 q1 p1 : V) :
    complexifiedHamiltonianDensity α n ((q0, p0), (q1, p1)) =
      (1 / 2 : ℝ) * ⟪p0, p0⟫ - (1 / 2 : ℝ) * ⟪p1, p1⟫ +
        ∑ k : ι, n k * Real.exp (-2 * ⟪α k, q0⟫) * Real.cos (2 * ⟪α k, q1⟫) := by
  unfold complexifiedHamiltonianDensity
  exact complexifiedScaledHamiltonianDensity_eq 2 α n q0 p0 q1 p1

/-- Complexified symplectic form $\omega^{\mathbb{C}} = (d\mathbf{p}^0 \wedge d\mathbf{q}^0) -
(d\mathbf{p}^1 \wedge d\mathbf{q}^1)$ (`\eqref{eq:ome_0}`) constructed via
`TauCeti.SymplecticForm.twistedProd`. -/
noncomputable def complexifiedSymplecticForm
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    TauCeti.SymplecticForm ((V × V) × (V × V)) :=
  (atftSymplecticForm V).twistedProd (atftSymplecticForm V)

/-- Evaluation of `complexifiedSymplecticForm` (`\eqref{eq:ome_0}`). -/
@[simp]
theorem complexifiedSymplecticForm_apply
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u w : (V × V) × (V × V)) :
    complexifiedSymplecticForm V u w =
      (⟪u.1.1, w.1.2⟫ - ⟪u.1.2, w.1.1⟫) - (⟪u.2.1, w.2.2⟫ - ⟪u.2.2, w.2.1⟫) := by
  unfold complexifiedSymplecticForm
  rw [TauCeti.SymplecticForm.twistedProd_apply, atftSymplecticForm_apply, atftSymplecticForm_apply]

/-- Real part coordinate $q_k^0$ on the complexified phase space. -/
noncomputable def coordQ0 {d : ℕ} (k : Fin d)
    (z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ :=
  z.1.1 k

/-- Real part momentum coordinate $p_k^0$ on the complexified phase space. -/
noncomputable def coordP0 {d : ℕ} (k : Fin d)
    (z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ :=
  z.1.2 k

/-- Imaginary part coordinate $q_k^1$ on the complexified phase space. -/
noncomputable def coordQ1 {d : ℕ} (k : Fin d)
    (z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ :=
  z.2.1 k

/-- Imaginary part momentum coordinate $p_k^1$ on the complexified phase space. -/
noncomputable def coordP1 {d : ℕ} (k : Fin d)
    (z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℝ :=
  z.2.2 k

private theorem coordQ0_eq_symplectic {d : ℕ} (k : Fin d)
    (z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    coordQ0 k z =
      complexifiedSymplecticForm (EuclideanSpace ℝ (Fin d))
        ((0, -EuclideanSpace.single k 1), (0, 0)) z := by
  unfold coordQ0
  simp [EuclideanSpace.inner_single_left]

private theorem coordP0_eq_symplectic {d : ℕ} (k : Fin d)
    (z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    coordP0 k z =
      complexifiedSymplecticForm (EuclideanSpace ℝ (Fin d))
        ((EuclideanSpace.single k 1, 0), (0, 0)) z := by
  unfold coordP0
  simp [EuclideanSpace.inner_single_left]

private theorem coordQ1_eq_symplectic {d : ℕ} (k : Fin d)
    (z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    coordQ1 k z =
      complexifiedSymplecticForm (EuclideanSpace ℝ (Fin d))
        ((0, 0), (0, EuclideanSpace.single k 1)) z := by
  unfold coordQ1
  simp [EuclideanSpace.inner_single_left]

private theorem coordP1_eq_symplectic {d : ℕ} (k : Fin d)
    (z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    coordP1 k z =
      complexifiedSymplecticForm (EuclideanSpace ℝ (Fin d))
        ((0, 0), (-EuclideanSpace.single k 1, 0)) z := by
  unfold coordP1
  simp [EuclideanSpace.inner_single_left]

/-- Complexified canonical Poisson bracket $\{q_k^0, p_j^0\}_{\omega^{\mathbb{C}}} = \delta_{kj}$
(`\eqref{eq:qp-pb}`). -/
@[simp]
theorem poissonBracket_coordQ0_coordP0 {d : ℕ} (k j : Fin d)
    (z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (complexifiedSymplecticForm (EuclideanSpace ℝ (Fin d))).poissonBracket
      (coordQ0 k) (coordP0 j) z = if k = j then 1 else 0 := by
  have hq : coordQ0 k = fun y ↦ complexifiedSymplecticForm (EuclideanSpace ℝ (Fin d))
      ((0, -EuclideanSpace.single k 1), (0, 0)) y := funext (coordQ0_eq_symplectic k)
  have hp : coordP0 j = fun y ↦ complexifiedSymplecticForm (EuclideanSpace ℝ (Fin d))
      ((EuclideanSpace.single j 1, 0), (0, 0)) y := funext (coordP0_eq_symplectic j)
  rw [hq, hp, TauCeti.SymplecticForm.poissonBracket_def,
    TauCeti.SymplecticForm.hamiltonianVectorField_apply_left,
    TauCeti.SymplecticForm.hamiltonianVectorField_apply_left,
    complexifiedSymplecticForm_apply]
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm]

/-- Complexified canonical Poisson bracket $\{q_k^1, p_j^1\}_{\omega^{\mathbb{C}}} = -\delta_{kj}$
(`\eqref{eq:qp-pb}`). -/
@[simp]
theorem poissonBracket_coordQ1_coordP1 {d : ℕ} (k j : Fin d)
    (z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (complexifiedSymplecticForm (EuclideanSpace ℝ (Fin d))).poissonBracket
      (coordQ1 k) (coordP1 j) z = if k = j then -1 else 0 := by
  have hq : coordQ1 k = fun y ↦ complexifiedSymplecticForm (EuclideanSpace ℝ (Fin d))
      ((0, 0), (0, EuclideanSpace.single k 1)) y := funext (coordQ1_eq_symplectic k)
  have hp : coordP1 j = fun y ↦ complexifiedSymplecticForm (EuclideanSpace ℝ (Fin d))
      ((0, 0), (-EuclideanSpace.single j 1, 0)) y := funext (coordP1_eq_symplectic j)
  rw [hq, hp, TauCeti.SymplecticForm.poissonBracket_def,
    TauCeti.SymplecticForm.hamiltonianVectorField_apply_left,
    TauCeti.SymplecticForm.hamiltonianVectorField_apply_left,
    complexifiedSymplecticForm_apply]
  simp only [EuclideanSpace.inner_single_left, PiLp.single_apply, inner_zero_right, inner_neg_right]
  by_cases h : k = j <;> simp [h]

/-- Vanishing mixed Poisson bracket $\{q_k^0, p_j^1\}_{\omega^{\mathbb{C}}} = 0$
(`\eqref{eq:qp-pb}`). -/
@[simp]
theorem poissonBracket_coordQ0_coordP1 {d : ℕ} (k j : Fin d)
    (z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (complexifiedSymplecticForm (EuclideanSpace ℝ (Fin d))).poissonBracket
      (coordQ0 k) (coordP1 j) z = 0 := by
  have hq : coordQ0 k = fun y ↦ complexifiedSymplecticForm (EuclideanSpace ℝ (Fin d))
      ((0, -EuclideanSpace.single k 1), (0, 0)) y := funext (coordQ0_eq_symplectic k)
  have hp : coordP1 j = fun y ↦ complexifiedSymplecticForm (EuclideanSpace ℝ (Fin d))
      ((0, 0), (-EuclideanSpace.single j 1, 0)) y := funext (coordP1_eq_symplectic j)
  rw [hq, hp, TauCeti.SymplecticForm.poissonBracket_def,
    TauCeti.SymplecticForm.hamiltonianVectorField_apply_left,
    TauCeti.SymplecticForm.hamiltonianVectorField_apply_left,
    complexifiedSymplecticForm_apply]
  simp

/-- Vanishing mixed Poisson bracket $\{q_k^1, p_j^0\}_{\omega^{\mathbb{C}}} = 0$
(`\eqref{eq:qp-pb}`). -/
@[simp]
theorem poissonBracket_coordQ1_coordP0 {d : ℕ} (k j : Fin d)
    (z : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    (complexifiedSymplecticForm (EuclideanSpace ℝ (Fin d))).poissonBracket
      (coordQ1 k) (coordP0 j) z = 0 := by
  have hq : coordQ1 k = fun y ↦ complexifiedSymplecticForm (EuclideanSpace ℝ (Fin d))
      ((0, 0), (0, EuclideanSpace.single k 1)) y := funext (coordQ1_eq_symplectic k)
  have hp : coordP0 j = fun y ↦ complexifiedSymplecticForm (EuclideanSpace ℝ (Fin d))
      ((EuclideanSpace.single j 1, 0), (0, 0)) y := funext (coordP0_eq_symplectic j)
  rw [hq, hp, TauCeti.SymplecticForm.poissonBracket_def,
    TauCeti.SymplecticForm.hamiltonianVectorField_apply_left,
    TauCeti.SymplecticForm.hamiltonianVectorField_apply_left,
    complexifiedSymplecticForm_apply]
  simp

/-! ### Phase-Space Involution $\mathcal{C}$, Dual Involution $\mathcal{C}^\#$, and RHF Subspace -/

/-- Phase-space involution $\mathcal{C}(\mathbf{q}, \mathbf{p}) = (C\mathbf{q}, C\mathbf{p})$
induced by a linear involution $C : V \to_{\mathbb{R}} V$ (`\eqref{eq:Cc}`). -/
def phaseInvolution {V : Type*} [AddCommGroup V] [Module ℝ V] (C : V →ₗ[ℝ] V) :
    (V × V) →ₗ[ℝ] (V × V) :=
  C.prodMap C

/-- $\mathcal{C}^2 = \mathrm{id}$ whenever $C^2 = \mathrm{id}$. -/
theorem phaseInvolution_invol {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : V →ₗ[ℝ] V) (hC : ∀ x : V, C (C x) = x) (qp : V × V) :
    phaseInvolution C (phaseInvolution C qp) = qp := by
  ext <;> simp [phaseInvolution, hC]

/-- Preservation of the canonical symplectic form $\omega_{\mathfrak{g}}(\mathcal{C}u,
\mathcal{C}w) = \omega_{\mathfrak{g}}(u, w)$ (`\eqref{eq:Cc}`(2)) when $C$ is orthogonal
(`⟪C x, C y⟫ = ⟪x, y⟫`). -/
theorem atftSymplecticForm_phaseInvolution
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (C : V →ₗ[ℝ] V) (horth : ∀ x y : V, ⟪C x, C y⟫ = ⟪x, y⟫) (u w : V × V) :
    atftSymplecticForm V (phaseInvolution C u) (phaseInvolution C w) =
      atftSymplecticForm V u w := by
  simp [phaseInvolution, atftSymplecticForm_apply, horth]

/-- Invariance of the ATFT Hamiltonian density $\mathcal{H}_{\mathfrak{g}}(\mathcal{C}(\mathbf{q}),
\mathcal{C}(\mathbf{p})) = \mathcal{H}_{\mathfrak{g}}(\mathbf{q}, \mathbf{p})$
(`\eqref{eq:Cc}`(3), `\eqref{eq:*1}`) when $C$ is an orthogonal involution permuting the admissible
roots via $\sigma \in \mathrm{Perm}(\iota)$ with $n_{\sigma(k)} = n_k$. -/
theorem atftRawHamiltonianDensity_phaseInvolution {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α : ι → V) (n : ι → ℝ) (C : V →ₗ[ℝ] V)
    (hC : ∀ x : V, C (C x) = x)
    (horth : ∀ x y : V, ⟪C x, C y⟫ = ⟪x, y⟫)
    (σ : Equiv.Perm ι) (hroot : ∀ k : ι, C (α k) = α (σ k))
    (hmark : ∀ k : ι, n (σ k) = n k) (q p : V) :
    atftRawHamiltonianDensity α n (phaseInvolution C (q, p)) =
      atftRawHamiltonianDensity α n (q, p) := by
  simp only [phaseInvolution, LinearMap.prodMap_apply, atftRawHamiltonianDensity_def, horth]
  congr 1
  have hcongr : ∑ k : ι, n k * Real.exp (-2 * ⟪α k, C q⟫) =
      ∑ k : ι, n (σ k) * Real.exp (-2 * ⟪α (σ k), q⟫) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hadj : ⟪α k, C q⟫ = ⟪α (σ k), q⟫ := by
      rw [← horth (α k) (C q), hroot, hC]
    rw [hadj, hmark]
  rw [hcongr]
  exact Equiv.sum_comp σ fun k ↦ n k * Real.exp (-2 * ⟪α k, q⟫)

/-- Plus-eigenspace $\mathbb{E}_+ = \ker(C - \mathrm{id})$ of an involution $C$
(`\eqref{eq:*3}`). -/
def rhfEigenspacePlus {V : Type*} [AddCommGroup V] [Module ℝ V] (C : V →ₗ[ℝ] V) :
    Submodule ℝ V :=
  LinearMap.ker (C - LinearMap.id)

/-- Minus-eigenspace $\mathbb{E}_- = \ker(C + \mathrm{id})$ of an involution $C$
(`\eqref{eq:*3}`). -/
def rhfEigenspaceMinus {V : Type*} [AddCommGroup V] [Module ℝ V] (C : V →ₗ[ℝ] V) :
    Submodule ℝ V :=
  LinearMap.ker (C + LinearMap.id)

/-- Averaged root $\beta_j = \frac{1}{2}(\alpha_j + \mathcal{C}^\#(\alpha_j))$
(`\eqref{eq:*2}`). -/
noncomputable def rhfAvgRoot {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : V →ₗ[ℝ] V) (α : V) : V :=
  (1 / 2 : ℝ) • (α + C α)

/-- Unfolding lemma for `rhfAvgRoot`. -/
theorem rhfAvgRoot_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : V →ₗ[ℝ] V) (α : V) :
    rhfAvgRoot C α = (1 / 2 : ℝ) • (α + C α) := by
  unfold rhfAvgRoot
  rfl

/-- Anti-averaged root $\gamma_j = \frac{1}{2}(\alpha_j - \mathcal{C}^\#(\alpha_j))$
(`\eqref{eq:*4}`). -/
noncomputable def rhfAntiAvgRoot {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : V →ₗ[ℝ] V) (α : V) : V :=
  (1 / 2 : ℝ) • (α - C α)

/-- Unfolding lemma for `rhfAntiAvgRoot`. -/
theorem rhfAntiAvgRoot_def {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : V →ₗ[ℝ] V) (α : V) :
    rhfAntiAvgRoot C α = (1 / 2 : ℝ) • (α - C α) := by
  unfold rhfAntiAvgRoot
  rfl

/-- Direct-sum decomposition $\mathbb{E} = \mathbb{E}_+ \oplus \mathbb{E}_-$
(`x = x^+ + x^-`, `\eqref{eq:*3}`) for any linear involution $C^2 = \mathrm{id}$. -/
theorem rhf_pos_neg_decomp {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : V →ₗ[ℝ] V) (hC : ∀ x : V, C (C x) = x) (x : V) :
    x = rhfAvgRoot C x + rhfAntiAvgRoot C x ∧
      rhfAvgRoot C x ∈ rhfEigenspacePlus C ∧
      rhfAntiAvgRoot C x ∈ rhfEigenspaceMinus C := by
  refine ⟨?_, ?_, ?_⟩
  · unfold rhfAvgRoot rhfAntiAvgRoot
    module
  · rw [rhfEigenspacePlus, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    unfold rhfAvgRoot
    rw [map_smul, map_add, hC, add_comm]
  · rw [rhfEigenspaceMinus, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
      add_eq_zero_iff_eq_neg]
    unfold rhfAntiAvgRoot
    rw [map_smul, map_sub, hC, ← smul_neg, neg_sub]

/-- Orthogonality $\langle \mathbf{q}^+, \mathbf{q}^-\rangle = 0$ of the eigenspace splitting
$\mathbb{E} = \mathbb{E}_+ \oplus \mathbb{E}_-$ (`\eqref{eq:*3}`) when $C$ is orthogonal. -/
theorem inner_rhfPlus_rhfMinus_eq_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (C : V →ₗ[ℝ] V) (horth : ∀ x y : V, ⟪C x, C y⟫ = ⟪x, y⟫)
    {u w : V} (hu : u ∈ rhfEigenspacePlus C) (hw : w ∈ rhfEigenspaceMinus C) :
    ⟪u, w⟫ = 0 := by
  rw [rhfEigenspacePlus, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero] at hu
  rw [rhfEigenspaceMinus, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg] at hw
  have h1 : ⟪u, w⟫ = -⟪u, w⟫ := by
    calc ⟪u, w⟫ = ⟪C u, C w⟫ := (horth u w).symm
      _ = ⟪u, -w⟫ := by rw [hu, hw]
      _ = -⟪u, w⟫ := inner_neg_right u w
  linarith

/-- Membership predicate for the $\tilde{\mathcal{C}}$-invariant real Hamiltonian form (RHF)
subspace $\mathcal{M}_+^{\mathbb{C}} = \mathcal{M}_0 \oplus i\mathcal{M}_1$
(`\eqref{eq:M-c}`): $\mathbf{q}^0, \mathbf{p}^0 \in \mathbb{E}_+$ and
$\mathbf{q}^1, \mathbf{p}^1 \in \mathbb{E}_-$. -/
def IsInRHFSubspace {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : V →ₗ[ℝ] V) (z : (V × V) × (V × V)) : Prop :=
  C z.1.1 = z.1.1 ∧ C z.1.2 = z.1.2 ∧ C z.2.1 = -z.2.1 ∧ C z.2.2 = -z.2.2

/-- Characterization of `IsInRHFSubspace`. -/
theorem isInRHFSubspace_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (C : V →ₗ[ℝ] V) (z : (V × V) × (V × V)) :
    IsInRHFSubspace C z ↔
      C z.1.1 = z.1.1 ∧ C z.1.2 = z.1.2 ∧ C z.2.1 = -z.2.1 ∧ C z.2.2 = -z.2.2 := by
  unfold IsInRHFSubspace
  rfl

/-- Pairing of $\alpha$ with a $+1$-eigenvector $\mathbf{q}^+ \in \mathbb{E}_+$ reduces to its
averaged root $\beta = \frac{1}{2}(\alpha + \mathcal{C}^\#(\alpha))$ (`\eqref{eq:*2}`). -/
theorem inner_rhfAvgRoot_of_fixed
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (C : V →ₗ[ℝ] V) (hsym : ∀ x y : V, ⟪C x, y⟫ = ⟪x, C y⟫)
    (α q : V) (hq : C q = q) :
    ⟪rhfAvgRoot C α, q⟫ = ⟪α, q⟫ := by
  unfold rhfAvgRoot
  rw [real_inner_smul_left, inner_add_left, hsym, hq]
  ring

/-- Pairing of $\alpha$ with a $-1$-eigenvector $\mathbf{q}^- \in \mathbb{E}_-$ reduces to its
anti-averaged root $\gamma = \frac{1}{2}(\alpha - \mathcal{C}^\#(\alpha))$ (`\eqref{eq:*4}`). -/
theorem inner_rhfAntiAvgRoot_of_neg
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (C : V →ₗ[ℝ] V) (hsym : ∀ x y : V, ⟪C x, y⟫ = ⟪x, C y⟫)
    (α q : V) (hq : C q = -q) :
    ⟪rhfAntiAvgRoot C α, q⟫ = ⟪α, q⟫ := by
  unfold rhfAntiAvgRoot
  rw [real_inner_smul_left, inner_sub_left, hsym, hq, inner_neg_right]
  ring

/-- General RHF Hamiltonian density on $\mathcal{M}_+^{\mathbb{C}}$ (`\eqref{eq:M-c}`,
`\eqref{eq:*2}`, `\eqref{eq:*4}`):
$$\mathcal{H}^{\mathbb{R}}(\mathbf{q}^+, \mathbf{p}^+, \mathbf{q}^-, \mathbf{p}^-) =
\frac{1}{2}\langle \mathbf{p}^+, \mathbf{p}^+\rangle -
\frac{1}{2}\langle \mathbf{p}^-, \mathbf{p}^-\rangle +
\sum_k n_k e^{-2\langle \beta_k, \mathbf{q}^+\rangle}
\cos(2\langle \gamma_k, \mathbf{q}^-\rangle).$$ -/
theorem complexifiedHamiltonianDensity_on_rhfSubspace {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α : ι → V) (n : ι → ℝ) (C : V →ₗ[ℝ] V)
    (hsym : ∀ x y : V, ⟪C x, y⟫ = ⟪x, C y⟫)
    (qPlus pPlus qMinus pMinus : V)
    (hrhf : IsInRHFSubspace C ((qPlus, pPlus), (qMinus, pMinus))) :
    complexifiedHamiltonianDensity α n ((qPlus, pPlus), (qMinus, pMinus)) =
      (1 / 2 : ℝ) * ⟪pPlus, pPlus⟫ - (1 / 2 : ℝ) * ⟪pMinus, pMinus⟫ +
        ∑ k : ι, n k * Real.exp (-2 * ⟪rhfAvgRoot C (α k), qPlus⟫) *
          Real.cos (2 * ⟪rhfAntiAvgRoot C (α k), qMinus⟫) := by
  rw [complexifiedHamiltonianDensity_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_rhfAvgRoot_of_fixed C hsym (α k) qPlus hrhf.1,
    inner_rhfAntiAvgRoot_of_neg C hsym (α k) qMinus hrhf.2.2.1]

/-- Restricting the general RHF Hamiltonian density to $\mathbb{E}_+$ (setting
$\mathbf{q}^- = 0, \mathbf{p}^- = 0$) yields the unshifted real ATFT Hamiltonian density
(`atftRawHamiltonianDensity`) for the averaged root system $\{\beta_k\}$ (`\eqref{eq:*2}`). -/
theorem complexifiedHamiltonianDensity_restrict_plus {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α : ι → V) (n : ι → ℝ) (C : V →ₗ[ℝ] V)
    (hsym : ∀ x y : V, ⟪C x, y⟫ = ⟪x, C y⟫)
    (qPlus pPlus : V) (hq : C qPlus = qPlus) (hp : C pPlus = pPlus) :
    complexifiedHamiltonianDensity α n ((qPlus, pPlus), (0, 0)) =
      atftRawHamiltonianDensity (fun k ↦ rhfAvgRoot C (α k)) n (qPlus, pPlus) := by
  have hrhf : IsInRHFSubspace C ((qPlus, pPlus), (0, 0)) :=
    ⟨hq, hp, by simp, by simp⟩
  rw [complexifiedHamiltonianDensity_on_rhfSubspace α n C hsym qPlus pPlus 0 0 hrhf,
    atftRawHamiltonianDensity_def]
  simp

end Papers.arxiv_2401_18027
