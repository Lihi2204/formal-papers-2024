module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir S. Gerdjikov, Georgi G. Grahovski,
   "On affine Toda field theories related to ${\bf D}_r$ algebras and their real Hamiltonian
   forms", arXiv:2401.18027 (v1), https://arxiv.org/abs/2401.18027, DOI:
   https://doi.org/10.1088/1742-6596/2719/1/012004. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.StandardCompatible
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Basic

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Algebra.BigOperators.Fin

/-!
# Affine Toda Field Theories: Canonical Hamiltonians, Symplectic Form, and Kac Marks

Formalizes the affine Toda field theory (ATFT) Hamiltonian densities, Lax pair zero-curvature
relations, symplectic structure, canonical Poisson brackets, admissible root systems, Kac marks,
and fundamental weights from Sections 1–2 and Section 4 of `arXiv:2401.18027v1`.

## Main declarations

- `Papers.arxiv_2401_18027.atftHamiltonianDensity`: canonical ATFT Hamiltonian density
  $\mathcal{H}_{\mathfrak{g}}(\mathbf{q}, \mathbf{p})$ (`\eqref{eq:H-g}`).
- `Papers.arxiv_2401_18027.atftForceField`: exponential Toda potential gradient
  $\sum_{j=0}^r n_j e^{-2\langle \alpha_j, \mathbf{q}\rangle}\alpha_j$ (`\eqref{eq:ATFT}`).
- `Papers.arxiv_2401_18027.atftLaxJ0`, `Papers.arxiv_2401_18027.atftLaxI`: Lax pair
  potentials $J_0$ and $I(\mathbf{q})$ (`\eqref{eq:2.1}`–`\eqref{eq:2.2}`) and their commutator.
- `Papers.arxiv_2401_18027.atftSymplecticForm`: canonical symplectic form
  $\omega_{\mathfrak{g}}$ (`\eqref{eq:ome-g}`) on $V \times V$ via `TauCeti.stdSymplecticForm`.
- `Papers.arxiv_2401_18027.poissonBracket_coordQ_coordP`: canonical Poisson bracket
  $\{q_k, p_j\} = \delta_{kj}$ (`\eqref{eq:ATFT-PB}`).
- `Papers.arxiv_2401_18027.dAffineRoot`, `Papers.arxiv_2401_18027.dAffineMark`: admissible
  roots and Kac marks of $\mathbf{D}_{r+1}^{(1)}$.
- `Papers.arxiv_2401_18027.dFundamentalWeight`: fundamental weights $\omega_1, \dots,
  \omega_{r+1}$ of $\mathbf{D}_{r+1}$ and duality pairing $\langle \omega_i, \alpha_j\rangle =
  \delta_{ij}$.
- `Papers.arxiv_2401_18027.bAffineRoot`, `Papers.arxiv_2401_18027.bAffineMark`: admissible
  roots and Kac marks of $\mathbf{B}_r^{(1)}$.
- `Papers.arxiv_2401_18027.dAffineHamiltonianDensity_eq`,
  `Papers.arxiv_2401_18027.bAffineHamiltonianDensity_eq`: explicit coordinate expansions
  (`\eqref{eq:Ham-Dr}`, `\eqref{eq:Ham-D4}`, `\eqref{eq:Ham-Br}`, `\eqref{eq:Ham-B3}`).

## Source correspondence

- `main.tex` lines 149–221.
- `main.tex` lines 325–349, lines 495–497, lines 633–636,
  and lines 668–671.
-/

public section

namespace Papers.arxiv_2401_18027

open scoped RealInnerProductSpace

/-! ### General Affine Toda Hamiltonian, Force Field, and Lax Pair Algebra -/

/-- Canonical ATFT Hamiltonian density
$\mathcal{H}(\mathbf{q}, \mathbf{p}) = \frac{1}{2}\langle \mathbf{p}, \mathbf{p}\rangle +
\sum_{k=0}^r n_k \left(e^{-c\langle \alpha_k, \mathbf{q}\rangle} - 1\right)$
for a finite family of admissible roots $\alpha_k \in V$, Kac marks $n_k \in \mathbb{R}$, and
coupling scale $c \in \mathbb{R}$ ($c = 1$ in `\eqref{eq:H-g}`, $c = 2$ in Section 4). -/
noncomputable def atftScaledHamiltonianDensity {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : ℝ) (α : ι → V) (n : ι → ℝ) (qp : V × V) : ℝ :=
  (1 / 2 : ℝ) * ⟪qp.2, qp.2⟫ + ∑ k : ι, n k * (Real.exp (-c * ⟪α k, qp.1⟫) - 1)

/-- Definition unfolding lemma for `atftScaledHamiltonianDensity`. -/
theorem atftScaledHamiltonianDensity_def {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : ℝ) (α : ι → V) (n : ι → ℝ) (q p : V) :
    atftScaledHamiltonianDensity c α n (q, p) =
      (1 / 2 : ℝ) * ⟪p, p⟫ + ∑ k : ι, n k * (Real.exp (-c * ⟪α k, q⟫) - 1) := by
  unfold atftScaledHamiltonianDensity
  rfl

/-- Canonical ATFT Hamiltonian density with standard exponent factor $c = 2$ (`\eqref{eq:ATFT}`,
`\eqref{eq:Ham-Dr}`). -/
noncomputable def atftHamiltonianDensity {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α : ι → V) (n : ι → ℝ) (qp : V × V) : ℝ :=
  atftScaledHamiltonianDensity 2 α n qp

/-- Definition unfolding lemma for `atftHamiltonianDensity`. -/
theorem atftHamiltonianDensity_def {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α : ι → V) (n : ι → ℝ) (q p : V) :
    atftHamiltonianDensity α n (q, p) =
      (1 / 2 : ℝ) * ⟪p, p⟫ + ∑ k : ι, n k * (Real.exp (-2 * ⟪α k, q⟫) - 1) := by
  unfold atftHamiltonianDensity atftScaledHamiltonianDensity
  rfl

/-- Unshifted ATFT Hamiltonian density
$\frac{1}{2}\langle \mathbf{p}, \mathbf{p}\rangle +
\sum_{k=0}^r n_k e^{-2\langle \alpha_k, \mathbf{q}\rangle}$
appearing in the expanded coordinate formulas (`\eqref{eq:Ham-Dr}`, `\eqref{eq:Ham-Br}`). -/
noncomputable def atftRawHamiltonianDensity {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α : ι → V) (n : ι → ℝ) (qp : V × V) : ℝ :=
  (1 / 2 : ℝ) * ⟪qp.2, qp.2⟫ + ∑ k : ι, n k * Real.exp (-2 * ⟪α k, qp.1⟫)

/-- Definition unfolding lemma for `atftRawHamiltonianDensity`. -/
theorem atftRawHamiltonianDensity_def {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α : ι → V) (n : ι → ℝ) (q p : V) :
    atftRawHamiltonianDensity α n (q, p) =
      (1 / 2 : ℝ) * ⟪p, p⟫ + ∑ k : ι, n k * Real.exp (-2 * ⟪α k, q⟫) := by
  unfold atftRawHamiltonianDensity
  rfl

/-- Difference between `atftHamiltonianDensity` and `atftRawHamiltonianDensity` is the
constant sum of Kac marks $-\sum_k n_k$. -/
theorem atftHamiltonianDensity_eq_raw_sub_sum {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α : ι → V) (n : ι → ℝ) (q p : V) :
    atftHamiltonianDensity α n (q, p) =
      atftRawHamiltonianDensity α n (q, p) - ∑ k : ι, n k := by
  simp only [atftHamiltonianDensity_def, atftRawHamiltonianDensity_def, mul_sub, mul_one,
    Finset.sum_sub_distrib]
  ring

/-- Right-hand side $\sum_{j=0}^r n_j e^{-2\langle \alpha_j, \mathbf{q}\rangle} \alpha_j$
of the 2D affine Toda equations of motion $\partial_x \partial_t \mathbf{q} = \dots$
(`\eqref{eq:ATFT}`). -/
noncomputable def atftForceField {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α : ι → V) (n : ι → ℝ) (q : V) : V :=
  ∑ j : ι, (n j * Real.exp (-2 * ⟪α j, q⟫)) • α j

/-- Definition unfolding lemma for `atftForceField`. -/
theorem atftForceField_def {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α : ι → V) (n : ι → ℝ) (q : V) :
    atftForceField α n q = ∑ j : ι, (n j * Real.exp (-2 * ⟪α j, q⟫)) • α j := by
  unfold atftForceField
  rfl

/-- When the roots and marks satisfy the null-root relation $\sum_{j=0}^r n_j \alpha_j = 0$
(`\eqref{eq:n_k}`), the origin $\mathbf{q} = 0$ is an equilibrium of `atftForceField`. -/
theorem atftForceField_zero_of_sum_smul_eq_zero {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {α : ι → V} {n : ι → ℝ} (hnull : ∑ j : ι, n j • α j = 0) :
    atftForceField α n 0 = 0 := by
  simp [atftForceField_def, hnull]

/-- Lax operator constant potential $J_0 = \sum_{\alpha \in \pi} E_\alpha$ (`\eqref{eq:2.2}`). -/
def atftLaxJ0 {ι : Type*} [Fintype ι] {𝔤 : Type*} [AddCommGroup 𝔤] (E_pos : ι → 𝔤) : 𝔤 :=
  ∑ j : ι, E_pos j

/-- Lax operator field potential $I(\mathbf{q}) = \sum_{\alpha \in \pi}
e^{-\langle \alpha, \mathbf{q}\rangle} E_{-\alpha}$ (`\eqref{eq:2.2}`). -/
noncomputable def atftLaxI {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤]
    (α : ι → V) (E_neg : ι → 𝔤) (q : V) : 𝔤 :=
  ∑ j : ι, Real.exp (-⟪α j, q⟫) • E_neg j

/-- Zero-curvature commutator identity $[J_0, I(\mathbf{q})] =
\sum_{j} e^{-\langle \alpha_j, \mathbf{q}\rangle} H_j$ for the ATFT Lax pair
(`\eqref{eq:2.1}`–`\eqref{eq:2.2}`) when $[E_{\alpha_i}, E_{-\alpha_j}] = \delta_{ij} H_i$. -/
theorem bracket_atftLaxJ0_atftLaxI {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (α : ι → V) (E_pos E_neg H : ι → 𝔤)
    (hbr : ∀ i j : ι, ⁅E_pos i, E_neg j⁆ = if i = j then H i else 0) (q : V) :
    ⁅atftLaxJ0 E_pos, atftLaxI α E_neg q⁆ =
      ∑ j : ι, Real.exp (-⟪α j, q⟫) • H j := by
  unfold atftLaxJ0 atftLaxI
  rw [sum_lie]
  simp only [lie_sum, lie_smul, hbr]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Cartan-element action $[H_{\mathrm{cartan}}(u), I(\mathbf{q})] =
-\sum_j \langle \alpha_j, u\rangle e^{-\langle \alpha_j, \mathbf{q}\rangle} E_{-\alpha_j}$
appearing in the $\lambda^{-1}$ compatibility condition of `\eqref{eq:2.1}`. -/
theorem bracket_cartan_atftLaxI {ι : Type*} [Fintype ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (α : ι → V) (E_neg : ι → 𝔤) (hCartan : V → 𝔤)
    (hroot : ∀ (u : V) (j : ι), ⁅hCartan u, E_neg j⁆ = (-⟪α j, u⟫) • E_neg j)
    (u q : V) :
    ⁅hCartan u, atftLaxI α E_neg q⁆ =
      -∑ j : ι, (⟪α j, u⟫ * Real.exp (-⟪α j, q⟫)) • E_neg j := by
  unfold atftLaxI
  rw [lie_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lie_smul, hroot, smul_smul, ← neg_smul]
  congr 1
  ring

/-! ### Canonical Symplectic Form and Poisson Brackets -/

/-- Canonical fiber symplectic form $\omega_{\mathfrak{g}}((\delta \mathbf{q}_1,
\delta \mathbf{p}_1), (\delta \mathbf{q}_2, \delta \mathbf{p}_2)) =
\langle \delta \mathbf{q}_1, \delta \mathbf{p}_2\rangle -
\langle \delta \mathbf{p}_1, \delta \mathbf{q}_2\rangle$ (`\eqref{eq:ome-g}`). -/
noncomputable def atftSymplecticForm
    (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    TauCeti.SymplecticForm (V × V) :=
  TauCeti.stdSymplecticForm

/-- Evaluation of `atftSymplecticForm`. -/
@[simp]
theorem atftSymplecticForm_apply
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u w : V × V) :
    atftSymplecticForm V u w = ⟪u.1, w.2⟫ - ⟪u.2, w.1⟫ := by
  unfold atftSymplecticForm
  exact TauCeti.stdSymplecticForm_apply u w

/-- The $k$-th canonical coordinate functional $q_k(\mathbf{q}, \mathbf{p}) = \mathbf{q}_k$
on `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
noncomputable def coordQ {d : ℕ} (k : Fin d)
    (qp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  qp.1 k

/-- Evaluation of `coordQ`. -/
@[simp]
theorem coordQ_apply {d : ℕ} (k : Fin d)
    (q p : EuclideanSpace ℝ (Fin d)) :
    coordQ k (q, p) = q k := by
  unfold coordQ
  rfl

/-- The $j$-th canonical momentum functional $p_j(\mathbf{q}, \mathbf{p}) = \mathbf{p}_j$
on `EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
noncomputable def coordP {d : ℕ} (j : Fin d)
    (qp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  qp.2 j

/-- Evaluation of `coordP`. -/
@[simp]
theorem coordP_apply {d : ℕ} (j : Fin d)
    (q p : EuclideanSpace ℝ (Fin d)) :
    coordP j (q, p) = p j := by
  unfold coordP
  rfl

private theorem coordQ_eq_inner_single {d : ℕ} (k : Fin d)
    (qp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    coordQ k qp =
      atftSymplecticForm (EuclideanSpace ℝ (Fin d))
        (0, -EuclideanSpace.single k 1) qp := by
  unfold coordQ
  simp [EuclideanSpace.inner_single_left]

private theorem coordP_eq_inner_single {d : ℕ} (j : Fin d)
    (qp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    coordP j qp =
      atftSymplecticForm (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace.single j 1, 0) qp := by
  unfold coordP
  simp [EuclideanSpace.inner_single_left]

/-- Canonical Poisson bracket $\{q_k, p_j\} = \delta_{kj}$ (`\eqref{eq:ATFT-PB}`) computed
with respect to `atftSymplecticForm`. -/
@[simp]
theorem poissonBracket_coordQ_coordP {d : ℕ} (k j : Fin d)
    (qp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (atftSymplecticForm (EuclideanSpace ℝ (Fin d))).poissonBracket
        (coordQ k) (coordP j) qp = if k = j then 1 else 0 := by
  have hq : coordQ k = fun y ↦
      atftSymplecticForm (EuclideanSpace ℝ (Fin d)) (0, -EuclideanSpace.single k 1) y :=
    funext (coordQ_eq_inner_single k)
  have hp : coordP j = fun y ↦
      atftSymplecticForm (EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single j 1, 0) y :=
    funext (coordP_eq_inner_single j)
  rw [hq, hp, TauCeti.SymplecticForm.poissonBracket_def,
    TauCeti.SymplecticForm.hamiltonianVectorField_apply_left,
    TauCeti.SymplecticForm.hamiltonianVectorField_apply_left,
    atftSymplecticForm_apply]
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm]

/-- Canonical Poisson bracket $\{q_k, q_j\} = 0$. -/
@[simp]
theorem poissonBracket_coordQ_coordQ {d : ℕ} (k j : Fin d)
    (qp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (atftSymplecticForm (EuclideanSpace ℝ (Fin d))).poissonBracket
        (coordQ k) (coordQ j) qp = 0 := by
  have hq : ∀ i, coordQ i = fun y ↦
      atftSymplecticForm (EuclideanSpace ℝ (Fin d)) (0, -EuclideanSpace.single i 1) y :=
    fun i ↦ funext (coordQ_eq_inner_single i)
  rw [hq k, hq j, TauCeti.SymplecticForm.poissonBracket_def,
    TauCeti.SymplecticForm.hamiltonianVectorField_apply_left,
    TauCeti.SymplecticForm.hamiltonianVectorField_apply_left,
    atftSymplecticForm_apply]
  simp

/-- Canonical Poisson bracket $\{p_k, p_j\} = 0$. -/
@[simp]
theorem poissonBracket_coordP_coordP {d : ℕ} (k j : Fin d)
    (qp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (atftSymplecticForm (EuclideanSpace ℝ (Fin d))).poissonBracket
        (coordP k) (coordP j) qp = 0 := by
  have hp : ∀ i, coordP i = fun y ↦
      atftSymplecticForm (EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single i 1, 0) y :=
    fun i ↦ funext (coordP_eq_inner_single i)
  rw [hp k, hp j, TauCeti.SymplecticForm.poissonBracket_def,
    TauCeti.SymplecticForm.hamiltonianVectorField_apply_left,
    TauCeti.SymplecticForm.hamiltonianVectorField_apply_left,
    atftSymplecticForm_apply]
  simp

/-! ### Admissible Roots, Kac Marks, and Fundamental Weights for $\mathbf{D}_{r+1}^{(1)}$ -/

/-- Standard orthonormal basis vector $e_k$ ($0$-indexed via `k : Fin d`) of
$\mathbb{E}^d = \text{EuclideanSpace }\mathbb{R}\text{ (Fin }d\text{)}$. -/
noncomputable def stdBasisVec (d : ℕ) (k : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single k 1

/-- Coordinate evaluation of `stdBasisVec`. -/
@[simp]
theorem stdBasisVec_apply {d : ℕ} (k j : Fin d) :
    stdBasisVec d k j = if k = j then 1 else 0 := by
  unfold stdBasisVec
  simp [PiLp.single_apply, eq_comm]

/-- Inner product of any vector $\mathbf{q} \in \mathbb{E}^d$ with `stdBasisVec d k`
extracts its $k$-th coordinate $\mathbf{q}_k$. -/
@[simp]
theorem inner_stdBasisVec_left {d : ℕ} (k : Fin d) (q : EuclideanSpace ℝ (Fin d)) :
    ⟪stdBasisVec d k, q⟫ = q k := by
  unfold stdBasisVec
  simp [EuclideanSpace.inner_single_left]

/-- Inner product of `stdBasisVec d k` on the right with $\mathbf{q} \in \mathbb{E}^d$. -/
@[simp]
theorem inner_stdBasisVec_right {d : ℕ} (q : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ⟪q, stdBasisVec d k⟫ = q k := by
  unfold stdBasisVec
  simp [EuclideanSpace.inner_single_right]

/-- Orthonormality pairing $\langle e_j, e_k\rangle = \delta_{jk}$. -/
theorem inner_stdBasisVec_stdBasisVec {d : ℕ} (j k : Fin d) :
    ⟪stdBasisVec d j, stdBasisVec d k⟫ = if j = k then 1 else 0 := by
  rw [inner_stdBasisVec_left]
  unfold stdBasisVec
  simp [PiLp.single_apply]

/-- Admissible root system $\pi_{\mathbf{D}_{r+1}^{(1)}} = \{\alpha_0, \alpha_1, \dots,
\alpha_{r+1}\} \subset \mathbb{E}^{r+1}$ (`\label{eq:Dr-roots}`, with $r \ge 2$):
$\alpha_0 = -(e_1 + e_2)$, $\alpha_k = e_k - e_{k+1}$ for $1 \le k \le r$, and
$\alpha_{r+1} = e_r + e_{r+1}$. -/
noncomputable def dAffineRoot (r : ℕ) (hr : 2 ≤ r) (k : Fin (r + 2)) :
    EuclideanSpace ℝ (Fin (r + 1)) :=
  if hk0 : (k : ℕ) = 0 then
    -(stdBasisVec (r + 1) ⟨0, by omega⟩ + stdBasisVec (r + 1) ⟨1, by omega⟩)
  else if hkr : (k : ℕ) ≤ r then
    stdBasisVec (r + 1) ⟨(k : ℕ) - 1, by omega⟩ - stdBasisVec (r + 1) ⟨(k : ℕ), by omega⟩
  else
    stdBasisVec (r + 1) ⟨r - 1, by omega⟩ + stdBasisVec (r + 1) ⟨r, by omega⟩

/-- Evaluation of `dAffineRoot` at $k = 0$ (the affine minimal root $\alpha_0 = -(e_1 + e_2)$). -/
theorem dAffineRoot_zero (r : ℕ) (hr : 2 ≤ r) :
    dAffineRoot r hr ⟨0, by omega⟩ =
      -(stdBasisVec (r + 1) ⟨0, by omega⟩ + stdBasisVec (r + 1) ⟨1, by omega⟩) := by
  unfold dAffineRoot
  simp

/-- Evaluation of `dAffineRoot` at $1 \le k \le r$ ($\alpha_k = e_k - e_{k+1}$). -/
theorem dAffineRoot_of_pos_le (r : ℕ) (hr : 2 ≤ r) (k : Fin (r + 2))
    (hk1 : 1 ≤ (k : ℕ)) (hkr : (k : ℕ) ≤ r) :
    dAffineRoot r hr k =
      stdBasisVec (r + 1) ⟨(k : ℕ) - 1, by omega⟩ - stdBasisVec (r + 1) ⟨(k : ℕ), by omega⟩ := by
  have hk0 : (k : ℕ) ≠ 0 := by omega
  unfold dAffineRoot
  simp [hk0, hkr]

/-- Evaluation of `dAffineRoot` at $k = r + 1$ ($\alpha_{r+1} = e_r + e_{r+1}$). -/
@[simp]
theorem dAffineRoot_last (r : ℕ) (hr : 2 ≤ r) :
    dAffineRoot r hr ⟨r + 1, by omega⟩ =
      stdBasisVec (r + 1) ⟨r - 1, by omega⟩ + stdBasisVec (r + 1) ⟨r, by omega⟩ := by
  unfold dAffineRoot
  simp

/-- Kac marks $n_k$ for $\mathbf{D}_{r+1}^{(1)}$:
$n_0 = 1$, $n_1 = 1$, $n_2 = \dots = n_{r-1} = 2$, $n_r = n_{r+1} = 1$. -/
def dAffineMark (r : ℕ) (k : Fin (r + 2)) : ℝ :=
  if 2 ≤ (k : ℕ) ∧ (k : ℕ) ≤ r - 1 then 2 else 1

/-- Evaluation of `dAffineMark` at $k = 0$. -/
theorem dAffineMark_zero (r : ℕ) : dAffineMark r ⟨0, by omega⟩ = 1 := by
  unfold dAffineMark
  simp

/-- Evaluation of `dAffineMark` at $k = 1$. -/
theorem dAffineMark_one (r : ℕ) : dAffineMark r ⟨1, by omega⟩ = 1 := by
  unfold dAffineMark
  simp

/-- Evaluation of `dAffineMark` at $2 \le k \le r - 1$. -/
theorem dAffineMark_interior (r : ℕ) (k : Fin (r + 2))
    (hk2 : 2 ≤ (k : ℕ)) (hkr : (k : ℕ) ≤ r - 1) :
    dAffineMark r k = 2 := by
  unfold dAffineMark
  simp [hk2, hkr]

/-- Evaluation of `dAffineMark` at $k = r$ ($r \ge 1$). -/
@[simp]
theorem dAffineMark_penultimate (r : ℕ) (_hr : 1 ≤ r) : dAffineMark r ⟨r, by omega⟩ = 1 := by
  unfold dAffineMark
  have h : ¬ (2 ≤ r ∧ r ≤ r - 1) := by omega
  simp [h]

/-- Evaluation of `dAffineMark` at $k = r + 1$. -/
@[simp]
theorem dAffineMark_last (r : ℕ) : dAffineMark r ⟨r + 1, by omega⟩ = 1 := by
  unfold dAffineMark
  simp

/-- Comparison between `dAffineMark r` (in the paper's node ordering $0, 1, \dots, r+1$) and
`(TauCeti.AffineDynkinType.D (r + 1)).marks` (where the two left leaves are at indices `0` and
`r - 1` via `Equiv.swap 1 (r - 1)` when `3 ≤ r`). -/
theorem dAffineMark_eq_tauCeti_marks (r : ℕ) (hr : 3 ≤ r) (k : Fin (r + 2)) :
    dAffineMark r k =
      ((TauCeti.AffineDynkinType.D (r + 1)).marks
        (Fin.cast (TauCeti.AffineDynkinType.nodes_D (r + 1)).symm
          (Equiv.swap ⟨1, by omega⟩ ⟨r - 1, by omega⟩ k)) : ℝ) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 3 := ⟨r - 3, by omega⟩
  rw [TauCeti.AffineDynkinType.marks_D_apply]
  unfold dAffineMark
  push_cast
  by_cases h1 : k = ⟨1, by omega⟩
  · subst h1
    simp only [Equiv.swap_apply_left, Fin.val_cast]
    split_ifs <;> first | rfl | omega
  · by_cases hr1 : k = ⟨r' + 2, by omega⟩
    · subst hr1
      simp only [Equiv.swap_apply_right, Fin.val_cast]
      split_ifs <;> first | rfl | omega
    · have hswap : Equiv.swap ⟨1, by omega⟩ ⟨r' + 2, by omega⟩ k = k :=
        Equiv.swap_apply_of_ne_of_ne h1 hr1
      rw [hswap]
      simp only [Fin.val_cast]
      have hk1 : (k : ℕ) ≠ 1 := fun h ↦ h1 (Fin.ext h)
      have hkr : (k : ℕ) ≠ r' + 2 := fun h ↦ hr1 (Fin.ext h)
      split_ifs <;> first | rfl | omega

/-- Null-root relation $\sum_{k=0}^{r+1} n_k \alpha_k = 0$ (`\eqref{eq:n_k}`) for
$\mathbf{D}_{r+1}^{(1)}$ ($r \ge 3$). -/
theorem sum_dAffineMark_smul_dAffineRoot (r : ℕ) (hr : 3 ≤ r) :
    ∑ k : Fin (r + 2), dAffineMark r k • dAffineRoot r (by omega) k = 0 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 3 := ⟨r - 3, by omega⟩
  have hsplit : ∑ k : Fin (r' + 3 + 2), dAffineMark (r' + 3) k • dAffineRoot (r' + 3) (by omega) k =
      dAffineMark (r' + 3) ⟨0, by omega⟩ • dAffineRoot (r' + 3) (by omega) ⟨0, by omega⟩ +
      dAffineMark (r' + 3) ⟨1, by omega⟩ • dAffineRoot (r' + 3) (by omega) ⟨1, by omega⟩ +
      (∑ m : Fin (r' + 1),
        dAffineMark (r' + 3) ⟨(m : ℕ) + 2, by omega⟩ •
          dAffineRoot (r' + 3) (by omega) ⟨(m : ℕ) + 2, by omega⟩) +
      dAffineMark (r' + 3) ⟨r' + 3, by omega⟩ •
        dAffineRoot (r' + 3) (by omega) ⟨r' + 3, by omega⟩ +
      dAffineMark (r' + 3) ⟨r' + 3 + 1, by omega⟩ •
        dAffineRoot (r' + 3) (by omega) ⟨r' + 3 + 1, by omega⟩ := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hidx : ∑ m : Fin (r' + 1),
        dAffineMark (r' + 3) ((m.succ).succ.castSucc.castSucc) •
          dAffineRoot (r' + 3) (by omega) ((m.succ).succ.castSucc.castSucc) =
        ∑ m : Fin (r' + 1),
          dAffineMark (r' + 3) ⟨(m : ℕ) + 2, by omega⟩ •
            dAffineRoot (r' + 3) (by omega) ⟨(m : ℕ) + 2, by omega⟩ := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have heq : ((m.succ).succ.castSucc.castSucc : Fin (r' + 3 + 2)) =
          ⟨(m : ℕ) + 2, by omega⟩ :=
        Fin.ext (by simp)
      rw [heq]
    have hr_last : (Fin.last (r' + 3 + 1) : Fin (r' + 3 + 2)) = ⟨r' + 3 + 1, by omega⟩ := rfl
    have hr_pen : ((Fin.last (r' + 3)).castSucc : Fin (r' + 3 + 2)) = ⟨r' + 3, by omega⟩ := rfl
    have h0 : ((0 : Fin (r' + 3)).castSucc.castSucc : Fin (r' + 3 + 2)) = ⟨0, by omega⟩ := rfl
    have h1' : (((0 : Fin (r' + 2)).succ).castSucc.castSucc : Fin (r' + 3 + 2)) =
        ⟨1, by omega⟩ := rfl
    rw [hidx, hr_last, hr_pen, h0, h1']
    abel
  have htel : ∑ m : Fin (r' + 1),
      dAffineMark (r' + 3) ⟨(m : ℕ) + 2, by omega⟩ •
        dAffineRoot (r' + 3) (by omega) ⟨(m : ℕ) + 2, by omega⟩ =
      (2 : ℝ) • stdBasisVec (r' + 3 + 1) ⟨1, by omega⟩ -
        (2 : ℝ) • stdBasisVec (r' + 3 + 1) ⟨r' + 2, by omega⟩ := by
    let f : Fin (r' + 2) → EuclideanSpace ℝ (Fin (r' + 3 + 1)) := fun m ↦
      (2 : ℝ) • stdBasisVec (r' + 3 + 1) ⟨(m : ℕ) + 1, by omega⟩
    have hcongr : ∑ m : Fin (r' + 1),
        dAffineMark (r' + 3) ⟨(m : ℕ) + 2, by omega⟩ •
          dAffineRoot (r' + 3) (by omega) ⟨(m : ℕ) + 2, by omega⟩ =
        ∑ m : Fin (r' + 1), (f m.castSucc - f m.succ) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm := m.isLt
      rw [dAffineMark_interior (r' + 3) ⟨(m : ℕ) + 2, by omega⟩ (by simp) (by simp; omega),
        dAffineRoot_of_pos_le (r' + 3) (by omega) ⟨(m : ℕ) + 2, by omega⟩
          (by simp) (by simp)]
      have hsub1 : (⟨(m : ℕ) + 2 - 1, by omega⟩ : Fin (r' + 3 + 1)) =
          ⟨(m : ℕ) + 1, by omega⟩ := Fin.ext (by simp)
      have hsub2 : (⟨(m : ℕ) + 2, by omega⟩ : Fin (r' + 3 + 1)) =
          ⟨(m.succ : ℕ) + 1, by omega⟩ := Fin.ext (by simp)
      rw [hsub1, hsub2]
      dsimp only [f, Fin.val_castSucc]
      rw [smul_sub]
    rw [hcongr, Fin.sum_univ_castSucc_sub_succ]
    rfl
  rw [hsplit, htel, dAffineMark_zero, dAffineRoot_zero, dAffineMark_one,
    dAffineRoot_of_pos_le (r' + 3) (by omega) ⟨1, by omega⟩ (by simp) (by simp),
    dAffineMark_penultimate (r' + 3) (by omega),
    dAffineRoot_of_pos_le (r' + 3) (by omega) ⟨r' + 3, by omega⟩ (by simp) (by simp),
    dAffineMark_last, dAffineRoot_last]
  have hpen_idx : (⟨r' + 3 - 1, by omega⟩ : Fin (r' + 3 + 1)) = ⟨r' + 2, by omega⟩ :=
    Fin.ext (by simp)
  rw [hpen_idx]
  simp only [one_smul]
  module

/-- Fundamental weights $\omega_1, \dots, \omega_{r+1}$ of $\mathbf{D}_{r+1}$
(`main.tex:340-344`, $0$-indexed by `i : Fin (r + 1)`):
$\omega_k = e_1 + \dots + e_k$ for $1 \le k \le r - 1$,
$\omega_r = \frac{1}{2}(e_1 + \dots + e_r - e_{r+1})$, and
$\omega_{r+1} = \frac{1}{2}(e_1 + \dots + e_r + e_{r+1})$. -/
noncomputable def dFundamentalWeight (r : ℕ) (_hr : 2 ≤ r) (i : Fin (r + 1)) :
    EuclideanSpace ℝ (Fin (r + 1)) :=
  if hi : (i : ℕ) < r - 1 then
    ∑ j : Fin ((i : ℕ) + 1), stdBasisVec (r + 1) ⟨(j : ℕ), by omega⟩
  else if hir : (i : ℕ) = r - 1 then
    (1 / 2 : ℝ) •
      ((∑ j : Fin r, stdBasisVec (r + 1) ⟨(j : ℕ), by omega⟩) -
        stdBasisVec (r + 1) ⟨r, by omega⟩)
  else
    (1 / 2 : ℝ) •
      ((∑ j : Fin r, stdBasisVec (r + 1) ⟨(j : ℕ), by omega⟩) +
        stdBasisVec (r + 1) ⟨r, by omega⟩)

private theorem inner_sum_stdBasisVec_stdBasisVec {d : ℕ} (m : ℕ) (hm : m ≤ d) (k : Fin d) :
    ⟪∑ a : Fin m, stdBasisVec d ⟨(a : ℕ), by omega⟩, stdBasisVec d k⟫ =
      if (k : ℕ) < m then 1 else 0 := by
  rw [sum_inner]
  by_cases hk : (k : ℕ) < m
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨(k : ℕ), hk⟩]
    · rw [inner_stdBasisVec_stdBasisVec]
      simp
    · intro a _ ha
      rw [inner_stdBasisVec_stdBasisVec]
      have hne : (⟨(a : ℕ), by omega⟩ : Fin d) ≠ k := fun hfin ↦
        ha (Fin.ext (by simpa using congrArg Fin.val hfin))
      simp [hne]
    · intro hnotmem
      exact absurd (Finset.mem_univ _) hnotmem
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have halt : (a : ℕ) < m := a.isLt
    rw [inner_stdBasisVec_stdBasisVec]
    have hne : (⟨(a : ℕ), by omega⟩ : Fin d) ≠ k := fun hfin ↦ by
      have hval : (a : ℕ) = (k : ℕ) := by simpa using congrArg Fin.val hfin
      omega
    simp [hne]

private theorem inner_dFundamentalWeight_stdBasisVec (r : ℕ) (hr : 2 ≤ r)
    (i k : Fin (r + 1)) :
    ⟪dFundamentalWeight r hr i, stdBasisVec (r + 1) k⟫ =
      if (i : ℕ) < r - 1 then
        if (k : ℕ) ≤ (i : ℕ) then 1 else 0
      else if (i : ℕ) = r - 1 then
        if (k : ℕ) < r then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
      else
        (1 / 2 : ℝ) := by
  have hklt : (k : ℕ) < r + 1 := k.isLt
  unfold dFundamentalWeight
  by_cases hi : (i : ℕ) < r - 1
  · simp only [hi, ↓reduceDIte, ↓reduceIte]
    rw [inner_sum_stdBasisVec_stdBasisVec _ (by omega)]
    by_cases hki : (k : ℕ) ≤ (i : ℕ)
    · have h1 : (k : ℕ) < (i : ℕ) + 1 := by omega
      simp [h1, hki]
    · have h1 : ¬ ((k : ℕ) < (i : ℕ) + 1) := by omega
      simp [h1, hki]
  · by_cases hir : (i : ℕ) = r - 1
    · simp only [hi, ↓reduceDIte, ↓reduceIte]
      simp only [hir, ↓reduceDIte, ↓reduceIte]
      rw [real_inner_smul_left, inner_sub_left,
        inner_sum_stdBasisVec_stdBasisVec _ (by omega), inner_stdBasisVec_stdBasisVec]
      by_cases hkr : (k : ℕ) < r
      · have hne : (⟨r, by omega⟩ : Fin (r + 1)) ≠ k := fun h ↦ by
          have : r = (k : ℕ) := congrArg Fin.val h
          omega
        simp [hkr, hne]
      · have heq : (⟨r, by omega⟩ : Fin (r + 1)) = k := Fin.ext (by simp; omega)
        simp [hkr, heq]
    · simp only [hi, hir, ↓reduceDIte, ↓reduceIte]
      rw [real_inner_smul_left, inner_add_left,
        inner_sum_stdBasisVec_stdBasisVec _ (by omega), inner_stdBasisVec_stdBasisVec]
      by_cases hkr : (k : ℕ) < r
      · have hne : (⟨r, by omega⟩ : Fin (r + 1)) ≠ k := fun h ↦ by
          have : r = (k : ℕ) := congrArg Fin.val h
          omega
        simp [hkr, hne]
      · have heq : (⟨r, by omega⟩ : Fin (r + 1)) = k := Fin.ext (by simp; omega)
        simp [hkr, heq]

/-- Duality pairing $\langle \omega_i, \alpha_j\rangle = \delta_{ij}$ between the fundamental
weights $\omega_1, \dots, \omega_{r+1}$ (`dFundamentalWeight`) and simple roots
$\alpha_1, \dots, \alpha_{r+1}$ (`dAffineRoot`) of $\mathbf{D}_{r+1}$ (`main.tex:340-344`). -/
theorem inner_dFundamentalWeight_dAffineRoot (r : ℕ) (hr : 2 ≤ r) (i j : Fin (r + 1)) :
    ⟪dFundamentalWeight r hr i, dAffineRoot r hr ⟨(j : ℕ) + 1, by omega⟩⟫ =
      if i = j then 1 else 0 := by
  have hilt : (i : ℕ) < r + 1 := i.isLt
  have hjlt : (j : ℕ) < r + 1 := j.isLt
  by_cases hjr : (j : ℕ) < r
  · have hroot_j : dAffineRoot r hr ⟨(j : ℕ) + 1, by omega⟩ =
        stdBasisVec (r + 1) j - stdBasisVec (r + 1) ⟨(j : ℕ) + 1, by omega⟩ := by
      rw [dAffineRoot_of_pos_le r hr ⟨(j : ℕ) + 1, by omega⟩ (by simp) (by simp; omega)]
      congr 1
    rw [hroot_j, inner_sub_right, inner_dFundamentalWeight_stdBasisVec,
      inner_dFundamentalWeight_stdBasisVec]
    dsimp only
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      split_ifs with hi hir h1 h2 <;> norm_num <;> omega
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      simp only [hij, ↓reduceIte]
      split_ifs with hi hir h1 h2 h3 h4 <;> norm_num <;> omega
  · have hj_eq : (j : ℕ) = r := by omega
    have hj_fin : j = ⟨r, by omega⟩ := Fin.ext hj_eq
    rw [hj_fin]
    simp only [dAffineRoot_last, inner_add_right, inner_dFundamentalWeight_stdBasisVec]
    by_cases hij : i = ⟨r, by omega⟩
    · rw [hij]
      simp only [↓reduceIte]
      split_ifs <;> norm_num <;> omega
    · have hne : (i : ℕ) ≠ r := fun h ↦ hij (Fin.ext h)
      simp only [hij, ↓reduceIte]
      split_ifs <;> norm_num <;> omega

/-- Admissible root system $\pi_{\mathbf{B}_r^{(1)}} = \{\beta_0, \beta_1, \dots,
\beta_r\} \subset \mathbb{E}^r$ (`\label{eq:bet-4}`, with $r \ge 2$):
$\beta_0 = -(e_1 + e_2)$, $\beta_k = e_k - e_{k+1}$ for $1 \le k \le r - 1$, and
$\beta_r = e_r$. -/
noncomputable def bAffineRoot (r : ℕ) (hr : 2 ≤ r) (k : Fin (r + 1)) :
    EuclideanSpace ℝ (Fin r) :=
  if hk0 : (k : ℕ) = 0 then
    -(stdBasisVec r ⟨0, by omega⟩ + stdBasisVec r ⟨1, by omega⟩)
  else if hkr : (k : ℕ) ≤ r - 1 then
    stdBasisVec r ⟨(k : ℕ) - 1, by omega⟩ - stdBasisVec r ⟨(k : ℕ), by omega⟩
  else
    stdBasisVec r ⟨r - 1, by omega⟩

/-- Evaluation of `bAffineRoot` at $k = 0$ ($\beta_0 = -(e_1 + e_2)$). -/
theorem bAffineRoot_zero (r : ℕ) (hr : 2 ≤ r) :
    bAffineRoot r hr ⟨0, by omega⟩ =
      -(stdBasisVec r ⟨0, by omega⟩ + stdBasisVec r ⟨1, by omega⟩) := by
  unfold bAffineRoot
  simp

/-- Evaluation of `bAffineRoot` at $1 \le k \le r - 1$ ($\beta_k = e_k - e_{k+1}$). -/
theorem bAffineRoot_of_pos_le (r : ℕ) (hr : 2 ≤ r) (k : Fin (r + 1))
    (hk1 : 1 ≤ (k : ℕ)) (hkr : (k : ℕ) ≤ r - 1) :
    bAffineRoot r hr k =
      stdBasisVec r ⟨(k : ℕ) - 1, by omega⟩ - stdBasisVec r ⟨(k : ℕ), by omega⟩ := by
  have hk0 : (k : ℕ) ≠ 0 := by omega
  unfold bAffineRoot
  simp [hk0, hkr]

/-- Evaluation of `bAffineRoot` at $k = r$ ($\beta_r = e_r$). -/
@[simp]
theorem bAffineRoot_last (r : ℕ) (hr : 2 ≤ r) :
    bAffineRoot r hr ⟨r, by omega⟩ = stdBasisVec r ⟨r - 1, by omega⟩ := by
  unfold bAffineRoot
  have h1 : r ≠ 0 := by omega
  have h2 : ¬ (r ≤ r - 1) := by omega
  simp [h1, h2]

/-- Kac marks $n_k$ for $\mathbf{B}_r^{(1)}$:
$n_0 = 1$, $n_1 = 1$, and $n_2 = n_3 = \dots = n_r = 2$. -/
def bAffineMark (r : ℕ) (k : Fin (r + 1)) : ℝ :=
  if 2 ≤ (k : ℕ) then 2 else 1

/-- Evaluation of `bAffineMark` at $k = 0$. -/
theorem bAffineMark_zero (r : ℕ) : bAffineMark r ⟨0, by omega⟩ = 1 := by
  unfold bAffineMark
  simp

/-- Evaluation of `bAffineMark` at $k = 1$. -/
@[simp]
theorem bAffineMark_one (r : ℕ) (hr : 1 ≤ r) : bAffineMark r ⟨1, by omega⟩ = 1 := by
  unfold bAffineMark
  simp

/-- Evaluation of `bAffineMark` at $2 \le k \le r$. -/
theorem bAffineMark_ge_two (r : ℕ) (k : Fin (r + 1)) (hk2 : 2 ≤ (k : ℕ)) :
    bAffineMark r k = 2 := by
  unfold bAffineMark
  simp [hk2]

/-- Null-root relation $\sum_{k=0}^r n_k \beta_k = 0$ (`\eqref{eq:n_k}`) for
$\mathbf{B}_r^{(1)}$ ($r \ge 2$). -/
theorem sum_bAffineMark_smul_bAffineRoot (r : ℕ) (hr : 2 ≤ r) :
    ∑ k : Fin (r + 1), bAffineMark r k • bAffineRoot r hr k = 0 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  have hsplit : ∑ k : Fin (r' + 2 + 1), bAffineMark (r' + 2) k • bAffineRoot (r' + 2) hr k =
      bAffineMark (r' + 2) ⟨0, by omega⟩ • bAffineRoot (r' + 2) hr ⟨0, by omega⟩ +
      bAffineMark (r' + 2) ⟨1, by omega⟩ • bAffineRoot (r' + 2) hr ⟨1, by omega⟩ +
      (∑ m : Fin r',
        bAffineMark (r' + 2) ⟨(m : ℕ) + 2, by omega⟩ •
          bAffineRoot (r' + 2) hr ⟨(m : ℕ) + 2, by omega⟩) +
      bAffineMark (r' + 2) ⟨r' + 2, by omega⟩ • bAffineRoot (r' + 2) hr ⟨r' + 2, by omega⟩ := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hidx : ∑ m : Fin r',
        bAffineMark (r' + 2) ((m.succ).succ.castSucc) •
          bAffineRoot (r' + 2) hr ((m.succ).succ.castSucc) =
        ∑ m : Fin r',
          bAffineMark (r' + 2) ⟨(m : ℕ) + 2, by omega⟩ •
            bAffineRoot (r' + 2) hr ⟨(m : ℕ) + 2, by omega⟩ := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have heq : ((m.succ).succ.castSucc : Fin (r' + 2 + 1)) = ⟨(m : ℕ) + 2, by omega⟩ :=
        Fin.ext (by simp)
      rw [heq]
    have hrlast : (Fin.last (r' + 2) : Fin (r' + 2 + 1)) = ⟨r' + 2, by omega⟩ := rfl
    have h0 : ((0 : Fin (r' + 2)).castSucc : Fin (r' + 2 + 1)) = ⟨0, by omega⟩ := rfl
    have h1' : (((0 : Fin (r' + 1)).succ).castSucc : Fin (r' + 2 + 1)) = ⟨1, by omega⟩ := rfl
    rw [hidx, hrlast, h0, h1']
    abel
  have htel : ∑ m : Fin r',
      bAffineMark (r' + 2) ⟨(m : ℕ) + 2, by omega⟩ •
        bAffineRoot (r' + 2) hr ⟨(m : ℕ) + 2, by omega⟩ =
      (2 : ℝ) • stdBasisVec (r' + 2) ⟨1, by omega⟩ -
        (2 : ℝ) • stdBasisVec (r' + 2) ⟨r' + 1, by omega⟩ := by
    let f : Fin (r' + 1) → EuclideanSpace ℝ (Fin (r' + 2)) := fun m ↦
      (2 : ℝ) • stdBasisVec (r' + 2) ⟨(m : ℕ) + 1, by omega⟩
    have hcongr : ∑ m : Fin r',
        bAffineMark (r' + 2) ⟨(m : ℕ) + 2, by omega⟩ •
          bAffineRoot (r' + 2) hr ⟨(m : ℕ) + 2, by omega⟩ =
        ∑ m : Fin r', (f m.castSucc - f m.succ) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm := m.isLt
      rw [bAffineMark_ge_two (r' + 2) ⟨(m : ℕ) + 2, by omega⟩ (by simp),
        bAffineRoot_of_pos_le (r' + 2) hr ⟨(m : ℕ) + 2, by omega⟩ (by simp) (by simp)]
      have hsub1 : (⟨(m : ℕ) + 2 - 1, by omega⟩ : Fin (r' + 2)) = ⟨(m : ℕ) + 1, by omega⟩ :=
        Fin.ext (by simp)
      have hsub2 : (⟨(m : ℕ) + 2, by omega⟩ : Fin (r' + 2)) = ⟨(m.succ : ℕ) + 1, by omega⟩ :=
        Fin.ext (by simp)
      rw [hsub1, hsub2]
      dsimp only [f, Fin.val_castSucc]
      rw [smul_sub]
    rw [hcongr, Fin.sum_univ_castSucc_sub_succ]
    rfl
  rw [hsplit, htel, bAffineMark_zero, bAffineRoot_zero, bAffineMark_one (r' + 2) (by omega),
    bAffineRoot_of_pos_le (r' + 2) hr ⟨1, by omega⟩ (by simp) (by simp),
    bAffineMark_ge_two (r' + 2) ⟨r' + 2, by omega⟩ (by simp), bAffineRoot_last]
  have hlast_idx : (⟨r' + 2 - 1, by omega⟩ : Fin (r' + 2)) = ⟨r' + 1, by omega⟩ :=
    Fin.ext (by simp)
  rw [hlast_idx]
  simp only [one_smul]
  module

/-! ### Coordinate Expansions of $\mathbf{D}_{r+1}^{(1)}$ and $\mathbf{B}_r^{(1)}$ Hamiltonians -/

/-- Exact coordinate expansion of the $\mathbf{D}_{r+1}^{(1)}$ ATFT Hamiltonian density
(`\eqref{eq:Ham-Dr}`):
$$\mathcal{H}_{\mathbf{D}_{r+1}^{(1)}}(\mathbf{q}, \mathbf{p}) =
\frac{1}{2}\sum_{k=1}^{r+1} p_k^2 + e^{2(q_1 + q_2)} +
\sum_{k=1}^{r-1} n_k e^{2(q_{k+1} - q_k)} + e^{2(q_{r+1} - q_r)} + e^{-2(q_r + q_{r+1})}.$$ -/
theorem dAffineHamiltonianDensity_eq (r : ℕ) (hr : 3 ≤ r)
    (q p : EuclideanSpace ℝ (Fin (r + 1))) :
    atftRawHamiltonianDensity (dAffineRoot r (by omega)) (dAffineMark r) (q, p) =
      (1 / 2 : ℝ) * ∑ k : Fin (r + 1), (p k) ^ 2 +
        Real.exp (2 * (q ⟨0, by omega⟩ + q ⟨1, by omega⟩)) +
        (∑ m : Fin (r - 1),
          dAffineMark r ⟨(m : ℕ) + 1, by omega⟩ *
            Real.exp (2 * (q ⟨(m : ℕ) + 1, by omega⟩ - q ⟨(m : ℕ), by omega⟩))) +
        Real.exp (2 * (q ⟨r, by omega⟩ - q ⟨r - 1, by omega⟩)) +
        Real.exp (-2 * (q ⟨r - 1, by omega⟩ + q ⟨r, by omega⟩)) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 3 := ⟨r - 3, by omega⟩
  rw [atftRawHamiltonianDensity_def]
  have hkin : (1 / 2 : ℝ) * ⟪p, p⟫ = (1 / 2 : ℝ) * ∑ k : Fin (r' + 3 + 1), (p k) ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, sq]
  rw [hkin]
  have hpot : ∑ k : Fin (r' + 3 + 2),
      dAffineMark (r' + 3) k * Real.exp (-2 * ⟪dAffineRoot (r' + 3) (by omega) k, q⟫) =
      Real.exp (2 * (q ⟨0, by omega⟩ + q ⟨1, by omega⟩)) +
      (∑ m : Fin (r' + 2),
        dAffineMark (r' + 3) ⟨(m : ℕ) + 1, by omega⟩ *
          Real.exp (2 * (q ⟨(m : ℕ) + 1, by omega⟩ - q ⟨(m : ℕ), by omega⟩))) +
      Real.exp (2 * (q ⟨r' + 3, by omega⟩ - q ⟨r' + 2, by omega⟩)) +
      Real.exp (-2 * (q ⟨r' + 2, by omega⟩ + q ⟨r' + 3, by omega⟩)) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have h0 : ((0 : Fin (r' + 3)).castSucc.castSucc : Fin (r' + 3 + 2)) = ⟨0, by omega⟩ := rfl
    have hr_pen : ((Fin.last (r' + 3)).castSucc : Fin (r' + 3 + 2)) = ⟨r' + 3, by omega⟩ := rfl
    have hr_last : (Fin.last (r' + 3 + 1) : Fin (r' + 3 + 2)) = ⟨r' + 3 + 1, by omega⟩ := rfl
    rw [h0, hr_pen, hr_last]
    simp only [dAffineMark_zero, dAffineRoot_zero, dAffineMark_penultimate (r' + 3) (by omega),
      dAffineMark_last, dAffineRoot_last, inner_neg_left, inner_add_left,
      inner_stdBasisVec_left, one_mul]
    rw [dAffineRoot_of_pos_le (r' + 3) (by omega) ⟨r' + 3, by omega⟩ (by simp) (by simp)]
    simp only [inner_sub_left, inner_stdBasisVec_left]
    have hsum_congr : ∑ m : Fin (r' + 2),
        dAffineMark (r' + 3) ((m.succ).castSucc.castSucc) *
          Real.exp (-2 * ⟪dAffineRoot (r' + 3) (by omega) ((m.succ).castSucc.castSucc), q⟫) =
        ∑ m : Fin (r' + 2),
          dAffineMark (r' + 3) ⟨(m : ℕ) + 1, by omega⟩ *
            Real.exp (2 * (q ⟨(m : ℕ) + 1, by omega⟩ - q ⟨(m : ℕ), by omega⟩)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm := m.isLt
      have hidx : ((m.succ).castSucc.castSucc : Fin (r' + 3 + 2)) =
          ⟨(m : ℕ) + 1, by omega⟩ := Fin.ext (by simp)
      rw [hidx, dAffineRoot_of_pos_le (r' + 3) (by omega) ⟨(m : ℕ) + 1, by omega⟩
        (by simp) (by simp)]
      simp only [inner_sub_left, inner_stdBasisVec_left, Nat.add_sub_cancel]
      congr 2
      ring
    rw [hsum_congr]
    have hexp0 : -2 * -(q ⟨0, by omega⟩ + q ⟨1, by omega⟩) =
        2 * (q ⟨0, by omega⟩ + q ⟨1, by omega⟩) := by ring
    have hexpr : -2 * (q ⟨r' + 3 - 1, by omega⟩ - q ⟨r' + 3, by omega⟩) =
        2 * (q ⟨r' + 3, by omega⟩ - q ⟨r' + 2, by omega⟩) := by
      have hsub : (⟨r' + 3 - 1, by omega⟩ : Fin (r' + 3 + 1)) = ⟨r' + 2, by omega⟩ :=
        Fin.ext (by simp)
      rw [hsub]
      ring
    have hexp_last : -2 * (q ⟨r' + 2, by omega⟩ + q ⟨r' + 3, by omega⟩) =
        -2 * (q ⟨r' + 3 - 1, by omega⟩ + q ⟨r' + 3, by omega⟩) := by
      have hsub : (⟨r' + 3 - 1, by omega⟩ : Fin (r' + 3 + 1)) = ⟨r' + 2, by omega⟩ :=
        Fin.ext (by simp)
      rw [hsub]
    rw [hexp0, hexpr, hexp_last]
  have hsub : (⟨r' + 3 - 1, by omega⟩ : Fin (r' + 3 + 1)) = ⟨r' + 2, by omega⟩ :=
    Fin.ext (by simp)
  rw [hpot]
  simp only [hsub]
  ac_rfl

/-- Special case $r = 3$ of `dAffineHamiltonianDensity_eq`: the $\mathbf{D}_4^{(1)}$ ATFT
Hamiltonian density (`\eqref{eq:Ham-D4}`):
$$\mathcal{H}_{\mathbf{D}_4^{(1)}}(\mathbf{q}, \mathbf{p}) =
\frac{1}{2}\sum_{k=1}^4 p_k^2 + e^{2(q_2 - q_1)} + 2 e^{2(q_3 - q_2)} +
e^{2(q_4 - q_3)} + e^{-2(q_3 + q_4)} + e^{2(q_1 + q_2)}.$$ -/
theorem d4AffineHamiltonianDensity_eq (q p : EuclideanSpace ℝ (Fin 4)) :
    atftRawHamiltonianDensity (dAffineRoot 3 (by omega)) (dAffineMark 3) (q, p) =
      (1 / 2 : ℝ) * ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2 + (p 3) ^ 2) +
        Real.exp (2 * (q 1 - q 0)) +
        2 * Real.exp (2 * (q 2 - q 1)) +
        Real.exp (2 * (q 3 - q 2)) +
        Real.exp (-2 * (q 2 + q 3)) +
        Real.exp (2 * (q 0 + q 1)) := by
  rw [dAffineHamiltonianDensity_eq 3 (by omega) q p, Fin.sum_univ_four, Fin.sum_univ_two]
  have hm1 : dAffineMark 3 ⟨1, by omega⟩ = 1 := rfl
  have hm2 : dAffineMark 3 ⟨2, by omega⟩ = 2 := by unfold dAffineMark; norm_num
  have h0 : (⟨0, by omega⟩ : Fin 4) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 4) = 1 := rfl
  have h2 : (⟨2, by omega⟩ : Fin 4) = 2 := rfl
  have h3 : (⟨3, by omega⟩ : Fin 4) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd, hm1, hm2,
    h0, h1, h2, h3, one_mul]
  ring

/-- Exact coordinate expansion of the $\mathbf{B}_r^{(1)}$ ATFT Hamiltonian density
(`\eqref{eq:Ham-Br}`):
$$\mathcal{H}_{\mathbf{B}_r^{(1)}}(\mathbf{q}, \mathbf{p}) =
\frac{1}{2}\sum_{k=1}^r p_k^2 + e^{2(q_1 + q_2)} +
\sum_{k=1}^{r-1} n_k e^{2(q_{k+1} - q_k)} + 2 e^{-2 q_r}.$$ -/
theorem bAffineHamiltonianDensity_eq (r : ℕ) (hr : 2 ≤ r)
    (q p : EuclideanSpace ℝ (Fin r)) :
    atftRawHamiltonianDensity (bAffineRoot r hr) (bAffineMark r) (q, p) =
      (1 / 2 : ℝ) * ∑ k : Fin r, (p k) ^ 2 +
        Real.exp (2 * (q ⟨0, by omega⟩ + q ⟨1, by omega⟩)) +
        (∑ m : Fin (r - 1),
          bAffineMark r ⟨(m : ℕ) + 1, by omega⟩ *
            Real.exp (2 * (q ⟨(m : ℕ) + 1, by omega⟩ - q ⟨(m : ℕ), by omega⟩))) +
        2 * Real.exp (-2 * q ⟨r - 1, by omega⟩) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 2 := ⟨r - 2, by omega⟩
  rw [atftRawHamiltonianDensity_def]
  have hkin : (1 / 2 : ℝ) * ⟪p, p⟫ = (1 / 2 : ℝ) * ∑ k : Fin (r' + 2), (p k) ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, sq]
  rw [hkin]
  have hpot : ∑ k : Fin (r' + 2 + 1),
      bAffineMark (r' + 2) k * Real.exp (-2 * ⟪bAffineRoot (r' + 2) hr k, q⟫) =
      Real.exp (2 * (q ⟨0, by omega⟩ + q ⟨1, by omega⟩)) +
      (∑ m : Fin (r' + 1),
        bAffineMark (r' + 2) ⟨(m : ℕ) + 1, by omega⟩ *
          Real.exp (2 * (q ⟨(m : ℕ) + 1, by omega⟩ - q ⟨(m : ℕ), by omega⟩))) +
      2 * Real.exp (-2 * q ⟨r' + 1, by omega⟩) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    have h0 : ((0 : Fin (r' + 2)).castSucc : Fin (r' + 2 + 1)) = ⟨0, by omega⟩ := rfl
    have hr_last : (Fin.last (r' + 2) : Fin (r' + 2 + 1)) = ⟨r' + 2, by omega⟩ := rfl
    rw [h0, hr_last]
    simp only [bAffineMark_zero, bAffineRoot_zero,
      bAffineMark_ge_two (r' + 2) ⟨r' + 2, by omega⟩ (by simp), bAffineRoot_last,
      inner_neg_left, inner_add_left, inner_stdBasisVec_left, one_mul]
    have hsum_congr : ∑ m : Fin (r' + 1),
        bAffineMark (r' + 2) ((m.succ).castSucc) *
          Real.exp (-2 * ⟪bAffineRoot (r' + 2) hr ((m.succ).castSucc), q⟫) =
        ∑ m : Fin (r' + 1),
          bAffineMark (r' + 2) ⟨(m : ℕ) + 1, by omega⟩ *
            Real.exp (2 * (q ⟨(m : ℕ) + 1, by omega⟩ - q ⟨(m : ℕ), by omega⟩)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm := m.isLt
      have hidx : ((m.succ).castSucc : Fin (r' + 2 + 1)) = ⟨(m : ℕ) + 1, by omega⟩ :=
        Fin.ext (by simp)
      rw [hidx, bAffineRoot_of_pos_le (r' + 2) hr ⟨(m : ℕ) + 1, by omega⟩
        (by simp) (by simp; omega)]
      simp only [inner_sub_left, inner_stdBasisVec_left, Nat.add_sub_cancel]
      congr 2
      ring
    rw [hsum_congr]
    have hexp0 : -2 * -(q ⟨0, by omega⟩ + q ⟨1, by omega⟩) =
        2 * (q ⟨0, by omega⟩ + q ⟨1, by omega⟩) := by ring
    have hsub : (⟨r' + 2 - 1, by omega⟩ : Fin (r' + 2)) = ⟨r' + 1, by omega⟩ :=
      Fin.ext (by simp)
    rw [hexp0, hsub]
  have hsub : (⟨r' + 2 - 1, by omega⟩ : Fin (r' + 2)) = ⟨r' + 1, by omega⟩ :=
    Fin.ext (by simp)
  rw [hpot]
  simp only [hsub]
  ac_rfl

/-- Special case $r = 3$ of `bAffineHamiltonianDensity_eq`: the $\mathbf{B}_3^{(1)}$ ATFT
Hamiltonian density (`\eqref{eq:Ham-B3}`):
$$\mathcal{H}_{\mathbf{B}_3^{(1)}}(\mathbf{q}, \mathbf{p}) =
\frac{1}{2}(p_1^2 + p_2^2 + p_3^2) + e^{2(q_2 - q_1)} + 2 e^{2(q_3 - q_2)} +
2 e^{-2 q_3} + e^{2(q_1 + q_2)}.$$ -/
theorem b3AffineHamiltonianDensity_eq (q p : EuclideanSpace ℝ (Fin 3)) :
    atftRawHamiltonianDensity (bAffineRoot 3 (by omega)) (bAffineMark 3) (q, p) =
      (1 / 2 : ℝ) * ((p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2) +
        Real.exp (2 * (q 1 - q 0)) +
        2 * Real.exp (2 * (q 2 - q 1)) +
        2 * Real.exp (-2 * q 2) +
        Real.exp (2 * (q 0 + q 1)) := by
  rw [bAffineHamiltonianDensity_eq 3 (by omega) q p, Fin.sum_univ_three, Fin.sum_univ_two]
  have hm1 : bAffineMark 3 ⟨1, by omega⟩ = 1 := rfl
  have hm2 : bAffineMark 3 ⟨2, by omega⟩ = 2 := by unfold bAffineMark; norm_num
  have h0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
  simp only [Fin.val_zero, Fin.val_one, Nat.zero_add, Nat.reduceAdd, hm1, hm2,
    h0, h1, h2, one_mul]
  ring

end Papers.arxiv_2401_18027
