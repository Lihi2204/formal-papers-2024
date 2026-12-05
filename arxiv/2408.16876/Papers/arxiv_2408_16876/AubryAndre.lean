module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Hetényi, "Scaling of the bulk
   polarization in extended and localized phases of a quasiperiodic model", arXiv:2408.16876
   (v1), https://arxiv.org/abs/2408.16876v1, DOI: https://doi.org/10.1103/PhysRevB.110.125124.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Aubry–André Model, Twist Operator, and Many-Body Slater Determinant Overlap

Formalization of Section II.A (`The twist operator`, Eqs. 1–2), Section III (`Model and
calculation details`, Eqs. `eqn:HAA`–24), the Peierls-phase hopping generalization (Section V /
Fig. 2), and the free-fermion ($W = 0$) plane-wave eigenstate result (Section VI, line 308) of
Balázs Hetényi, *Scaling of the bulk polarization in extended and localized phases of a
quasiperiodic model* (`arXiv:2408.16876v1`).

## Main declarations

- `latticeShift`: periodic lattice translation $(T \psi)_j = \psi_{j+1}$ on
  `EuclideanSpace ℂ (Fin L)` and its unitarity `latticeShift_inner`.
- `aubryAndreHamiltonian`: one-dimensional Aubry–André tight-binding Hamiltonian $H_\phi$ with
  Peierls phase $\phi$ and quasiperiodic potential $W \cos(2\pi \alpha j)$, proved Hermitian in
  `aubryAndreHamiltonian_hermitian`.
- `fibonacciRationalApproximant`: rational approximant $F_{n+1} / F_n$ to the golden ratio
  for periodic finite systems, with monotonicity (`fib_le_fib_succ`) and positivity for $n \ge 1$.
- `oneBodyTwist`: one-body twist operator $(\hat{u}^q \psi)_j = \exp(i \frac{2\pi q}{L} j)\psi_j$,
  proved unitary, additive in $q$, and $L$-periodic.
- `slaterDetState`, `slaterTwistExpectation`: $N$-particle Slater determinant wave function
  $\Psi(j_1,\dots,j_N) = \det[\Phi_\lambda(j_\mu)]$ and many-body twist expectation value
  $Z_q = \langle \Psi | \hat{U}^q | \Psi \rangle$, rewritten as an ordered-configuration sum over
  `Finset.powersetCard N Finset.univ` (`slaterTwistExpectation_eq_sum_powersetCard`) and proved
  equal to the overlap determinant
  $\det[\langle \Phi_\lambda | \hat{u}^q | \Phi_{\lambda'} \rangle]$
  (`slaterTwistExpectation_eq_det`).
- `planeWaveState`, `aubryAndreHamiltonian_free_planeWaveState`,
  `planeWaveState_geometricBinderCumulant_eq_half`: exact Bloch plane-wave eigenstates at $W = 0,
  \phi = 0$ with eigenvalues $-2 t \cos(2\pi m / L)$, $Z_0 = 1$, $Z_q = 0$ ($1 \le q < L$), and
  geometric Binder cumulant $U_4 = 1/2$.

## Source correspondence

- `artcl1_rxv.tex` Section II.A (`The twist operator`, Eqs. 1–2):
  `oneBodyTwist`, `slaterTwistExpectation`.
- `artcl1_rxv.tex` Section III (`Model and calculation details`, Eqs. 21–24)
  and Section V / Fig. 2 caption: `aubryAndreHamiltonian`, `fibonacciRationalApproximant`,
  `slaterDetState`, `slaterTwistExpectation_eq_det`, `slaterTwistExpectation_fin_one`.
- `artcl1_rxv.tex` Section VI (`Results`, line 308): `planeWaveState`,
  `aubryAndreHamiltonian_free_planeWaveState`, `planeWaveState_twistExpectation_eq_zero`,
  `planeWaveState_geometricBinderCumulant_eq_half`.
-/

public section

namespace Papers.arxiv_2408_16876

open Complex
open scoped Real InnerProductSpace Matrix

/-! ### Periodic Lattice Shift and Aubry–André Hamiltonian (Section III, Eq. `eqn:HAA`) -/

/-- Periodic nearest-neighbor shift operator $(T \psi)_j = \psi_{j+1 \pmod L}$ on the $L$-site
periodic lattice `EuclideanSpace ℂ (Fin L)`. -/
noncomputable def latticeShift (L : ℕ) [NeZero L] :
    EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin L) where
  toFun ψ := WithLp.toLp 2 fun j : Fin L ↦ ψ (j + 1)
  map_add' ψ χ := by ext j; simp
  map_smul' c ψ := by ext j; simp

lemma latticeShift_def (L : ℕ) [NeZero L] (ψ : EuclideanSpace ℂ (Fin L)) :
    latticeShift L ψ = WithLp.toLp 2 fun j : Fin L ↦ ψ (j + 1) := by
  unfold latticeShift; rfl

@[simp]
lemma latticeShift_apply (L : ℕ) [NeZero L] (ψ : EuclideanSpace ℂ (Fin L)) (j : Fin L) :
    latticeShift L ψ j = ψ (j + 1) := by
  rw [latticeShift_def]

/-- Unitarity of the periodic lattice shift operator:
$\langle T \psi, T \chi \rangle = \langle \psi, \chi \rangle$. -/
theorem latticeShift_inner (L : ℕ) [NeZero L] (ψ χ : EuclideanSpace ℂ (Fin L)) :
    ⟪latticeShift L ψ, latticeShift L χ⟫_ℂ = ⟪ψ, χ⟫_ℂ := by
  simp only [PiLp.inner_apply, latticeShift_apply]
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin L)) (fun j : Fin L ↦ ⟪ψ j, χ j⟫_ℂ)

/-- Single-particle Aubry–André tight-binding Hamiltonian $H_\phi$ on an $L$-site periodic ring
with hopping amplitude $t$, quasiperiodic potential strength $W$, modulation frequency $\alpha$,
and Peierls phase $\phi$:
$(H_\phi \psi)_j = -t (e^{i\phi}\psi_{j+1} + e^{-i\phi}\psi_{j-1}) + W \cos(2\pi\alpha j)\psi_j$
(Eq. `\label{eqn:HAA}` and Section V / Fig. 2 caption of `arXiv:2408.16876v1`). -/
noncomputable def aubryAndreHamiltonian (L : ℕ) [NeZero L] (t W α φ : ℝ) :
    EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin L) where
  toFun ψ := WithLp.toLp 2 fun j : Fin L ↦
    -(t : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * ψ (j + 1) +
        Complex.exp (-Complex.I * (φ : ℂ)) * ψ (j - 1)) +
      (W : ℂ) * (Real.cos (2 * Real.pi * α * (j.val : ℝ)) : ℂ) * ψ j
  map_add' ψ χ := by
    ext j
    simp only [WithLp.ofLp_add, Pi.add_apply]
    ring
  map_smul' c ψ := by
    ext j
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma aubryAndreHamiltonian_def (L : ℕ) [NeZero L] (t W α φ : ℝ)
    (ψ : EuclideanSpace ℂ (Fin L)) :
    aubryAndreHamiltonian L t W α φ ψ = WithLp.toLp 2 fun j : Fin L ↦
      -(t : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * ψ (j + 1) +
          Complex.exp (-Complex.I * (φ : ℂ)) * ψ (j - 1)) +
        (W : ℂ) * (Real.cos (2 * Real.pi * α * (j.val : ℝ)) : ℂ) * ψ j := by
  unfold aubryAndreHamiltonian; rfl

@[simp]
lemma aubryAndreHamiltonian_apply (L : ℕ) [NeZero L] (t W α φ : ℝ)
    (ψ : EuclideanSpace ℂ (Fin L)) (j : Fin L) :
    aubryAndreHamiltonian L t W α φ ψ j =
      -(t : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * ψ (j + 1) +
          Complex.exp (-Complex.I * (φ : ℂ)) * ψ (j - 1)) +
        (W : ℂ) * (Real.cos (2 * Real.pi * α * (j.val : ℝ)) : ℂ) * ψ j := by
  rw [aubryAndreHamiltonian_def]

/-- Hermiticity of the Aubry–André tight-binding Hamiltonian with Peierls phase $\phi$:
$\langle H_\phi \psi, \chi \rangle = \langle \psi, H_\phi \chi \rangle$. -/
theorem aubryAndreHamiltonian_hermitian (L : ℕ) [NeZero L] (t W α φ : ℝ)
    (ψ χ : EuclideanSpace ℂ (Fin L)) :
    ⟪aubryAndreHamiltonian L t W α φ ψ, χ⟫_ℂ =
      ⟪ψ, aubryAndreHamiltonian L t W α φ χ⟫_ℂ := by
  simp only [PiLp.inner_apply, aubryAndreHamiltonian_apply, RCLike.inner_apply]
  have h1 : ∀ j : Fin L,
      χ j * starRingEnd ℂ (-(t : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * ψ (j + 1) +
          Complex.exp (-Complex.I * (φ : ℂ)) * ψ (j - 1)) +
        (W : ℂ) * (Real.cos (2 * Real.pi * α * (j.val : ℝ)) : ℂ) * ψ j) =
      -(t : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) * starRingEnd ℂ (ψ (j + 1)) * χ j +
        -(t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) * starRingEnd ℂ (ψ (j - 1)) * χ j +
        (W : ℂ) * (Real.cos (2 * Real.pi * α * (j.val : ℝ)) : ℂ) * starRingEnd ℂ (ψ j) * χ j := by
    intro j
    simp only [map_add, map_mul, map_neg, Complex.conj_ofReal, ← Complex.exp_conj,
      Complex.conj_I]
    ring
  have h2 : ∀ j : Fin L,
      (-(t : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * χ (j + 1) +
          Complex.exp (-Complex.I * (φ : ℂ)) * χ (j - 1)) +
        (W : ℂ) * (Real.cos (2 * Real.pi * α * (j.val : ℝ)) : ℂ) * χ j) *
        starRingEnd ℂ (ψ j) =
      -(t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) * starRingEnd ℂ (ψ j) * χ (j + 1) +
        -(t : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) * starRingEnd ℂ (ψ j) * χ (j - 1) +
        (W : ℂ) * (Real.cos (2 * Real.pi * α * (j.val : ℝ)) : ℂ) * starRingEnd ℂ (ψ j) * χ j := by
    intro j; ring
  simp_rw [h1, h2, Finset.sum_add_distrib]
  have hs1 : (∑ j : Fin L, -(t : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
        starRingEnd ℂ (ψ (j + 1)) * χ j) =
      ∑ j : Fin L, -(t : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
        starRingEnd ℂ (ψ j) * χ (j - 1) := by
    refine (Equiv.sum_comp (Equiv.subRight (1 : Fin L)) fun j : Fin L ↦
      -(t : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
        starRingEnd ℂ (ψ (j + 1)) * χ j).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Equiv.subRight_apply, sub_add_cancel]
  have hs2 : (∑ j : Fin L, -(t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
        starRingEnd ℂ (ψ (j - 1)) * χ j) =
      ∑ j : Fin L, -(t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
        starRingEnd ℂ (ψ j) * χ (j + 1) := by
    refine (Equiv.sum_comp (Equiv.addRight (1 : Fin L)) fun j : Fin L ↦
      -(t : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
        starRingEnd ℂ (ψ (j - 1)) * χ j).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Equiv.addRight]
  rw [hs1, hs2]
  ring

/-- Rational Fibonacci approximant $F_{n+1} / F_n$ used in finite periodic Aubry–André
calculations to approximate the golden ratio (Section III, line 209 of `arXiv:2408.16876v1`). -/
def fibonacciRationalApproximant (n : ℕ) : ℚ :=
  (Nat.fib (n + 1) : ℚ) / (Nat.fib n : ℚ)

lemma fibonacciRationalApproximant_def (n : ℕ) :
    fibonacciRationalApproximant n = (Nat.fib (n + 1) : ℚ) / (Nat.fib n : ℚ) := by
  unfold fibonacciRationalApproximant; rfl

/-- Monotonicity of consecutive Fibonacci numbers: $F_n \le F_{n+1}$. -/
theorem fib_le_fib_succ (n : ℕ) : Nat.fib n ≤ Nat.fib (n + 1) :=
  Nat.fib_mono (Nat.le_succ n)

/-- Positivity of the Fibonacci rational approximant $F_{n+1} / F_n > 0$ for $n \ge 1$. -/
theorem fibonacciRationalApproximant_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < fibonacciRationalApproximant n := by
  rw [fibonacciRationalApproximant_def]
  have h1 : 0 < (Nat.fib n : ℚ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  have h2 : 0 < (Nat.fib (n + 1) : ℚ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
  exact div_pos h2 h1

/-- Lower bound $1 \le F_{n+1} / F_n$ for $n \ge 1$. -/
theorem one_le_fibonacciRationalApproximant {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ fibonacciRationalApproximant n := by
  rw [fibonacciRationalApproximant_def, one_le_div
    (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega)))]
  exact Nat.cast_le.mpr (fib_le_fib_succ n)

/-! ### One-Body Twist Operator $\hat{u}^q$ (Section II.A, Eq. 1 & Section III, Eq. 24) -/

/-- One-body twist operator $(\hat{u}^q \psi)_j = \exp\left(i \frac{2\pi q}{L} j\right) \psi_j$
on the $L$-site periodic ring (Eqs. `\label{eqn:U}` and 24 of `arXiv:2408.16876v1`). -/
noncomputable def oneBodyTwist (L : ℕ) (q : ℤ) :
    EuclideanSpace ℂ (Fin L) →ₗ[ℂ] EuclideanSpace ℂ (Fin L) where
  toFun ψ := WithLp.toLp 2 fun j : Fin L ↦
    Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ)) * ψ j
  map_add' ψ χ := by
    ext j
    simp only [WithLp.ofLp_add, Pi.add_apply]
    ring
  map_smul' c ψ := by
    ext j
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma oneBodyTwist_def (L : ℕ) (q : ℤ) (ψ : EuclideanSpace ℂ (Fin L)) :
    oneBodyTwist L q ψ = WithLp.toLp 2 fun j : Fin L ↦
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
        ψ j := by
  unfold oneBodyTwist; rfl

@[simp]
lemma oneBodyTwist_apply (L : ℕ) (q : ℤ) (ψ : EuclideanSpace ℂ (Fin L))
    (j : Fin L) :
    oneBodyTwist L q ψ j =
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
        ψ j := by
  rw [oneBodyTwist_def]

/-- Unitarity of the one-body twist operator:
$\langle \hat{u}^q \psi, \hat{u}^q \chi \rangle = \langle \psi, \chi \rangle$. -/
theorem oneBodyTwist_inner (L : ℕ) (q : ℤ) (ψ χ : EuclideanSpace ℂ (Fin L)) :
    ⟪oneBodyTwist L q ψ, oneBodyTwist L q χ⟫_ℂ = ⟪ψ, χ⟫_ℂ := by
  simp only [PiLp.inner_apply, oneBodyTwist_apply, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hunit :
      starRingEnd ℂ
          (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ))) *
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_natCast,
      map_intCast, map_ofNat]
    have hzero :
        -Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ) +
          Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ) = 0 := by ring
    rw [hzero, Complex.exp_zero]
  calc (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ)) * χ j) *
        starRingEnd ℂ
          (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ)) * ψ j)
      = (starRingEnd ℂ
          (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ))) *
          Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ))) *
        (χ j * starRingEnd ℂ (ψ j)) := by rw [map_mul]; ring
    _ = χ j * starRingEnd ℂ (ψ j) := by rw [hunit, one_mul]

/-- Identity at zero twist momentum: $\hat{u}^0 = \mathrm{id}$. -/
theorem oneBodyTwist_zero (L : ℕ) :
    oneBodyTwist L 0 = LinearMap.id := by
  ext ψ j
  simp

/-- Group homomorphism property of the one-body twist operator in $q$:
$\hat{u}^{p+q} = \hat{u}^p \circ \hat{u}^q$. -/
theorem oneBodyTwist_add (L : ℕ) (p q : ℤ) :
    oneBodyTwist L (p + q) = (oneBodyTwist L p).comp (oneBodyTwist L q) := by
  ext ψ j
  simp only [oneBodyTwist_apply, LinearMap.comp_apply, Int.cast_add]
  have harg :
      Complex.I * (2 * (Real.pi : ℂ) * ((p : ℂ) + (q : ℂ)) / (L : ℂ)) * (j.val : ℂ) =
        Complex.I * (2 * (Real.pi : ℂ) * (p : ℂ) / (L : ℂ)) * (j.val : ℂ) +
          Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ) := by ring
  rw [harg, Complex.exp_add, mul_assoc]

/-- Discrete Brillouin-zone $L$-periodicity of the one-body twist operator:
$\hat{u}^{q+L} = \hat{u}^q$. -/
theorem oneBodyTwist_add_period (L : ℕ) [NeZero L] (q : ℤ) :
    oneBodyTwist L (q + L) = oneBodyTwist L q := by
  ext ψ j
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  simp only [oneBodyTwist_apply, Int.cast_add, Int.cast_natCast]
  have harg :
      Complex.I * (2 * (Real.pi : ℂ) * ((q : ℂ) + (L : ℂ)) / (L : ℂ)) * (j.val : ℂ) =
        Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ) +
          (j.val : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    field_simp [hL]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-! ### Many-Body Slater Determinant and Overlap Theorem (Section III, Eqs. 22–23) -/

/-- $N$-particle Slater determinant wave function
$\Psi(j_1, \dots, j_N) = \det[\Phi_\lambda(j_\mu)]$ constructed from $N$ single-particle
orbitals $\Phi_\lambda$ evaluated at particle coordinates $j_\mu \in \mathrm{Fin}\,L$
(Eq. 22 of `arXiv:2408.16876v1`). -/
def slaterDetState {L N : ℕ} (Φ : Fin N → EuclideanSpace ℂ (Fin L)) (j : Fin N → Fin L) : ℂ :=
  Matrix.det (Matrix.of fun l m ↦ Φ l (j m))

lemma slaterDetState_def {L N : ℕ} (Φ : Fin N → EuclideanSpace ℂ (Fin L))
    (j : Fin N → Fin L) :
    slaterDetState Φ j = Matrix.det (Matrix.of fun l m ↦ Φ l (j m)) := by
  unfold slaterDetState; rfl

/-- Antisymmetry of the Slater determinant under coordinate permutations:
$\Psi(j_{\sigma(1)}, \dots, j_{\sigma(N)}) = \mathrm{sgn}(\sigma)\,\Psi(j_1, \dots, j_N)$. -/
theorem slaterDetState_comp_perm {L N : ℕ} (Φ : Fin N → EuclideanSpace ℂ (Fin L))
    (j : Fin N → Fin L) (σ : Equiv.Perm (Fin N)) :
    slaterDetState Φ (j ∘ σ) = (Equiv.Perm.sign σ : ℂ) * slaterDetState Φ j := by
  rw [slaterDetState_def, slaterDetState_def]
  have hsub : (Matrix.of fun l m ↦ Φ l ((j ∘ σ) m)) =
      (Matrix.of fun l m ↦ Φ l (j m)).submatrix id σ := by
    ext l m; rfl
  rw [hsub, Matrix.det_permute']

/-- Pauli exclusion vanishing: if two particles occupy the same lattice site
($\neg \mathrm{Injective}(j)$), then $\Psi(j_1, \dots, j_N) = 0$. -/
theorem slaterDetState_eq_zero_of_not_injective {L N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin L)) {j : Fin N → Fin L} (hj : ¬ Function.Injective j) :
    slaterDetState Φ j = 0 := by
  rw [slaterDetState_def]
  unfold Function.Injective at hj
  push Not at hj
  obtain ⟨μ₁, μ₂, h_eq, h_ne⟩ := hj
  exact Matrix.det_zero_of_column_eq h_ne fun l ↦ by simp [h_eq]

/-- Many-body twist expectation value $Z_q = \langle \Psi | \hat{U}^q | \Psi \rangle$ for the
$N$-particle Slater determinant state $\Psi$, normalized by $1/N!$ over all $N$-tuples of
lattice coordinates $(j_1, \dots, j_N) \in (\mathrm{Fin}\,L)^N$ (Eqs. 2 and 23 of
`arXiv:2408.16876v1`). -/
noncomputable def slaterTwistExpectation {L N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin L)) (q : ℤ) : ℂ :=
  ((Nat.factorial N : ℂ))⁻¹ *
    ∑ j : Fin N → Fin L,
      starRingEnd ℂ (slaterDetState Φ j) *
        slaterDetState (fun l ↦ oneBodyTwist L q (Φ l)) j

lemma slaterTwistExpectation_def {L N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin L)) (q : ℤ) :
    slaterTwistExpectation Φ q =
      ((Nat.factorial N : ℂ))⁻¹ *
        ∑ j : Fin N → Fin L,
          starRingEnd ℂ (slaterDetState Φ j) *
            slaterDetState (fun l ↦ oneBodyTwist L q (Φ l)) j := by
  unfold slaterTwistExpectation; rfl

private noncomputable def injToSubsetEquiv {L N : ℕ} (j : Fin N → Fin L)
    (hj : Function.Injective j) : Fin N ≃ (Finset.univ.image j : Finset (Fin L)) :=
  Equiv.ofBijective
    (fun μ : Fin N ↦ (⟨j μ, Finset.mem_image_of_mem j (Finset.mem_univ μ)⟩ :
      (Finset.univ.image j : Finset (Fin L))))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ hj (Subtype.mk.inj h), by
        rw [Fintype.card_fin, Fintype.card_coe, Finset.card_image_of_injective _ hj,
          Finset.card_univ, Fintype.card_fin]⟩)

private lemma prod_perm_eq_of_orderEmb_eq {L N : ℕ}
    {p₁ p₂ : {S : Finset (Fin L) // S.card = N} × Equiv.Perm (Fin N)}
    (h1 : p₁.1.1 = p₂.1.1)
    (h2 : ∀ μ : Fin N,
      p₁.1.1.orderEmbOfFin p₁.1.2 (p₁.2 μ) = p₂.1.1.orderEmbOfFin p₂.1.2 (p₂.2 μ)) :
    p₁ = p₂ := by
  rcases p₁ with ⟨⟨S₁, hS₁⟩, σ₁⟩
  rcases p₂ with ⟨⟨S₂, hS₂⟩, σ₂⟩
  dsimp only at h1 h2
  subst h1
  congr 1
  exact Equiv.ext fun μ ↦ (S₁.orderEmbOfFin hS₁).injective (h2 μ)

private noncomputable def orderedConfigEquiv {L N : ℕ} :
    ({S : Finset (Fin L) // S.card = N} × Equiv.Perm (Fin N)) ≃
      {j : Fin N → Fin L // Function.Injective j} where
  toFun p :=
    ⟨fun μ ↦ p.1.1.orderEmbOfFin p.1.2 (p.2 μ),
      (p.1.1.orderEmbOfFin p.1.2).injective.comp p.2.injective⟩
  invFun j :=
    let S : Finset (Fin L) := Finset.univ.image j.1
    have hS : S.card = N := by
      rw [Finset.card_image_of_injective _ j.2, Finset.card_univ, Fintype.card_fin]
    let σ : Equiv.Perm (Fin N) :=
      (injToSubsetEquiv j.1 j.2).trans (S.orderIsoOfFin hS).symm.toEquiv
    (⟨S, hS⟩, σ)
  left_inv := by
    rintro ⟨⟨S, hS⟩, σ⟩
    have hrange : Finset.univ.image (fun μ ↦ S.orderEmbOfFin hS (σ μ)) = S := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨μ, rfl⟩
        exact S.orderEmbOfFin_mem hS (σ μ)
      · intro hx
        refine ⟨σ.symm ((S.orderIsoOfFin hS).symm ⟨x, hx⟩), ?_⟩
        rw [← Finset.coe_orderIsoOfFin_apply, Equiv.apply_symm_apply, OrderIso.apply_symm_apply]
    refine prod_perm_eq_of_orderEmb_eq hrange fun μ ↦ ?_
    dsimp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv]
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    rfl
  right_inv := by
    rintro ⟨j, hj⟩
    ext μ
    dsimp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv]
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
    rfl

/-- Equivalence between the $N$-tuple configuration sum and the sum over ordered $N$-site
subsets $S \in \binom{\mathrm{Fin}\,L}{N}$ (`Finset.powersetCard N Finset.univ`). -/
theorem slaterTwistExpectation_eq_sum_powersetCard {L N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin L)) (q : ℤ) :
    slaterTwistExpectation Φ q =
      ∑ S ∈ Finset.powersetCard N (Finset.univ : Finset (Fin L)),
        if hS : S.card = N then
          starRingEnd ℂ (slaterDetState Φ fun μ ↦ S.orderEmbOfFin hS μ) *
            slaterDetState (fun l ↦ oneBodyTwist L q (Φ l)) fun μ ↦ S.orderEmbOfFin hS μ
        else 0 := by
  rw [slaterTwistExpectation_def]
  have h_inj_sum :
      (∑ j : Fin N → Fin L,
        starRingEnd ℂ (slaterDetState Φ j) *
          slaterDetState (fun l ↦ oneBodyTwist L q (Φ l)) j) =
      ∑ j : {j : Fin N → Fin L // Function.Injective j},
        starRingEnd ℂ (slaterDetState Φ j.1) *
          slaterDetState (fun l ↦ oneBodyTwist L q (Φ l)) j.1 := by
    rw [← Finset.sum_subtype (Finset.univ.filter Function.Injective)
      (fun j ↦ by simp)
      (fun j ↦ starRingEnd ℂ (slaterDetState Φ j) *
        slaterDetState (fun l ↦ oneBodyTwist L q (Φ l)) j)]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_).symm
    have hnot_inj : ¬ Function.Injective j := by simpa using hnot
    simp [slaterDetState_eq_zero_of_not_injective Φ hnot_inj]
  rw [h_inj_sum, ← orderedConfigEquiv.sum_comp, Fintype.sum_prod_type]
  have h_perm_sum :
      ∀ S : {S : Finset (Fin L) // S.card = N},
        (∑ σ : Equiv.Perm (Fin N),
          starRingEnd ℂ (slaterDetState Φ (orderedConfigEquiv (S, σ)).1) *
            slaterDetState (fun l ↦ oneBodyTwist L q (Φ l)) (orderedConfigEquiv (S, σ)).1) =
        (Nat.factorial N : ℂ) *
          (starRingEnd ℂ (slaterDetState Φ fun μ ↦ S.1.orderEmbOfFin S.2 μ) *
            slaterDetState (fun l ↦ oneBodyTwist L q (Φ l))
              fun μ ↦ S.1.orderEmbOfFin S.2 μ) := by
    intro S
    have hterm :
        ∀ σ : Equiv.Perm (Fin N),
          starRingEnd ℂ (slaterDetState Φ (orderedConfigEquiv (S, σ)).1) *
            slaterDetState (fun l ↦ oneBodyTwist L q (Φ l)) (orderedConfigEquiv (S, σ)).1 =
          starRingEnd ℂ (slaterDetState Φ fun μ ↦ S.1.orderEmbOfFin S.2 μ) *
            slaterDetState (fun l ↦ oneBodyTwist L q (Φ l))
              fun μ ↦ S.1.orderEmbOfFin S.2 μ := by
      intro σ
      have heq : (orderedConfigEquiv (S, σ)).1 = (fun μ ↦ S.1.orderEmbOfFin S.2 μ) ∘ σ := rfl
      rw [heq, slaterDetState_comp_perm, slaterDetState_comp_perm]
      have hsign : ((Equiv.Perm.sign σ : ℂ)) * ((Equiv.Perm.sign σ : ℂ)) = 1 := by
        rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
        simp
      simp only [map_mul, map_intCast]
      calc ((Equiv.Perm.sign σ : ℂ)) *
              starRingEnd ℂ (slaterDetState Φ fun μ ↦ S.1.orderEmbOfFin S.2 μ) *
              (((Equiv.Perm.sign σ : ℂ)) *
                slaterDetState (fun l ↦ oneBodyTwist L q (Φ l))
                  fun μ ↦ S.1.orderEmbOfFin S.2 μ)
          = (((Equiv.Perm.sign σ : ℂ)) * ((Equiv.Perm.sign σ : ℂ))) *
              (starRingEnd ℂ (slaterDetState Φ fun μ ↦ S.1.orderEmbOfFin S.2 μ) *
                slaterDetState (fun l ↦ oneBodyTwist L q (Φ l))
                  fun μ ↦ S.1.orderEmbOfFin S.2 μ) := by ring
        _ = starRingEnd ℂ (slaterDetState Φ fun μ ↦ S.1.orderEmbOfFin S.2 μ) *
              slaterDetState (fun l ↦ oneBodyTwist L q (Φ l))
                fun μ ↦ S.1.orderEmbOfFin S.2 μ := by rw [hsign, one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  simp_rw [h_perm_sum, ← Finset.mul_sum]
  have hfact : (Nat.factorial N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [← mul_assoc, inv_mul_cancel₀ hfact, one_mul]
  have h_sub_lhs :
      (∑ S : {S : Finset (Fin L) // S.card = N},
        starRingEnd ℂ (slaterDetState Φ fun μ ↦ S.1.orderEmbOfFin S.2 μ) *
          slaterDetState (fun l ↦ oneBodyTwist L q (Φ l)) fun μ ↦ S.1.orderEmbOfFin S.2 μ) =
      ∑ S : {S : Finset (Fin L) // S.card = N},
        if hS : S.1.card = N then
          starRingEnd ℂ (slaterDetState Φ fun μ ↦ S.1.orderEmbOfFin hS μ) *
            slaterDetState (fun l ↦ oneBodyTwist L q (Φ l)) fun μ ↦ S.1.orderEmbOfFin hS μ
        else 0 := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp [S.2]
  rw [h_sub_lhs]
  exact (Finset.sum_subtype (Finset.powersetCard N (Finset.univ : Finset (Fin L)))
    (p := fun S : Finset (Fin L) ↦ S.card = N)
    (fun S ↦ by simp [Finset.mem_powersetCard])
    (fun S ↦ if hS : S.card = N then
      starRingEnd ℂ (slaterDetState Φ fun μ ↦ S.orderEmbOfFin hS μ) *
        slaterDetState (fun l ↦ oneBodyTwist L q (Φ l)) fun μ ↦ S.orderEmbOfFin hS μ
    else 0)).symm

/-- **Many-body Slater determinant overlap theorem (Eq. 23 of `arXiv:2408.16876v1`)**:
the expectation value $Z_q = \langle \Psi | \hat{U}^q | \Psi \rangle$ of the many-body twist
operator in an $N$-particle Slater determinant state equals the $N \times N$ determinant of
single-particle overlap matrix elements:
$Z_q = \det\left[\langle \Phi_\lambda | \hat{u}^q | \Phi_{\lambda'} \rangle\right]$. -/
theorem slaterTwistExpectation_eq_det {L N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin L)) (q : ℤ) :
    slaterTwistExpectation Φ q =
      Matrix.det (Matrix.of fun l l' ↦ ⟪Φ l, oneBodyTwist L q (Φ l')⟫_ℂ) := by
  rw [slaterTwistExpectation_def]
  set M : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun l l' ↦ ⟪Φ l, oneBodyTwist L q (Φ l')⟫_ℂ
  have h_expand :
      ∀ j : Fin N → Fin L,
        starRingEnd ℂ (slaterDetState Φ j) *
            slaterDetState (fun l ↦ oneBodyTwist L q (Φ l)) j =
          ∑ σ : Equiv.Perm (Fin N), ∑ τ : Equiv.Perm (Fin N),
            ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
              ∏ μ : Fin N,
                starRingEnd ℂ (Φ (σ μ) (j μ)) * (oneBodyTwist L q (Φ (τ μ))) (j μ) := by
    intro j
    simp only [slaterDetState_def, Matrix.det_apply', Matrix.of_apply,
      map_sum, map_mul, map_intCast, map_prod, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    calc ((Equiv.Perm.sign σ : ℂ) * ∏ x : Fin N, starRingEnd ℂ (Φ (σ x) (j x))) *
            ((Equiv.Perm.sign τ : ℂ) * ∏ x : Fin N, (oneBodyTwist L q (Φ (τ x))) (j x))
        = ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
            ((∏ x : Fin N, starRingEnd ℂ (Φ (σ x) (j x))) *
              (∏ x : Fin N, (oneBodyTwist L q (Φ (τ x))) (j x))) := by ring
      _ = ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
            ∏ μ : Fin N,
              starRingEnd ℂ (Φ (σ μ) (j μ)) * (oneBodyTwist L q (Φ (τ μ))) (j μ) := by
          rw [← Finset.prod_mul_distrib]
  simp_rw [h_expand]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, 2, σ]
    rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have h_prod_sum :
      ∀ σ τ : Equiv.Perm (Fin N),
        (∑ j : Fin N → Fin L,
          ∏ μ : Fin N,
            starRingEnd ℂ (Φ (σ μ) (j μ)) * (oneBodyTwist L q (Φ (τ μ))) (j μ)) =
        ∏ μ : Fin N, M (σ μ) (τ μ) := by
    intro σ τ
    simp only [M, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.prod_congr rfl fun μ _ ↦ mul_comm _ _
  simp_rw [h_prod_sum]
  have h_reindex :
      ∀ σ : Equiv.Perm (Fin N),
        (∑ τ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) *
            ∏ μ : Fin N, M (σ μ) (τ μ)) =
        Matrix.det M := by
    intro σ
    rw [← Matrix.det_transpose, Matrix.det_apply']
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight σ⁻¹) fun ρ : Equiv.Perm (Fin N) ↦
      (Equiv.Perm.sign ρ : ℂ) * ∏ l : Fin N, Mᵀ (ρ l) l)
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hsign :
        ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ)) =
          (Equiv.Perm.sign (τ * σ⁻¹) : ℂ) := by
      rw [map_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul, mul_comm]
    have hprod :
        (∏ μ : Fin N, M (σ μ) (τ μ)) = ∏ l : Fin N, Mᵀ ((τ * σ⁻¹) l) l := by
      refine Eq.trans ?_ (Equiv.prod_comp σ fun l : Fin N ↦ Mᵀ ((τ * σ⁻¹) l) l)
      refine Finset.prod_congr rfl fun μ _ ↦ ?_
      simp [Matrix.transpose_apply, Equiv.Perm.mul_apply]
    rw [hsign, hprod]
    rfl
  simp_rw [h_reindex, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc]
  have hfact : (Nat.factorial N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  rw [inv_mul_cancel₀ hfact, one_mul]

/-- Normalization $Z_0 = 1$ for any orthonormal family of $N$ single-particle orbitals
(Section II.A / Section III of `arXiv:2408.16876v1`). -/
theorem slaterTwistExpectation_zero {L N : ℕ}
    {Φ : Fin N → EuclideanSpace ℂ (Fin L)} (hΦ : Orthonormal ℂ Φ) :
    slaterTwistExpectation Φ 0 = 1 := by
  rw [slaterTwistExpectation_eq_det, oneBodyTwist_zero]
  have hmat :
      (Matrix.of fun l l' : Fin N ↦ ⟪Φ l, (LinearMap.id : _ →ₗ[ℂ] _) (Φ l')⟫_ℂ) = 1 := by
    ext l l'
    by_cases h : l = l'
    · subst h
      simp [hΦ.1 l]
    · simp [h, hΦ.2 h]
  rw [hmat, Matrix.det_one]

/-- Hermitian symmetry $Z_{-q} = \overline{Z_q}$ of the many-body Slater determinant twist
expectation value (Section II.C, line 146 & Eq. 23 of `arXiv:2408.16876v1`). -/
theorem slaterTwistExpectation_neg {L N : ℕ}
    (Φ : Fin N → EuclideanSpace ℂ (Fin L)) (q : ℤ) :
    slaterTwistExpectation Φ (-q) = starRingEnd ℂ (slaterTwistExpectation Φ q) := by
  rw [slaterTwistExpectation_eq_det, slaterTwistExpectation_eq_det]
  change _ = star (Matrix.det _)
  rw [← Matrix.det_conjTranspose]
  congr 1
  ext l l'
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Complex.star_def, inner_conj_symm]
  have hunit := oneBodyTwist_inner L (-q) (oneBodyTwist L q (Φ l)) (Φ l')
  have hcomp : oneBodyTwist L (-q) (oneBodyTwist L q (Φ l)) = Φ l := by
    have hadd := LinearMap.congr_fun (oneBodyTwist_add L (-q) q) (Φ l)
    rw [neg_add_cancel, oneBodyTwist_zero, LinearMap.id_apply] at hadd
    exact hadd.symm
  rw [← hunit, hcomp]

/-! ### Single-Particle Specialization and Free-Fermion ($W = 0$) Plane Waves (Line 308) -/

/-- Single-particle ($N = 1$) Slater determinant reduces to the orbital amplitude $\psi(j_0)$. -/
theorem slaterDetState_fin_one {L : ℕ} (ψ : EuclideanSpace ℂ (Fin L)) (j : Fin 1 → Fin L) :
    slaterDetState (fun _ : Fin 1 ↦ ψ) j = ψ (j 0) := by
  rw [slaterDetState_def, Matrix.det_fin_one]
  rfl

/-- Single-particle ($N = 1$) twist expectation value equals the one-body matrix element
$\langle \psi | \hat{u}^q | \psi \rangle = \sum_{j=0}^{L-1} \psi^*(j) e^{i \frac{2\pi q}{L} j}
\psi(j)$ (Eq. 24 of `arXiv:2408.16876v1`). -/
theorem slaterTwistExpectation_fin_one {L : ℕ}
    (ψ : EuclideanSpace ℂ (Fin L)) (q : ℤ) :
    slaterTwistExpectation (fun _ : Fin 1 ↦ ψ) q =
      ∑ j : Fin L,
        starRingEnd ℂ (ψ j) *
          (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
            ψ j) := by
  rw [slaterTwistExpectation_eq_det, Matrix.det_fin_one]
  simp only [Matrix.of_apply, PiLp.inner_apply, oneBodyTwist_apply, RCLike.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Normalized Bloch plane-wave state $\psi_m(j) = L^{-1/2} \exp\left(i \frac{2\pi m}{L} j\right)$
with discrete crystal momentum $k_m = 2\pi m / L$ on the $L$-site periodic lattice. -/
noncomputable def planeWaveState (L : ℕ) (m : ℤ) : EuclideanSpace ℂ (Fin L) :=
  WithLp.toLp 2 fun j : Fin L ↦
    (((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ))

lemma planeWaveState_def (L : ℕ) (m : ℤ) :
    planeWaveState L m = WithLp.toLp 2 fun j : Fin L ↦
      (((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ)) := by
  unfold planeWaveState; rfl

@[simp]
lemma planeWaveState_apply (L : ℕ) (m : ℤ) (j : Fin L) :
    planeWaveState L m j =
      (((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ)) := by
  rw [planeWaveState_def]

private lemma exp_planeWave_step (L : ℕ) [NeZero L] (m : ℤ) (j : Fin L) :
    Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * ((j + 1).val : ℂ)) =
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ))) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  let q_div : ℕ := (j.val + 1) / L
  have hmod : ((j + 1).val : ℂ) + (L : ℂ) * (q_div : ℂ) = (j.val : ℂ) + 1 := by
    have hnat : (j + 1).val + L * q_div = j.val + 1 := by
      dsimp only [q_div]
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      exact Nat.mod_add_div (j.val + 1) L
    exact_mod_cast hnat
  have harg :
      Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * ((j + 1).val : ℂ) +
        (q_div : ℂ) * ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
      Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ) +
        Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) := by
    have hsplit : ((j + 1).val : ℂ) = (j.val : ℂ) + 1 - (L : ℂ) * (q_div : ℂ) := by
      linear_combination hmod
    rw [hsplit]
    field_simp [hL]
    ring
  have hper :
      Complex.exp ((q_div : ℂ) * ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) = 1 := by
    have hmul :
        (q_div : ℂ) * ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
          (((q_div : ℤ) * m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  calc Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * ((j + 1).val : ℂ))
      = Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * ((j + 1).val : ℂ)) *
          Complex.exp ((q_div : ℂ) * ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) := by
        rw [hper, mul_one]
    _ = Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * ((j + 1).val : ℂ) +
          (q_div : ℂ) * ((m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))) :=
        (Complex.exp_add _ _).symm
    _ = Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
          Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ))) := by
        rw [harg, Complex.exp_add]

private lemma exp_planeWave_back_step (L : ℕ) [NeZero L] (m : ℤ) (j : Fin L) :
    Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * ((j - 1).val : ℂ)) =
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
        Complex.exp (-Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ))) := by
  have hstep := exp_planeWave_step L m (j - 1)
  rw [sub_add_cancel] at hstep
  calc Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * ((j - 1).val : ℂ))
      = Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * ((j - 1).val : ℂ)) *
          (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ))) *
            Complex.exp (-Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)))) := by
        rw [← Complex.exp_add]
        have h0 :
            Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) +
              -Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) = 0 := by ring
        rw [h0, Complex.exp_zero, mul_one]
    _ = (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * ((j - 1).val : ℂ)) *
          Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)))) *
          Complex.exp (-Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ))) := by ring
    _ = Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
          Complex.exp (-Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ))) := by
        rw [← hstep]

/-- Normalization $\langle \psi_m, \psi_m \rangle = 1$ of the Bloch plane-wave state. -/
theorem planeWaveState_inner_self (L : ℕ) [NeZero L] (m : ℤ) :
    ⟪planeWaveState L m, planeWaveState L m⟫_ℂ = 1 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hamp : (((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (L : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hL_pos]
    norm_num [Real.rpow_neg_one]
  simp only [PiLp.inner_apply, planeWaveState_apply, RCLike.inner_apply]
  have hterm :
      ∀ j : Fin L,
        ((((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ))) *
          starRingEnd ℂ ((((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ))) =
        (L : ℂ)⁻¹ := by
    intro j
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_natCast,
      map_intCast, map_ofNat]
    have hphase :
        Complex.exp (-Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
          Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have h0 :
          -Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ) +
            Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    calc ((((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ))) *
          ((((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ)))
        = ((((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
              Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ))) := by
          ring
      _ = (L : ℂ)⁻¹ := by rw [hamp, hphase, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ hL_ne

/-- **Free-fermion ($W = 0, \phi = 0$) Bloch plane-wave eigenstate theorem (Section VI, line 308
of `arXiv:2408.16876v1`)**: $\psi_m(j) = L^{-1/2} \exp(i \frac{2\pi m}{L} j)$ is an eigenvector
of `aubryAndreHamiltonian L t 0 α 0` with energy eigenvalue $-2 t \cos(2\pi m / L)$. -/
theorem aubryAndreHamiltonian_free_planeWaveState (L : ℕ) [NeZero L] (t α : ℝ) (m : ℤ) :
    aubryAndreHamiltonian L t 0 α 0 (planeWaveState L m) =
      ((-2 * t * Real.cos (2 * Real.pi * (m : ℝ) / (L : ℝ)) : ℝ) : ℂ) •
        planeWaveState L m := by
  ext j
  simp only [aubryAndreHamiltonian_apply, planeWaveState_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, zero_mul, add_zero]
  rw [exp_planeWave_step, exp_planeWave_back_step]
  have hcos :
      Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ))) +
        Complex.exp (-Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ))) =
      2 * (Real.cos (2 * Real.pi * (m : ℝ) / (L : ℝ)) : ℂ) := by
    have h1 : Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) =
        ((2 * Real.pi * (m : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : -Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) =
        -((2 * Real.pi * (m : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, h2, ← Complex.two_cos, Complex.ofReal_cos]
  calc -(t : ℂ) *
        ((((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
              Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)))) +
          (((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
              Complex.exp (-Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)))))
      = -(t : ℂ) *
          (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ))) +
            Complex.exp (-Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)))) *
          ((((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ))) := by
        ring
    _ = ((-2 * t * Real.cos (2 * Real.pi * (m : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
          ((((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ))) := by
        rw [hcos]
        push_cast
        ring

/-- Normalization $Z_0 = 1$ for a Bloch plane-wave eigenstate $\psi_m$. -/
theorem planeWaveState_twistExpectation_zero (L : ℕ) [NeZero L] (m : ℤ) :
    slaterTwistExpectation (fun _ : Fin 1 ↦ planeWaveState L m) 0 = 1 := by
  have hortho : Orthonormal ℂ (fun _ : Fin 1 ↦ planeWaveState L m) := by
    refine ⟨fun _ ↦ ?_, fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij⟩
    have h1 := planeWaveState_inner_self L m
    rw [inner_self_eq_norm_sq_to_K] at h1
    have h2 : ‖planeWaveState L m‖ ^ 2 = 1 := Complex.ofReal_inj.mp (by simpa using h1)
    nlinarith [norm_nonneg (planeWaveState L m)]
  exact slaterTwistExpectation_zero hortho

/-- Vanishing of nonzero discrete twist expectations $Z_q = 0$ for $1 \le q < L$ in a Bloch
plane-wave eigenstate $\psi_m$ (Section VI, line 308 of `arXiv:2408.16876v1`). -/
theorem planeWaveState_twistExpectation_eq_zero (L : ℕ) [NeZero L] (m : ℤ) {q : ℤ}
    (hq1 : 1 ≤ q) (hqL : q < (L : ℤ)) :
    slaterTwistExpectation (fun _ : Fin 1 ↦ planeWaveState L m) q = 0 := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hamp : (((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      (L : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hL_pos]
    norm_num [Real.rpow_neg_one]
  rw [slaterTwistExpectation_fin_one]
  let ζ : ℂ := Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)))
  have hterm :
      ∀ j : Fin L,
        starRingEnd ℂ (planeWaveState L m j) *
            (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
              planeWaveState L m j) =
          (L : ℂ)⁻¹ * ζ ^ j.val := by
    intro j
    simp only [planeWaveState_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_natCast,
      map_intCast, map_ofNat]
    have hphase :
        Complex.exp (-Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
            (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
              Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ))) =
          ζ ^ j.val := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1
      ring
    calc (((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
            (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
              ((((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ))))
        = ((((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((L : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
              (Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ)) * (j.val : ℂ)) *
                Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (L : ℂ)) *
                  (j.val : ℂ)))) := by
          ring
      _ = (L : ℂ)⁻¹ * ζ ^ j.val := by rw [hamp, hphase]
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  have hζ_pow : ζ ^ L = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have harg : (L : ℂ) * (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ))) =
        (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      field_simp [hL_ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hq_eq : (q : ℂ) = (n : ℂ) * (L : ℂ) := by
      have hn' : (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ))) * (L : ℂ) =
          ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (L : ℂ) := by rw [hn]
      have hq' : (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          ((n : ℂ) * (L : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
        calc (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
            = (Complex.I * (2 * (Real.pi : ℂ) * (q : ℂ) / (L : ℂ))) * (L : ℂ) := by
              field_simp [hL_ne]
          _ = ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * (L : ℂ) := hn'
          _ = ((n : ℂ) * (L : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      exact mul_right_cancel₀ h2piI hq'
    have hq_int : q = n * (L : ℤ) := by exact_mod_cast hq_eq
    have hL_pos_int : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr (NeZero.pos L)
    rcases le_or_gt n 0 with hn0 | hn1
    · have : n * (L : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn0 (le_of_lt hL_pos_int)
      omega
    · have : (L : ℤ) ≤ n * (L : ℤ) :=
        le_mul_of_one_le_left (le_of_lt hL_pos_int) (by omega)
      omega
  have hgeom : (∑ k ∈ Finset.range L, ζ ^ k) * (ζ - 1) = 0 := by
    rw [geom_sum_mul, hζ_pow, sub_self]
  have hsum_zero : ∑ k ∈ Finset.range L, ζ ^ k = 0 :=
    (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
  rw [hsum_zero, mul_zero]

/-- **Extended-phase geometric Binder cumulant $U_4 = 1/2$ for every free-fermion ($W = 0$)
Bloch plane-wave eigenstate (Section VI, line 308 and Eqs. `\label{eqn:C2C4}`–`\label{eqn:U4}`
of `arXiv:2408.16876v1`)**: for any periodic ring of size $L \ge 3$, a plane-wave eigenstate
$\psi_m$ satisfies $Z_0 = 1$, $Z_1 = 0$, $Z_2 = 0$, and hence
$U_4 = -\frac{1}{3} \frac{C_4}{C_2^2} = \frac{1}{2}$. -/
theorem planeWaveState_geometricBinderCumulant_eq_half (L : ℕ) [NeZero L] (hL : 3 ≤ L)
    (m : ℤ) :
    let Z : ℤ → ℂ := fun q ↦ slaterTwistExpectation (fun _ : Fin 1 ↦ planeWaveState L m) q
    let C₂ : ℝ := (L : ℝ) ^ 2 / (2 * Real.pi ^ 2) * (1 - ‖Z 1‖)
    let C₄ : ℝ := (L : ℝ) ^ 4 / (8 * Real.pi ^ 4) * (-‖Z 2‖ + 4 * ‖Z 1‖ - 3)
    Z 0 = 1 ∧ Z 1 = 0 ∧ Z 2 = 0 ∧ -(1 / 3 : ℝ) * (C₄ / C₂ ^ 2) = 1 / 2 := by
  intro Z C₂ C₄
  have hZ0 : Z 0 = 1 := planeWaveState_twistExpectation_zero L m
  have hZ1 : Z 1 = 0 := planeWaveState_twistExpectation_eq_zero L m (by decide) (by omega)
  have hZ2 : Z 2 = 0 := planeWaveState_twistExpectation_eq_zero L m (by decide) (by omega)
  refine ⟨hZ0, hZ1, hZ2, ?_⟩
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp only [C₂, C₄]
  rw [hZ1, hZ2]
  simp only [norm_zero, sub_zero, neg_zero, mul_zero, zero_add]
  field_simp [hL_ne, hpi_ne]
  norm_num

end Papers.arxiv_2408_16876
