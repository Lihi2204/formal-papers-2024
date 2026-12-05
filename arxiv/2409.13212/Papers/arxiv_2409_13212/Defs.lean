module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shushi Harashita, Yuya Yamamoto, "The
   multiplicity-one theorem for the superspeciality of curves of genus two", arXiv:2409.13212,
   https://arxiv.org/abs/2409.13212. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Core Definitions for the Multiplicity-One Theorem for Genus-Two Curves

This module defines the shared mathematical objects used across the formalization of Harashita and
Yamamoto's multiplicity-one theorem for the superspeciality of genus-two curves in Rosenhain form
(`arXiv:2409.13212`):

- The Lauricella hypergeometric series $F_D$ in three variables on `MvPowerSeries (Fin 3) K`
  and its system of partial differential operators $\mathcal{D}_\ell$ and $\mathcal{D}_{\ell, m}$
  on both `MvPowerSeries (Fin 3) R` and `MvPolynomial (Fin 3) R`.
- The Rosenhain polynomial $f(x) = x(x - 1) \prod_{k=1}^{2g-1} (x - z_k)$, its power coefficients
  $c_k$, its Cartier–Manin matrix $M = (c_{ip - j})_{1 \le i, j \le g}$, and the genus-two
  Cartier–Manin ideal $I = (c_{p-1}, c_{2p-1}, c_{p-2}, c_{2p-2})$.
- The Ohashi–Harashita truncation parameters $(a', b', c', d')$, support $\mathsf{supp}^{(i,j)}$,
  rational hypergeometric coefficients $A^{(i,j)}_{n_1, n_2, n_3}$, and truncated polynomials
  $\widetilde{\mathcal{F}}_{i,j}$ over $\mathbb{Q}$ and $\mathbb{F}_p$.
- The Jacobian matrix of a polynomial family and the $3 \times 4$ Cartier–Manin Jacobian matrix.

## Source correspondence

- `def:Appell`, `eq:Appell3` (`Proof_ver.tex:361-369`): `lauricellaCoeff`, `lauricellaSeries`.
- `eq:Dl`, `thm:main1` (`Proof_ver.tex:270-284, 374-418`): `lauricellaOpPS`, `lauricellaAuxOpPS`,
  `lauricellaOp`, `lauricellaAuxOp`, `lauricellaOpCharP`, `lauricellaAuxOpHalf`.
- `def:CMMatrix` (`Proof_ver.tex:672-687`): `rosenhainPoly`, `cartierManinCoeff`,
  `cartierManinMatrix`, `cartierManinIdeal`.
- `def:Truncation`, `eq:Aij`, `eq:supp` (`Proof_ver.tex:696-746`): `truncParamA`, `truncParamB`,
  `truncParamC`, `truncParamD`, `truncSupport`, `truncCoeffQ`, `truncLauricellaQ`,
  `truncLauricella`.
- `JacobianMatrix` (`Proof_ver.tex:1221, 1834-1841`): `jacobianMatrix`, `cartierManinJacobian`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_13212

open MvPolynomial Finsupp

section Lauricella

/-- Total degree of a 3-variable exponent multi-index `n : Fin 3 →₀ ℕ`. -/
def multiDeg (n : Fin 3 →₀ ℕ) : ℕ :=
  n 0 + n 1 + n 2

@[simp]
theorem multiDeg_zero : multiDeg 0 = 0 := by
  simp [multiDeg]

@[simp]
theorem multiDeg_single (k : Fin 3) (m : ℕ) : multiDeg (Finsupp.single k m) = m := by
  fin_cases k <;> simp [multiDeg]

theorem multiDeg_add (m n : Fin 3 →₀ ℕ) : multiDeg (m + n) = multiDeg m + multiDeg n := by
  simp only [multiDeg, Finsupp.add_apply]
  omega

theorem multiDeg_eq_sum (n : Fin 3 →₀ ℕ) : multiDeg n = ∑ k : Fin 3, n k := by
  simp [multiDeg, Fin.sum_univ_three]

/-- The rising factorial `(x; n) = x (x + 1) ... (x + n - 1)` via `ascPochhammer`. -/
noncomputable def poch {R : Type*} [CommSemiring R] (x : R) (n : ℕ) : R :=
  (ascPochhammer R n).eval x

@[simp]
theorem poch_zero {R : Type*} [CommSemiring R] (x : R) : poch x 0 = 1 := by
  simp [poch]

theorem poch_succ {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    poch x (n + 1) = poch x n * (x + n) := by
  simp [poch, ascPochhammer_succ_right]

theorem poch_succ_left {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    poch x (n + 1) = x * poch (x + 1) n := by
  simp [poch, ascPochhammer_succ_left]

@[simp]
theorem poch_one {R : Type*} [CommSemiring R] (n : ℕ) : poch (1 : R) n = (n.factorial : R) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [poch_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_comm (k.factorial : R), add_comm (1 : R)]

/-- The `(n₁, n₂, n₃)`-coefficient $A_{n_1, n_2, n_3}$ of the Lauricella hypergeometric series
$F_D(a, b_1, b_2, b_3, c; z_1, z_2, z_3)$ over a field `K`. -/
noncomputable def lauricellaCoeff {K : Type*} [Field K]
    (a : K) (b : Fin 3 → K) (c : K) (n : Fin 3 →₀ ℕ) : K :=
  (poch a (multiDeg n) * ∏ k : Fin 3, poch (b k) (n k)) /
    (poch c (multiDeg n) * ∏ k : Fin 3, poch (1 : K) (n k))

theorem lauricellaCoeff_def {K : Type*} [Field K]
    (a : K) (b : Fin 3 → K) (c : K) (n : Fin 3 →₀ ℕ) :
    lauricellaCoeff a b c n =
      (poch a (multiDeg n) * ∏ k : Fin 3, poch (b k) (n k)) /
        (poch c (multiDeg n) * ∏ k : Fin 3, poch (1 : K) (n k)) :=
  rfl

/-- The Lauricella hypergeometric series of type (D) in three variables as an element of
`MvPowerSeries (Fin 3) K`. -/
noncomputable def lauricellaSeries {K : Type*} [Field K]
    (a : K) (b : Fin 3 → K) (c : K) : MvPowerSeries (Fin 3) K :=
  fun n ↦ lauricellaCoeff a b c n

@[simp]
theorem coeff_lauricellaSeries {K : Type*} [Field K]
    (a : K) (b : Fin 3 → K) (c : K) (n : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff n (lauricellaSeries a b c) = lauricellaCoeff a b c n :=
  rfl

/-- The partial differential operator $\mathcal{D}_\ell$ of the Lauricella $F_D$ system acting on
`MvPowerSeries (Fin 3) R`. -/
noncomputable def lauricellaOpPS {R : Type*} [CommRing R]
    (a : R) (b : Fin 3 → R) (c : R) (ℓ : Fin 3) (w : MvPowerSeries (Fin 3) R) :
    MvPowerSeries (Fin 3) R :=
  MvPowerSeries.X ℓ * (1 - MvPowerSeries.X ℓ) *
      MvPowerSeries.pderiv ℓ (MvPowerSeries.pderiv ℓ w) +
    ∑ k ∈ Finset.univ.erase ℓ,
      MvPowerSeries.X k * (1 - MvPowerSeries.X ℓ) *
        MvPowerSeries.pderiv ℓ (MvPowerSeries.pderiv k w) +
    (MvPowerSeries.C c - MvPowerSeries.C (a + b ℓ + 1) * MvPowerSeries.X ℓ) *
      MvPowerSeries.pderiv ℓ w -
    ∑ k ∈ Finset.univ.erase ℓ,
      MvPowerSeries.C (b ℓ) * MvPowerSeries.X k * MvPowerSeries.pderiv k w -
    MvPowerSeries.C (a * b ℓ) * w

/-- The auxiliary partial differential operator $\mathcal{D}_{\ell, m}$ of the Lauricella $F_D$
system acting on `MvPowerSeries (Fin 3) R`. -/
noncomputable def lauricellaAuxOpPS {R : Type*} [CommRing R]
    (b : Fin 3 → R) (ℓ m : Fin 3) (w : MvPowerSeries (Fin 3) R) :
    MvPowerSeries (Fin 3) R :=
  (MvPowerSeries.X ℓ - MvPowerSeries.X m) *
      MvPowerSeries.pderiv ℓ (MvPowerSeries.pderiv m w) +
    MvPowerSeries.C (b ℓ) * MvPowerSeries.pderiv m w -
    MvPowerSeries.C (b m) * MvPowerSeries.pderiv ℓ w

/-- The partial differential operator $\mathcal{D}_\ell$ of the Lauricella $F_D$ system acting on
`MvPolynomial (Fin 3) R`. -/
noncomputable def lauricellaOp {R : Type*} [CommRing R]
    (a : R) (b : Fin 3 → R) (c : R) (ℓ : Fin 3) (f : MvPolynomial (Fin 3) R) :
    MvPolynomial (Fin 3) R :=
  X ℓ * (1 - X ℓ) * pderiv ℓ (pderiv ℓ f) +
    ∑ k ∈ Finset.univ.erase ℓ,
      X k * (1 - X ℓ) * pderiv ℓ (pderiv k f) +
    (C c - C (a + b ℓ + 1) * X ℓ) * pderiv ℓ f -
    ∑ k ∈ Finset.univ.erase ℓ,
      C (b ℓ) * X k * pderiv k f -
    C (a * b ℓ) * f

/-- The auxiliary partial differential operator $\mathcal{D}_{\ell, m}$ acting on
`MvPolynomial (Fin 3) R`. -/
noncomputable def lauricellaAuxOp {R : Type*} [CommRing R]
    (b : Fin 3 → R) (ℓ m : Fin 3) (f : MvPolynomial (Fin 3) R) :
    MvPolynomial (Fin 3) R :=
  (X ℓ - X m) * pderiv ℓ (pderiv m f) +
    C (b ℓ) * pderiv m f -
    C (b m) * pderiv ℓ f

theorem coe_lauricellaOp {R : Type*} [CommRing R]
    (a : R) (b : Fin 3 → R) (c : R) (ℓ : Fin 3) (f : MvPolynomial (Fin 3) R) :
    ((lauricellaOp a b c ℓ f : MvPolynomial (Fin 3) R) : MvPowerSeries (Fin 3) R) =
      lauricellaOpPS a b c ℓ (f : MvPowerSeries (Fin 3) R) := by
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  simp only [lauricellaOp, lauricellaOpPS, map_sub, map_add, map_mul, map_one, map_sum,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X, MvPolynomial.coe_C,
    ← MvPowerSeries.pderiv_coe]

theorem coe_lauricellaAuxOp {R : Type*} [CommRing R]
    (b : Fin 3 → R) (ℓ m : Fin 3) (f : MvPolynomial (Fin 3) R) :
    ((lauricellaAuxOp b ℓ m f : MvPolynomial (Fin 3) R) : MvPowerSeries (Fin 3) R) =
      lauricellaAuxOpPS b ℓ m (f : MvPowerSeries (Fin 3) R) := by
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  simp only [lauricellaAuxOp, lauricellaAuxOpPS, map_sub, map_add, map_mul,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X, MvPolynomial.coe_C,
    ← MvPowerSeries.pderiv_coe]

/-- The specialized differential operator $\mathcal{D}_\ell^{(j)}$ ($j \in \{1, 2\}$, indexed by
`j : Fin 2` as `j.val + 1`) with $a = 5/2 - (j + 1)$, $b_k = 1/2$, $c = 3 - (j + 1)$. -/
noncomputable def lauricellaOpCharP {K : Type*} [Field K]
    (j : Fin 2) (ℓ : Fin 3) (f : MvPolynomial (Fin 3) K) : MvPolynomial (Fin 3) K :=
  lauricellaOp ((5 : K) / 2 - (j.val + 1 : K)) (fun _ ↦ (2 : K)⁻¹) (3 - (j.val + 1 : K)) ℓ f

/-- The specialized auxiliary differential operator $\mathcal{D}_{\ell, m}$ with
$(b_1, b_2, b_3) = (1/2, 1/2, 1/2)$. -/
noncomputable def lauricellaAuxOpHalf {K : Type*} [Field K]
    (ℓ m : Fin 3) (f : MvPolynomial (Fin 3) K) : MvPolynomial (Fin 3) K :=
  lauricellaAuxOp (fun _ ↦ (2 : K)⁻¹) ℓ m f

theorem lauricellaOpCharP_def {K : Type*} [Field K]
    (j : Fin 2) (ℓ : Fin 3) (f : MvPolynomial (Fin 3) K) :
    lauricellaOpCharP j ℓ f =
      lauricellaOp ((5 : K) / 2 - (j.val + 1 : K)) (fun _ ↦ (2 : K)⁻¹) (3 - (j.val + 1 : K)) ℓ f :=
  rfl

theorem lauricellaAuxOpHalf_def {K : Type*} [Field K]
    (ℓ m : Fin 3) (f : MvPolynomial (Fin 3) K) :
    lauricellaAuxOpHalf ℓ m f = lauricellaAuxOp (fun _ ↦ (2 : K)⁻¹) ℓ m f :=
  rfl

end Lauricella

section CartierManin

/-- The universal Rosenhain polynomial $f(x) = x(x - 1)\prod_{k=0}^{2g-2}(x - z_k)$ over
`MvPolynomial (Fin (2 * g - 1)) R`. -/
noncomputable def rosenhainPoly (R : Type*) [CommRing R] (g : ℕ) :
    Polynomial (MvPolynomial (Fin (2 * g - 1)) R) :=
  Polynomial.X * (Polynomial.X - 1) *
    ∏ k : Fin (2 * g - 1), (Polynomial.X - Polynomial.C (MvPolynomial.X k))

/-- The specialized Rosenhain polynomial $f_\lambda(x) = x(x - 1)\prod_{k}(x - \lambda_k)$
over `R` for a point `lam : Fin (2 * g - 1) → R`. -/
noncomputable def rosenhainPolyEval {R : Type*} [CommRing R] {g : ℕ}
    (lam : Fin (2 * g - 1) → R) : Polynomial R :=
  Polynomial.X * (Polynomial.X - 1) *
    ∏ k : Fin (2 * g - 1), (Polynomial.X - Polynomial.C (lam k))

/-- The $x^k$-coefficient $c_k$ of $f(x)^{(p - 1) / 2}$ as a polynomial in $z_1, \dots, z_{2g-1}$.
-/
noncomputable def cartierManinCoeff (R : Type*) [CommRing R] (p g k : ℕ) :
    MvPolynomial (Fin (2 * g - 1)) R :=
  ((rosenhainPoly R g) ^ ((p - 1) / 2)).coeff k

/-- The $g \times g$ universal Cartier–Manin matrix $M = (c_{ip - j})_{1 \le i, j \le g}$
indexed by `i j : Fin g` via `i.val + 1` and `j.val + 1`. -/
noncomputable def cartierManinMatrix (R : Type*) [CommRing R] (p g : ℕ) :
    Matrix (Fin g) (Fin g) (MvPolynomial (Fin (2 * g - 1)) R) :=
  Matrix.of fun i j ↦ cartierManinCoeff R p g ((i.val + 1) * p - (j.val + 1))

/-- The $g \times g$ Cartier–Manin matrix evaluated at a concrete point
`lam : Fin (2 * g - 1) → R`. -/
noncomputable def cartierManinMatrixEval {R : Type*} [CommRing R] (p g : ℕ)
    (lam : Fin (2 * g - 1) → R) : Matrix (Fin g) (Fin g) R :=
  Matrix.of fun i j ↦
    ((rosenhainPolyEval lam) ^ ((p - 1) / 2)).coeff ((i.val + 1) * p - (j.val + 1))

theorem map_rosenhainPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (g : ℕ) :
    (rosenhainPoly R g).map (MvPolynomial.map φ) = rosenhainPoly S g := by
  simp [rosenhainPoly, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_prod]

theorem map_cartierManinCoeff {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (p g k : ℕ) :
    MvPolynomial.map φ (cartierManinCoeff R p g k) = cartierManinCoeff S p g k := by
  rw [cartierManinCoeff, cartierManinCoeff, ← Polynomial.coeff_map, Polynomial.map_pow,
    map_rosenhainPoly]

theorem eval_rosenhainPoly {R : Type*} [CommRing R] {g : ℕ} (lam : Fin (2 * g - 1) → R) :
    (rosenhainPoly R g).map (MvPolynomial.eval lam) = rosenhainPolyEval lam := by
  simp [rosenhainPoly, rosenhainPolyEval, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_prod]

theorem eval_cartierManinCoeff {R : Type*} [CommRing R] (p g k : ℕ)
    (lam : Fin (2 * g - 1) → R) :
    MvPolynomial.eval lam (cartierManinCoeff R p g k) =
      ((rosenhainPolyEval lam) ^ ((p - 1) / 2)).coeff k := by
  rw [cartierManinCoeff, ← Polynomial.coeff_map, Polynomial.map_pow, eval_rosenhainPoly]

theorem eval_cartierManinMatrix {R : Type*} [CommRing R] (p g : ℕ)
    (lam : Fin (2 * g - 1) → R) (i j : Fin g) :
    MvPolynomial.eval lam (cartierManinMatrix R p g i j) =
      cartierManinMatrixEval p g lam i j := by
  simp [cartierManinMatrix, cartierManinMatrixEval, eval_cartierManinCoeff]

/-- The four genus-two Cartier–Manin generators ordered as $(c_{p-1}, c_{2p-1}, c_{p-2}, c_{2p-2})$
matching the column order of the Jacobian matrix $J = (v_{1,1}, v_{2,1}, v_{1,2}, v_{2,2})$. -/
noncomputable def cartierManinTuple (R : Type*) [CommRing R] (p : ℕ) :
    Fin 4 → MvPolynomial (Fin 3) R
  | ⟨0, _⟩ => cartierManinCoeff R p 2 (p - 1)
  | ⟨1, _⟩ => cartierManinCoeff R p 2 (2 * p - 1)
  | ⟨2, _⟩ => cartierManinCoeff R p 2 (p - 2)
  | ⟨3, _⟩ => cartierManinCoeff R p 2 (2 * p - 2)

@[simp]
theorem cartierManinTuple_0 (R : Type*) [CommRing R] (p : ℕ) :
    cartierManinTuple R p 0 = cartierManinCoeff R p 2 (p - 1) := rfl

@[simp]
theorem cartierManinTuple_1 (R : Type*) [CommRing R] (p : ℕ) :
    cartierManinTuple R p 1 = cartierManinCoeff R p 2 (2 * p - 1) := rfl

@[simp]
theorem cartierManinTuple_2 (R : Type*) [CommRing R] (p : ℕ) :
    cartierManinTuple R p 2 = cartierManinCoeff R p 2 (p - 2) := rfl

@[simp]
theorem cartierManinTuple_3 (R : Type*) [CommRing R] (p : ℕ) :
    cartierManinTuple R p 3 = cartierManinCoeff R p 2 (2 * p - 2) := rfl

theorem map_cartierManinTuple {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (p : ℕ) (s : Fin 4) :
    MvPolynomial.map φ (cartierManinTuple R p s) = cartierManinTuple S p s := by
  fin_cases s
  · exact map_cartierManinCoeff φ p 2 (p - 1)
  · exact map_cartierManinCoeff φ p 2 (2 * p - 1)
  · exact map_cartierManinCoeff φ p 2 (p - 2)
  · exact map_cartierManinCoeff φ p 2 (2 * p - 2)

/-- The superspeciality ideal $I = (c_{p-1}, c_{2p-1}, c_{p-2}, c_{2p-2})$ in $R[z_1, z_2, z_3]$.
-/
noncomputable def cartierManinIdeal (R : Type*) [CommRing R] (p : ℕ) :
    Ideal (MvPolynomial (Fin 3) R) :=
  Ideal.span (Set.range (cartierManinTuple R p))

theorem cartierManinIdeal_eq_span_four (R : Type*) [CommRing R] (p : ℕ) :
    cartierManinIdeal R p =
      Ideal.span ({cartierManinCoeff R p 2 (p - 1), cartierManinCoeff R p 2 (2 * p - 1),
        cartierManinCoeff R p 2 (p - 2), cartierManinCoeff R p 2 (2 * p - 2)} :
          Set (MvPolynomial (Fin 3) R)) := by
  unfold cartierManinIdeal
  congr 1
  ext f
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, rfl⟩
    fin_cases s <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

end CartierManin

section Truncation

/-- Rational parameter $a' = 5/2 - (j + 1)$ for $j \in \mathrm{Fin}\ 2$. -/
def truncParamA (j : Fin 2) : ℚ :=
  (5 : ℚ) / 2 - (j.val + 1 : ℚ)

/-- Rational parameter $b' = 1/2$. -/
def truncParamB : ℚ :=
  (1 : ℚ) / 2

/-- Rational parameter $c' = 3 - (j + 1)$ for $j \in \mathrm{Fin}\ 2$. -/
def truncParamC (j : Fin 2) : ℚ :=
  3 - (j.val + 1 : ℚ)

/-- Degree parameter $d' = 5 \cdot \frac{p - 1}{2} + (j + 1) - (i + 1) p$ for
$i, j \in \mathrm{Fin}\ 2$. -/
def truncParamD (p : ℕ) (i j : Fin 2) : ℕ :=
  (p - 1) / 2 * 5 + (j.val + 1) - (i.val + 1) * p

theorem truncParamD_def (p : ℕ) (i j : Fin 2) :
    truncParamD p i j = (p - 1) / 2 * 5 + (j.val + 1) - (i.val + 1) * p :=
  rfl

@[simp]
theorem truncParamA_zero : truncParamA 0 = 3 / 2 := by
  norm_num [truncParamA]

@[simp]
theorem truncParamA_one : truncParamA 1 = 1 / 2 := by
  norm_num [truncParamA]

@[simp]
theorem truncParamC_zero : truncParamC 0 = 2 := by
  norm_num [truncParamC]

@[simp]
theorem truncParamC_one : truncParamC 1 = 1 := by
  norm_num [truncParamC]

/-- The rational prefactor $(c'; d') / (a'; d')$ relating $c_{ip - j}$ to
$\widetilde{\mathcal{F}}_{i, j}$. -/
noncomputable def truncPrefactorQ (p : ℕ) (i j : Fin 2) : ℚ :=
  poch (truncParamC j) (truncParamD p i j) / poch (truncParamA j) (truncParamD p i j)

/-- The rational Lauricella coefficient $A^{(i,j)}_{n_1, n_2, n_3}$. -/
noncomputable def truncCoeffQ (_i j : Fin 2) (n : Fin 3 →₀ ℕ) : ℚ :=
  lauricellaCoeff (truncParamA j) (fun _ ↦ truncParamB) (truncParamC j) n

theorem truncCoeffQ_def (i j : Fin 2) (n : Fin 3 →₀ ℕ) :
    truncCoeffQ i j n =
      lauricellaCoeff (truncParamA j) (fun _ ↦ truncParamB) (truncParamC j) n :=
  rfl

/-- Canonical reduction of a rational number to `ZMod p` via `q.num * (q.den)⁻¹`. On
$p$-integral rationals (`¬ p ∣ q.den`), this is the canonical ring homomorphism
$\mathbb{Z}_{(p)} \to \mathbb{F}_p$. -/
def ratToZMod (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * (q.den : ZMod p)⁻¹

theorem ratToZMod_def (p : ℕ) (q : ℚ) :
    ratToZMod p q = (q.num : ZMod p) * (q.den : ZMod p)⁻¹ :=
  rfl

theorem ratToZMod_eq_div (p : ℕ) [Fact p.Prime] (q : ℚ) :
    ratToZMod p q = (q.num : ZMod p) / (q.den : ZMod p) :=
  (div_eq_mul_inv _ _).symm

/-- Embed a 3-tuple `(a, b, c) : ℕ × ℕ × ℕ` as a multi-index `Fin 3 →₀ ℕ`. -/
noncomputable def toMultiIndex (t : ℕ × ℕ × ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 t.1 + Finsupp.single 1 t.2.1 + Finsupp.single 2 t.2.2

@[simp]
theorem toMultiIndex_apply_0 (t : ℕ × ℕ × ℕ) : toMultiIndex t 0 = t.1 := by
  simp [toMultiIndex]

@[simp]
theorem toMultiIndex_apply_1 (t : ℕ × ℕ × ℕ) : toMultiIndex t 1 = t.2.1 := by
  simp [toMultiIndex]

@[simp]
theorem toMultiIndex_apply_2 (t : ℕ × ℕ × ℕ) : toMultiIndex t 2 = t.2.2 := by
  simp [toMultiIndex]

theorem toMultiIndex_injective : Function.Injective toMultiIndex := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ h
  have h0 : a₁ = a₂ := by simpa using congrArg (fun f ↦ f 0) h
  have h1 : b₁ = b₂ := by simpa using congrArg (fun f ↦ f 1) h
  have h2 : c₁ = c₂ := by simpa using congrArg (fun f ↦ f 2) h
  simp [h0, h1, h2]

/-- The finite support set $\mathsf{supp}^{(i, j)}$ of exponents $(n_1, n_2, n_3) \in \mathbb{N}^3$
satisfying $n_k \le (p - 1)/2$ and $d' - (p - 1)/2 \le n_1 + n_2 + n_3 \le d'$ (expressed without
natural-number truncation as $d' \le n_1 + n_2 + n_3 + (p - 1)/2$). -/
noncomputable def truncSupport (p : ℕ) (i j : Fin 2) : Finset (Fin 3 →₀ ℕ) :=
  let e := (p - 1) / 2
  let box : Finset (ℕ × ℕ × ℕ) :=
    Finset.range (e + 1) ×ˢ (Finset.range (e + 1) ×ˢ Finset.range (e + 1))
  (box.image toMultiIndex).filter fun n ↦
    truncParamD p i j ≤ multiDeg n + e ∧ multiDeg n ≤ truncParamD p i j

theorem mem_truncSupport_iff {p : ℕ} {i j : Fin 2} {n : Fin 3 →₀ ℕ} :
    n ∈ truncSupport p i j ↔
      (∀ k : Fin 3, n k ≤ (p - 1) / 2) ∧
        truncParamD p i j ≤ multiDeg n + (p - 1) / 2 ∧
        multiDeg n ≤ truncParamD p i j := by
  simp only [truncSupport, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩, rfl⟩, hlo, hhi⟩
    refine ⟨fun k ↦ ?_, hlo, hhi⟩
    fin_cases k
    · simpa using Nat.le_of_lt_succ ha
    · simpa using Nat.le_of_lt_succ hb
    · simpa using Nat.le_of_lt_succ hc
  · rintro ⟨hbd, hlo, hhi⟩
    refine ⟨⟨(n 0, n 1, n 2), ⟨?_, ?_, ?_⟩, ?_⟩, hlo, hhi⟩
    · exact Nat.lt_succ_of_le (hbd 0)
    · exact Nat.lt_succ_of_le (hbd 1)
    · exact Nat.lt_succ_of_le (hbd 2)
    · ext k
      fin_cases k <;> simp

/-- The truncated Lauricella polynomial
$\widetilde{\mathcal{F}}_{i, j} \in \mathbb{Q}[z_1, z_2, z_3]$. -/
noncomputable def truncLauricellaQ (p : ℕ) (i j : Fin 2) : MvPolynomial (Fin 3) ℚ :=
  ∑ n ∈ truncSupport p i j, MvPolynomial.monomial n (truncCoeffQ i j n)

/-- The truncated Lauricella polynomial
$\widetilde{\mathcal{F}}_{i, j} \in \mathbb{F}_p[z_1, z_2, z_3]$ obtained by reducing the
$p$-integral coefficients modulo $p$. -/
noncomputable def truncLauricella (p : ℕ) (i j : Fin 2) : MvPolynomial (Fin 3) (ZMod p) :=
  ∑ n ∈ truncSupport p i j, MvPolynomial.monomial n (ratToZMod p (truncCoeffQ i j n))

theorem coeff_truncLauricellaQ (p : ℕ) (i j : Fin 2) (n : Fin 3 →₀ ℕ) :
    (truncLauricellaQ p i j).coeff n =
      if n ∈ truncSupport p i j then truncCoeffQ i j n else 0 := by
  classical
  simp only [truncLauricellaQ, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Finset.sum_ite_eq']

theorem coeff_truncLauricella (p : ℕ) (i j : Fin 2) (n : Fin 3 →₀ ℕ) :
    (truncLauricella p i j).coeff n =
      if n ∈ truncSupport p i j then ratToZMod p (truncCoeffQ i j n) else 0 := by
  classical
  simp only [truncLauricella, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Finset.sum_ite_eq']

end Truncation

section Jacobian

/-- The $n \times m$ Jacobian matrix $\left(\frac{\partial f_s}{\partial x_r}(a)\right)$ of a
family `f : Fin m → MvPolynomial (Fin n) R` evaluated at `a : Fin n → R`. -/
noncomputable def jacobianMatrix {R : Type*} [CommRing R] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) R) (a : Fin n → R) : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun r s ↦ MvPolynomial.eval a (MvPolynomial.pderiv r (f s))

@[simp]
theorem jacobianMatrix_apply {R : Type*} [CommRing R] {n m : ℕ}
    (f : Fin m → MvPolynomial (Fin n) R) (a : Fin n → R) (r : Fin n) (s : Fin m) :
    jacobianMatrix f a r s = MvPolynomial.eval a (MvPolynomial.pderiv r (f s)) :=
  rfl

/-- The $3 \times 4$ Jacobian matrix $J = (v_{1,1}, v_{2,1}, v_{1,2}, v_{2,2})$ of the four
genus-two Cartier–Manin entries $(c_{p-1}, c_{2p-1}, c_{p-2}, c_{2p-2})$ evaluated at `a`. -/
noncomputable def cartierManinJacobian (R : Type*) [CommRing R] (p : ℕ) (a : Fin 3 → R) :
    Matrix (Fin 3) (Fin 4) R :=
  jacobianMatrix (cartierManinTuple R p) a

@[simp]
theorem cartierManinJacobian_apply (R : Type*) [CommRing R] (p : ℕ) (a : Fin 3 → R)
    (r : Fin 3) (s : Fin 4) :
    cartierManinJacobian R p a r s =
      MvPolynomial.eval a (MvPolynomial.pderiv r (cartierManinTuple R p s)) :=
  rfl

end Jacobian

end Papers.arxiv_2409_13212
