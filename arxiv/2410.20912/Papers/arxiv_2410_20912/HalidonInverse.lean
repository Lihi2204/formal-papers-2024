module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Telveenus, "An RSA Cryptosystem over a
   Halidon Group Ring of a Dihedral Group", arXiv:2410.20912, https://arxiv.org/abs/2410.20912.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20912.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Fourier Diagonalization and Explicit Inverses in Dihedral Halidon Group Rings

Formalizes Theorem 2, Theorem 3, and Remark 1 of A. Telveenus,
*An RSA Cryptosystem over a Halidon Group Ring of a Dihedral Group* (`arXiv:2410.20912`, Section 2,
lines 94–121, and Section 3, lines 313–315) under standard Lean axioms.

## Main results

- `Papers.arxiv_2410_20912.theorem3_lambda_neg`, `Papers.arxiv_2410_20912.theorem3_gamma_neg`,
  `Papers.arxiv_2410_20912.theorem3_lCoeff`, `Papers.arxiv_2410_20912.theorem3_sCoeff`,
  `Papers.arxiv_2410_20912.theorem3_rd6`: all four symmetry and inverse-coefficient identities
  of Theorem 3.
- `Papers.arxiv_2410_20912.isUnit_iff_forall_isUnit_blockDet`: exact invertibility criterion
  (Remark 1, lines 313–315): `u ∈ R D_m` is a unit iff `λ_i λ_{-i} - γ_i γ_{-i}` is a unit in `R`
  for every `i : Fin m`.
- `Papers.arxiv_2410_20912.mul_halidonDihedralInv`,
  `Papers.arxiv_2410_20912.halidonDihedralInv_mul`,
  `Papers.arxiv_2410_20912.halidonDihedralInv_involutive`: correctness and involutivity of the
  explicit inverse formula (and Computer Programme-2).
- `Papers.arxiv_2410_20912.theorem2_rd5`,
  `Papers.arxiv_2410_20912.theorem2_rd5_explicit`: existential and explicit inverse formulas
  of Theorem 2 (, equations (2)–(3) and lines 103–108).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2410_20912

section DiscreteFourierTransform

/-- Discrete Fourier transform `a ↦ (k ↦ ∑ r, a r * (ω ^ k) ^ r)` on `Fin m → R`. -/
def halidonDft {R : Type*} [Semiring R] {m : ℕ} (ω : R) (a : Fin m → R) (k : Fin m) : R :=
  ∑ r : Fin m, a r * (ω ^ (k : ℕ)) ^ (r : ℕ)

private lemma halidonDft_eq {R : Type*} [Semiring R] {m : ℕ} (ω : R) (a : Fin m → R) (k : Fin m) :
    halidonDft ω a k = ∑ r : Fin m, a r * (ω ^ (k : ℕ)) ^ (r : ℕ) := rfl

private lemma etaCoeff_eq_dft {R : Type*} [Semiring R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (k : Fin m) :
    etaCoeff ω u k = halidonDft ω (rotCoeff u) k :=
  etaCoeff_eq ω u k

private lemma gammaCoeff_eq_dft {R : Type*} [Semiring R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (k : Fin m) :
    gammaCoeff ω u k = halidonDft ω (refCoeff u) k :=
  gammaCoeff_eq ω u k

private lemma lambdaCoeff_eq_dft {R : Type*} [Semiring R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (k : Fin m) :
    lambdaCoeff ω u k = halidonDft ω (fun r ↦ rotCoeff u (-r)) k :=
  lambdaCoeff_eq ω u k

private lemma deltaCoeff_eq_dft {R : Type*} [Semiring R] {m : ℕ} (ω : R)
    (u : MonoidAlgebra R (DihedralGroup m)) (k : Fin m) :
    deltaCoeff ω u k = halidonDft ω (fun r ↦ refCoeff u (-r)) k :=
  deltaCoeff_eq ω u k

private lemma pow_fin_mul_eq {R : Type*} [Ring R] {m : ℕ} {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) {i j i' j' : Fin m}
    (h : (i.val : ZMod m) * (j.val : ZMod m) = (i'.val : ZMod m) * (j'.val : ZMod m)) :
    (ω ^ (i : ℕ)) ^ (j : ℕ) = (ω ^ (i' : ℕ)) ^ (j' : ℕ) := by
  rw [← pow_mul, ← pow_mul]
  apply hω.pow_eq_of_modEq
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa [Nat.cast_mul] using h

private lemma pow_fin_mul_add {R : Type*} [Ring R] {m : ℕ} {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (i j k : Fin m) :
    (ω ^ (i : ℕ)) ^ ((j + k : Fin m) : ℕ) =
      (ω ^ (i : ℕ)) ^ (j : ℕ) * (ω ^ (i : ℕ)) ^ (k : ℕ) := by
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  apply hω.pow_eq_of_modEq
  rw [← ZMod.natCast_eq_natCast_iff]
  simp [Nat.cast_mul, Nat.cast_add, finVal_add_zmod, mul_add]

private lemma sum_pow_fin_mul_eq {R : Type*} [Ring R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (a b : Fin m) :
    ∑ r : Fin m, (ω ^ (a : ℕ)) ^ (r : ℕ) * (ω ^ (b : ℕ)) ^ (r : ℕ) =
      if a + b = 0 then (m : R) else 0 := by
  have hterm : ∀ r : Fin m,
      (ω ^ (a : ℕ)) ^ (r : ℕ) * (ω ^ (b : ℕ)) ^ (r : ℕ) =
        (ω ^ ((a + b : Fin m) : ℕ)) ^ (r : ℕ) := by
    intro r
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    apply hω.pow_eq_of_modEq
    rw [← ZMod.natCast_eq_natCast_iff]
    simp [Nat.cast_mul, Nat.cast_add, finVal_add_zmod, add_mul]
  simp_rw [hterm]
  exact hω.sum_fin_mul (a + b)

private lemma halidonDft_add {R : Type*} [Semiring R] {m : ℕ} (ω : R) (a b : Fin m → R)
    (k : Fin m) :
    halidonDft ω (fun i ↦ a i + b i) k = halidonDft ω a k + halidonDft ω b k := by
  simp only [halidonDft_eq, add_mul, Finset.sum_add_distrib]

private lemma halidonDft_convolution {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (a b : Fin m → R) (k : Fin m) :
    halidonDft ω (fun d ↦ ∑ i : Fin m, a i * b (d - i)) k =
      halidonDft ω a k * halidonDft ω b k := by
  simp only [halidonDft_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun d ↦ ?_
  simp only [Equiv.subRight_apply]
  have hpow : (ω ^ (k : ℕ)) ^ (d : ℕ) =
      (ω ^ (k : ℕ)) ^ (i : ℕ) * (ω ^ (k : ℕ)) ^ ((d - i : Fin m) : ℕ) := by
    have hd : d = i + (d - i) := by abel
    conv_lhs => rw [hd]
    exact pow_fin_mul_add hω k i (d - i)
  rw [hpow]
  ring

private lemma halidonDft_rev_convolution {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (a b : Fin m → R) (k : Fin m) :
    halidonDft ω (fun d ↦ ∑ i : Fin m, a i * b (i - d)) k =
      halidonDft ω a k * halidonDft ω (fun r ↦ b (-r)) k := by
  have hrew : (fun d : Fin m ↦ ∑ i : Fin m, a i * b (i - d)) =
      (fun d : Fin m ↦ ∑ i : Fin m, a i * b (-(d - i))) := by
    ext d
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    abel
  rw [hrew]
  exact halidonDft_convolution hω a (fun r ↦ b (-r)) k

/-- Fourier inversion over a commutative halidon ring: applying `halidonDft` twice scales by `m`
and reflects indices (`k ↦ -k`). -/
theorem halidonDft_halidonDft {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (c : Fin m → R) (k : Fin m) :
    halidonDft ω (halidonDft ω c) k = (m : R) * c (-k) := by
  simp only [halidonDft_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin m,
      ∑ r : Fin m, c j * (ω ^ (r : ℕ)) ^ (j : ℕ) * (ω ^ (k : ℕ)) ^ (r : ℕ) =
        c j * if j + k = 0 then (m : R) else 0 := by
    intro j
    rw [← sum_pow_fin_mul_eq hω j k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_assoc]
    congr 1
    have hcomm : (ω ^ (r : ℕ)) ^ (j : ℕ) = (ω ^ (j : ℕ)) ^ (r : ℕ) :=
      pow_fin_mul_eq hω (mul_comm _ _)
    rw [hcomm]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (-k)]
  · simp [mul_comm]
  · intro j _ hjk
    have hne : j + k ≠ 0 := fun h0 ↦ hjk (eq_neg_of_add_eq_zero_left h0)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- `halidonDft` is injective whenever `m` is a unit in `R`. -/
theorem halidonDft_injective {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (hm : IsUnit (m : R)) :
    Function.Injective (halidonDft (R := R) (m := m) ω) := by
  intro a b hab
  ext i
  have h1 := congrFun (congrArg (halidonDft ω) hab) (-i)
  rw [halidonDft_halidonDft hω, halidonDft_halidonDft hω, neg_neg] at h1
  have h2 := congrArg (Ring.inverse (m : R) * ·) h1
  simp only [← mul_assoc, Ring.inverse_mul_cancel _ hm, one_mul] at h2
  exact h2

end DiscreteFourierTransform

/-! ### Theorem 3: Symmetries and reduced inverse formulas -/

section TheoremThree

/-- **Theorem 3(1)** (`arXiv:2410.20912`, , line 115): `λ_{-i} = η_i`
(in 1-based paper indexing, `λ_{m - i + 2} = η_i`). -/
theorem theorem3_lambda_neg {R : Type*} [Ring R] {m : ℕ} {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    lambdaCoeff ω u (-i) = etaCoeff ω u i := by
  have : NeZero m := ⟨Nat.ne_of_gt hω.pos⟩
  rw [lambdaCoeff_eq, etaCoeff_eq]
  refine Fintype.sum_equiv (Equiv.neg (Fin m)) _ _ fun r ↦ ?_
  simp only [Equiv.neg_apply]
  congr 1
  exact pow_fin_mul_eq hω (by rw [finVal_neg_zmod, finVal_neg_zmod]; ring)

/-- **Theorem 3(2)** (`arXiv:2410.20912`, , line 116): `γ_{-i} = δ_i`
(in 1-based paper indexing, `γ_{m - i + 2} = δ_i`). -/
theorem theorem3_gamma_neg {R : Type*} [Ring R] {m : ℕ} {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    gammaCoeff ω u (-i) = deltaCoeff ω u i := by
  have : NeZero m := ⟨Nat.ne_of_gt hω.pos⟩
  rw [gammaCoeff_eq, deltaCoeff_eq]
  refine Fintype.sum_equiv (Equiv.neg (Fin m)) _ _ fun r ↦ ?_
  simp only [Equiv.neg_apply, neg_neg]
  congr 1
  exact pow_fin_mul_eq hω (by rw [finVal_neg_zmod, finVal_neg_zmod]; ring)

/-- Companion reflection identity `η_{-i} = λ_i`. -/
theorem etaCoeff_neg {R : Type*} [Ring R] {m : ℕ} {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    etaCoeff ω u (-i) = lambdaCoeff ω u i := by
  have : NeZero m := ⟨Nat.ne_of_gt hω.pos⟩
  have h := theorem3_lambda_neg hω u (-i)
  rw [neg_neg] at h
  exact h.symm

/-- Companion reflection identity `δ_{-i} = γ_i`. -/
theorem deltaCoeff_neg {R : Type*} [Ring R] {m : ℕ} {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    deltaCoeff ω u (-i) = gammaCoeff ω u i := by
  have : NeZero m := ⟨Nat.ne_of_gt hω.pos⟩
  have h := theorem3_gamma_neg hω u (-i)
  rw [neg_neg] at h
  exact h.symm

/-- Reduced formula for the `2 × 2` block determinant: `Δ_i = λ_i λ_{-i} - γ_i γ_{-i}`. -/
theorem blockDet_eq_lambda_gamma {R : Type*} [Ring R] {m : ℕ} {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    blockDet ω u i =
      lambdaCoeff ω u i * lambdaCoeff ω u (-i) - gammaCoeff ω u i * gammaCoeff ω u (-i) := by
  rw [blockDet_eq, ← theorem3_lambda_neg hω, ← theorem3_gamma_neg hω]

/-- Symmetry of the `2 × 2` block determinant: `Δ_{-i} = Δ_i`. -/
theorem blockDet_neg {R : Type*} [CommRing R] {m : ℕ} {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    blockDet ω u (-i) = blockDet ω u i := by
  rw [blockDet_eq, blockDet_eq, theorem3_lambda_neg hω, etaCoeff_neg hω,
    theorem3_gamma_neg hω, deltaCoeff_neg hω]
  ring

/-- **Theorem 3(3)** (`arXiv:2410.20912`, , line 117):
`l_i = λ_{-i} (λ_i λ_{-i} - γ_i γ_{-i})⁻¹`. -/
theorem theorem3_lCoeff {R : Type*} [CommRing R] {m : ℕ} {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    lCoeff ω u i =
      lambdaCoeff ω u (-i) *
        Ring.inverse (lambdaCoeff ω u i * lambdaCoeff ω u (-i) -
          gammaCoeff ω u i * gammaCoeff ω u (-i)) := by
  rw [lCoeff_eq, ← theorem3_lambda_neg hω, blockDet_eq_lambda_gamma hω]

/-- **Theorem 3(4)** (`arXiv:2410.20912`, , line 118):
`s_i = -γ_{-i} (λ_i λ_{-i} - γ_i γ_{-i})⁻¹`. -/
theorem theorem3_sCoeff {R : Type*} [CommRing R] {m : ℕ} {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    sCoeff ω u i =
      -(gammaCoeff ω u (-i)) *
        Ring.inverse (lambdaCoeff ω u i * lambdaCoeff ω u (-i) -
          gammaCoeff ω u i * gammaCoeff ω u (-i)) := by
  rw [sCoeff_eq, ← theorem3_gamma_neg hω, blockDet_eq_lambda_gamma hω]

/-- **Theorem 3** (`arXiv:2410.20912`, , lines 111–121), bundled statement of all
four identities for every `i : Fin m`. -/
theorem theorem3_rd6 {R : Type*} [CommRing R] {m : ℕ} {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (u : MonoidAlgebra R (DihedralGroup m)) (i : Fin m) :
    lambdaCoeff ω u (-i) = etaCoeff ω u i ∧
    gammaCoeff ω u (-i) = deltaCoeff ω u i ∧
    lCoeff ω u i = lambdaCoeff ω u (-i) *
      Ring.inverse (lambdaCoeff ω u i * lambdaCoeff ω u (-i) -
        gammaCoeff ω u i * gammaCoeff ω u (-i)) ∧
    sCoeff ω u i = -(gammaCoeff ω u (-i)) *
      Ring.inverse (lambdaCoeff ω u i * lambdaCoeff ω u (-i) -
        gammaCoeff ω u i * gammaCoeff ω u (-i)) :=
  ⟨theorem3_lambda_neg hω u i, theorem3_gamma_neg hω u i,
    theorem3_lCoeff hω u i, theorem3_sCoeff hω u i⟩

end TheoremThree

/-! ### Theorem 2 and Remark 1: Exact invertibility and explicit inverse -/

section TheoremTwo

private lemma etaCoeff_one {R : Type*} [Semiring R] {m : ℕ} [NeZero m] (ω : R) (k : Fin m) :
    etaCoeff ω (1 : MonoidAlgebra R (DihedralGroup m)) k = 1 := by
  rw [etaCoeff_eq, Finset.sum_eq_single 0]
  · simp [rotCoeff_one]
  · intro r _ hr
    simp [rotCoeff_one, hr]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma gammaCoeff_one {R : Type*} [Semiring R] {m : ℕ} (ω : R) (k : Fin m) :
    gammaCoeff ω (1 : MonoidAlgebra R (DihedralGroup m)) k = 0 := by
  rw [gammaCoeff_eq]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  simp [refCoeff_one]

private lemma lambdaCoeff_one {R : Type*} [Ring R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (k : Fin m) :
    lambdaCoeff ω (1 : MonoidAlgebra R (DihedralGroup m)) k = 1 := by
  rw [← etaCoeff_neg hω, etaCoeff_one]

private lemma deltaCoeff_one {R : Type*} [Ring R] {m : ℕ} {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (k : Fin m) :
    deltaCoeff ω (1 : MonoidAlgebra R (DihedralGroup m)) k = 0 := by
  rw [← theorem3_gamma_neg hω, gammaCoeff_one]

/-- Fourier multiplication law for `η_k(u * v)`. -/
theorem etaCoeff_mul {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (u v : MonoidAlgebra R (DihedralGroup m)) (k : Fin m) :
    etaCoeff ω (u * v) k =
      etaCoeff ω u k * etaCoeff ω v k + gammaCoeff ω u k * deltaCoeff ω v k := by
  rw [etaCoeff_eq_dft, etaCoeff_eq_dft, etaCoeff_eq_dft, gammaCoeff_eq_dft, deltaCoeff_eq_dft]
  have hfun : rotCoeff (u * v) =
      fun d ↦ (∑ i : Fin m, rotCoeff u i * rotCoeff v (d - i)) +
        (∑ i : Fin m, refCoeff u i * refCoeff v (i - d)) := by
    ext d
    exact rotCoeff_mul u v d
  rw [hfun, halidonDft_add, halidonDft_convolution hω, halidonDft_rev_convolution hω]

/-- Fourier multiplication law for `γ_k(u * v)`. -/
theorem gammaCoeff_mul {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (u v : MonoidAlgebra R (DihedralGroup m)) (k : Fin m) :
    gammaCoeff ω (u * v) k =
      etaCoeff ω u k * gammaCoeff ω v k + gammaCoeff ω u k * lambdaCoeff ω v k := by
  rw [gammaCoeff_eq_dft, etaCoeff_eq_dft, gammaCoeff_eq_dft, gammaCoeff_eq_dft, lambdaCoeff_eq_dft]
  have hfun : refCoeff (u * v) =
      fun d ↦ (∑ i : Fin m, rotCoeff u i * refCoeff v (d - i)) +
        (∑ i : Fin m, refCoeff u i * rotCoeff v (i - d)) := by
    ext d
    exact refCoeff_mul u v d
  rw [hfun, halidonDft_add, halidonDft_convolution hω, halidonDft_rev_convolution hω]

/-- Fourier multiplication law for `λ_k(u * v)`. -/
theorem lambdaCoeff_mul {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (u v : MonoidAlgebra R (DihedralGroup m)) (k : Fin m) :
    lambdaCoeff ω (u * v) k =
      lambdaCoeff ω u k * lambdaCoeff ω v k + deltaCoeff ω u k * gammaCoeff ω v k := by
  rw [← etaCoeff_neg hω, etaCoeff_mul hω, etaCoeff_neg hω, etaCoeff_neg hω,
    theorem3_gamma_neg hω, deltaCoeff_neg hω]

/-- Fourier multiplication law for `δ_k(u * v)`. -/
theorem deltaCoeff_mul {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (u v : MonoidAlgebra R (DihedralGroup m)) (k : Fin m) :
    deltaCoeff ω (u * v) k =
      lambdaCoeff ω u k * deltaCoeff ω v k + deltaCoeff ω u k * etaCoeff ω v k := by
  rw [← theorem3_gamma_neg hω, gammaCoeff_mul hω, etaCoeff_neg hω, theorem3_gamma_neg hω,
    theorem3_gamma_neg hω, theorem3_lambda_neg hω]

/-- Multiplicativity of the `2 × 2` block determinant: `Δ_k(u * v) = Δ_k(u) * Δ_k(v)`. -/
theorem blockDet_mul {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (u v : MonoidAlgebra R (DihedralGroup m)) (k : Fin m) :
    blockDet ω (u * v) k = blockDet ω u k * blockDet ω v k := by
  rw [blockDet_eq, blockDet_eq, blockDet_eq, lambdaCoeff_mul hω, etaCoeff_mul hω,
    gammaCoeff_mul hω, deltaCoeff_mul hω]
  ring

/-- `blockDet ω 1 k = 1`. -/
theorem blockDet_one {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (k : Fin m) :
    blockDet ω (1 : MonoidAlgebra R (DihedralGroup m)) k = 1 := by
  rw [blockDet_eq, lambdaCoeff_one hω, etaCoeff_one, gammaCoeff_one, deltaCoeff_one hω]
  ring

private lemma etaCoeff_halidonDihedralInv {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (hm : IsUnit (m : R))
    (u : MonoidAlgebra R (DihedralGroup m)) (k : Fin m) :
    etaCoeff ω (halidonDihedralInv ω u) k =
      lambdaCoeff ω u k * Ring.inverse (blockDet ω u k) := by
  rw [etaCoeff_eq]
  have hsum : ∑ r : Fin m, rotCoeff (halidonDihedralInv ω u) r * (ω ^ (k : ℕ)) ^ (r : ℕ) =
      Ring.inverse (m : R) * halidonDft ω (halidonDft ω (lCoeff ω u)) k := by
    simp only [rotCoeff_halidonDihedralInv, halidonDft_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum, mul_assoc]
  rw [hsum, halidonDft_halidonDft hω, ← mul_assoc, Ring.inverse_mul_cancel _ hm, one_mul,
    lCoeff_eq, etaCoeff_neg hω, blockDet_neg hω]

private lemma gammaCoeff_halidonDihedralInv {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (hm : IsUnit (m : R))
    (u : MonoidAlgebra R (DihedralGroup m)) (k : Fin m) :
    gammaCoeff ω (halidonDihedralInv ω u) k =
      -(gammaCoeff ω u k) * Ring.inverse (blockDet ω u k) := by
  rw [gammaCoeff_eq]
  have hsum : ∑ r : Fin m, refCoeff (halidonDihedralInv ω u) r * (ω ^ (k : ℕ)) ^ (r : ℕ) =
      Ring.inverse (m : R) * halidonDft ω (halidonDft ω (sCoeff ω u)) k := by
    simp only [refCoeff_halidonDihedralInv, halidonDft_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum, mul_assoc]
  rw [hsum, halidonDft_halidonDft hω, ← mul_assoc, Ring.inverse_mul_cancel _ hm, one_mul,
    sCoeff_eq, deltaCoeff_neg hω, blockDet_neg hω]

private lemma lambdaCoeff_halidonDihedralInv {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (hm : IsUnit (m : R))
    (u : MonoidAlgebra R (DihedralGroup m)) (k : Fin m) :
    lambdaCoeff ω (halidonDihedralInv ω u) k =
      etaCoeff ω u k * Ring.inverse (blockDet ω u k) := by
  rw [← etaCoeff_neg hω, etaCoeff_halidonDihedralInv hω hm, theorem3_lambda_neg hω, blockDet_neg hω]

private lemma deltaCoeff_halidonDihedralInv {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (hm : IsUnit (m : R))
    (u : MonoidAlgebra R (DihedralGroup m)) (k : Fin m) :
    deltaCoeff ω (halidonDihedralInv ω u) k =
      -(deltaCoeff ω u k) * Ring.inverse (blockDet ω u k) := by
  rw [← theorem3_gamma_neg hω, gammaCoeff_halidonDihedralInv hω hm, theorem3_gamma_neg hω,
    blockDet_neg hω]

private lemma dihedral_ext_of_eta_gamma {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (hm : IsUnit (m : R))
    {u v : MonoidAlgebra R (DihedralGroup m)}
    (heta : ∀ k : Fin m, etaCoeff ω u k = etaCoeff ω v k)
    (hgamma : ∀ k : Fin m, gammaCoeff ω u k = gammaCoeff ω v k) : u = v := by
  have hrot : rotCoeff u = rotCoeff v :=
    halidonDft_injective hω hm (funext fun k ↦ by
      rw [← etaCoeff_eq_dft, ← etaCoeff_eq_dft]
      exact heta k)
  have href : refCoeff u = refCoeff v :=
    halidonDft_injective hω hm (funext fun k ↦ by
      rw [← gammaCoeff_eq_dft, ← gammaCoeff_eq_dft]
      exact hgamma k)
  exact dihedral_ext (congrFun hrot) (congrFun href)

/-- Right-inverse property of `halidonDihedralInv`: whenever every `blockDet ω u k` is a unit,
`u * halidonDihedralInv ω u = 1`. -/
theorem mul_halidonDihedralInv {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (hm : IsUnit (m : R))
    (u : MonoidAlgebra R (DihedralGroup m))
    (hdet : ∀ k : Fin m, IsUnit (blockDet ω u k)) :
    u * halidonDihedralInv ω u = 1 := by
  refine dihedral_ext_of_eta_gamma hω hm (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [etaCoeff_mul hω, etaCoeff_halidonDihedralInv hω hm, deltaCoeff_halidonDihedralInv hω hm,
      etaCoeff_one]
    have hinv : (lambdaCoeff ω u k * etaCoeff ω u k - gammaCoeff ω u k * deltaCoeff ω u k) *
        Ring.inverse (blockDet ω u k) = 1 := by
      rw [← blockDet_eq]
      exact Ring.mul_inverse_cancel _ (hdet k)
    linear_combination hinv
  · rw [gammaCoeff_mul hω, gammaCoeff_halidonDihedralInv hω hm,
      lambdaCoeff_halidonDihedralInv hω hm, gammaCoeff_one]
    ring

/-- Left-inverse property of `halidonDihedralInv`: whenever every `blockDet ω u k` is a unit,
`halidonDihedralInv ω u * u = 1`. -/
theorem halidonDihedralInv_mul {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (hm : IsUnit (m : R))
    (u : MonoidAlgebra R (DihedralGroup m))
    (hdet : ∀ k : Fin m, IsUnit (blockDet ω u k)) :
    halidonDihedralInv ω u * u = 1 := by
  refine dihedral_ext_of_eta_gamma hω hm (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [etaCoeff_mul hω, etaCoeff_halidonDihedralInv hω hm, gammaCoeff_halidonDihedralInv hω hm,
      etaCoeff_one]
    have hinv : (lambdaCoeff ω u k * etaCoeff ω u k - gammaCoeff ω u k * deltaCoeff ω u k) *
        Ring.inverse (blockDet ω u k) = 1 := by
      rw [← blockDet_eq]
      exact Ring.mul_inverse_cancel _ (hdet k)
    linear_combination hinv
  · rw [gammaCoeff_mul hω, etaCoeff_halidonDihedralInv hω hm,
      gammaCoeff_halidonDihedralInv hω hm, gammaCoeff_one]
    ring

/-- **Remark 1 invertibility criterion** (`arXiv:2410.20912`, Section 3, lines 313–315):
over a commutative halidon ring `(R, m, ω)`, an element `u ∈ R D_m` is invertible if and only if
`λ_i λ_{-i} - γ_i γ_{-i}` is invertible in `R` for every `i : Fin m`. -/
theorem isUnit_iff_forall_isUnit_blockDet {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (hm : IsUnit (m : R))
    (u : MonoidAlgebra R (DihedralGroup m)) :
    IsUnit u ↔
      ∀ i : Fin m, IsUnit (lambdaCoeff ω u i * lambdaCoeff ω u (-i) -
        gammaCoeff ω u i * gammaCoeff ω u (-i)) := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩ i
    rw [← blockDet_eq_lambda_gamma hω]
    have h1 : blockDet ω u i * blockDet ω v i = 1 := by
      rw [← blockDet_mul hω, huv, blockDet_one hω]
    exact ⟨⟨blockDet ω u i, blockDet ω v i, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  · intro hdet
    have hdet' : ∀ k : Fin m, IsUnit (blockDet ω u k) := fun k ↦ by
      rw [blockDet_eq_lambda_gamma hω]
      exact hdet k
    exact ⟨⟨u, halidonDihedralInv ω u, mul_halidonDihedralInv hω hm u hdet',
      halidonDihedralInv_mul hω hm u hdet'⟩, rfl⟩

/-- **Theorem 2, explicit form** (`arXiv:2410.20912`, lines 94–110):
if `u` is a unit in `R D_m`, then every block determinant `blockDet ω u k` is a unit and
`(u⁻¹ : R D_m) = halidonDihedralInv ω u`, so its rotation and reflection coefficients are given
explicitly by equations (2)–(3) with `l_r = lCoeff ω u r` and `s_r = sCoeff ω u r`. -/
theorem theorem2_rd5_explicit {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (hm : IsUnit (m : R))
    (u : (MonoidAlgebra R (DihedralGroup m))ˣ) :
    (∀ k : Fin m, IsUnit (blockDet ω (u : MonoidAlgebra R (DihedralGroup m)) k)) ∧
    (u⁻¹ : (MonoidAlgebra R (DihedralGroup m))ˣ).val =
      halidonDihedralInv ω (u : MonoidAlgebra R (DihedralGroup m)) ∧
    (∀ i : Fin m, rotCoeff (u⁻¹ : (MonoidAlgebra R (DihedralGroup m))ˣ).val i =
      Ring.inverse (m : R) *
        ∑ r : Fin m, lCoeff ω (u : MonoidAlgebra R (DihedralGroup m)) r *
          (ω ^ (i : ℕ)) ^ (r : ℕ)) ∧
    (∀ i : Fin m, refCoeff (u⁻¹ : (MonoidAlgebra R (DihedralGroup m))ˣ).val i =
      Ring.inverse (m : R) *
        ∑ r : Fin m, sCoeff ω (u : MonoidAlgebra R (DihedralGroup m)) r *
          (ω ^ (i : ℕ)) ^ (r : ℕ)) := by
  have hdet : ∀ k : Fin m, IsUnit (blockDet ω (u : MonoidAlgebra R (DihedralGroup m)) k) := by
    have h := (isUnit_iff_forall_isUnit_blockDet hω hm u.val).mp u.isUnit
    intro k
    rw [blockDet_eq_lambda_gamma hω]
    exact h k
  have hinv_eq : (u⁻¹ : (MonoidAlgebra R (DihedralGroup m))ˣ).val =
      halidonDihedralInv ω u.val := by
    have h1 := mul_halidonDihedralInv hω hm u.val hdet
    have h2 : (u⁻¹ : (MonoidAlgebra R (DihedralGroup m))ˣ).val *
        (u.val * halidonDihedralInv ω u.val) =
        (u⁻¹ : (MonoidAlgebra R (DihedralGroup m))ˣ).val * 1 := congrArg _ h1
    rw [← mul_assoc, Units.inv_mul, one_mul, mul_one] at h2
    exact h2.symm
  refine ⟨hdet, hinv_eq, ?_, ?_⟩
  · intro i
    rw [hinv_eq, rotCoeff_halidonDihedralInv]
  · intro i
    rw [hinv_eq, refCoeff_halidonDihedralInv]

/-- **Theorem 2** (`arXiv:2410.20912`, , lines 94–102):
for any invertible `u ∈ R D_m` over a commutative halidon ring `(R, m, ω)`, there exist
`l, s : Fin m → R` expressing the coefficients of `u⁻¹` by equations (2) and (3). -/
theorem theorem2_rd5 {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (hm : IsUnit (m : R))
    (u : (MonoidAlgebra R (DihedralGroup m))ˣ) :
    ∃ l s : Fin m → R,
      (∀ i : Fin m, rotCoeff (u⁻¹ : (MonoidAlgebra R (DihedralGroup m))ˣ).val i =
        Ring.inverse (m : R) * ∑ r : Fin m, l r * (ω ^ (i : ℕ)) ^ (r : ℕ)) ∧
      (∀ i : Fin m, refCoeff (u⁻¹ : (MonoidAlgebra R (DihedralGroup m))ˣ).val i =
        Ring.inverse (m : R) * ∑ r : Fin m, s r * (ω ^ (i : ℕ)) ^ (r : ℕ)) := by
  have hex := theorem2_rd5_explicit hω hm u
  exact ⟨lCoeff ω u.val, sCoeff ω u.val, hex.2.2.1, hex.2.2.2⟩

/-- Involutivity of `halidonDihedralInv` (Stage 2 encryption/decryption round-trip in
`arXiv:2410.20912`, Section 3, lines 337–355): applying `halidonDihedralInv ω` twice to any
element with invertible block determinants recovers the original element `u`. -/
theorem halidonDihedralInv_involutive {R : Type*} [CommRing R] {m : ℕ} [NeZero m] {ω : R}
    (hω : IsHalidonPrimitiveRoot ω m) (hm : IsUnit (m : R))
    (u : MonoidAlgebra R (DihedralGroup m))
    (hdet : ∀ k : Fin m, IsUnit (blockDet ω u k)) :
    halidonDihedralInv ω (halidonDihedralInv ω u) = u := by
  let u_unit : (MonoidAlgebra R (DihedralGroup m))ˣ :=
    ⟨u, halidonDihedralInv ω u, mul_halidonDihedralInv hω hm u hdet,
      halidonDihedralInv_mul hω hm u hdet⟩
  have hinv_eq : (u_unit⁻¹ : (MonoidAlgebra R (DihedralGroup m))ˣ).val =
      halidonDihedralInv ω u := rfl
  have h2 := (theorem2_rd5_explicit hω hm u_unit⁻¹).2.1
  rw [inv_inv, hinv_eq] at h2
  exact h2.symm

end TheoremTwo

end Papers.arxiv_2410_20912
