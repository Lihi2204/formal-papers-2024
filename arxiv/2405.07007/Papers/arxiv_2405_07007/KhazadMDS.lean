module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. R. Mishra, Yogesh Kumar, Susanta
   Samanta, Atul Gaur, "A New Algorithm for Computing Branch Number of Non-Singular Matrices
   over Finite Fields", arXiv:2405.07007, https://arxiv.org/abs/2405.07007, DOI:
   https://doi.org/10.1007/978-3-031-71073-5_9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07007.Examples

import Mathlib.Data.Nat.Bitwise
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Full MDS Branch Number Verification for Example 1 (Khazad `8 × 8` Matrix)

Completes Example 1 (`branch_no_exm`, `main.tex:387-415`) of Mishra–Kumar–Samanta–Gaur
(`arXiv:2405.07007`) by proving that the `8 × 8` Khazad involutory Hadamard matrix over
`GF256 ≅ 𝔽_2[x] / (x^8 + x^4 + x^3 + x^2 + 1)` has differential and linear branch numbers equal
to `9`, and attains minimum weight sum `9` on each of the four representative classes
`S_1, S_2, S_3, S_4`.

## Proof strategy

By Theorem 1 (`diffBranchNumber_eq_sInf_half_weight`) and involutoriness (`khazadMatrix⁻¹ =
khazadMatrix`), `\mathcal{B}(M) = 9` holds if every `k × k` submatrix (`1 ≤ k ≤ 4`) of
`khazadMatrix` is non-singular. Exploiting the XOR translation symmetry `(R, C) ↦ (R ⊕ a, C ⊕ a)`
of `khazadMatrix` reduces all `8,884` square submatrices of size `≤ 4` to `7` row orbits for
`k = 2` (`196` checks), `7` row orbits for `k = 3` (`392` checks), and `14` row orbits for
`k = 4` (`980` checks), all verified directly in the Lean kernel using pure `Nat` arithmetic
proven equivalent to `Matrix.det` over `GF256`.

## Main results

- `Papers.arxiv_2405_07007.diffBranchNumber_khazadMatrix`: `\mathcal{B}_d(M) = 9`.
- `Papers.arxiv_2405_07007.linBranchNumber_khazadMatrix`: `\mathcal{B}_l(M) = 9`.
- `Papers.arxiv_2405_07007.getBranchNumber_khazadMatrix` and
  `getBranchNumberSpecial_khazadMatrix`: Algorithm 1 and its single-multiplication variant both
  return `9` on `khazadMatrix`.
- `khazad_min_S1`, `khazad_min_S2`, `khazad_min_S3`, `khazad_min_S4`: minimum weight sum equals
  `9` on each class `S_1, S_2, S_3, S_4` (`main.tex:409-412`).
-/

public section

namespace Papers.arxiv_2405_07007

open Matrix

section SubmatrixReduction

private def SubmatrixNonsing (R C : Finset (Fin 8)) : Prop :=
  ∀ x : Fin 8 → GF256,
    (∀ j, j ∉ C → x j = 0) → (∀ i ∈ R, (khazadMatrix *ᵥ x) i = 0) → x = 0

private lemma submatrixNonsing_of_det_ne_zero {k : ℕ} {R C : Finset (Fin 8)}
    (r c : Fin k → Fin 8)
    (hr : ∀ a, r a ∈ R) (hc_inj : Function.Injective c) (hc_mem : ∀ b, c b ∈ C)
    (hc_card : C.card = k)
    (hdet : (khazadMatrix.submatrix r c).det ≠ 0) :
    SubmatrixNonsing R C := by
  intro x hxC hxR
  have hC_img : Finset.univ.image c = C := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
      exact hc_mem b
    · rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin, hc_card]
  let v : Fin k → GF256 := fun b ↦ x (c b)
  have hMv : (khazadMatrix.submatrix r c) *ᵥ v = 0 := by
    funext a
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.zero_apply, v]
    have hsum : ∑ b : Fin k, khazadMatrix (r a) (c b) * x (c b) =
        ∑ j ∈ C, khazadMatrix (r a) j * x j := by
      rw [← hC_img, Finset.sum_image (fun b₁ _ b₂ _ h ↦ hc_inj h)]
    rw [hsum]
    have hfull : ∑ j ∈ C, khazadMatrix (r a) j * x j =
        ∑ j : Fin 8, khazadMatrix (r a) j * x j :=
      Finset.sum_subset (Finset.subset_univ C) fun j _ hjC ↦ by rw [hxC j hjC, mul_zero]
    rw [hfull]
    exact hxR (r a) (hr a)
  have hunit : IsUnit (khazadMatrix.submatrix r c) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hv0 : v = 0 := eq_zero_of_mulVec_eq_zero_of_isUnit hunit hMv
  funext j
  by_cases hj : j ∈ C
  · rw [← hC_img] at hj
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
    exact congr_fun hv0 b
  · exact hxC j hj

private def finXor (a i : Fin 8) : Fin 8 :=
  ⟨i.1 ^^^ a.1, Nat.xor_lt_two_pow (n := 3) i.2 a.2⟩

private lemma finXor_involutive (a : Fin 8) : Function.Involutive (finXor a) := by
  intro i
  ext
  simp [finXor, Nat.xor_assoc]

private lemma khazadMatrix_finXor (a i j : Fin 8) :
    khazadMatrix (finXor a i) (finXor a j) = khazadMatrix i j := by
  rw [khazadMatrix_apply, khazadMatrix_apply]
  congr 1
  ext
  change (i.1 ^^^ a.1) ^^^ (j.1 ^^^ a.1) = i.1 ^^^ j.1
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_xor]
  cases i.1.testBit k <;> cases j.1.testBit k <;> cases a.1.testBit k <;> rfl

/-- XOR-translating both row and column subsets preserves `SubmatrixNonsing`. -/
private lemma submatrixNonsing_xor (a : Fin 8) {R C : Finset (Fin 8)} :
    SubmatrixNonsing (R.image (finXor a)) (C.image (finXor a)) → SubmatrixNonsing R C := by
  intro hns x hxC hxR
  let y : Fin 8 → GF256 := fun j ↦ x (finXor a j)
  have hyC : ∀ j, j ∉ C.image (finXor a) → y j = 0 := by
    intro j hj
    apply hxC
    intro hmem
    apply hj
    have : finXor a (finXor a j) = j := finXor_involutive a j
    rw [← this]
    exact Finset.mem_image_of_mem _ hmem
  have hyR : ∀ i ∈ R.image (finXor a), (khazadMatrix *ᵥ y) i = 0 := by
    intro i hi
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp hi
    change ∑ j : Fin 8, khazadMatrix (finXor a i₀) j * x (finXor a j) = 0
    let hequiv : Equiv.Perm (Fin 8) := (finXor_involutive a).toPerm (finXor a)
    rw [← Equiv.sum_comp hequiv]
    have hsum : ∑ j : Fin 8, khazadMatrix (finXor a i₀) (finXor a j) * x (finXor a (finXor a j)) =
        ∑ j : Fin 8, khazadMatrix i₀ j * x j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [khazadMatrix_finXor, finXor_involutive]
    change ∑ j : Fin 8, khazadMatrix (finXor a i₀) (finXor a j) * x (finXor a (finXor a j)) = 0
    rw [hsum]
    exact hxR i₀ hi₀
  have hy0 : y = 0 := hns y hyC hyR
  funext j
  have h := congr_fun hy0 (finXor a j)
  dsimp [y] at h
  rwa [finXor_involutive] at h

end SubmatrixReduction

section BitmaskAndPureNatDets

private def maskToFinset (m : ℕ) : Finset (Fin 8) :=
  Finset.univ.filter (fun i : Fin 8 ↦ m.testBit i.1)

private def maskOfFinset (S : Finset (Fin 8)) : ℕ :=
  (if (0 : Fin 8) ∈ S then 1 else 0) |||
  (if (1 : Fin 8) ∈ S then 2 else 0) |||
  (if (2 : Fin 8) ∈ S then 4 else 0) |||
  (if (3 : Fin 8) ∈ S then 8 else 0) |||
  (if (4 : Fin 8) ∈ S then 16 else 0) |||
  (if (5 : Fin 8) ∈ S then 32 else 0) |||
  (if (6 : Fin 8) ∈ S then 64 else 0) |||
  (if (7 : Fin 8) ∈ S then 128 else 0)

private lemma testBit_ite_pow (p : Prop) [Decidable p] (k j : ℕ) :
    (if p then 2 ^ k else 0).testBit j = if k = j then decide p else false := by
  split_ifs with hp hkj
  · subst hkj; simp [hp]
  · simp [hkj]
  · simp [hp]
  · simp

private lemma maskOfFinset_lt (S : Finset (Fin 8)) : maskOfFinset S < 256 := by
  unfold maskOfFinset
  have h0 : (if (0 : Fin 8) ∈ S then 1 else 0) < 2 ^ 8 := by split_ifs <;> norm_num
  have h1 : (if (1 : Fin 8) ∈ S then 2 else 0) < 2 ^ 8 := by split_ifs <;> norm_num
  have h2 : (if (2 : Fin 8) ∈ S then 4 else 0) < 2 ^ 8 := by split_ifs <;> norm_num
  have h3 : (if (3 : Fin 8) ∈ S then 8 else 0) < 2 ^ 8 := by split_ifs <;> norm_num
  have h4 : (if (4 : Fin 8) ∈ S then 16 else 0) < 2 ^ 8 := by split_ifs <;> norm_num
  have h5 : (if (5 : Fin 8) ∈ S then 32 else 0) < 2 ^ 8 := by split_ifs <;> norm_num
  have h6 : (if (6 : Fin 8) ∈ S then 64 else 0) < 2 ^ 8 := by split_ifs <;> norm_num
  have h7 : (if (7 : Fin 8) ∈ S then 128 else 0) < 2 ^ 8 := by split_ifs <;> norm_num
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow h0 h1) h2) h3) h4) h5) h6) h7

private lemma testBit_maskOfFinset (S : Finset (Fin 8)) (i : Fin 8) :
    (maskOfFinset S).testBit i.1 = decide (i ∈ S) := by
  unfold maskOfFinset
  simp only [Nat.testBit_or]
  have h0 : (if (0 : Fin 8) ∈ S then 1 else 0).testBit i.1 =
      if 0 = i.1 then decide ((0 : Fin 8) ∈ S) else false := testBit_ite_pow _ 0 i.1
  have h1 : (if (1 : Fin 8) ∈ S then 2 else 0).testBit i.1 =
      if 1 = i.1 then decide ((1 : Fin 8) ∈ S) else false := testBit_ite_pow _ 1 i.1
  have h2 : (if (2 : Fin 8) ∈ S then 4 else 0).testBit i.1 =
      if 2 = i.1 then decide ((2 : Fin 8) ∈ S) else false := testBit_ite_pow _ 2 i.1
  have h3 : (if (3 : Fin 8) ∈ S then 8 else 0).testBit i.1 =
      if 3 = i.1 then decide ((3 : Fin 8) ∈ S) else false := testBit_ite_pow _ 3 i.1
  have h4 : (if (4 : Fin 8) ∈ S then 16 else 0).testBit i.1 =
      if 4 = i.1 then decide ((4 : Fin 8) ∈ S) else false := testBit_ite_pow _ 4 i.1
  have h5 : (if (5 : Fin 8) ∈ S then 32 else 0).testBit i.1 =
      if 5 = i.1 then decide ((5 : Fin 8) ∈ S) else false := testBit_ite_pow _ 5 i.1
  have h6 : (if (6 : Fin 8) ∈ S then 64 else 0).testBit i.1 =
      if 6 = i.1 then decide ((6 : Fin 8) ∈ S) else false := testBit_ite_pow _ 6 i.1
  have h7 : (if (7 : Fin 8) ∈ S then 128 else 0).testBit i.1 =
      if 7 = i.1 then decide ((7 : Fin 8) ∈ S) else false := testBit_ite_pow _ 7 i.1
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  fin_cases i <;> simp

private lemma maskToFinset_maskOfFinset (S : Finset (Fin 8)) :
    maskToFinset (maskOfFinset S) = S := by
  ext i
  simp [maskToFinset, testBit_maskOfFinset]

private def xorMask (m a : ℕ) : ℕ :=
  (if m.testBit (0 ^^^ a) then 1 else 0) |||
  (if m.testBit (1 ^^^ a) then 2 else 0) |||
  (if m.testBit (2 ^^^ a) then 4 else 0) |||
  (if m.testBit (3 ^^^ a) then 8 else 0) |||
  (if m.testBit (4 ^^^ a) then 16 else 0) |||
  (if m.testBit (5 ^^^ a) then 32 else 0) |||
  (if m.testBit (6 ^^^ a) then 64 else 0) |||
  (if m.testBit (7 ^^^ a) then 128 else 0)

private lemma testBit_xorMask (m : ℕ) (a i : Fin 8) :
    (xorMask m a.1).testBit i.1 = m.testBit (i.1 ^^^ a.1) := by
  unfold xorMask
  simp only [Nat.testBit_or]
  have h0 : (if m.testBit (0 ^^^ a.1) then 1 else 0).testBit i.1 =
      if 0 = i.1 then m.testBit (0 ^^^ a.1) else false := by
    simpa using testBit_ite_pow (m.testBit (0 ^^^ a.1) = true) 0 i.1
  have h1 : (if m.testBit (1 ^^^ a.1) then 2 else 0).testBit i.1 =
      if 1 = i.1 then m.testBit (1 ^^^ a.1) else false := by
    simpa using testBit_ite_pow (m.testBit (1 ^^^ a.1) = true) 1 i.1
  have h2 : (if m.testBit (2 ^^^ a.1) then 4 else 0).testBit i.1 =
      if 2 = i.1 then m.testBit (2 ^^^ a.1) else false := by
    simpa using testBit_ite_pow (m.testBit (2 ^^^ a.1) = true) 2 i.1
  have h3 : (if m.testBit (3 ^^^ a.1) then 8 else 0).testBit i.1 =
      if 3 = i.1 then m.testBit (3 ^^^ a.1) else false := by
    simpa using testBit_ite_pow (m.testBit (3 ^^^ a.1) = true) 3 i.1
  have h4 : (if m.testBit (4 ^^^ a.1) then 16 else 0).testBit i.1 =
      if 4 = i.1 then m.testBit (4 ^^^ a.1) else false := by
    simpa using testBit_ite_pow (m.testBit (4 ^^^ a.1) = true) 4 i.1
  have h5 : (if m.testBit (5 ^^^ a.1) then 32 else 0).testBit i.1 =
      if 5 = i.1 then m.testBit (5 ^^^ a.1) else false := by
    simpa using testBit_ite_pow (m.testBit (5 ^^^ a.1) = true) 5 i.1
  have h6 : (if m.testBit (6 ^^^ a.1) then 64 else 0).testBit i.1 =
      if 6 = i.1 then m.testBit (6 ^^^ a.1) else false := by
    simpa using testBit_ite_pow (m.testBit (6 ^^^ a.1) = true) 6 i.1
  have h7 : (if m.testBit (7 ^^^ a.1) then 128 else 0).testBit i.1 =
      if 7 = i.1 then m.testBit (7 ^^^ a.1) else false := by
    simpa using testBit_ite_pow (m.testBit (7 ^^^ a.1) = true) 7 i.1
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  fin_cases i <;> simp

private lemma maskToFinset_xorMask (m : ℕ) (a : Fin 8) :
    maskToFinset (xorMask m a.1) = (maskToFinset m).image (finXor a) := by
  ext i
  simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    testBit_xorMask]
  constructor
  · intro h
    refine ⟨finXor a i, h, finXor_involutive a i⟩
  · rintro ⟨j, hj, rfl⟩
    simpa [finXor, Nat.xor_assoc] using hj

private def khazadRowNat (k : ℕ) : ℕ :=
  match k with
  | 0 => 0x01
  | 1 => 0x03
  | 2 => 0x04
  | 3 => 0x05
  | 4 => 0x06
  | 5 => 0x08
  | 6 => 0x0B
  | _ => 0x07

private lemma khazadRow_val (k : Fin 8) : (khazadRow k).val.1 = khazadRowNat k.1 := by
  fin_cases k <;> rfl

private lemma khazadMatrix_val (i j : Fin 8) :
    (khazadMatrix i j).val.1 = khazadRowNat (i.1 ^^^ j.1) :=
  khazadRow_val ⟨i.1 ^^^ j.1, Nat.xor_lt_two_pow (n := 3) i.2 j.2⟩

private lemma mulAux_eq_add {k m a b : ℕ} (hb : b < 2 ^ k) :
    GF256.mulAux k a b = GF256.mulAux (k + m) a b := by
  induction k generalizing a b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    have hzero : ∀ j x, GF256.mulAux j x 0 = 0 := by
      intro j
      induction j with
      | zero => intro _; exact GF256.mulAux_zero _ _
      | succ j ih =>
        intro x
        rw [GF256.mulAux_succ]
        simp [ih]
    rw [Nat.zero_add, GF256.mulAux_zero, hzero]
  | succ k ih =>
    have hstep : k + 1 + m = (k + m) + 1 := by omega
    rw [hstep, GF256.mulAux_succ, GF256.mulAux_succ]
    have hb' : b >>> 1 < 2 ^ k := by
      rw [Nat.shiftRight_eq_div_pow, pow_one]
      have : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      omega
    rw [ih hb']

private lemma mulAux_four_eq_eight {a b : ℕ} (hb : b < 16) :
    GF256.mulAux 4 a b = GF256.mulAux 8 a b :=
  mulAux_eq_add (k := 4) (m := 4) hb

private def mul4 (a b : ℕ) : ℕ :=
  GF256.mulAux 4 a b

private def mul8 (a b : ℕ) : ℕ :=
  GF256.mulAux 8 a b

private def det2Nat (r0 r1 c0 c1 : ℕ) : ℕ :=
  mul4 (khazadRowNat (r0 ^^^ c0)) (khazadRowNat (r1 ^^^ c1)) ^^^
  mul4 (khazadRowNat (r0 ^^^ c1)) (khazadRowNat (r1 ^^^ c0))

private def det3Nat (r0 r1 r2 c0 c1 c2 : ℕ) : ℕ :=
  mul4 (det2Nat r1 r2 c1 c2) (khazadRowNat (r0 ^^^ c0)) ^^^
  mul4 (det2Nat r1 r2 c0 c2) (khazadRowNat (r0 ^^^ c1)) ^^^
  mul4 (det2Nat r1 r2 c0 c1) (khazadRowNat (r0 ^^^ c2))

private def det4Nat (r0 r1 r2 r3 c0 c1 c2 c3 : ℕ) : ℕ :=
  mul8 (det2Nat r0 r1 c0 c1) (det2Nat r2 r3 c2 c3) ^^^
  mul8 (det2Nat r0 r1 c0 c2) (det2Nat r2 r3 c1 c3) ^^^
  mul8 (det2Nat r0 r1 c0 c3) (det2Nat r2 r3 c1 c2) ^^^
  mul8 (det2Nat r0 r1 c1 c2) (det2Nat r2 r3 c0 c3) ^^^
  mul8 (det2Nat r0 r1 c1 c3) (det2Nat r2 r3 c0 c2) ^^^
  mul8 (det2Nat r0 r1 c2 c3) (det2Nat r2 r3 c0 c1)

private lemma khazadRowNat_lt_16 (k : ℕ) : khazadRowNat k < 16 := by
  unfold khazadRowNat
  split <;> norm_num

private lemma gf256_neg_eq (x : GF256) : -x = x := rfl

private lemma gf256_add_val (x y : GF256) : (x + y).val.1 = x.val.1 ^^^ y.val.1 := rfl

private lemma gf256_mul_val (x y : GF256) : (x * y).val.1 = mul8 x.val.1 y.val.1 := rfl

private lemma det2_val (r0 r1 c0 c1 : Fin 8) :
    (khazadMatrix r0 c0 * khazadMatrix r1 c1 + khazadMatrix r0 c1 * khazadMatrix r1 c0).val.1 =
      det2Nat r0.1 r1.1 c0.1 c1.1 := by
  rw [gf256_add_val, gf256_mul_val, gf256_mul_val,
    khazadMatrix_val, khazadMatrix_val, khazadMatrix_val, khazadMatrix_val]
  unfold det2Nat mul4 mul8
  rw [mulAux_four_eq_eight (khazadRowNat_lt_16 _), mulAux_four_eq_eight (khazadRowNat_lt_16 _)]

private lemma det_fin_two_val (r c : Fin 2 → Fin 8) :
    ((khazadMatrix.submatrix r c).det).val.1 =
      det2Nat (r 0).1 (r 1).1 (c 0).1 (c 1).1 := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, sub_eq_add_neg, gf256_neg_eq]
  exact det2_val (r 0) (r 1) (c 0) (c 1)

private lemma det_fin_three_val (r c : Fin 3 → Fin 8) :
    ((khazadMatrix.submatrix r c).det).val.1 =
      det3Nat (r 0).1 (r 1).1 (r 2).1 (c 0).1 (c 1).1 (c 2).1 := by
  have hring :
      (khazadMatrix.submatrix r c).det =
        (khazadMatrix (r 1) (c 1) * khazadMatrix (r 2) (c 2) +
            khazadMatrix (r 1) (c 2) * khazadMatrix (r 2) (c 1)) * khazadMatrix (r 0) (c 0) +
        (khazadMatrix (r 1) (c 0) * khazadMatrix (r 2) (c 2) +
            khazadMatrix (r 1) (c 2) * khazadMatrix (r 2) (c 0)) * khazadMatrix (r 0) (c 1) +
        (khazadMatrix (r 1) (c 0) * khazadMatrix (r 2) (c 1) +
            khazadMatrix (r 1) (c 1) * khazadMatrix (r 2) (c 0)) * khazadMatrix (r 0) (c 2) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, sub_eq_add_neg, gf256_neg_eq]
    ring
  rw [hring, gf256_add_val, gf256_add_val, gf256_mul_val, gf256_mul_val, gf256_mul_val,
    det2_val, det2_val, det2_val, khazadMatrix_val, khazadMatrix_val, khazadMatrix_val]
  unfold det3Nat mul4 mul8
  rw [mulAux_four_eq_eight (khazadRowNat_lt_16 _), mulAux_four_eq_eight (khazadRowNat_lt_16 _),
    mulAux_four_eq_eight (khazadRowNat_lt_16 _)]

private lemma det_fin_four_val (r c : Fin 4 → Fin 8) :
    ((khazadMatrix.submatrix r c).det).val.1 =
      det4Nat (r 0).1 (r 1).1 (r 2).1 (r 3).1 (c 0).1 (c 1).1 (c 2).1 (c 3).1 := by
  let a := fun (i j : Fin 4) ↦ khazadMatrix (r i) (c j)
  have h00 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have h01 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h02 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have h10 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h12 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have h20 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h22 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have h30 : (3 : Fin 4).succAbove 0 = 0 := rfl
  have h31 : (3 : Fin 4).succAbove 1 = 1 := rfl
  have h32 : (3 : Fin 4).succAbove 2 = 2 := rfl
  have hs0 : (0 : Fin 3).succ = 1 := rfl
  have hs1 : (1 : Fin 3).succ = 2 := rfl
  have hs2 : (2 : Fin 3).succ = 3 := rfl
  have hm1 : (-1 : GF256) = 1 := rfl
  have hring :
      (khazadMatrix.submatrix r c).det =
        (a 0 0 * a 1 1 + a 0 1 * a 1 0) * (a 2 2 * a 3 3 + a 2 3 * a 3 2) +
        (a 0 0 * a 1 2 + a 0 2 * a 1 0) * (a 2 1 * a 3 3 + a 2 3 * a 3 1) +
        (a 0 0 * a 1 3 + a 0 3 * a 1 0) * (a 2 1 * a 3 2 + a 2 2 * a 3 1) +
        (a 0 1 * a 1 2 + a 0 2 * a 1 1) * (a 2 0 * a 3 3 + a 2 3 * a 3 0) +
        (a 0 1 * a 1 3 + a 0 3 * a 1 1) * (a 2 0 * a 3 2 + a 2 2 * a 3 0) +
        (a 0 2 * a 1 3 + a 0 3 * a 1 2) * (a 2 0 * a 3 1 + a 2 1 * a 3 0) := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, hm1, one_pow, one_mul,
      Matrix.submatrix_submatrix, Matrix.submatrix_apply, Matrix.det_fin_three, Function.comp_def,
      hs0, hs1, hs2, h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32,
      sub_eq_add_neg, gf256_neg_eq, a]
    ring
  rw [hring]
  simp only [a]
  rw [gf256_add_val, gf256_add_val, gf256_add_val, gf256_add_val, gf256_add_val]
  simp only [gf256_mul_val, det2_val]
  rfl

private def maskToList (m : ℕ) : List (Fin 8) :=
  (List.finRange 8).filter (fun i ↦ m.testBit i.1)

private lemma mem_maskToList_iff (m : ℕ) (i : Fin 8) :
    i ∈ maskToList m ↔ i ∈ maskToFinset m := by
  simp [maskToList, maskToFinset]

private lemma nodup_maskToList (m : ℕ) : (maskToList m).Nodup :=
  (List.nodup_finRange 8).filter _

private lemma length_maskToList (m : ℕ) : (maskToList m).length = (maskToFinset m).card := by
  rw [← List.toFinset_card_of_nodup (nodup_maskToList m)]
  congr 1
  ext i
  simp [mem_maskToList_iff]

private def checkMask2 (r c : ℕ) : Bool :=
  match maskToList r, maskToList c with
  | [r0, r1], [c0, c1] => det2Nat r0.1 r1.1 c0.1 c1.1 != 0
  | _, _ => false

private def checkMask3 (r c : ℕ) : Bool :=
  match maskToList r, maskToList c with
  | [r0, r1, r2], [c0, c1, c2] => det3Nat r0.1 r1.1 r2.1 c0.1 c1.1 c2.1 != 0
  | _, _ => false

private def checkMask4 (r c : ℕ) : Bool :=
  match maskToList r, maskToList c with
  | [r0, r1, r2, r3], [c0, c1, c2, c3] =>
      det4Nat r0.1 r1.1 r2.1 r3.1 c0.1 c1.1 c2.1 c3.1 != 0
  | _, _ => false

private lemma gf256_ne_zero_of_val_ne_zero {x : GF256} (h : x.val.1 ≠ 0) : x ≠ 0 := by
  intro hx
  apply h
  rw [hx]
  rfl

private lemma submatrixNonsing_of_checkMask2 {r c : ℕ} (h : checkMask2 r c = true) :
    SubmatrixNonsing (maskToFinset r) (maskToFinset c) := by
  unfold checkMask2 at h
  have hnodup_c := nodup_maskToList c
  have hlen_c := length_maskToList c
  cases hr : maskToList r with
  | nil => simp [hr] at h
  | cons r0 tr =>
    cases tr with
    | nil => simp [hr] at h
    | cons r1 tr' =>
      cases tr' with
      | cons _ _ => simp [hr] at h
      | nil =>
        cases hc : maskToList c with
        | nil => simp [hr, hc] at h
        | cons c0 tc =>
          cases tc with
          | nil => simp [hr, hc] at h
          | cons c1 tc' =>
            cases tc' with
            | cons _ _ => simp [hr, hc] at h
            | nil =>
              simp only [hr, hc, bne_iff_ne, ne_eq] at h
              rw [hc] at hnodup_c hlen_c
              have hc_ne : c0 ≠ c1 := by simpa using hnodup_c
              let rf : Fin 2 → Fin 8 := ![r0, r1]
              let cf : Fin 2 → Fin 8 := ![c0, c1]
              apply submatrixNonsing_of_det_ne_zero rf cf
              · intro a; fin_cases a <;>
                  exact (mem_maskToList_iff r _).mp (by simp [hr, rf])
              · intro a b hab
                fin_cases a <;> fin_cases b
                · rfl
                · exact absurd hab hc_ne
                · exact absurd hab.symm hc_ne
                · rfl
              · intro b; fin_cases b <;>
                  exact (mem_maskToList_iff c _).mp (by simp [hc, cf])
              · simpa using hlen_c.symm
              · apply gf256_ne_zero_of_val_ne_zero
                rw [det_fin_two_val]
                exact h

private lemma submatrixNonsing_of_checkMask3 {r c : ℕ} (h : checkMask3 r c = true) :
    SubmatrixNonsing (maskToFinset r) (maskToFinset c) := by
  unfold checkMask3 at h
  have hnodup_c := nodup_maskToList c
  have hlen_c := length_maskToList c
  cases hr : maskToList r with
  | nil => simp [hr] at h
  | cons r0 tr1 =>
    cases tr1 with
    | nil => simp [hr] at h
    | cons r1 tr2 =>
      cases tr2 with
      | nil => simp [hr] at h
      | cons r2 tr3 =>
        cases tr3 with
        | cons _ _ => simp [hr] at h
        | nil =>
          cases hc : maskToList c with
          | nil => simp [hr, hc] at h
          | cons c0 tc1 =>
            cases tc1 with
            | nil => simp [hr, hc] at h
            | cons c1 tc2 =>
              cases tc2 with
              | nil => simp [hr, hc] at h
              | cons c2 tc3 =>
                cases tc3 with
                | cons _ _ => simp [hr, hc] at h
                | nil =>
                  simp only [hr, hc, bne_iff_ne, ne_eq] at h
                  rw [hc] at hnodup_c hlen_c
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, not_false_eq_true, and_true] at hnodup_c
                  let rf : Fin 3 → Fin 8 := ![r0, r1, r2]
                  let cf : Fin 3 → Fin 8 := ![c0, c1, c2]
                  apply submatrixNonsing_of_det_ne_zero rf cf
                  · intro a; fin_cases a <;>
                      exact (mem_maskToList_iff r _).mp (by simp [hr, rf])
                  · intro a b hab
                    fin_cases a <;> fin_cases b <;>
                      first | rfl
                            | exact absurd hab hnodup_c.1.1
                            | exact absurd hab hnodup_c.1.2
                            | exact absurd hab hnodup_c.2
                            | exact absurd hab.symm hnodup_c.1.1
                            | exact absurd hab.symm hnodup_c.1.2
                            | exact absurd hab.symm hnodup_c.2
                  · intro b; fin_cases b <;>
                      exact (mem_maskToList_iff c _).mp (by simp [hc, cf])
                  · simpa using hlen_c.symm
                  · apply gf256_ne_zero_of_val_ne_zero
                    rw [det_fin_three_val]
                    exact h

private lemma submatrixNonsing_of_checkMask4 {r c : ℕ} (h : checkMask4 r c = true) :
    SubmatrixNonsing (maskToFinset r) (maskToFinset c) := by
  unfold checkMask4 at h
  have hnodup_c := nodup_maskToList c
  have hlen_c := length_maskToList c
  cases hr : maskToList r with
  | nil => simp [hr] at h
  | cons r0 tr1 =>
    cases tr1 with
    | nil => simp [hr] at h
    | cons r1 tr2 =>
      cases tr2 with
      | nil => simp [hr] at h
      | cons r2 tr3 =>
        cases tr3 with
        | nil => simp [hr] at h
        | cons r3 tr4 =>
          cases tr4 with
          | cons _ _ => simp [hr] at h
          | nil =>
            cases hc : maskToList c with
            | nil => simp [hr, hc] at h
            | cons c0 tc1 =>
              cases tc1 with
              | nil => simp [hr, hc] at h
              | cons c1 tc2 =>
                cases tc2 with
                | nil => simp [hr, hc] at h
                | cons c2 tc3 =>
                  cases tc3 with
                  | nil => simp [hr, hc] at h
                  | cons c3 tc4 =>
                    cases tc4 with
                    | cons _ _ => simp [hr, hc] at h
                    | nil =>
                      simp only [hr, hc, bne_iff_ne, ne_eq] at h
                      rw [hc] at hnodup_c hlen_c
                      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                        not_or, List.nodup_nil, not_false_eq_true, and_true] at hnodup_c
                      let rf : Fin 4 → Fin 8 := ![r0, r1, r2, r3]
                      let cf : Fin 4 → Fin 8 := ![c0, c1, c2, c3]
                      apply submatrixNonsing_of_det_ne_zero rf cf
                      · intro a; fin_cases a <;>
                          exact (mem_maskToList_iff r _).mp (by simp [hr, rf])
                      · intro a b hab
                        fin_cases a <;> fin_cases b <;>
                          first | rfl
                                | exact absurd hab hnodup_c.1.1
                                | exact absurd hab hnodup_c.1.2.1
                                | exact absurd hab hnodup_c.1.2.2
                                | exact absurd hab hnodup_c.2.1.1
                                | exact absurd hab hnodup_c.2.1.2
                                | exact absurd hab hnodup_c.2.2
                                | exact absurd hab.symm hnodup_c.1.1
                                | exact absurd hab.symm hnodup_c.1.2.1
                                | exact absurd hab.symm hnodup_c.1.2.2
                                | exact absurd hab.symm hnodup_c.2.1.1
                                | exact absurd hab.symm hnodup_c.2.1.2
                                | exact absurd hab.symm hnodup_c.2.2
                      · intro b; fin_cases b <;>
                          exact (mem_maskToList_iff c _).mp (by simp [hc, cf])
                      · simpa using hlen_c.symm
                      · apply gf256_ne_zero_of_val_ne_zero
                        rw [det_fin_four_val]
                        exact h

private def masksOfCard (k : ℕ) : List ℕ :=
  (List.range 256).filter (fun m ↦ (maskToList m).length == k)

private lemma mem_masksOfCard {m k : ℕ} (hm : m < 256) (hk : (maskToFinset m).card = k) :
    m ∈ masksOfCard k := by
  unfold masksOfCard
  simp only [List.mem_filter, List.mem_range, beq_iff_eq, length_maskToList]
  exact ⟨hm, hk⟩

private lemma xorMask_lt (m a : ℕ) : xorMask m a < 256 := by
  unfold xorMask
  have h0 : (if m.testBit (0 ^^^ a) then 1 else 0) < 2 ^ 8 := by split_ifs <;> norm_num
  have h1 : (if m.testBit (1 ^^^ a) then 2 else 0) < 2 ^ 8 := by split_ifs <;> norm_num
  have h2 : (if m.testBit (2 ^^^ a) then 4 else 0) < 2 ^ 8 := by split_ifs <;> norm_num
  have h3 : (if m.testBit (3 ^^^ a) then 8 else 0) < 2 ^ 8 := by split_ifs <;> norm_num
  have h4 : (if m.testBit (4 ^^^ a) then 16 else 0) < 2 ^ 8 := by split_ifs <;> norm_num
  have h5 : (if m.testBit (5 ^^^ a) then 32 else 0) < 2 ^ 8 := by split_ifs <;> norm_num
  have h6 : (if m.testBit (6 ^^^ a) then 64 else 0) < 2 ^ 8 := by split_ifs <;> norm_num
  have h7 : (if m.testBit (7 ^^^ a) then 128 else 0) < 2 ^ 8 := by split_ifs <;> norm_num
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow h0 h1) h2) h3) h4) h5) h6) h7

/-- `k = 1`: all `1 × 1` submatrices of `khazadMatrix` are non-singular. -/
private lemma submatrixNonsing_card1 {R C : Finset (Fin 8)} (hR : R.card = 1) (hC : C.card = 1) :
    SubmatrixNonsing R C := by
  obtain ⟨r0, rfl⟩ := Finset.card_eq_one.mp hR
  obtain ⟨c0, rfl⟩ := Finset.card_eq_one.mp hC
  apply submatrixNonsing_of_det_ne_zero (fun _ : Fin 1 ↦ r0) (fun _ : Fin 1 ↦ c0)
  · intro _; exact Finset.mem_singleton_self r0
  · intro a b _; exact Subsingleton.elim a b
  · intro _; exact Finset.mem_singleton_self c0
  · exact Finset.card_singleton c0
  · rw [Matrix.det_fin_one]
    apply gf256_ne_zero_of_val_ne_zero
    rw [Matrix.submatrix_apply, khazadMatrix_val]
    have hnz : ∀ k : Fin 8, khazadRowNat k.1 ≠ 0 := by decide
    exact hnz ⟨r0.1 ^^^ c0.1, Nat.xor_lt_two_pow (n := 3) r0.2 c0.2⟩

private def canonRows2 : List ℕ :=
  [3, 5, 6, 17, 18, 20, 24]

private def canonRows3 : List ℕ :=
  [7, 19, 21, 22, 25, 26, 28]

private def canonRows4 : List ℕ :=
  [15, 23, 27, 29, 30, 51, 53, 54, 60, 85, 86, 90, 102, 105]

private lemma submatrixNonsing_of_canon {k : ℕ} (canon : List ℕ)
    (chk : ℕ → ℕ → Bool)
    (hchk_sound : ∀ r c, chk r c = true → SubmatrixNonsing (maskToFinset r) (maskToFinset c))
    (hcover : (masksOfCard k).all
      (fun m ↦ (List.finRange 8).any (fun a ↦ xorMask m a.1 ∈ canon)) = true)
    (hall : canon.all (fun r ↦ (masksOfCard k).all (fun c ↦ chk r c)) = true)
    {R C : Finset (Fin 8)} (hR : R.card = k) (hC : C.card = k) :
    SubmatrixNonsing R C := by
  have hmR : maskOfFinset R ∈ masksOfCard k :=
    mem_masksOfCard (maskOfFinset_lt R) (by rw [maskToFinset_maskOfFinset, hR])
  have hany := List.all_eq_true.mp hcover _ hmR
  obtain ⟨a, _, ha_mem⟩ := List.any_eq_true.mp hany
  have ha_canon : xorMask (maskOfFinset R) a.1 ∈ canon := of_decide_eq_true ha_mem
  apply submatrixNonsing_xor a
  rw [← maskToFinset_maskOfFinset R, ← maskToFinset_maskOfFinset C,
    ← maskToFinset_xorMask, ← maskToFinset_xorMask]
  have hmC' : xorMask (maskOfFinset C) a.1 ∈ masksOfCard k := by
    apply mem_masksOfCard (xorMask_lt _ _)
    rw [maskToFinset_xorMask, maskToFinset_maskOfFinset,
      Finset.card_image_of_injective _ (finXor_involutive a).injective, hC]
  exact hchk_sound _ _ (List.all_eq_true.mp (List.all_eq_true.mp hall _ ha_canon) _ hmC')

/-- `k = 2`: all `2 × 2` submatrices of `khazadMatrix` are non-singular (`7 × 28 = 196` checks). -/
private lemma submatrixNonsing_card2 {R C : Finset (Fin 8)} (hR : R.card = 2) (hC : C.card = 2) :
    SubmatrixNonsing R C := by
  have hcover : (masksOfCard 2).all
      (fun m ↦ (List.finRange 8).any (fun a ↦ xorMask m a.1 ∈ canonRows2)) = true := by decide
  have hall : canonRows2.all
      (fun r ↦ (masksOfCard 2).all (fun c ↦ checkMask2 r c)) = true := by decide
  exact submatrixNonsing_of_canon canonRows2 checkMask2
    (fun _ _ h ↦ submatrixNonsing_of_checkMask2 h) hcover hall hR hC

/-- `k = 3`: all `3 × 3` submatrices of `khazadMatrix` are non-singular (`7 × 56 = 392` checks). -/
private lemma submatrixNonsing_card3 {R C : Finset (Fin 8)} (hR : R.card = 3) (hC : C.card = 3) :
    SubmatrixNonsing R C := by
  have hcover : (masksOfCard 3).all
      (fun m ↦ (List.finRange 8).any (fun a ↦ xorMask m a.1 ∈ canonRows3)) = true := by decide
  have h0 : ([7, 19] : List ℕ).all
      (fun r ↦ (masksOfCard 3).all (fun c ↦ checkMask3 r c)) = true := by decide
  have h1 : ([21, 22] : List ℕ).all
      (fun r ↦ (masksOfCard 3).all (fun c ↦ checkMask3 r c)) = true := by decide
  have h2 : ([25, 26, 28] : List ℕ).all
      (fun r ↦ (masksOfCard 3).all (fun c ↦ checkMask3 r c)) = true := by decide
  have hall : canonRows3.all
      (fun r ↦ (masksOfCard 3).all (fun c ↦ checkMask3 r c)) = true := by
    have hcat : canonRows3 = [7, 19] ++ [21, 22] ++ [25, 26, 28] := rfl
    rw [hcat]
    simp only [List.all_append, h0, h1, h2, Bool.and_self]
  exact submatrixNonsing_of_canon canonRows3 checkMask3
    (fun _ _ h ↦ submatrixNonsing_of_checkMask3 h) hcover hall hR hC

private lemma canonRows4_check :
    canonRows4.all (fun r ↦ (masksOfCard 4).all (fun c ↦ checkMask4 r c)) = true := by
  have h0 : ([15, 23] : List ℕ).all
      (fun r ↦ (masksOfCard 4).all (fun c ↦ checkMask4 r c)) = true := by decide
  have h1 : ([27, 29] : List ℕ).all
      (fun r ↦ (masksOfCard 4).all (fun c ↦ checkMask4 r c)) = true := by decide
  have h2 : ([30, 51] : List ℕ).all
      (fun r ↦ (masksOfCard 4).all (fun c ↦ checkMask4 r c)) = true := by decide
  have h3 : ([53, 54] : List ℕ).all
      (fun r ↦ (masksOfCard 4).all (fun c ↦ checkMask4 r c)) = true := by decide
  have h4 : ([60, 85] : List ℕ).all
      (fun r ↦ (masksOfCard 4).all (fun c ↦ checkMask4 r c)) = true := by decide
  have h5 : ([86, 90] : List ℕ).all
      (fun r ↦ (masksOfCard 4).all (fun c ↦ checkMask4 r c)) = true := by decide
  have h6 : ([102, 105] : List ℕ).all
      (fun r ↦ (masksOfCard 4).all (fun c ↦ checkMask4 r c)) = true := by decide
  have hcat : canonRows4 =
      [15, 23] ++ [27, 29] ++ [30, 51] ++ [53, 54] ++ [60, 85] ++ [86, 90] ++ [102, 105] := rfl
  rw [hcat]
  simp only [List.all_append, h0, h1, h2, h3, h4, h5, h6, Bool.and_self]

/-- `k = 4`: all `4 × 4` submatrices of `khazadMatrix` are non-singular (`14 × 70 = 980` checks). -/
private lemma submatrixNonsing_card4 {R C : Finset (Fin 8)} (hR : R.card = 4) (hC : C.card = 4) :
    SubmatrixNonsing R C := by
  have hcover : (masksOfCard 4).all
      (fun m ↦ (List.finRange 8).any (fun a ↦ xorMask m a.1 ∈ canonRows4)) = true := by decide
  exact submatrixNonsing_of_canon canonRows4 checkMask4
    (fun _ _ h ↦ submatrixNonsing_of_checkMask4 h) hcover canonRows4_check hR hC

private lemma khazad_weightSum_ge_nine {x : Fin 8 → GF256}
    (hx1 : 1 ≤ hammingNorm x) (hx4 : hammingNorm x ≤ 4) :
    9 ≤ weightSum khazadMatrix x := by
  by_contra hlt
  push Not at hlt
  rw [weightSum_eq] at hlt
  set k := hammingNorm x
  let C : Finset (Fin 8) := Finset.univ.filter (fun j ↦ x j ≠ 0)
  let Z : Finset (Fin 8) := Finset.univ.filter (fun i ↦ (khazadMatrix *ᵥ x) i = 0)
  have hC : C.card = k := rfl
  have hZ : k ≤ Z.card := by
    have hcomp : Z = (Finset.univ.filter (fun i ↦ (khazadMatrix *ᵥ x) i ≠ 0))ᶜ := by
      ext i
      simp [Z]
    have hcard : Z.card = 8 - hammingNorm (khazadMatrix *ᵥ x) := by
      rw [hcomp, Finset.card_compl, Fintype.card_fin]
      rfl
    omega
  obtain ⟨R, hRZ, hR⟩ := Finset.exists_subset_card_eq hZ
  have hxC : ∀ j, j ∉ C → x j = 0 := by
    intro j hj
    by_contra hne
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
  have hxR : ∀ i ∈ R, (khazadMatrix *ᵥ x) i = 0 := fun i hi ↦ (Finset.mem_filter.mp (hRZ hi)).2
  have hns : SubmatrixNonsing R C := by
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with hk | hk | hk | hk
    · exact submatrixNonsing_card1 (hR.trans hk) (hC.trans hk)
    · exact submatrixNonsing_card2 (hR.trans hk) (hC.trans hk)
    · exact submatrixNonsing_card3 (hR.trans hk) (hC.trans hk)
    · exact submatrixNonsing_card4 (hR.trans hk) (hC.trans hk)
  have hx0 : x = 0 := hns x hxC hxR
  have hk0 : k = 0 := by simp [k, hx0]
  omega

end BitmaskAndPureNatDets

section ExampleOneMainResults

/-- Example 1 (`branch_no_exm`, `main.tex:414`): the Khazad `8 × 8` involutory matrix has
differential branch number `9` (hence is MDS). -/
theorem diffBranchNumber_khazadMatrix : diffBranchNumber khazadMatrix = 9 := by
  apply le_antisymm
  · simpa using diffBranchNumber_le_card_add_one khazadMatrix
  · rw [diffBranchNumber_eq_sInf_half_weight (by omega) isUnit_khazadMatrix]
    apply le_csInf
    · let e0 : Fin 8 → GF256 := fun i ↦ if i = 0 then 1 else 0
      refine ⟨min (weightSum khazadMatrix e0) (weightSum khazadMatrix⁻¹ e0), e0, ?_, ?_, rfl⟩
      · decide
      · decide
    · rintro d ⟨x, hx1, hxle, rfl⟩
      rw [khazadMatrix_inv_eq_self, min_self]
      exact khazad_weightSum_ge_nine hx1 (by omega)

/-- Example 1: the Khazad `8 × 8` matrix also has linear branch number `9`. -/
theorem linBranchNumber_khazadMatrix : linBranchNumber khazadMatrix = 9 :=
  (diffBranchNumber_eq_card_add_one_iff_linBranchNumber_eq_card_add_one khazadMatrix).mp
    diffBranchNumber_khazadMatrix

/-- Example 1: Algorithm 1 (`getBranchNumber`) returns `9` on `khazadMatrix`. -/
theorem getBranchNumber_khazadMatrix : getBranchNumber khazadMatrix = 9 := by
  rw [getBranchNumber_eq_diffBranchNumber (by omega) isUnit_khazadMatrix,
    diffBranchNumber_khazadMatrix]

/-- Example 1: the single-multiplication Algorithm 1 variant (`getBranchNumberSpecial`) returns
`9` on `khazadMatrix`. -/
theorem getBranchNumberSpecial_khazadMatrix : getBranchNumberSpecial khazadMatrix = 9 := by
  rw [getBranchNumberSpecial_eq_diffBranchNumber_of_isInvolutory (by omega)
    isInvolutory_khazadMatrix, diffBranchNumber_khazadMatrix]

private lemma khazad_min_Sk {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (w : Fin 8 → GF256) (hw_mem : w ∈ repSet 8 GF256 k) (hw_val : weightSum khazadMatrix w = 9) :
    sInf { d : ℕ | ∃ x ∈ repSet 8 GF256 k, weightSum khazadMatrix x = d } = 9 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨w, hw_mem, hw_val⟩
  · apply le_csInf
    · exact ⟨9, w, hw_mem, hw_val⟩
    · rintro d ⟨x, hx, rfl⟩
      rw [mem_repSet_iff] at hx
      exact khazad_weightSum_ge_nine (by omega) (by omega)

/-- Example 1 (`main.tex:409`): `min_{x ∈ S_1} (w_h(x) + w_h(Mx)) = 9`. -/
theorem khazad_min_S1 :
    sInf { d : ℕ | ∃ x ∈ repSet 8 GF256 1, weightSum khazadMatrix x = d } = 9 := by
  let w : Fin 8 → GF256 := fun i ↦ if i = 0 then GF256.ofNat 0x01 else 0
  refine khazad_min_Sk (by omega) (by omega) w ?_ ?_
  · rw [mem_repSet_iff]
    exact ⟨by decide, 0, by decide, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  · rw [weightSum_eq]; decide

/-- Example 1 (`main.tex:410`): `min_{x ∈ S_2} (w_h(x) + w_h(Mx)) = 9`. -/
theorem khazad_min_S2 :
    sInf { d : ℕ | ∃ x ∈ repSet 8 GF256 2, weightSum khazadMatrix x = d } = 9 := by
  let w : Fin 8 → GF256 := fun i ↦
    match i with
    | 0 => GF256.ofNat 0x01
    | 1 => GF256.ofNat 0xf4
    | _ => 0
  refine khazad_min_Sk (by omega) (by omega) w ?_ ?_
  · rw [mem_repSet_iff]
    exact ⟨by decide, 0, by decide, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  · rw [weightSum_eq]; decide

/-- Example 1 (`main.tex:411`): `min_{x ∈ S_3} (w_h(x) + w_h(Mx)) = 9`. -/
theorem khazad_min_S3 :
    sInf { d : ℕ | ∃ x ∈ repSet 8 GF256 3, weightSum khazadMatrix x = d } = 9 := by
  let w : Fin 8 → GF256 := fun i ↦
    match i with
    | 0 => GF256.ofNat 0x01
    | 1 => GF256.ofNat 0x2c
    | 2 => GF256.ofNat 0x5a
    | _ => 0
  refine khazad_min_Sk (by omega) (by omega) w ?_ ?_
  · rw [mem_repSet_iff]
    exact ⟨by decide, 0, by decide, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  · rw [weightSum_eq]; decide

/-- Example 1 (`main.tex:412`): `min_{x ∈ S_4} (w_h(x) + w_h(Mx)) = 9`. -/
theorem khazad_min_S4 :
    sInf { d : ℕ | ∃ x ∈ repSet 8 GF256 4, weightSum khazadMatrix x = d } = 9 := by
  let w : Fin 8 → GF256 := fun i ↦
    match i with
    | 0 => GF256.ofNat 0x01
    | 1 => GF256.ofNat 0xa6
    | 2 => GF256.ofNat 0xf4
    | 3 => GF256.ofNat 0xa7
    | _ => 0
  refine khazad_min_Sk (by omega) (by omega) w ?_ ?_
  · rw [mem_repSet_iff]
    exact ⟨by decide, 0, by decide, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  · rw [weightSum_eq]; decide

end ExampleOneMainResults

end Papers.arxiv_2405_07007
