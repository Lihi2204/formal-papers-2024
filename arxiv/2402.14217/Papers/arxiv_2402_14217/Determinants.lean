module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, Nazar Korniichuk,
   Kostiantyn Molokanov, Severyn Khomych, "The diagonal derivative of a skew Schur polynomial",
   arXiv:2402.14217, https://arxiv.org/abs/2402.14217v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.SchurDerivative
public import Papers.arxiv_2402_14217.PartitionTuples
public import TauCeti.RingTheory.Derivation.Bimodule

/-!
# Complete Homogeneous Polynomial Derivatives and Determinantal Identities

Formalization of Sections 3, 4, and 5 of Grinberg, Korniichuk, Molokanov, and Khomych
(`arXiv:2402.14217v1`):

1. **Complete homogeneous symmetric polynomials and diagonal derivatives**: the `Finset.piAntidiag`
   monomial expansion of `TauCeti.hsymmInt`, the partial derivative formula for
   `MvPolynomial.hsymm`, and the action of `TauCeti.diagDeriv` on `TauCeti.hsymmInt`:
   $\nabla(h_n) = (n + N - 1) h_{n - 1}$ over $\mathbb{Z}$ and over any commutative ring `R`.
2. **Multi-factor Leibniz rules**: the noncommutative derivation product rule on `List.ofFn`, the
   `Derivation` product rule, and the `Finset.Iio` / `Finset.Ioi` product rule for
   `TauCeti.diagDeriv`.
3. **Shifted Jacobi–Trudi determinants**: identities expressing `tupleSkewSchurPoly` and its
   row-decremented and column-incremented variants as determinants of $h_{\ell_i - m_j}$, together
   with row and column vanishing outside $\mathcal{P}_r$.
4. **Permuted-product and determinantal derivative engine**: the permutation-product derivative
   decomposition and the general determinantal derivation formula `derivation_det_seq`.

## Main declarations

- `Papers.arxiv_2402_14217.hsymmInt_eq_sum_piAntidiag`,
  `Papers.arxiv_2402_14217.pderiv_hsymm_eq_sum_piAntidiag`,
  `Papers.arxiv_2402_14217.diagDeriv_hsymmInt_int`,
  `Papers.arxiv_2402_14217.diagDeriv_hsymmInt`: monomial expansion and diagonal derivative of
  complete homogeneous symmetric polynomials.
- `Papers.arxiv_2402_14217.bimoduleDerivation_prod_ofFn`,
  `Papers.arxiv_2402_14217.derivation_prod_ofFn`,
  `Papers.arxiv_2402_14217.diagDeriv_prod_Iio_Ioi`: multi-factor Leibniz rules for derivations.
- `Papers.arxiv_2402_14217.det_hsymmInt_shiftedPartTuple_eq_tupleSkewSchurPoly`,
  `Papers.arxiv_2402_14217.det_hsymmInt_sub_single_eq_tupleSkewSchurPoly`,
  `Papers.arxiv_2402_14217.det_hsymmInt_add_single_eq_tupleSkewSchurPoly`: shifted Jacobi–Trudi
  determinant identities.
- `Papers.arxiv_2402_14217.det_seq_sub_single_eq_zero_of_not_isBoundedPartTuple`,
  `Papers.arxiv_2402_14217.det_hsymmInt_sub_single_eq_zero`,
  `Papers.arxiv_2402_14217.det_seq_add_single_eq_zero_of_not_isBoundedPartTuple`,
  `Papers.arxiv_2402_14217.det_hsymmInt_add_single_eq_zero`: row and column determinantal
  vanishing outside $\mathcal{P}_r$.
- `Papers.arxiv_2402_14217.derivation_prod_seq_perm`,
  `Papers.arxiv_2402_14217.diagDeriv_prod_hsymmInt_perm`,
  `Papers.arxiv_2402_14217.derivation_det_seq`: permutation-product and determinantal derivation
  identities.

## Source correspondence

Source file: `main.tex` (`arXiv:2402.14217v1`, Sections 3–5)

- `\label{eq.def.hn}` (lines 187–198): `hsymmInt_eq_sum_piAntidiag`.
- `\label{lem.Nabla-h}` (Section 3, lines 358–429): `pderiv_hsymm_eq_sum_piAntidiag`,
  `diagDeriv_hsymmInt_int`, `diagDeriv_hsymmInt`.
- `\label{lem.det.s}` (Section 4, lines 435–456):
  `det_hsymmInt_shiftedPartTuple_eq_tupleSkewSchurPoly`.
- `\label{lem.det1.rows}` (Section 4, lines 458–481):
  `det_hsymmInt_sub_single_eq_tupleSkewSchurPoly`.
- `\label{lem.det1.cols}` (Section 4, lines 483–498):
  `det_hsymmInt_add_single_eq_tupleSkewSchurPoly`.
- `\label{lem.det0.rows}` (Section 4, lines 500–609):
  `det_seq_sub_single_eq_zero_of_not_isBoundedPartTuple`, `det_hsymmInt_sub_single_eq_zero`.
- `\label{lem.det0.cols}` (Section 4, lines 611–680):
  `det_seq_add_single_eq_zero_of_not_isBoundedPartTuple`, `det_hsymmInt_add_single_eq_zero`.
- `\label{lem.leib-n}` (Section 4, lines 682–699): `bimoduleDerivation_prod_ofFn`,
  `derivation_prod_ofFn`, `diagDeriv_prod_Iio_Ioi`.
- `\label{lem.Dprod}` and determinantal expansion (Sections 5–6, lines 701–909):
  `derivation_prod_seq_perm`, `diagDeriv_prod_hsymmInt_perm`, `derivation_det_seq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_14217

open Finset MvPolynomial TauCeti

/-! ### Complete Homogeneous Symmetric Polynomials and Diagonal Derivatives -/

section CompleteHomogeneous

/-- Monomial expansion of `TauCeti.hsymmInt` at nonnegative integer degree `n ≥ 0` over
`Finset.piAntidiag Finset.univ n.toNat`. -/
theorem hsymmInt_eq_sum_piAntidiag (N : ℕ) (R : Type*) [CommSemiring R] {n : ℤ} (hn : 0 ≤ n) :
    hsymmInt (Fin N) R n =
      ∑ γ ∈ Finset.piAntidiag Finset.univ n.toNat,
        ∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ γ i := by
  rw [hsymmInt_of_nonneg hn, hsymm_eq_sum_piAntidiag]

/-- Partial derivative of a variable-avoiding monomial product vanishes. -/
private theorem pderiv_prod_erase_X_pow {N : ℕ} {R : Type*} [CommSemiring R]
    (k : Fin N) (α : Fin N → ℕ) :
    MvPolynomial.pderiv k
        (∏ i ∈ (Finset.univ : Finset (Fin N)).erase k,
          (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ α i) = 0 := by
  have hmem : ∀ s : Finset (Fin N), k ∉ s →
      MvPolynomial.pderiv k
        (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ α i) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a s ha ih =>
      intro hks
      have hak : a ≠ k := fun h ↦ hks (h ▸ Finset.mem_insert_self a s)
      have hks' : k ∉ s := fun h ↦ hks (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert ha, (MvPolynomial.pderiv k).leibniz, ih hks', smul_zero, zero_add,
        (MvPolynomial.pderiv k).leibniz_pow, MvPolynomial.pderiv_X_of_ne hak, smul_zero,
        smul_zero, smul_zero]
  exact hmem _ (Finset.notMem_erase k _)

/-- Partial derivative $\partial / \partial x_k$ of the `n`-th complete homogeneous symmetric
polynomial `MvPolynomial.hsymm (Fin N) R n` for `n > 0`, expressed as a sum over exponent tuples
of total degree `n - 1`. -/
theorem pderiv_hsymm_eq_sum_piAntidiag {N : ℕ} {R : Type*} [CommSemiring R]
    (k : Fin N) {n : ℕ} (hn : 0 < n) :
    MvPolynomial.pderiv k (MvPolynomial.hsymm (Fin N) R n) =
      ∑ γ ∈ Finset.piAntidiag Finset.univ (n - 1),
        ((γ k + 1 : ℕ) : R) •
          ∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ γ i := by
  rw [hsymm_eq_sum_piAntidiag, map_sum]
  have hterm : ∀ α : Fin N → ℕ,
      MvPolynomial.pderiv k (∏ i : Fin N, (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ α i) =
        if 0 < α k then
          ((α k : ℕ) : R) •
            ∏ i : Fin N,
              (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ Function.update α k (α k - 1) i
        else 0 := by
    intro α
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      (MvPolynomial.pderiv k).leibniz, pderiv_prod_erase_X_pow, smul_zero, zero_add,
      (MvPolynomial.pderiv k).leibniz_pow, MvPolynomial.pderiv_X_self]
    simp only [smul_eq_mul, mul_one]
    split_ifs with hpos
    · rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, nsmul_eq_mul, mul_comm, mul_assoc,
        ← Finset.mul_prod_erase Finset.univ
          (fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ Function.update α k (α k - 1) i)
          (Finset.mem_univ k), Function.update_self]
      have hprod :
          (∏ i ∈ Finset.univ.erase k,
              (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ α i) =
            ∏ i ∈ Finset.univ.erase k,
              (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ Function.update α k (α k - 1) i :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hprod]
    · have h0 : α k = 0 := Nat.eq_zero_of_not_pos hpos
      rw [h0, zero_nsmul, mul_zero]
  simp_rw [hterm, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun γ _ ↦ Function.update γ k (γ k + 1)) ?_ ?_ ?_ ?_
  · intro γ hγ
    rw [Finset.mem_piAntidiag] at hγ
    have hγsum : ∑ i : Fin N, γ i = n - 1 := hγ.1
    rw [Finset.mem_filter, Finset.mem_piAntidiag]
    refine ⟨⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, by simp⟩
    change ∑ i : Fin N, Function.update γ k (γ k + 1) i = n
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
    have herase : ∑ i ∈ Finset.univ.erase k, Function.update γ k (γ k + 1) i =
        ∑ i ∈ Finset.univ.erase k, γ i :=
      Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [herase]
    rw [← Finset.add_sum_erase Finset.univ γ (Finset.mem_univ k)] at hγsum
    omega
  · intro γ₁ _ γ₂ _ heq
    funext i
    have hi := congrFun heq i
    by_cases hik : i = k
    · subst hik
      simp only [Function.update_self] at hi
      omega
    · simpa only [Function.update_of_ne hik] using hi
  · intro α hα
    rw [Finset.mem_filter, Finset.mem_piAntidiag] at hα
    obtain ⟨⟨hsum, -⟩, hpos⟩ := hα
    change ∑ i : Fin N, α i = n at hsum
    refine ⟨Function.update α k (α k - 1), ?_, ?_⟩
    · rw [Finset.mem_piAntidiag]
      refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
      change ∑ i : Fin N, Function.update α k (α k - 1) i = n - 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
      have herase : ∑ i ∈ Finset.univ.erase k, Function.update α k (α k - 1) i =
          ∑ i ∈ Finset.univ.erase k, α i :=
        Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
      rw [herase]
      rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ k)] at hsum
      omega
    · funext i
      by_cases hik : i = k
      · subst hik
        simp only [Function.update_self]
        omega
      · simp only [Function.update_of_ne hik]
  · intro γ _
    rw [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hik : i = k
    · subst hik
      simp
    · simp [Function.update_of_ne hik]

/-- **Diagonal derivative of $h_n$ over $\mathbb{Z}$**: for every alphabet size `N : ℕ` and every
integer `n : ℤ`, $\nabla(h_n) = (n + N - 1) h_{n - 1}$. -/
theorem diagDeriv_hsymmInt_int (N : ℕ) (n : ℤ) :
    diagDeriv (Fin N) ℤ (hsymmInt (Fin N) ℤ n) =
      (n + (N : ℤ) - 1) • hsymmInt (Fin N) ℤ (n - 1) := by
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · rw [hsymmInt_of_neg hneg, map_zero, hsymmInt_of_neg (by omega), smul_zero]
  · rw [hsymmInt_zero, (diagDeriv (Fin N) ℤ).map_one_eq_zero, hsymmInt_of_neg (by omega),
      smul_zero]
  · have hn0 : 0 ≤ n := hpos.le
    have hn1 : 0 ≤ n - 1 := by omega
    have hm_pos : 0 < n.toNat := by omega
    rw [hsymmInt_of_nonneg hn0, diagDeriv_apply]
    simp_rw [pderiv_hsymm_eq_sum_piAntidiag _ hm_pos]
    rw [Finset.sum_comm]
    have htoNat : n.toNat - 1 = (n - 1).toNat := by omega
    rw [htoNat, hsymmInt_eq_sum_piAntidiag N ℤ hn1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    have hsum : (∑ k : Fin N, γ k) = (n - 1).toNat := (Finset.mem_piAntidiag.mp hγ).1
    have hsumZ : ∑ k : Fin N, ((γ k + 1 : ℕ) : ℤ) = (∑ k : Fin N, (γ k : ℤ)) + (N : ℤ) := by
      simp [Finset.sum_add_distrib]
    rw [hsumZ, ← Nat.cast_sum, hsum]
    omega

/-- **Diagonal derivative of $h_n$ over any commutative ring `R`**: for every alphabet size `N : ℕ`
and every integer `n : ℤ`, $\nabla(h_n) = (n + N - 1) h_{n - 1}$. -/
theorem diagDeriv_hsymmInt (N : ℕ) (R : Type*) [CommRing R] (n : ℤ) :
    diagDeriv (Fin N) R (hsymmInt (Fin N) R n) =
      ((n : R) + (N : R) - 1) • hsymmInt (Fin N) R (n - 1) := by
  have hmap := congrArg (MvPolynomial.map (Int.castRingHom R)) (diagDeriv_hsymmInt_int N n)
  rw [← diagDeriv_map, map_hsymmInt, map_zsmul, map_hsymmInt,
    ← Int.cast_smul_eq_zsmul R] at hmap
  refine hmap.trans ?_
  congr 1
  push_cast
  ring

end CompleteHomogeneous

/-! ### Multi-Factor Leibniz Rules -/

section LeibnizProd

/-- **Multi-factor Leibniz rule for a bimodule derivation of a possibly noncommutative semiring**:
differentiating `(List.ofFn a).prod` differentiates each factor `a k` in turn while preserving the
order of prefix and suffix factors. -/
theorem bimoduleDerivation_prod_ofFn {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (D : BimoduleDerivation R A A) {n : ℕ} (a : Fin n → A) :
    D (List.ofFn a).prod =
      ∑ k : Fin n,
        ((List.ofFn a).take k).prod * D (a k) * ((List.ofFn a).drop (k + 1)).prod := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, D.leibniz, smul_eq_mul, op_smul_eq_mul,
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.take_zero, List.prod_nil, one_mul, zero_add,
      List.drop_succ_cons, List.drop_zero, Fin.val_succ, List.take_succ_cons]
    rw [ih (fun i ↦ a i.succ), Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [List.prod_cons, mul_assoc]

/-- **Multi-factor Leibniz rule for `Derivation R A A`**: differentiating `(List.ofFn a).prod`
sums `((List.ofFn a).take k).prod * D (a k) * ((List.ofFn a).drop (k + 1)).prod` over
`k : Fin n`. -/
theorem derivation_prod_ofFn {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (D : Derivation R A A) {n : ℕ} (a : Fin n → A) :
    D (List.ofFn a).prod =
      ∑ k : Fin n,
        ((List.ofFn a).take k).prod * D (a k) * ((List.ofFn a).drop (k + 1)).prod := by
  let D' : BimoduleDerivation R A A :=
    { toLinearMap := D.toLinearMap
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := fun x y ↦ by
        simp only [Derivation.coeFn_coe, D.leibniz, smul_eq_mul, op_smul_eq_mul, mul_comm y] }
  exact bimoduleDerivation_prod_ofFn D' a

private theorem prod_take_ofFn_eq_prod_Iio {M : Type*} [CommMonoid M] {n : ℕ}
    (a : Fin n → M) (k : Fin n) :
    ((List.ofFn a).take k).prod = ∏ i ∈ Finset.Iio k, a i := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp only [Fin.val_zero, List.take_zero, List.prod_nil]
      symm
      exact Finset.prod_eq_one fun i hi ↦ absurd (Finset.mem_Iio.mp hi) (Fin.not_lt_zero i)
    · rw [List.ofFn_succ, Fin.val_succ, List.take_succ_cons, List.prod_cons,
        ih (fun i ↦ a i.succ) j]
      symm
      rw [← Finset.mul_prod_erase (Finset.Iio j.succ) a
        (Finset.mem_Iio.mpr (Fin.succ_pos j))]
      congr 1
      refine (Finset.prod_bij (fun (i : Fin n) _ ↦ i.succ) ?_ ?_ ?_ ?_).symm
      · intro i hi
        rw [Finset.mem_Iio] at hi
        rw [Finset.mem_erase, Finset.mem_Iio]
        exact ⟨Fin.succ_ne_zero i, Fin.succ_lt_succ_iff.mpr hi⟩
      · intro i₁ _ i₂ _ h
        exact Fin.succ_injective _ h
      · intro i hi
        rw [Finset.mem_erase, Finset.mem_Iio] at hi
        obtain ⟨hne, hlt⟩ := hi
        obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero hne
        exact ⟨m, Finset.mem_Iio.mpr (Fin.succ_lt_succ_iff.mp hlt), rfl⟩
      · intro _ _
        rfl

private theorem prod_drop_succ_ofFn_eq_prod_Ioi {M : Type*} [CommMonoid M] {n : ℕ}
    (a : Fin n → M) (k : Fin n) :
    ((List.ofFn a).drop (k + 1)).prod = ∏ i ∈ Finset.Ioi k, a i := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rw [List.ofFn_succ, Fin.val_zero, zero_add, List.drop_succ_cons, List.drop_zero,
        Fin.prod_ofFn]
      refine Finset.prod_bij (fun (i : Fin n) _ ↦ i.succ) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_Ioi.mpr (Fin.succ_pos i)
      · intro i₁ _ i₂ _ h
        exact Fin.succ_injective _ h
      · intro i hi
        rw [Finset.mem_Ioi] at hi
        obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero hi.ne'
        exact ⟨m, Finset.mem_univ m, rfl⟩
      · intro _ _
        rfl
    · rw [List.ofFn_succ, Fin.val_succ, List.drop_succ_cons, ih (fun i ↦ a i.succ) j]
      refine Finset.prod_bij (fun (i : Fin n) _ ↦ i.succ) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hi))
      · intro i₁ _ i₂ _ h
        exact Fin.succ_injective _ h
      · intro i hi
        rw [Finset.mem_Ioi] at hi
        have hne : i ≠ 0 := Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hi)
        obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero hne
        exact ⟨m, Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mp hi), rfl⟩
      · intro _ _
        rfl

/-- **Multi-factor Leibniz rule for the diagonal derivative**: for any `n` polynomials
`a : Fin n → MvPolynomial (Fin N) ℤ`, differentiating `∏ i, a i` sums
`(∏ i < k, a i) * ∇(a k) * (∏ i > k, a i)` over `k : Fin n`. -/
theorem diagDeriv_prod_Iio_Ioi {N n : ℕ} (a : Fin n → MvPolynomial (Fin N) ℤ) :
    diagDeriv (Fin N) ℤ (∏ i : Fin n, a i) =
      ∑ k : Fin n,
        (∏ i ∈ Finset.Iio k, a i) * diagDeriv (Fin N) ℤ (a k) * (∏ i ∈ Finset.Ioi k, a i) := by
  rw [← Fin.prod_ofFn, derivation_prod_ofFn (diagDeriv (Fin N) ℤ) a]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [prod_take_ofFn_eq_prod_Iio, prod_drop_succ_ofFn_eq_prod_Ioi]

end LeibnizProd

/-! ### Shifted Jacobi–Trudi Determinants and Vanishing Outside $\mathcal{P}_N$ -/

section DetShifted

/-- **Shifted Jacobi–Trudi formula**: for $\lambda, \mu \in \mathcal{P}_N$ with shifted tuples
$\ell_i = \lambda_i - i$ and $m_j = \mu_j - j$, $\det(h_{\ell_i - m_j})_{i,j} = s_{\lambda/\mu}$.
-/
theorem det_hsymmInt_shiftedPartTuple_eq_tupleSkewSchurPoly {N : ℕ} (R : Type*) [CommRing R]
    {lam mu : Fin N → ℤ} (hlam : IsBoundedPartTuple lam) (hmu : IsBoundedPartTuple mu) :
    (Matrix.of fun i j : Fin N ↦
        hsymmInt (Fin N) R (shiftedPartTuple lam i - shiftedPartTuple mu j)).det =
      tupleSkewSchurPoly R lam mu := by
  rw [tupleSkewSchurPoly_eq_det_hsymmInt R hlam hmu]
  congr 1
  ext i j : 1
  simp only [Matrix.of_apply, shiftedPartTuple_sub_shiftedPartTuple]

/-- **Row-decremented shifted Jacobi–Trudi formula**: if $\lambda, \mu \in \mathcal{P}_N$ and
$\lambda - e_k \in \mathcal{P}_N$, then
$\det(h_{(\ell - e_k)_i - m_j})_{i,j} = s_{(\lambda - e_k)/\mu}$. -/
theorem det_hsymmInt_sub_single_eq_tupleSkewSchurPoly {N : ℕ} (R : Type*) [CommRing R]
    {lam mu : Fin N → ℤ} (hmu : IsBoundedPartTuple mu) {k : Fin N}
    (hk : IsBoundedPartTuple (lam - Pi.single k 1)) :
    (Matrix.of fun i j : Fin N ↦
        hsymmInt (Fin N) R
          ((shiftedPartTuple lam - Pi.single (M := fun _ ↦ ℤ) k 1) i -
            shiftedPartTuple mu j)).det =
      tupleSkewSchurPoly R (lam - Pi.single k 1) mu := by
  rw [← det_hsymmInt_shiftedPartTuple_eq_tupleSkewSchurPoly R hk hmu, shiftedPartTuple_sub_single]

/-- **Column-incremented shifted Jacobi–Trudi formula**: if $\lambda, \mu \in \mathcal{P}_N$ and
$\mu + e_k \in \mathcal{P}_N$, then
$\det(h_{\ell_i - (m + e_k)_j})_{i,j} = s_{\lambda/(\mu + e_k)}$. -/
theorem det_hsymmInt_add_single_eq_tupleSkewSchurPoly {N : ℕ} (R : Type*) [CommRing R]
    {lam mu : Fin N → ℤ} (hlam : IsBoundedPartTuple lam) {k : Fin N}
    (hk : IsBoundedPartTuple (mu + Pi.single k 1)) :
    (Matrix.of fun i j : Fin N ↦
        hsymmInt (Fin N) R
          (shiftedPartTuple lam i -
            (shiftedPartTuple mu + Pi.single (M := fun _ ↦ ℤ) k 1) j)).det =
      tupleSkewSchurPoly R lam (mu + Pi.single k 1) := by
  rw [← det_hsymmInt_shiftedPartTuple_eq_tupleSkewSchurPoly R hlam hk, shiftedPartTuple_add_single]

end DetShifted

section DetSeqVanishing

variable {A : Type*} [CommRing A]

/-- **Row-shift determinantal vanishing**: if `H n = 0` for `n < 0`,
$\lambda, \mu \in \mathcal{P}_r$, and $\lambda - e_k \notin \mathcal{P}_r$, then the determinant
$\det(H((\ell - e_k)_i - m_j))_{i, j \in \mathrm{Fin}\, r}$ vanishes (either rows `k` and `k + 1`
coincide, or `k = r - 1` and row `k` is identically zero). -/
theorem det_seq_sub_single_eq_zero_of_not_isBoundedPartTuple
    {r : ℕ} {H : ℤ → A} (hH : ∀ n < 0, H n = 0) {lam mu : Fin r → ℤ}
    (hlam : IsBoundedPartTuple lam) (hmu : IsBoundedPartTuple mu)
    {k : Fin r} (hk : ¬ IsBoundedPartTuple (lam - Pi.single k 1)) :
    (Matrix.of fun i j : Fin r ↦
      H (shiftedPartTuple (lam - Pi.single k 1) i - shiftedPartTuple mu j)).det = 0 := by
  by_cases hlt : (k : ℕ) + 1 < r
  · let k' : Fin r := ⟨(k : ℕ) + 1, hlt⟩
    have hkk' : k ≠ k' := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [k'] at this; omega
    have hlam_eq : lam k = lam k' := by
      have hge : lam k' ≤ lam k := hlam.antitone (Fin.le_def.mpr (Nat.le_succ _))
      by_contra hne
      have hgt : lam k' < lam k := lt_of_le_of_ne hge (Ne.symm hne)
      apply hk
      rw [isBoundedPartTuple_iff]
      refine ⟨fun u v huv ↦ ?_, fun i ↦ ?_⟩
      · rcases eq_or_lt_of_le huv with rfl | hlt_uv
        · exact le_rfl
        · simp only [Pi.sub_apply]
          by_cases huk : u = k
          · subst huk
            rw [Pi.single_eq_same, Pi.single_eq_of_ne hlt_uv.ne']
            have hk'v : k' ≤ v := Fin.le_def.mpr hlt_uv
            have hvk' := hlam.antitone hk'v
            omega
          · rw [Pi.single_eq_of_ne huk, sub_zero]
            have hvu := hlam.antitone huv
            by_cases hvk : v = k
            · subst hvk; rw [Pi.single_eq_same]; omega
            · rw [Pi.single_eq_of_ne hvk]; omega
      · simp only [Pi.sub_apply]
        by_cases hik : i = k
        · subst hik
          rw [Pi.single_eq_same]
          have := hlam.nonneg k'
          omega
        · rw [Pi.single_eq_of_ne hik, sub_zero]
          exact hlam.nonneg i
    refine Matrix.det_zero_of_row_eq hkk' (funext fun j ↦ ?_)
    simp only [Matrix.of_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hkk'.symm,
      sub_zero, shiftedPartTuple_apply, hlam_eq]
    congr 1
    dsimp only [k']
    push_cast
    ring
  · have hlast : (k : ℕ) + 1 = r := by have := k.isLt; omega
    have hlam_zero : lam k ≤ 0 := by
      by_contra hpos
      push Not at hpos
      apply hk
      rw [isBoundedPartTuple_iff]
      refine ⟨fun u v huv ↦ ?_, fun i ↦ ?_⟩
      · rcases eq_or_lt_of_le huv with rfl | hlt_uv
        · exact le_rfl
        · have huk : u ≠ k := fun h ↦ by
            have hv := v.isLt; have hu : (u : ℕ) < (v : ℕ) := hlt_uv; subst h; omega
          simp only [Pi.sub_apply, Pi.single_eq_of_ne huk, sub_zero]
          have hvu := hlam.antitone huv
          by_cases hvk : v = k
          · subst hvk; rw [Pi.single_eq_same]; omega
          · rw [Pi.single_eq_of_ne hvk]; omega
      · simp only [Pi.sub_apply]
        by_cases hik : i = k
        · subst hik; rw [Pi.single_eq_same]; omega
        · rw [Pi.single_eq_of_ne hik, sub_zero]; exact hlam.nonneg i
    refine Matrix.det_eq_zero_of_row_eq_zero k fun j ↦ ?_
    rw [Matrix.of_apply]
    refine hH _ ?_
    simp only [Pi.sub_apply, Pi.single_eq_same, shiftedPartTuple_apply]
    have hmuj := hmu.nonneg j
    have hjlt := j.isLt
    omega

/-- **Row-shift vanishing for complete homogeneous determinants**: if
$\lambda, \mu \in \mathcal{P}_N$ and $\lambda - e_k \notin \mathcal{P}_N$, then
$\det(h_{(\ell - e_k)_i - m_j})_{i,j} = 0$. -/
theorem det_hsymmInt_sub_single_eq_zero {N : ℕ} (R : Type*) [CommRing R]
    {lam mu : Fin N → ℤ} (hlam : IsBoundedPartTuple lam) (hmu : IsBoundedPartTuple mu)
    {k : Fin N} (hk : ¬ IsBoundedPartTuple (lam - Pi.single k 1)) :
    (Matrix.of fun i j : Fin N ↦
        hsymmInt (Fin N) R
          ((shiftedPartTuple lam - Pi.single (M := fun _ ↦ ℤ) k 1) i -
            shiftedPartTuple mu j)).det = 0 := by
  have h := det_seq_sub_single_eq_zero_of_not_isBoundedPartTuple
    (H := hsymmInt (Fin N) R) (fun _ hn ↦ hsymmInt_of_neg hn) hlam hmu hk
  simpa only [shiftedPartTuple_sub_single] using h

/-- **Column-shift determinantal vanishing**: if $\mu \in \mathcal{P}_r$ and
$\mu + e_k \notin \mathcal{P}_r$, then `k > 0` and columns `k - 1` and `k` of
$\left(H(\ell_i - (m + e_k)_j)\right)_{i, j \in \mathrm{Fin}\, r}$ coincide, so its determinant
vanishes. -/
theorem det_seq_add_single_eq_zero_of_not_isBoundedPartTuple
    {r : ℕ} {H : ℤ → A} {lam mu : Fin r → ℤ}
    (hmu : IsBoundedPartTuple mu) {k : Fin r}
    (hk : ¬ IsBoundedPartTuple (mu + Pi.single k 1)) :
    (Matrix.of fun i j : Fin r ↦
      H (shiftedPartTuple lam i - shiftedPartTuple (mu + Pi.single k 1) j)).det = 0 := by
  have hk_pos : 0 < (k : ℕ) := by
    by_contra hk0
    have hk_eq : (k : ℕ) = 0 := Nat.eq_zero_of_not_pos hk0
    apply hk
    rw [isBoundedPartTuple_iff]
    refine ⟨fun u v huv ↦ ?_, fun i ↦ ?_⟩
    · rcases eq_or_lt_of_le huv with rfl | hlt_uv
      · exact le_rfl
      · have hvk : v ≠ k := fun h ↦ by
          have : (0 : ℕ) < (v : ℕ) := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt_uv
          subst h; omega
        simp only [Pi.add_apply, Pi.single_eq_of_ne hvk, add_zero]
        have hvu := hmu.antitone huv
        by_cases huk : u = k
        · subst huk; rw [Pi.single_eq_same]; omega
        · rw [Pi.single_eq_of_ne huk]; omega
    · simp only [Pi.add_apply]
      by_cases hik : i = k
      · subst hik; rw [Pi.single_eq_same]; have := hmu.nonneg i; omega
      · rw [Pi.single_eq_of_ne hik, add_zero]; exact hmu.nonneg i
  let k' : Fin r := ⟨(k : ℕ) - 1, by have := k.isLt; omega⟩
  have hkk' : k' ≠ k := fun h ↦ by
    have := congrArg Fin.val h; dsimp only [k'] at this; omega
  have hmu_eq : mu k' = mu k := by
    have hge : mu k ≤ mu k' := hmu.antitone (Fin.le_def.mpr (by dsimp only [k']; omega))
    by_contra hne
    have hgt : mu k < mu k' := lt_of_le_of_ne hge (Ne.symm hne)
    apply hk
    rw [isBoundedPartTuple_iff]
    refine ⟨fun u v huv ↦ ?_, fun i ↦ ?_⟩
    · rcases eq_or_lt_of_le huv with rfl | hlt_uv
      · exact le_rfl
      · simp only [Pi.add_apply]
        by_cases hvk : v = k
        · subst hvk
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hlt_uv.ne]
          have huk' : u ≤ k' := Fin.le_def.mpr (by
            dsimp only [k']
            have : (u : ℕ) < (v : ℕ) := hlt_uv
            omega)
          have hk'u := hmu.antitone huk'
          omega
        · rw [Pi.single_eq_of_ne hvk, add_zero]
          have hvu := hmu.antitone huv
          by_cases huk : u = k
          · subst huk; rw [Pi.single_eq_same]; omega
          · rw [Pi.single_eq_of_ne huk]; omega
    · simp only [Pi.add_apply]
      by_cases hik : i = k
      · subst hik; rw [Pi.single_eq_same]; have := hmu.nonneg i; omega
      · rw [Pi.single_eq_of_ne hik, add_zero]; exact hmu.nonneg i
  refine Matrix.det_zero_of_column_eq hkk' fun i ↦ ?_
  simp only [Matrix.of_apply, Pi.add_apply, Pi.single_eq_of_ne hkk', Pi.single_eq_same, add_zero,
    shiftedPartTuple_apply, hmu_eq]
  congr 1
  dsimp only [k']
  omega

/-- **Column-shift vanishing for complete homogeneous determinants**: if $\mu \in \mathcal{P}_N$
and $\mu + e_k \notin \mathcal{P}_N$, then
$\det(h_{\ell_i - (m + e_k)_j})_{i,j} = 0$. -/
theorem det_hsymmInt_add_single_eq_zero {N : ℕ} (R : Type*) [CommRing R]
    {lam mu : Fin N → ℤ} (hmu : IsBoundedPartTuple mu)
    {k : Fin N} (hk : ¬ IsBoundedPartTuple (mu + Pi.single k 1)) :
    (Matrix.of fun i j : Fin N ↦
        hsymmInt (Fin N) R
          (shiftedPartTuple lam i -
            (shiftedPartTuple mu + Pi.single (M := fun _ ↦ ℤ) k 1) j)).det = 0 := by
  have h := det_seq_add_single_eq_zero_of_not_isBoundedPartTuple
    (H := hsymmInt (Fin N) R) (lam := lam) hmu hk
  simpa only [shiftedPartTuple_add_single] using h

end DetSeqVanishing

/-! ### Permuted-Product and Determinantal Derivative Engine -/

section DetSeqDerivation

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

private theorem derivation_prod_univ {r : ℕ} (D : Derivation R A A) (f : Fin r → A) :
    D (∏ i : Fin r, f i) = ∑ k : Fin r, D (f k) * ∏ i ∈ Finset.univ.erase k, f i := by
  have hprod : ∀ s : Finset (Fin r),
      D (∏ i ∈ s, f i) = ∑ k ∈ s, D (f k) * ∏ i ∈ s.erase k, f i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, D.leibniz, smul_eq_mul, smul_eq_mul, ih, Finset.mul_sum,
        Finset.sum_insert ha, Finset.erase_insert ha, add_comm]
      congr 1
      · rw [mul_comm]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hja : j ≠ a := fun h ↦ ha (h ▸ hj)
        have ha_er : a ∉ s.erase j := fun h ↦ ha (Finset.mem_of_mem_erase h)
        rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert ha_er]
        ring
  exact hprod Finset.univ

private theorem det_eq_sum_perm_row_col {r : ℕ} (M : Matrix (Fin r) (Fin r) A) :
    M.det = ∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i : Fin r, M i (σ i) := by
  rw [Matrix.det_apply, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin r)))]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv]
  congr 1
  rw [← Equiv.prod_comp σ]
  simp

/-- **Derivative of a permuted difference product**: if `D (H n) = (n + q - 1) • H (n - 1)` for
all `n : ℤ` and `a + b = q - 1`, then differentiating $\prod_i H(\ell_i - m_{\sigma(i)})$ splits
into a sum decrementing each $\ell_k$ weighted by $\ell_k + a$ plus a sum incrementing each $m_k$
weighted by $b - m_k$. -/
theorem derivation_prod_seq_perm {r : ℕ} (D : Derivation R A A) {H : ℤ → A} {q a b : R}
    (hDH : ∀ n : ℤ, D (H n) = ((n : R) + q - 1) • H (n - 1))
    (hab : a + b = q - 1) (σ : Equiv.Perm (Fin r)) (l m : Fin r → ℤ) :
    D (∏ i : Fin r, H (l i - m (σ i))) =
      (∑ k : Fin r, ((l k : R) + a) •
        ∏ i : Fin r, H ((l - Pi.single (M := fun _ ↦ ℤ) k 1) i - m (σ i))) +
      (∑ k : Fin r, (b - (m k : R)) •
        ∏ i : Fin r, H (l i - (m + Pi.single (M := fun _ ↦ ℤ) k 1) (σ i))) := by
  have hpr1 : ∀ k : Fin r,
      ∏ i : Fin r, H ((l - Pi.single (M := fun _ ↦ ℤ) k 1) i - m (σ i)) =
        H (l k - m (σ k) - 1) * ∏ i ∈ Finset.univ.erase k, H (l i - m (σ i)) := by
    intro k
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    congr 1
    · simp only [Pi.sub_apply, Pi.single_eq_same]
      congr 1
      ring
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Pi.sub_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), sub_zero]
  have hpr2 : ∀ k : Fin r,
      ∏ i : Fin r, H (l i - (m + Pi.single (M := fun _ ↦ ℤ) (σ k) 1) (σ i)) =
        H (l k - m (σ k) - 1) * ∏ i ∈ Finset.univ.erase k, H (l i - m (σ i)) := by
    intro k
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    congr 1
    · simp only [Pi.add_apply, Pi.single_eq_same]
      congr 1
      ring
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hσne : σ i ≠ σ k := σ.injective.ne (Finset.ne_of_mem_erase hi)
      rw [Pi.add_apply, Pi.single_eq_of_ne hσne, add_zero]
  rw [derivation_prod_univ D (fun i ↦ H (l i - m (σ i)))]
  have hsplit : ∀ k : Fin r,
      D (H (l k - m (σ k))) * ∏ i ∈ Finset.univ.erase k, H (l i - m (σ i)) =
        ((l k : R) + a) •
            (∏ i : Fin r, H ((l - Pi.single (M := fun _ ↦ ℤ) k 1) i - m (σ i))) +
          (b - (m (σ k) : R)) •
            (∏ i : Fin r, H (l i - (m + Pi.single (M := fun _ ↦ ℤ) (σ k) 1) (σ i))) := by
    intro k
    have hscalar : (((l k - m (σ k) : ℤ) : R) + q - 1) =
        ((l k : R) + a) + (b - (m (σ k) : R)) := by
      rw [sub_eq_iff_eq_add.mp hab.symm]
      push_cast
      ring
    rw [hDH, hscalar, add_smul, add_mul, smul_mul_assoc, smul_mul_assoc, hpr1, hpr2]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  congr 1
  exact Equiv.sum_comp σ
    (fun k ↦ (b - (m k : R)) •
      ∏ i : Fin r, H (l i - (m + Pi.single (M := fun _ ↦ ℤ) k 1) (σ i)))

/-- **Diagonal derivative of a permuted product of complete homogeneous polynomials**: for
`σ : Equiv.Perm (Fin N)`, `l m : Fin N → ℤ`, and `a b : ℤ` with `a + b = (N : ℤ) - 1`,
$$\nabla\Bigl(\prod_{i} h_{\ell_i - m_{\sigma(i)}}\Bigr) =
  \sum_{k} (\ell_k + a) \prod_{i} h_{(\ell - e_k)_i - m_{\sigma(i)}} +
  \sum_{k} (b - m_k) \prod_{i} h_{\ell_i - (m + e_k)_{\sigma(i)}}.$$ -/
theorem diagDeriv_prod_hsymmInt_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) (l m : Fin N → ℤ)
    {a b : ℤ} (hab : a + b = (N : ℤ) - 1) :
    diagDeriv (Fin N) ℤ (∏ i : Fin N, hsymmInt (Fin N) ℤ (l i - m (σ i))) =
      (∑ k : Fin N, (l k + a) •
        ∏ i : Fin N, hsymmInt (Fin N) ℤ ((l - Pi.single (M := fun _ ↦ ℤ) k 1) i - m (σ i))) +
      (∑ k : Fin N, (b - m k) •
        ∏ i : Fin N,
          hsymmInt (Fin N) ℤ (l i - (m + Pi.single (M := fun _ ↦ ℤ) k 1) (σ i))) := by
  have h := derivation_prod_seq_perm (diagDeriv (Fin N) ℤ) (H := hsymmInt (Fin N) ℤ)
    (q := (N : ℤ)) (a := a) (b := b) (diagDeriv_hsymmInt_int N) hab σ l m
  simpa only [Int.cast_id] using h

/-- **General determinantal derivative identity**: for any derivation `D : Derivation R A A`,
integer-indexed family `H : ℤ → A` vanishing on negative indices with
`D (H n) = (n + q - 1) • H (n - 1)`, scalars `a + b = q - 1`, and bounded partition tuples
$\lambda, \mu \in \mathcal{P}_r$, differentiating $\det(H(\ell_i - m_j))$ sums the row-decremented
determinants over $\lambda - e_k \in \mathcal{P}_r$ and the column-incremented determinants over
$\mu + e_k \in \mathcal{P}_r$. -/
theorem derivation_det_seq {r : ℕ} (D : Derivation R A A) {H : ℤ → A} {q a b : R}
    (hH : ∀ n < 0, H n = 0)
    (hDH : ∀ n : ℤ, D (H n) = ((n : R) + q - 1) • H (n - 1))
    (hab : a + b = q - 1) {lam mu : Fin r → ℤ}
    (hlam : IsBoundedPartTuple lam) (hmu : IsBoundedPartTuple mu) :
    D (Matrix.of fun i j : Fin r ↦ H (shiftedPartTuple lam i - shiftedPartTuple mu j)).det =
      (∑ k : Fin r with IsBoundedPartTuple (lam - Pi.single k 1),
        ((shiftedPartTuple lam k : R) + a) •
          (Matrix.of fun i j : Fin r ↦
            H (shiftedPartTuple (lam - Pi.single k 1) i - shiftedPartTuple mu j)).det) +
      (∑ k : Fin r with IsBoundedPartTuple (mu + Pi.single k 1),
        (b - (shiftedPartTuple mu k : R)) •
          (Matrix.of fun i j : Fin r ↦
            H (shiftedPartTuple lam i - shiftedPartTuple (mu + Pi.single k 1) j)).det) := by
  rw [det_eq_sum_perm_row_col, map_sum]
  simp only [Matrix.of_apply, Units.smul_def, map_zsmul,
    derivation_prod_seq_perm D hDH hab _ (shiftedPartTuple lam) (shiftedPartTuple mu), smul_add,
    Finset.sum_add_distrib]
  have hsum1 :
      (∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℤ) •
          ∑ k : Fin r, ((shiftedPartTuple lam k : R) + a) •
            ∏ i : Fin r, H ((shiftedPartTuple lam - Pi.single (M := fun _ ↦ ℤ) k 1) i -
              shiftedPartTuple mu (σ i))) =
        ∑ k : Fin r with IsBoundedPartTuple (lam - Pi.single k 1),
          ((shiftedPartTuple lam k : R) + a) •
            (Matrix.of fun i j : Fin r ↦
              H (shiftedPartTuple (lam - Pi.single k 1) i - shiftedPartTuple mu j)).det := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    have hunfilt :
        (∑ k : Fin r, ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℤ) •
            (((shiftedPartTuple lam k : R) + a) •
              ∏ i : Fin r, H ((shiftedPartTuple lam - Pi.single (M := fun _ ↦ ℤ) k 1) i -
                shiftedPartTuple mu (σ i)))) =
          ∑ k : Fin r, ((shiftedPartTuple lam k : R) + a) •
            (Matrix.of fun i j : Fin r ↦
              H (shiftedPartTuple (lam - Pi.single k 1) i - shiftedPartTuple mu j)).det := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [det_eq_sum_perm_row_col, Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, smul_comm]
      congr 2
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Matrix.of_apply, shiftedPartTuple_sub_single]
    rw [hunfilt]
    refine (Finset.sum_filter_of_ne fun k _ hne ↦ ?_).symm
    by_contra hnot
    exact hne (by
      rw [det_seq_sub_single_eq_zero_of_not_isBoundedPartTuple hH hlam hmu hnot, smul_zero])
  have hsum2 :
      (∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℤ) •
          ∑ k : Fin r, (b - (shiftedPartTuple mu k : R)) •
            ∏ i : Fin r, H (shiftedPartTuple lam i -
              (shiftedPartTuple mu + Pi.single (M := fun _ ↦ ℤ) k 1) (σ i))) =
        ∑ k : Fin r with IsBoundedPartTuple (mu + Pi.single k 1),
          (b - (shiftedPartTuple mu k : R)) •
            (Matrix.of fun i j : Fin r ↦
              H (shiftedPartTuple lam i - shiftedPartTuple (mu + Pi.single k 1) j)).det := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    have hunfilt :
        (∑ k : Fin r, ∑ σ : Equiv.Perm (Fin r), (Equiv.Perm.sign σ : ℤ) •
            ((b - (shiftedPartTuple mu k : R)) •
              ∏ i : Fin r, H (shiftedPartTuple lam i -
                (shiftedPartTuple mu + Pi.single (M := fun _ ↦ ℤ) k 1) (σ i)))) =
          ∑ k : Fin r, (b - (shiftedPartTuple mu k : R)) •
            (Matrix.of fun i j : Fin r ↦
              H (shiftedPartTuple lam i - shiftedPartTuple (mu + Pi.single k 1) j)).det := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [det_eq_sum_perm_row_col, Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, smul_comm]
      congr 2
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Matrix.of_apply, shiftedPartTuple_add_single]
    rw [hunfilt]
    refine (Finset.sum_filter_of_ne fun k _ hne ↦ ?_).symm
    by_contra hnot
    exact hne (by
      rw [det_seq_add_single_eq_zero_of_not_isBoundedPartTuple hmu hnot, smul_zero])
  rw [hsum1, hsum2]

end DetSeqDerivation

end Papers.arxiv_2402_14217
