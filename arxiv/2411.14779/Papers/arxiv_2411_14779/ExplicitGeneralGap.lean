module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingfei Jin, Liming Ma, Chaoping Xing,
   Haiyan Zhou, "New Families of Non-Reed–Solomon MDS Codes", arXiv:2411.14779,
   https://arxiv.org/abs/2411.14779, DOI: https://doi.org/10.1109/tit.2025.3647222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14779.Framework

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.PowerBasis

/-!
# Explicit General-Gap Non-Reed–Solomon MDS Codes (Section 6)

This module formalizes Section 6 (`\label{sec:6}`, lines 819–896) of
`main.tex` for general singly punctured exponent sets
`I = {0, 1, ..., k} \ {k - r}` (`1 ≤ r ≤ k - 1`), together with a concrete characteristic-`3`
boundary counterexample over `GF(243)` showing sharpness of the coprimality hypothesis
`p ∤ Nat.choose k r` in Theorem 6.3, and shared elementary-symmetric and power-basis helpers used by
`MainTheorem3.lean`.

## Main declarations

* `proposition_6_1`: Vieta elementary-symmetric non-RS MDS criterion for general punctured
  intervals `puncturedInterval k r` (`1 ≤ r ≤ k - 1`).
* `corollary_6_2`: Explicit prime-field `[n, k]` non-RS MDS family over `ZMod p` using consecutive
  residues `{0, 1, ..., n - 1}` when `(n * k) ^ r ≤ r! * p`.
* `theorem_6_3`, `counterexample_theorem_6_3_drop_coprime_f243`,
  `exists_counterexample_theorem_6_3_drop_coprime`: Explicit extension-field `[n, k]` non-RS MDS
  family in `1 + span{ζ, ..., ζ^t}` (`t = (m - 1) / r`) under `¬ p ∣ Nat.choose k r`, together
  with the `[6, 3]_{243}` boundary counterexample when `p ∣ Nat.choose k r`.
* `theorem_6_4`: Hybrid extension-field `[n, k]` non-RS MDS family combining constant-term bounds
  `1 ≤ a_{i,0} ≤ B` with low-degree `ζ`-expansions up to length `B * p ^ ((m - 1) / r)`.

## Source correspondence

Corresponds to `main.tex`:
* Section 6 (`\label{sec:6}`, lines 819–896):
  * Proposition 6.1 (`\label{prop:6.1}`, `\eqref{eq:4}`, lines 826–842): `proposition_6_1`.
  * Corollary 6.2 (`\label{cor:6.2}`, lines 848–857): `corollary_6_2`.
  * Theorem 6.3 (`\label{thm:6.3}`, lines 860–875): `theorem_6_3`,
    `counterexample_theorem_6_3_drop_coprime_f243`,
    `exists_counterexample_theorem_6_3_drop_coprime`.
  * Theorem 6.4 (`\label{thm:6.4}`, lines 879–896): `theorem_6_4`.

## Formalization notes

* **Theorem 6.4 (`\label{thm:6.4}`, lines 879–896) at `r = 1`**: In `main.tex` line 891, the strict
  inequality `M < \binom{k}{r} \frac{r! \cdot p}{k^r} \le p` holds unconditionally for all
  `2 ≤ r ≤ k - 1` (since `\binom{k}{r} r! = k(k - 1)\cdots(k - r + 1) < k^r`), whereas at `r = 1`
  the boundary case `k = p, B = 1` yields `\binom{p}{1} \cdot 1 = p \equiv 0 \pmod p`. Adding
  `2 ≤ r ∨ k < p` (which holds automatically in the `r ≥ 2` setting of Section 6 and Main
  Theorem 3) ensures strict inequality `M < p` in all cases.
-/

public section
noncomputable section

open Polynomial TauCeti CodingTheory
open scoped Matrix Pointwise

namespace Papers.arxiv_2411_14779

local instance instFactPrime2 : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance instFactPrime13 : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance instFactPrime17 : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance instFactPrime163 : Fact (Nat.Prime 163) := ⟨by decide⟩

/-! ### Elementary-Symmetric, Arithmetic, and Power-Basis Helpers -/

section Helpers

/-- Coefficient of a finite sum of polynomials equals the sum of the coefficients. -/
theorem polynomial_coeff_sum {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → R[X]) (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma finsetEsymm_image_of_injOn {α R : Type*} [DecidableEq R] [CommSemiring R]
    {S : Finset α} {f : α → R} (hf : Set.InjOn f S) (r : ℕ) :
    finsetEsymm (S.image f) r = ∑ B ∈ S.powersetCard r, ∏ a ∈ B, f a := by
  classical
  have hpow : (S.powersetCard r).image (Finset.image f) = (S.image f).powersetCard r := by
    ext C
    simp only [Finset.mem_image, Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · rintro ⟨B, ⟨hBS, hBr⟩, rfl⟩
      exact ⟨Finset.image_subset_image hBS,
        (Finset.card_image_of_injOn (hf.mono hBS)).trans hBr⟩
    · rintro ⟨hCS, hCr⟩
      obtain ⟨B, hBS, rfl⟩ := Finset.subset_image_iff.mp hCS
      exact ⟨B, ⟨hBS, (Finset.card_image_of_injOn (hf.mono hBS)).symm.trans hCr⟩, rfl⟩
  have hinj_pow : Set.InjOn (Finset.image f) (S.powersetCard r : Set (Finset α)) := by
    intro B₁ hB₁ B₂ hB₂ hEq
    have h1 : B₁ ⊆ S := (Finset.mem_powersetCard.mp hB₁).1
    have h2 : B₂ ⊆ S := (Finset.mem_powersetCard.mp hB₂).1
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (hEq ▸ Finset.mem_image_of_mem f hx)
      exact hf (h2 hy) (h1 hx) hyx ▸ hy
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (hEq.symm ▸ Finset.mem_image_of_mem f hx)
      exact hf (h1 hy) (h2 hx) hyx ▸ hy
  rw [finsetEsymm_def, ← hpow, Finset.sum_image hinj_pow]
  exact Finset.sum_congr rfl fun B hB ↦
    Finset.prod_image (hf.mono (Finset.mem_powersetCard.mp hB).1)

/-- `finsetEsymm` commutes with injective ring homomorphisms on a finset `A`. -/
theorem finsetEsymm_map_ringHom_of_injOn {R S : Type*} [DecidableEq S]
    [CommSemiring R] [CommSemiring S] {A : Finset R} (f : R →+* S) (hf : Set.InjOn f A) (r : ℕ) :
    finsetEsymm (A.image f) r = f (finsetEsymm A r) := by
  rw [finsetEsymm_image_of_injOn hf r, finsetEsymm_def, map_sum]
  exact Finset.sum_congr rfl fun B _ ↦ (map_prod f (fun a ↦ a) B).symm

/-- `finsetEsymm` commutes with injective natural-number casts into `ZMod p`. -/
theorem finsetEsymm_image_natCast_of_injOn {p : ℕ} [Fact (Nat.Prime p)]
    {A : Finset ℕ} (hf : Set.InjOn (Nat.cast : ℕ → ZMod p) A) (r : ℕ) :
    finsetEsymm (A.image (Nat.cast : ℕ → ZMod p)) r = ((finsetEsymm A r : ℕ) : ZMod p) :=
  finsetEsymm_map_ringHom_of_injOn (Nat.castRingHom (ZMod p)) hf r

/-- For `1 ≤ r < k`, `r! < k ^ r`. -/
theorem factorial_lt_pow_of_lt {r k : ℕ} (hr1 : 1 ≤ r) (hrk : r < k) :
    Nat.factorial r < k ^ r :=
  (Nat.factorial_le_pow r).trans_lt (Nat.pow_lt_pow_left hrk (by omega))

private lemma choose_mul_factorial_le_pow {k r : ℕ} :
    Nat.choose k r * Nat.factorial r ≤ k ^ r := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow k r

private lemma choose_mul_factorial_lt_pow {k r : ℕ} (hr2 : 2 ≤ r) (hrk : r < k) :
    Nat.choose k r * Nat.factorial r < k ^ r := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr2
  rw [add_comm 2 s, Nat.descFactorial_succ, pow_succ, mul_comm (k ^ (s + 1)) k]
  have hpos : 0 < k.descFactorial (s + 1) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos (by omega))
  exact Nat.mul_lt_mul_of_lt_of_le' (by omega : k - (s + 1) < k)
    (Nat.descFactorial_le_pow k (s + 1)) hpos

/-- For `1 ≤ k`, the `(2 * k - 1)`-th elementary symmetric sum of `Finset.range (2 * k)` equals
`(2 * k - 1)!`. -/
theorem finsetEsymm_range_two_mul_sub_one {k : ℕ} (hk : 1 ≤ k) :
    finsetEsymm (Finset.range (2 * k)) (2 * k - 1) = Nat.factorial (2 * k - 1) := by
  let R := Finset.range (2 * k)
  have hpow : R.powersetCard (2 * k - 1) = R.image (fun x ↦ R.erase x) := by
    ext B
    simp only [Finset.mem_powersetCard, Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨hBR, hBcard⟩
      have hsdiff : (R \ B).card = 1 := by
        rw [Finset.card_sdiff_of_subset hBR, Finset.card_range, hBcard]; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsdiff
      refine ⟨x, (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1, ?_⟩
      ext y
      simp only [Finset.mem_erase]
      refine ⟨fun ⟨hyx, hyR⟩ ↦ ?_, fun hyB ↦ ⟨fun hyx ↦ ?_, hBR hyB⟩⟩
      · by_contra hyB
        have hy_sdiff : y ∈ R \ B := Finset.mem_sdiff.mpr ⟨hyR, hyB⟩
        rw [hx, Finset.mem_singleton] at hy_sdiff
        exact hyx hy_sdiff
      · exact (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2 (hyx ▸ hyB)
    · rintro ⟨x, hxR, rfl⟩
      refine ⟨Finset.erase_subset x R, ?_⟩
      rw [Finset.card_erase_of_mem hxR, Finset.card_range]
  have hinj : Set.InjOn (fun x ↦ R.erase x) R := by
    intro x hx y _ hEq
    by_contra hxy
    have hx_in : x ∈ R.erase y := Finset.mem_erase.mpr ⟨hxy, hx⟩
    have hEq' : R.erase x = R.erase y := hEq
    rw [← hEq'] at hx_in
    exact (Finset.mem_erase.mp hx_in).1 rfl
  rw [finsetEsymm_def, hpow, Finset.sum_image hinj]
  have hzero : 0 ∈ R := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hzero]
  have hrest : ∑ x ∈ R.erase 0, ∏ a ∈ R.erase x, a = 0 :=
    Finset.sum_eq_zero fun x hx ↦
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1.symm, hzero⟩) rfl
  rw [hrest, add_zero]
  have herase : R.erase 0 = (Finset.range (2 * k - 1)).image (fun i ↦ i + 1) := by
    ext x
    simp only [R, Finset.mem_erase, Finset.mem_range, Finset.mem_image]
    exact ⟨fun ⟨hx0, hxk⟩ ↦ ⟨x - 1, by omega, by omega⟩, fun ⟨i, hik, hx⟩ ↦ by omega⟩
  rw [herase, Finset.prod_image (fun _ _ _ _ h ↦ Nat.succ.inj h),
    Finset.prod_range_add_one_eq_factorial]

/-- Pascal-type insertion formula `e_m(insert x T') = ∏ T' + x * e_{m - 1}(T')` when `x ∉ T'` and
`T'.card = m ≥ 1`. -/
theorem finsetEsymm_insert_of_notMem {R : Type*} [DecidableEq R] [CommSemiring R]
    {x : R} {T' : Finset R} (hx : x ∉ T') {m : ℕ} (hm1 : 1 ≤ m) (hT' : T'.card = m) :
    finsetEsymm (insert x T') m = (∏ a ∈ T', a) + x * finsetEsymm T' (m - 1) := by
  have hm : m = (m - 1) + 1 := by omega
  rw [finsetEsymm_def]
  conv_lhs => rw [hm]
  rw [Finset.powersetCard_succ_insert hx, Finset.sum_union]
  · have h1 : ∑ B ∈ T'.powersetCard ((m - 1) + 1), ∏ a ∈ B, a = ∏ a ∈ T', a := by
      rw [← hm, ← hT', Finset.powersetCard_self, Finset.sum_singleton]
    have hinj_ins : Set.InjOn (insert x) (T'.powersetCard (m - 1) : Set (Finset R)) := by
      intro B₁ hB₁ B₂ hB₂ hEq
      have hx1 : x ∉ B₁ := fun h ↦ hx ((Finset.mem_powersetCard.mp hB₁).1 h)
      have hx2 : x ∉ B₂ := fun h ↦ hx ((Finset.mem_powersetCard.mp hB₂).1 h)
      simpa only [Finset.erase_insert hx1, Finset.erase_insert hx2] using
        congrArg (fun S ↦ S.erase x) hEq
    have h2 : ∑ B ∈ (T'.powersetCard (m - 1)).image (insert x), ∏ a ∈ B, a =
        x * finsetEsymm T' (m - 1) := by
      rw [Finset.sum_image hinj_ins, finsetEsymm_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun B hB ↦
        Finset.prod_insert fun h ↦ hx ((Finset.mem_powersetCard.mp hB).1 h)
    rw [h1, h2]
  · rw [Finset.disjoint_left]
    intro B hB1 hB2
    obtain ⟨B₂, _, rfl⟩ := Finset.mem_image.mp hB2
    exact hx ((Finset.mem_powersetCard.mp hB1).1 (Finset.mem_insert_self x B₂))

private lemma powerBasis_repr_aeval_eq_coeff {R F : Type*} [CommRing R] [Ring F] [Algebra R F]
    (pb : PowerBasis R F) {Q : R[X]} (hQ : Q.natDegree < pb.dim) (j : Fin pb.dim) :
    pb.basis.repr (Polynomial.aeval pb.gen Q) j = Q.coeff (j : ℕ) := by
  have hQ_eq : Q = ∑ i ∈ Finset.range pb.dim, Polynomial.C (Q.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow Q]
    refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr
      ((Polynomial.le_natDegree_of_mem_supp i hi).trans_lt hQ)) fun i _ hi ↦ ?_
    rw [Polynomial.notMem_support_iff.mp hi, Polynomial.C_0, zero_mul]
  have haeval : Polynomial.aeval pb.gen Q =
      ∑ i : Fin pb.dim, Q.coeff (i : ℕ) • pb.basis i := by
    conv_lhs => rw [hQ_eq]
    rw [map_sum, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i < pb.dim
    · simp only [hi, ↓reduceDIte, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Algebra.smul_def, pb.basis_eq_pow]
    · simp only [hi, ↓reduceDIte]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.trans_le (not_lt.mp hi)),
        Polynomial.C_0, zero_mul, map_zero]
  have hcoord := congrArg (Finsupp.lapply (R := R) (M := R) j) (congrArg pb.basis.repr haeval)
  rw [Finsupp.lapply_apply, map_sum, map_sum, Finset.sum_eq_single j] at hcoord
  · simpa only [Finsupp.lapply_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      pb.basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one] using hcoord
  · intro i _ hij
    simp only [Finsupp.lapply_apply, map_smul, pb.basis.repr_self, Finsupp.single_apply,
      hij, ↓reduceIte, smul_eq_mul, mul_zero]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

private lemma powerBasis_repr_finsetEsymm_zero_eq {R F : Type*} [CommRing R]
    [Field F] [Algebra R F] (pb : PowerBasis R F) {t r : ℕ} (hr1 : 1 ≤ r)
    (hrt : r * t < pb.dim) {A : Finset F}
    (hA_deg : ∀ α ∈ A, ∀ j : Fin pb.dim, t + 1 ≤ (j : ℕ) → pb.basis.repr α j = 0) :
    pb.basis.repr (finsetEsymm A r) ⟨0, pb.dim_pos⟩ =
      ∑ B ∈ A.powersetCard r, ∏ α ∈ B, pb.basis.repr α ⟨0, pb.dim_pos⟩ := by
  classical
  have ht_lt : t < pb.dim := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left t hr1) hrt
  let coeffAt : F → ℕ → R := fun α i ↦ if h : i < pb.dim then pb.basis.repr α ⟨i, h⟩ else 0
  let P : F → R[X] := fun α ↦
    ∑ i ∈ Finset.range (t + 1), Polynomial.C (coeffAt α i) * Polynomial.X ^ i
  have hP_eval : ∀ α ∈ A, Polynomial.aeval pb.gen (P α) = α := by
    intro α hα
    conv_rhs => rw [← pb.basis.sum_repr α]
    dsimp only [P]
    rw [map_sum, Finset.sum_fin_eq_sum_range]
    refine (Finset.sum_subset (Finset.range_mono (by omega : t + 1 ≤ pb.dim))
      fun i hi hnot ↦ ?_).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    · have hi_lt : i < pb.dim := Finset.mem_range.mp hi
      have hi_ge : t + 1 ≤ i := not_lt.mp (Finset.mem_range.not.mp hnot)
      simp only [coeffAt, hi_lt, ↓reduceDIte, hA_deg α hα ⟨i, hi_lt⟩ hi_ge, zero_mul, map_zero]
    · by_cases hi : i < pb.dim
      · simp only [coeffAt, hi, ↓reduceDIte, map_mul, Polynomial.aeval_C, map_pow,
          Polynomial.aeval_X, Algebra.smul_def, pb.basis_eq_pow]
      · simp only [coeffAt, hi, ↓reduceDIte, zero_mul, map_zero]
  have hP_deg : ∀ α : F, (P α).natDegree ≤ t := fun α ↦
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ i).trans
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hP_coeff0 : ∀ α : F, (P α).coeff 0 = pb.basis.repr α ⟨0, pb.dim_pos⟩ := by
    intro α
    dsimp only [P]
    rw [Finset.sum_range_succ', Polynomial.coeff_add, polynomial_coeff_sum]
    have h0 : ∑ x ∈ Finset.range t,
        (Polynomial.C (coeffAt α (x + 1)) * Polynomial.X ^ (x + 1)).coeff 0 = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
    rw [h0, zero_add, pow_zero, mul_one, Polynomial.coeff_C_zero]
    simp [coeffAt, pb.dim_pos]
  let Q : R[X] := ∑ B ∈ A.powersetCard r, ∏ α ∈ B, P α
  have hQ_eval : Polynomial.aeval pb.gen Q = finsetEsymm A r := by
    dsimp only [Q]
    rw [map_sum, finsetEsymm_def]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [map_prod]
    exact Finset.prod_congr rfl fun α hα ↦
      hP_eval α ((Finset.mem_powersetCard.mp hB).1 hα)
  have hQ_deg : Q.natDegree < pb.dim := by
    refine (Polynomial.natDegree_sum_le_of_forall_le _ _ fun B hB ↦ ?_).trans_lt hrt
    calc
      (∏ α ∈ B, P α).natDegree ≤ ∑ α ∈ B, (P α).natDegree := Polynomial.natDegree_prod_le B P
      _ ≤ ∑ _ ∈ B, t := Finset.sum_le_sum fun α _ ↦ hP_deg α
      _ = r * t := by rw [Finset.sum_const, (Finset.mem_powersetCard.mp hB).2, smul_eq_mul]
  rw [← hQ_eval, powerBasis_repr_aeval_eq_coeff pb hQ_deg ⟨0, pb.dim_pos⟩]
  dsimp only [Q]
  rw [polynomial_coeff_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  rw [Polynomial.coeff_zero_prod]
  exact Finset.prod_congr rfl fun α _ ↦ hP_coeff0 α

private lemma charP_of_card_eq_prime_pow {F : Type*} [Field F] [Fintype F] {p m : ℕ}
    [hp : Fact (Nat.Prime p)] (hcard : Fintype.card F = p ^ m) (hm : 1 ≤ m) :
    CharP F p := by
  obtain ⟨p₀, hc₀, n₀, hp₀, hcard₀⟩ := FiniteField.card' F
  have hp_eq : p = p₀ := by
    have hdvd : p ∣ p₀ ^ (n₀ : ℕ) := by
      rw [← hcard₀, hcard]; exact dvd_pow_self p (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hp.out hp₀).mp (hp.out.dvd_of_dvd_pow hdvd)
  exact hp_eq ▸ hc₀

private lemma prod_X_sub_C_dvd_of_roots {F : Type*} [Field F] {A : Finset F}
    {f : F[X]} (hroots : ∀ a ∈ A, f.eval a = 0) :
    (∏ a ∈ A, (Polynomial.X - Polynomial.C a)) ∣ f := by
  classical
  exact Finset.prod_dvd_of_coprime
    (fun a _ b _ hab ↦ Polynomial.pairwise_coprime_X_sub_C Function.injective_id hab)
    fun a ha ↦ Polynomial.dvd_iff_isRoot.mpr (hroots a ha)

private lemma eq_C_leadingCoeff_mul_of_monic_dvd {F : Type*} [Field F] {P f : F[X]}
    (hPm : P.Monic) (hdvd : P ∣ f) (hf0 : f ≠ 0) (hdeg : f.natDegree ≤ P.natDegree) :
    f = Polynomial.C f.leadingCoeff * P := by
  rcases hdvd with ⟨q, rfl⟩
  have hqdeg : q.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hPm.ne_zero (right_ne_zero_of_mul hf0); omega
  have hqC : q = Polynomial.C (P * q).leadingCoeff := by
    rw [Polynomial.leadingCoeff_mul, hPm.leadingCoeff, one_mul, Polynomial.leadingCoeff, hqdeg]
    exact Polynomial.eq_C_of_natDegree_eq_zero hqdeg
  conv_lhs => rw [hqC, mul_comm]

private lemma card_filter_eval_le_of_twisted_props {F : Type*} [Field F] [DecidableEq F]
    {T : Finset F} {k r : ℕ} (hrk : r ≤ k) (δ : F)
    (hesymm : ∀ A ∈ T.powersetCard k, finsetEsymm A r ≠ δ)
    {f : F[X]} (hf_deg : f.natDegree ≤ k)
    (hf_rel : f.coeff (k - r) = ((-1 : F) ^ r * δ) * f.coeff k) (hf0 : f ≠ 0) :
    (Finset.univ.filter fun a : T ↦ f.eval (a : F) = 0).card ≤ k - 1 := by
  by_contra hgt
  have hle : k ≤ (Finset.univ.filter fun a : T ↦ f.eval (a : F) = 0).card := by omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hle
  let A : Finset F := B.image Subtype.val
  have hAcard : A.card = k := by
    rw [Finset.card_image_of_injective B Subtype.val_injective, hBcard]
  have hAT : A ⊆ T := fun x hx ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact a.2
  have hA_roots : ∀ a ∈ A, f.eval a = 0 := fun x hx ↦ by
    obtain ⟨a, haB, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp (hBsub haB)).2
  let P : F[X] := ∏ a ∈ A, (Polynomial.X - Polynomial.C a)
  have hPm : P.Monic := Polynomial.monic_prod_X_sub_C id A
  have hPdeg : P.natDegree = k :=
    (Polynomial.natDegree_finsetProd_X_sub_C_eq_card A id).trans hAcard
  have hfeq : f = Polynomial.C f.leadingCoeff * P :=
    eq_C_leadingCoeff_mul_of_monic_dvd hPm (prod_X_sub_C_dvd_of_roots hA_roots) hf0
      (hPdeg.symm ▸ hf_deg)
  have hfk : f.coeff k = f.leadingCoeff := by
    conv_lhs => rw [hfeq]
    rw [Polynomial.coeff_C_mul, ← hPdeg, Polynomial.coeff_natDegree, hPm.leadingCoeff, mul_one]
  have hfkr : f.coeff (k - r) = f.leadingCoeff * ((-1 : F) ^ r * finsetEsymm A r) := by
    conv_lhs => rw [hfeq]
    rw [Polynomial.coeff_C_mul, ← hAcard,
      coeff_prod_X_sub_C_eq_finsetEsymm A (hAcard ▸ hrk)]
  rw [hfkr, hfk] at hf_rel
  have hlead_ne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  have hsign_ne : (-1 : F) ^ r ≠ 0 := pow_ne_zero r (neg_ne_zero.mpr (one_ne_zero (α := F)))
  have hmul_eq : f.leadingCoeff * ((-1 : F) ^ r * finsetEsymm A r) =
      f.leadingCoeff * ((-1 : F) ^ r * δ) := hf_rel.trans (by ring)
  exact hesymm A (Finset.mem_powersetCard.mpr ⟨hAT, hAcard⟩)
    (mul_left_cancel₀ hsign_ne (mul_left_cancel₀ hlead_ne hmul_eq))

private lemma not_isMDS_finsetMonomialEvalCode_puncturedInterval_of_esymm_zero
    {F : Type*} [Field F] [DecidableEq F] {T : Finset F} {n k r : ℕ}
    (hk3 : 3 ≤ k) (hkn : k ≤ n / 2) (hrk : r ≤ k) (hT : T.card = n)
    {A : Finset F} (hA : A ∈ T.powersetCard k) (hesymm : finsetEsymm A r = 0) :
    ¬ IsMDS (finsetMonomialEvalCode T (puncturedInterval k r)) := by
  intro hMDS
  obtain ⟨hAT, hAcard⟩ := Finset.mem_powersetCard.mp hA
  let P : F[X] := ∏ a ∈ A, (Polynomial.X - Polynomial.C a)
  have hPm : P.Monic := Polynomial.monic_prod_X_sub_C id A
  have hPdeg : P.natDegree = k :=
    (Polynomial.natDegree_finsetProd_X_sub_C_eq_card A id).trans hAcard
  have hPcoeff : P.coeff (k - r) = (-1) ^ r * finsetEsymm A r :=
    hAcard ▸ coeff_prod_X_sub_C_eq_finsetEsymm A (hAcard ▸ hrk)
  have hPI : P ∈ monomialSpan F (puncturedInterval k r) :=
    mem_monomialSpan_iff.mpr fun i hi ↦ mem_puncturedInterval.mpr
      ⟨fun hikr ↦ Polynomial.mem_support_iff.mp hi (by rw [hikr, hPcoeff, hesymm, mul_zero]),
       by have hle := Polynomial.le_natDegree_of_mem_supp i hi; omega⟩
  let cw : T → F := fun a ↦ P.eval (a : F)
  have hcw_mem : cw ∈ finsetMonomialEvalCode T (puncturedInterval k r) :=
    mem_finsetMonomialEvalCode.mpr ⟨P, mem_monomialSpan_iff.mp hPI, fun _ ↦ rfl⟩
  have hcw_ne : cw ≠ 0 := by
    intro hcw0
    have hdvd := prod_X_sub_C_dvd_of_roots (fun a ha ↦ congrFun hcw0 ⟨a, ha⟩)
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hPm.ne_zero
    have hdegT : (∏ a ∈ T, (Polynomial.X - Polynomial.C a)).natDegree = T.card :=
      Polynomial.natDegree_finsetProd_X_sub_C_eq_card T id
    rw [hdegT, hT, hPdeg] at hdeg_le
    omega
  have hdim_le : Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k r)) ≤ k := by
    have hle := finrank_finsetMonomialEvalCode_of_lt_card (T := T) (I := puncturedInterval k r)
      fun i hi ↦ by have hlt := (mem_puncturedInterval.mp hi).2; omega
    rw [hle, card_puncturedInterval]
  have hne_bot : finsetMonomialEvalCode T (puncturedInterval k r) ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨cw, hcw_mem, hcw_ne⟩
  have hmin := (isMDS_iff_of_ne_bot hne_bot).mp hMDS
  have hdist := Set.hammingMinDist_le_hammingNorm
    (finsetMonomialEvalCode T (puncturedInterval k r)).zero_mem hcw_mem hcw_ne
  rw [Fintype.card_coe, hT] at hmin
  have hzero_sub : A.attach.image (fun x : A ↦ (⟨x.1, hAT x.2⟩ : T)) ⊆
      Finset.univ.filter (fun a : T ↦ cw a = 0) := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [cw, P]; rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero x.2 (by simp)
  have hinj_emb : Function.Injective (fun x : A ↦ (⟨x.1, hAT x.2⟩ : T)) :=
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hzero_card : k ≤ (Finset.univ.filter (fun a : T ↦ cw a = 0)).card := by
    calc
      k = A.card := hAcard.symm
      _ = A.attach.card := Finset.card_attach.symm
      _ = (A.attach.image (fun x : A ↦ (⟨x.1, hAT x.2⟩ : T))).card :=
          (Finset.card_image_of_injective _ hinj_emb).symm
      _ ≤ (Finset.univ.filter (fun a : T ↦ cw a = 0)).card := Finset.card_le_card hzero_sub
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset T))
    (fun a ↦ cw a = 0)
  rw [Finset.card_univ, Fintype.card_coe, hT] at hpart
  have hwt : hammingNorm cw = (Finset.univ.filter (fun a : T ↦ ¬ cw a = 0)).card := rfl
  rw [← hwt] at hpart
  omega

private lemma forall_powersetCard_three_of_fin6 {R : Type*} [DecidableEq R]
    {v : Fin 6 → R} (hv : Function.Injective v)
    (P : Finset R → Prop)
    (hP : ∀ i j l : Fin 6, i < j → j < l → P {v i, v j, v l}) :
    ∀ A ∈ (Finset.univ.image v).powersetCard 3, P A := by
  intro A hA
  obtain ⟨hAT, hAcard⟩ := Finset.mem_powersetCard.mp hA
  obtain ⟨I, _, rfl⟩ := Finset.subset_image_iff.mp hAT
  have hIcard : I.card = 3 := by rwa [Finset.card_image_of_injective I hv] at hAcard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hIcard
  have hsort : ∀ x y z : Fin 6, x ≠ y → x ≠ z → y ≠ z →
      ∃ i j l : Fin 6, i < j ∧ j < l ∧
        ({v x, v y, v z} : Finset R) = {v i, v j, v l} := by
    intro x y z hxy hxz hyz
    rcases lt_trichotomy x y with h1 | rfl | h1
    · rcases lt_trichotomy y z with h2 | rfl | h2
      · exact ⟨x, y, z, h1, h2, rfl⟩
      · exact (hyz rfl).elim
      · rcases lt_trichotomy x z with h3 | rfl | h3
        · exact ⟨x, z, y, h3, h2, by rw [Finset.pair_comm (v y) (v z)]⟩
        · exact (hxz rfl).elim
        · exact ⟨z, x, y, h3, h1, by
            rw [Finset.pair_comm (v y) (v z), Finset.insert_comm (v x) (v z)]⟩
    · exact (hxy rfl).elim
    · rcases lt_trichotomy x z with h2 | rfl | h2
      · exact ⟨y, x, z, h1, h2, Finset.insert_comm (v x) (v y) {v z}⟩
      · exact (hxz rfl).elim
      · rcases lt_trichotomy y z with h3 | rfl | h3
        · exact ⟨y, z, x, h3, h2, by
            rw [Finset.insert_comm (v x) (v y), Finset.pair_comm (v x) (v z)]⟩
        · exact (hyz rfl).elim
        · exact ⟨z, y, x, h3, h1, by
            rw [Finset.insert_comm (v x) (v y), Finset.pair_comm (v x) (v z),
              Finset.insert_comm (v y) (v z)]⟩
  obtain ⟨i, j, l, hij, hjl, hEq⟩ := hsort a b c hab hac hbc
  have himg : ({a, b, c} : Finset (Fin 6)).image v = {v a, v b, v c} := by
    simp [Finset.image_insert, Finset.image_singleton]
  rw [himg, hEq]
  exact hP i j l hij hjl

end Helpers

/-! ### Section 6: Explicit Constructions for General Punctured Intervals -/

section Section6

/-- **Proposition 6.1** (`\label{prop:6.1}`, `\eqref{eq:4}`): for `3 ≤ k ≤ n / 2`, `1 ≤ r ≤ k - 1`,
and `T : Finset F` of cardinality `n`, if `finsetEsymm A r ≠ 0` for every `k`-subset `A ⊆ T` and
the Schur-square boundary condition holds, then `finsetMonomialEvalCode T (puncturedInterval k r)`
is an `[n, k]` non-Reed–Solomon MDS code. -/
theorem proposition_6_1 {F : Type*} [Field F] [DecidableEq F]
    {T : Finset F} {n k r : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n / 2) (hr1 : 1 ≤ r)
    (hrk : r ≤ k - 1) (hT : T.card = n)
    (hesymm : ∀ A ∈ T.powersetCard k, finsetEsymm A r ≠ 0)
    (hsq_cond : 2 * k < n ∨ (2 ≤ r ∧ r ≤ k - 2) ∨ (r = 1 ∧ ∑ a ∈ T, a ≠ 0) ∨
      (r = k - 1 ∧ finsetEsymm T (2 * k - 1) ≠ 0)) :
    Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k r)) = k ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval k r)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k r)) := by
  have hdim : Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k r)) = k := by
    rw [finrank_finsetMonomialEvalCode_of_lt_card, card_puncturedInterval]
    intro i hi; have hlt := (mem_puncturedInterval.mp hi).2; omega
  have hMDS : IsMDS (finsetMonomialEvalCode T (puncturedInterval k r)) := by
    have hVdim : Module.finrank F (monomialSpan F (puncturedInterval k r)) = k := by
      rw [finrank_monomialSpan, card_puncturedInterval]
    have hkn' : k ≤ Fintype.card T := by rw [Fintype.card_coe, hT]; omega
    rw [finsetMonomialEvalCode_def, monomialEvalCode_def]
    refine isMDS_polySubspaceEvalCode_of_card_filter_eval_le hVdim (by omega) hkn'
      fun f hfI hf0 ↦ ?_
    have hf_deg : f.natDegree ≤ k :=
      (natDegree_le_max'_of_mem_monomialSpan hfI
        ⟨k, mem_puncturedInterval.mpr ⟨by omega, by omega⟩⟩).trans
        (Finset.max'_le _ _ _ fun x hx ↦ Nat.lt_succ_iff.mp (mem_puncturedInterval.mp hx).2)
    have hfc0 : f.coeff (k - r) = 0 := Polynomial.notMem_support_iff.mp fun hmem ↦
      (mem_puncturedInterval.mp (mem_monomialSpan_iff.mp hfI hmem)).1 rfl
    exact card_filter_eval_le_of_twisted_props (by omega) 0 hesymm hf_deg (by simp [hfc0]) hf0
  have hsq := (two_mul_le_finrank_finsetMonomialEvalCode_puncturedInterval_sq_iff hk3 hr1 hrk
    (by omega : 2 * k ≤ T.card)).mpr (hT.symm ▸ hsq_cond)
  have hdim_le : Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k r)) ≤
      Fintype.card T / 2 := by rw [hdim, Fintype.card_coe, hT]; exact hkn
  exact ⟨hdim, hMDS,
    not_isEquivalentReedSolomon_of_isMDS_of_two_mul_finrank_le_sq hMDS hdim_le (hdim.symm ▸ hsq)⟩

/-- **Corollary 6.2**: over `ZMod p` (`p` prime), when `3 ≤ k ≤ n / 2`,
`1 ≤ r ≤ k - 1`, and `(n * k) ^ r ≤ Nat.factorial r * p`, the consecutive evaluation set
`T = {0, 1, ..., n - 1}` yields a `p`-ary `[n, k]` non-Reed–Solomon MDS code. -/
theorem corollary_6_2 {p n k r : ℕ} [hp : Fact (Nat.Prime p)] (hk3 : 3 ≤ k) (hkn : k ≤ n / 2)
    (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) (hbound : (n * k) ^ r ≤ Nat.factorial r * p) :
    let T : Finset (ZMod p) := (Finset.range n).image (Nat.cast : ℕ → ZMod p)
    T.card = n ∧
      Module.finrank (ZMod p) (finsetMonomialEvalCode T (puncturedInterval k r)) = k ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval k r)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k r)) := by
  intro T
  have hn6 : 6 ≤ n := by omega
  have hfact_lt : Nat.factorial r < k ^ r := factorial_lt_pow_of_lt hr1 (by omega)
  have hnp : n < p := by
    have hmul_lt : n * Nat.factorial r < p * Nat.factorial r := by
      calc
        n * Nat.factorial r ≤ n ^ r * Nat.factorial r :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) n)
        _ < n ^ r * k ^ r := Nat.mul_lt_mul_of_pos_left hfact_lt (Nat.pow_pos (by omega))
        _ = (n * k) ^ r := (mul_pow n k r).symm
        _ ≤ Nat.factorial r * p := hbound
        _ = p * Nat.factorial r := mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.range n) := by
    intro a ha b hb hab
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ((Finset.mem_range.mp ha).trans hnp),
      ZMod.val_natCast_of_lt ((Finset.mem_range.mp hb).trans hnp)] at hval
  have hTcard : T.card = n := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hesymm : ∀ A ∈ T.powersetCard k, finsetEsymm A r ≠ 0 := by
    intro A hA
    obtain ⟨hAT, hAcard⟩ := Finset.mem_powersetCard.mp hA
    let A₀ : Finset ℕ := A.image ZMod.val
    have hA₀_card : A₀.card = k := by
      rw [Finset.card_image_of_injective A (ZMod.val_injective p), hAcard]
    have hA₀_sub : A₀ ⊆ Finset.range n := by
      intro m hm
      obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hAT haA)
      rwa [ZMod.val_natCast_of_lt ((Finset.mem_range.mp hi).trans hnp)]
    have hA_eq : A = A₀.image (Nat.cast : ℕ → ZMod p) := by
      ext a
      simp only [A₀, Finset.mem_image]
      exact ⟨fun ha ↦ ⟨a.val, ⟨a, ha, rfl⟩, ZMod.natCast_zmod_val a⟩,
        fun ⟨m, ⟨b, hb, hbm⟩, hma⟩ ↦ by subst hbm; rwa [← hma, ZMod.natCast_zmod_val]⟩
    let M : ℕ := finsetEsymm A₀ r
    have hM_cast : (M : ZMod p) = finsetEsymm A r := by
      rw [hA_eq, finsetEsymm_image_natCast_of_injOn (hinj.mono hA₀_sub) r]
    have hM_pos : 1 ≤ M := by
      have herase_card : r ≤ (A₀.erase 0).card := by
        have hle := Finset.pred_card_le_card_erase (s := A₀) (a := 0); omega
      obtain ⟨B₁, hB₁⟩ := Finset.exists_subset_card_eq herase_card
      have hB₁_mem : B₁ ∈ A₀.powersetCard r :=
        Finset.mem_powersetCard.mpr ⟨hB₁.1.trans (Finset.erase_subset 0 A₀), hB₁.2⟩
      have hprod_pos : 1 ≤ ∏ x ∈ B₁, x :=
        Finset.one_le_prod fun x hx ↦ by
          have hx0 : x ≠ 0 := (Finset.mem_erase.mp (hB₁.1 hx)).1; omega
      have hsum_ge : ∏ x ∈ B₁, x ≤ M := by
        dsimp only [M]
        rw [finsetEsymm_def]
        exact Finset.single_le_sum (f := fun B ↦ ∏ x ∈ B, x) (fun _ _ ↦ Nat.zero_le _) hB₁_mem
      exact hprod_pos.trans hsum_ge
    have hM_lt_p : M < p := by
      have hM_le : M ≤ Nat.choose k r * (n - 1) ^ r := by
        dsimp only [M]
        rw [finsetEsymm_def]
        calc
          ∑ B ∈ A₀.powersetCard r, ∏ x ∈ B, x
            ≤ ∑ _ ∈ A₀.powersetCard r, (n - 1) ^ r := by
                refine Finset.sum_le_sum fun B hB ↦ ?_
                have hB_sub := (Finset.mem_powersetCard.mp hB).1
                have hB_card := (Finset.mem_powersetCard.mp hB).2
                calc
                  ∏ x ∈ B, x ≤ ∏ _ ∈ B, (n - 1) :=
                    Finset.prod_le_prod fun x hx ↦ by
                      have hxn : x < n := Finset.mem_range.mp (hA₀_sub (hB_sub hx)); omega
                  _ = (n - 1) ^ r := by rw [Finset.prod_const, hB_card]
          _ = Nat.choose k r * (n - 1) ^ r := by
                rw [Finset.sum_const, Finset.card_powersetCard, hA₀_card, smul_eq_mul]
      have hmul_lt : M * Nat.factorial r < p * Nat.factorial r := by
        have hch_pos : 1 ≤ Nat.choose k r * Nat.factorial r :=
          Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.factorial_pos r)
        have hnr_lt : (n - 1) ^ r < n ^ r := Nat.pow_lt_pow_left (by omega) (by omega)
        calc
          M * Nat.factorial r ≤ (Nat.choose k r * (n - 1) ^ r) * Nat.factorial r :=
            Nat.mul_le_mul_right _ hM_le
          _ = (Nat.choose k r * Nat.factorial r) * (n - 1) ^ r := by ring
          _ < (Nat.choose k r * Nat.factorial r) * n ^ r :=
            Nat.mul_lt_mul_of_pos_left hnr_lt hch_pos
          _ ≤ k ^ r * n ^ r := Nat.mul_le_mul_right _ choose_mul_factorial_le_pow
          _ = (n * k) ^ r := by rw [mul_comm (k ^ r), ← mul_pow]
          _ ≤ Nat.factorial r * p := hbound
          _ = p * Nat.factorial r := mul_comm _ _
      exact Nat.lt_of_mul_lt_mul_right hmul_lt
    rw [← hM_cast, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hM_lt_p
  have hsq_cond : 2 * k < n ∨ (2 ≤ r ∧ r ≤ k - 2) ∨ (r = 1 ∧ ∑ a ∈ T, a ≠ 0) ∨
      (r = k - 1 ∧ finsetEsymm T (2 * k - 1) ≠ 0) := by
    by_cases hgt : 2 * k < n
    · exact Or.inl hgt
    · by_cases hint : 2 ≤ r ∧ r ≤ k - 2
      · exact Or.inr (Or.inl hint)
      · have hneq : n = 2 * k := by omega
        rcases (by omega : r = 1 ∨ r = k - 1) with rfl | rfl
        · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
          rw [Finset.sum_image hinj]
          let S₁ : ℕ := ∑ i ∈ Finset.range n, i
          have hS₁_pos : 1 ≤ S₁ :=
            Finset.single_le_sum (f := fun i ↦ i) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_range.mpr (by omega))
          have hS₁_lt : S₁ < p := by
            have h2 : S₁ * 2 = n * (n - 1) := Finset.sum_range_id_mul_two n
            have hbound1 : n * k ≤ p := by simpa using hbound
            have hlt2 : S₁ * 2 < (n * k) * 2 := by
              rw [h2, hneq]
              have hk1 : 1 ≤ k := by omega
              have hprod_lt : (2 * k) * (2 * k - 1) < (2 * k) * (2 * k) :=
                Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
              nlinarith
            exact (Nat.lt_of_mul_lt_mul_right hlt2).trans_le hbound1
          have hS₁_cast : (∑ x ∈ Finset.range n, (x : ZMod p)) = (S₁ : ZMod p) :=
            (Nat.cast_sum (Finset.range n) (fun x ↦ x)).symm
          rw [hS₁_cast, Ne, ZMod.natCast_eq_zero_iff]
          exact Nat.not_dvd_of_pos_of_lt (by omega) hS₁_lt
        · refine Or.inr (Or.inr (Or.inr ⟨rfl, ?_⟩))
          have hT_eq : T = (Finset.range (2 * k)).image (Nat.cast : ℕ → ZMod p) := by rw [← hneq]
          have hinj2k : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.range (2 * k)) := hneq ▸ hinj
          rw [hT_eq, finsetEsymm_image_natCast_of_injOn hinj2k (2 * k - 1),
            finsetEsymm_range_two_mul_sub_one (by omega), Ne, ZMod.natCast_eq_zero_iff,
            Nat.Prime.dvd_factorial hp.out]
          omega
  exact ⟨hTcard, proposition_6_1 hk3 hkn hr1 hrk hTcard hesymm hsq_cond⟩

/-- **Theorem 6.3**: over a finite field `F` of cardinality `p ^ m` with
`ZMod p`-power basis `pb` of dimension `m`, if `3 ≤ k`, `1 ≤ r ≤ k - 1`, `¬ p ∣ Nat.choose k r`,
`t = (m - 1) / r`, `2 * k ≤ n ≤ p ^ t`, and every `α ∈ T` (`T.card = n`) has constant coordinate `1`
and degree `≤ t` in `pb.gen`, then `finsetMonomialEvalCode T (puncturedInterval k r)` is an
`[n, k]` non-Reed–Solomon MDS code. -/
theorem theorem_6_3 {p m n k r : ℕ} [hp : Fact (Nat.Prime p)]
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hcard : Fintype.card F = p ^ m) (hm : 1 ≤ m) [Algebra (ZMod p) F]
    (pb : PowerBasis (ZMod p) F) (hpdim : pb.dim = m)
    (hk3 : 3 ≤ k) (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) (hcop : ¬ p ∣ Nat.choose k r)
    (hn_lo : 2 * k ≤ n) (hn_hi : n ≤ p ^ ((m - 1) / r))
    {T : Finset F} (hT : T.card = n)
    (hT_const : ∀ α ∈ T, pb.basis.repr α ⟨0, by omega⟩ = 1)
    (hT_deg : ∀ α ∈ T, ∀ j : Fin pb.dim, (m - 1) / r + 1 ≤ (j : ℕ) → pb.basis.repr α j = 0)
    (hsq_cond : 2 * k < n ∨ (2 ≤ r ∧ r ≤ k - 2) ∨ (r = 1 ∧ p ≠ 2) ∨
      (r = k - 1 ∧ finsetEsymm T (2 * k - 1) ≠ 0)) :
    Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k r)) = k ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval k r)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k r)) := by
  have _ := hcard
  have _ := hn_hi
  have hrt : r * ((m - 1) / r) < pb.dim := by have hle := Nat.mul_div_le (m - 1) r; omega
  have hesymm : ∀ A ∈ T.powersetCard k, finsetEsymm A r ≠ 0 := by
    intro A hA
    obtain ⟨hAT, hAcard⟩ := Finset.mem_powersetCard.mp hA
    have hrepr := powerBasis_repr_finsetEsymm_zero_eq pb hr1 hrt
      (fun α hα ↦ hT_deg α (hAT hα))
    have hsum : ∑ B ∈ A.powersetCard r, ∏ α ∈ B, pb.basis.repr α ⟨0, pb.dim_pos⟩ =
        (Nat.choose k r : ZMod p) := by
      have hprod1 : ∀ B ∈ A.powersetCard r,
          ∏ α ∈ B, pb.basis.repr α ⟨0, pb.dim_pos⟩ = 1 := fun B hB ↦
        Finset.prod_eq_one fun α hα ↦ hT_const α (hAT ((Finset.mem_powersetCard.mp hB).1 hα))
      rw [Finset.sum_congr rfl hprod1, Finset.sum_const, Finset.card_powersetCard, hAcard,
        nsmul_eq_mul, mul_one]
    intro h0
    rw [h0, map_zero, hsum] at hrepr
    exact hcop ((ZMod.natCast_eq_zero_iff (Nat.choose k r) p).mp hrepr.symm)
  have hsq' : 2 * k < n ∨ (2 ≤ r ∧ r ≤ k - 2) ∨ (r = 1 ∧ ∑ a ∈ T, a ≠ 0) ∨
      (r = k - 1 ∧ finsetEsymm T (2 * k - 1) ≠ 0) := by
    rcases hsq_cond with h1 | h2 | ⟨rfl, _⟩ | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · by_cases hgt : 2 * k < n
      · exact Or.inl hgt
      · refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
        have hneq : n = 2 * k := by omega
        have ht1 : 1 * ((m - 1) / 1) < pb.dim := by simp; omega
        have hrepr := powerBasis_repr_finsetEsymm_zero_eq pb (by decide) ht1 hT_deg
        rw [finsetEsymm_one] at hrepr
        have hsum1 : ∑ B ∈ T.powersetCard 1, ∏ α ∈ B, pb.basis.repr α ⟨0, pb.dim_pos⟩ =
            (n : ZMod p) := by
          rw [Finset.powersetCard_one, Finset.sum_map]
          simp only [Function.Embedding.coeFn_mk]
          have hterm : ∀ x ∈ T,
              ∏ α ∈ ({x} : Finset F), pb.basis.repr α ⟨0, pb.dim_pos⟩ = 1 :=
            fun x hx ↦ by simp [hT_const x hx]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, hT, nsmul_eq_mul, mul_one]
        intro hsum0
        rw [hsum0, map_zero, hsum1, hneq, Nat.cast_mul, Nat.cast_ofNat] at hrepr
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h20
          have hp_le := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h20)
          have hp_ge := hp.out.two_le; omega
        have hkne : (k : ZMod p) ≠ 0 := by
          intro hk0
          rw [Nat.choose_one_right] at hcop
          exact hcop ((ZMod.natCast_eq_zero_iff k p).mp hk0)
        exact mul_ne_zero h2ne hkne hrepr.symm
    · exact Or.inr (Or.inr (Or.inr h4))
  exact proposition_6_1 hk3 (by omega) hr1 hrk hT hesymm hsq'

/-- **Boundary counterexample for Theorem 6.3 (`p = 3, m = 5, k = 3, r = 2, n = 6, t = 2`)**:
over any field `F` of cardinality `3 ^ 5 = 243` with `ZMod 3`-power basis `pb` of dimension `5`
and generator `ζ = pb.gen`, when `3 ∣ Nat.choose 3 2` holds, the `6`-element subset
`T = {1 + ζ, 1 + 2*ζ, 1 + 2*ζ^2, 1, 1 + ζ^2, 1 + ζ + ζ^2}` satisfies all other hypotheses of
Theorem 6.3 (`2 * k ≤ n ≤ 3 ^ 2`, constant term `1`, degree `≤ 2`), yet `A = {1 + ζ, 1 + 2*ζ,
1 + 2*ζ^2}` has `finsetEsymm A 2 = 0`, so `finsetMonomialEvalCode T (puncturedInterval 3 2)` is
not MDS. -/
theorem counterexample_theorem_6_3_drop_coprime_f243
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hcard : Fintype.card F = 3 ^ 5) [Algebra (ZMod 3) F]
    (pb : PowerBasis (ZMod 3) F) (hpdim : pb.dim = 5) :
    let ζ : F := pb.gen
    let T : Finset F := {1 + ζ, 1 + 2 * ζ, 1 + 2 * ζ ^ 2, 1, 1 + ζ ^ 2, 1 + ζ + ζ ^ 2}
    3 ∣ Nat.choose 3 2 ∧
      T.card = 6 ∧
      (∀ α ∈ T, pb.basis.repr α ⟨0, by omega⟩ = 1) ∧
      (∀ α ∈ T, ∀ j : Fin pb.dim, (5 - 1) / 2 + 1 ≤ (j : ℕ) → pb.basis.repr α j = 0) ∧
      (∃ A ∈ T.powersetCard 3, finsetEsymm A 2 = 0) ∧
      ¬ IsMDS (finsetMonomialEvalCode T (puncturedInterval 3 2)) := by
  intro ζ T
  have hchar3 : CharP F 3 := charP_of_card_eq_prime_pow hcard (by decide)
  let _ : CharP F 3 := hchar3
  let enc : ZMod 3 × ZMod 3 × ZMod 3 → F := fun c ↦
    c.1 • (1 : F) + c.2.1 • ζ + c.2.2 • ζ ^ 2
  have hcoord : ∀ (c : ZMod 3 × ZMod 3 × ZMod 3) (j : Fin pb.dim),
      pb.basis.repr (enc c) j =
        if (j : ℕ) = 0 then c.1 else if (j : ℕ) = 1 then c.2.1
        else if (j : ℕ) = 2 then c.2.2 else 0 := by
    intro c j
    have h1_eq : (1 : F) = pb.basis ⟨0, by omega⟩ := by rw [pb.basis_eq_pow]; simp
    have hζ_eq : ζ = pb.basis ⟨1, by omega⟩ := by rw [pb.basis_eq_pow]; simp [ζ]
    have hζ2_eq : ζ ^ 2 = pb.basis ⟨2, by omega⟩ := by rw [pb.basis_eq_pow]
    dsimp only [enc]
    rw [h1_eq, hζ2_eq, hζ_eq, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rcases j with ⟨_ | _ | _ | j', hj⟩ <;> simp
  have henc_inj : Function.Injective enc := by
    intro c₁ c₂ hEq
    have h0 := congrArg (fun x ↦ pb.basis.repr x ⟨0, by omega⟩) hEq
    have h1 := congrArg (fun x ↦ pb.basis.repr x ⟨1, by omega⟩) hEq
    have h2 := congrArg (fun x ↦ pb.basis.repr x ⟨2, by omega⟩) hEq
    rw [hcoord, hcoord] at h0 h1 h2
    simp only [↓reduceIte, one_ne_zero, two_ne_zero] at h0 h1 h2
    exact Prod.ext h0 (Prod.ext h1 h2)
  have h2_eq : ∀ y : F, (2 : F) * y = (2 : ZMod 3) • y := fun y ↦ by
    rw [Algebra.smul_def, map_ofNat]
  let coords : Finset (ZMod 3 × ZMod 3 × ZMod 3) :=
    {(1, 1, 0), (1, 2, 0), (1, 0, 2), (1, 0, 0), (1, 0, 1), (1, 1, 1)}
  have hT_eq : T = coords.image enc := by
    simp only [T, coords, enc, Finset.image_insert, Finset.image_singleton, h2_eq]
    simp [add_assoc]
  have hTcard : T.card = 6 := by
    rw [hT_eq, Finset.card_image_of_injective _ henc_inj]; decide
  have hT_const : ∀ α ∈ T, pb.basis.repr α ⟨0, by omega⟩ = 1 := by
    intro α hα
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (hT_eq ▸ hα)
    rw [hcoord]; simp only [↓reduceIte]
    exact (by decide : ∀ x ∈ coords, x.1 = 1) c hc
  have hT_deg : ∀ α ∈ T, ∀ j : Fin pb.dim, (5 - 1) / 2 + 1 ≤ (j : ℕ) → pb.basis.repr α j = 0 := by
    intro α hα j hj
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (hT_eq ▸ hα)
    rw [hcoord]
    simp [show (j : ℕ) ≠ 0 by omega, show (j : ℕ) ≠ 1 by omega, show (j : ℕ) ≠ 2 by omega]
  let A : Finset F := {1 + ζ, 1 + 2 * ζ, 1 + 2 * ζ ^ 2}
  have hA_eq : A = ({(1, 1, 0), (1, 2, 0), (1, 0, 2)} :
      Finset (ZMod 3 × ZMod 3 × ZMod 3)).image enc := by
    simp only [A, enc, Finset.image_insert, Finset.image_singleton, h2_eq]; simp
  have hAcard : A.card = 3 := by
    rw [hA_eq, Finset.card_image_of_injective _ henc_inj]; decide
  have hA_sub : A ⊆ T := by
    rw [hA_eq, hT_eq]; exact Finset.image_subset_image (by decide)
  have hnot1 : (1 + ζ : F) ∉ ({1 + 2 * ζ, 1 + 2 * ζ ^ 2} : Finset F) := by
    have h1 : (1 + ζ : F) = enc (1, 1, 0) := by simp [enc]
    have h2 : (1 + 2 * ζ : F) = enc (1, 2, 0) := by simp [enc, h2_eq]
    have h3 : (1 + 2 * ζ ^ 2 : F) = enc (1, 0, 2) := by simp [enc, h2_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton, h1, h2, h3]
    rintro (h | h) <;> exact absurd (henc_inj h) (by decide)
  have hne23 : (1 + 2 * ζ : F) ≠ 1 + 2 * ζ ^ 2 := by
    have h2 : (1 + 2 * ζ : F) = enc (1, 2, 0) := by simp [enc, h2_eq]
    have h3 : (1 + 2 * ζ ^ 2 : F) = enc (1, 0, 2) := by simp [enc, h2_eq]
    rw [h2, h3]; intro h; exact absurd (henc_inj h) (by decide)
  have hA_esymm : finsetEsymm A 2 = 0 := by
    have hA_ins : A = insert (1 + ζ) {1 + 2 * ζ, 1 + 2 * ζ ^ 2} := rfl
    rw [hA_ins, finsetEsymm_insert_of_notMem hnot1 (by decide) (Finset.card_pair hne23),
      finsetEsymm_one, Finset.prod_pair hne23, Finset.sum_pair hne23]
    have hthree : (3 : F) = 0 := CharP.cast_eq_zero F 3
    calc
      (1 + 2 * ζ) * (1 + 2 * ζ ^ 2) + (1 + ζ) * (1 + 2 * ζ + (1 + 2 * ζ ^ 2))
        = (3 : F) * (1 + 2 * ζ + 2 * ζ ^ 2 + 2 * ζ ^ 3) := by ring
      _ = 0 := by rw [hthree, zero_mul]
  have hA_mem : A ∈ T.powersetCard 3 := Finset.mem_powersetCard.mpr ⟨hA_sub, hAcard⟩
  exact ⟨by decide, hTcard, hT_const, hT_deg, ⟨A, hA_mem, hA_esymm⟩,
    not_isMDS_finsetMonomialEvalCode_puncturedInterval_of_esymm_zero
      (by decide) (by decide) (by decide) hTcard hA_mem hA_esymm⟩

/-- Classical decidable equality on `GaloisField 3 5`. -/
local instance instDecidableEqGaloisField35 : DecidableEq (GaloisField 3 5) := Classical.decEq _

/-- Instantiation of `counterexample_theorem_6_3_drop_coprime_f243` on `GaloisField 3 5`. -/
theorem exists_counterexample_theorem_6_3_drop_coprime :
    ∃ (T : Finset (GaloisField 3 5)),
      T.card = 6 ∧ ¬ IsMDS (finsetMonomialEvalCode T (puncturedInterval 3 2)) := by
  let _ : Fintype (GaloisField 3 5) := Fintype.ofFinite (GaloisField 3 5)
  have hcard : Fintype.card (GaloisField 3 5) = 3 ^ 5 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 5 (by decide)]
  let pb : PowerBasis (ZMod 3) (GaloisField 3 5) :=
    Field.powerBasisOfFiniteOfSeparable (ZMod 3) (GaloisField 3 5)
  have hpdim : pb.dim = 5 := by
    have hcard_pb : Fintype.card (GaloisField 3 5) = 3 ^ pb.dim := by
      rw [Module.card_eq_pow_finrank (K := ZMod 3) (V := GaloisField 3 5), ZMod.card, pb.finrank]
    exact Nat.pow_right_injective (by decide : 1 < 3) (hcard_pb.symm.trans hcard)
  obtain ⟨_, hTcard, _, _, _, hnotMDS⟩ :=
    counterexample_theorem_6_3_drop_coprime_f243 hcard pb hpdim
  exact ⟨_, hTcard, hnotMDS⟩

/-- **Theorem 6.4**: over a finite field `F` of cardinality `p ^ m` (`p` odd
prime) with `ZMod p`-power basis `pb` of dimension `m`, if `3 ≤ k`, `1 ≤ r ≤ k - 1`,
`2 ≤ r ∨ k < p`, `1 ≤ B`, `(B * k) ^ r ≤ Nat.factorial r * p`, `t = (m - 1) / r`,
`2 * k ≤ n ≤ B * p ^ t`, and every `α ∈ T` (`T.card = n`) has constant coordinate `a_{α,0} ∈
{1, ..., B}` and degree `≤ t` in `pb.gen`, then `finsetMonomialEvalCode T (puncturedInterval k r)`
is an `[n, k]` non-Reed–Solomon MDS code. -/
theorem theorem_6_4 {p m n k r B : ℕ} [hp : Fact (Nat.Prime p)] (hp2 : 2 < p)
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hcard : Fintype.card F = p ^ m) (hm : 1 ≤ m) [Algebra (ZMod p) F]
    (pb : PowerBasis (ZMod p) F) (hpdim : pb.dim = m)
    (hk3 : 3 ≤ k) (hr1 : 1 ≤ r) (hrk : r ≤ k - 1) (hr_or_lt : 2 ≤ r ∨ k < p)
    (hB1 : 1 ≤ B) (hB_bound : (B * k) ^ r ≤ Nat.factorial r * p)
    (hn_lo : 2 * k ≤ n) (hn_hi : n ≤ B * p ^ ((m - 1) / r))
    {T : Finset F} (hT : T.card = n)
    (hT_const : ∀ α ∈ T,
      1 ≤ (pb.basis.repr α ⟨0, by omega⟩).val ∧ (pb.basis.repr α ⟨0, by omega⟩).val ≤ B)
    (hT_deg : ∀ α ∈ T, ∀ j : Fin pb.dim, (m - 1) / r + 1 ≤ (j : ℕ) → pb.basis.repr α j = 0)
    (hsq_cond : 2 * k < n ∨ (2 ≤ r ∧ r ≤ k - 2) ∨ (r = 1 ∧ ∑ a ∈ T, a ≠ 0) ∨
      (r = k - 1 ∧ finsetEsymm T (2 * k - 1) ≠ 0)) :
    Module.finrank F (finsetMonomialEvalCode T (puncturedInterval k r)) = k ∧
      IsMDS (finsetMonomialEvalCode T (puncturedInterval k r)) ∧
      ¬ IsEquivalentReedSolomon (finsetMonomialEvalCode T (puncturedInterval k r)) := by
  have _ := hp2
  have _ := hcard
  have _ := hn_hi
  have hrt : r * ((m - 1) / r) < pb.dim := by have hle := Nat.mul_div_le (m - 1) r; omega
  have hesymm : ∀ A ∈ T.powersetCard k, finsetEsymm A r ≠ 0 := by
    intro A hA
    obtain ⟨hAT, hAcard⟩ := Finset.mem_powersetCard.mp hA
    have hrepr := powerBasis_repr_finsetEsymm_zero_eq pb hr1 hrt
      (fun α hα ↦ hT_deg α (hAT hα))
    let M : ℕ := ∑ B' ∈ A.powersetCard r,
      ∏ α ∈ B', (pb.basis.repr α ⟨0, pb.dim_pos⟩).val
    have hM_cast : (M : ZMod p) =
        ∑ B' ∈ A.powersetCard r, ∏ α ∈ B', pb.basis.repr α ⟨0, pb.dim_pos⟩ := by
      dsimp only [M]
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun B' _ ↦ ?_
      rw [Nat.cast_prod]
      exact Finset.prod_congr rfl fun α _ ↦ ZMod.natCast_zmod_val _
    have hM_pos : 1 ≤ M := by
      obtain ⟨B', hB'⟩ := Finset.powersetCard_nonempty.mpr (show r ≤ A.card by omega)
      have hprod_pos : 1 ≤ ∏ α ∈ B', (pb.basis.repr α ⟨0, pb.dim_pos⟩).val :=
        Finset.one_le_prod fun α hα ↦
          (hT_const α (hAT ((Finset.mem_powersetCard.mp hB').1 hα))).1
      have hsum_ge : ∏ α ∈ B', (pb.basis.repr α ⟨0, pb.dim_pos⟩).val ≤
          ∑ B'' ∈ A.powersetCard r, ∏ α ∈ B'', (pb.basis.repr α ⟨0, pb.dim_pos⟩).val :=
        Finset.single_le_sum (f := fun B'' ↦ ∏ α ∈ B'', (pb.basis.repr α ⟨0, pb.dim_pos⟩).val)
          (fun _ _ ↦ Nat.zero_le _) hB'
      exact hprod_pos.trans hsum_ge
    have hM_le : M ≤ Nat.choose k r * B ^ r := by
      dsimp only [M]
      calc
        ∑ B' ∈ A.powersetCard r, ∏ α ∈ B', (pb.basis.repr α ⟨0, pb.dim_pos⟩).val
          ≤ ∑ _ ∈ A.powersetCard r, B ^ r := by
              refine Finset.sum_le_sum fun B' hB' ↦ ?_
              have hB'_sub := (Finset.mem_powersetCard.mp hB').1
              have hB'_card := (Finset.mem_powersetCard.mp hB').2
              calc
                ∏ α ∈ B', (pb.basis.repr α ⟨0, pb.dim_pos⟩).val
                  ≤ ∏ _ ∈ B', B := Finset.prod_le_prod fun α hα ↦
                      (hT_const α (hAT (hB'_sub hα))).2
                _ = B ^ r := by rw [Finset.prod_const, hB'_card]
        _ = Nat.choose k r * B ^ r := by
              rw [Finset.sum_const, Finset.card_powersetCard, hAcard, smul_eq_mul]
    have hM_lt_p : M < p := by
      by_cases hr2 : 2 ≤ r
      · have hmul_lt : M * Nat.factorial r < p * Nat.factorial r := by
          have hBr_pos : 1 ≤ B ^ r := Nat.pow_pos hB1
          calc
            M * Nat.factorial r ≤ (Nat.choose k r * B ^ r) * Nat.factorial r :=
              Nat.mul_le_mul_right _ hM_le
            _ = (Nat.choose k r * Nat.factorial r) * B ^ r := by ring
            _ < k ^ r * B ^ r :=
              Nat.mul_lt_mul_of_pos_right (choose_mul_factorial_lt_pow hr2 (by omega)) hBr_pos
            _ = (B * k) ^ r := by rw [mul_comm (k ^ r), ← mul_pow]
            _ ≤ Nat.factorial r * p := hB_bound
            _ = p * Nat.factorial r := mul_comm _ _
        exact Nat.lt_of_mul_lt_mul_right hmul_lt
      · have hkp : k < p := hr_or_lt.resolve_left hr2
        obtain rfl : r = 1 := by omega
        have hM_le_Bk : M ≤ B * k := by
          simpa [Nat.choose_one_right, pow_one, mul_comm] using hM_le
        have hBk_le : B * k ≤ p := by simpa using hB_bound
        have hBk_ne : B * k ≠ p := by
          intro hEq
          have hdvd : p ∣ B * k := hEq ▸ dvd_rfl
          rcases hp.out.dvd_mul.mp hdvd with hB_dvd | hk_dvd
          · have hp_le_B : p ≤ B := Nat.le_of_dvd hB1 hB_dvd
            nlinarith
          · exact absurd (Nat.le_of_dvd (by omega) hk_dvd) (not_le.mpr hkp)
        omega
    intro h0
    rw [h0, map_zero, ← hM_cast] at hrepr
    exact Nat.not_dvd_of_pos_of_lt (by omega) hM_lt_p
      ((ZMod.natCast_eq_zero_iff M p).mp hrepr.symm)
  exact proposition_6_1 hk3 (by omega) hr1 hrk hT hesymm hsq_cond

end Section6

end Papers.arxiv_2411_14779
