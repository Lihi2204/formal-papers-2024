module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Wang, JungHo Lee, Lek-Heng Lim,
   "Summing divergent matrix series", arXiv:2405.19713v2, https://arxiv.org/abs/2405.19713v2,
   journal DOI: https://doi.org/10.1007/s00211-025-01493-4. Original preprint copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19713.Defs
public import Papers.arxiv_2405_19713.PowerSeries
public import Papers.arxiv_2405_19713.SchurReorder

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Schur–Parlett Algorithm for Sequential Matrix Power Series

Formalization of Parlett's block recurrence (Eq. (7.6)), Sylvester uniqueness, the polynomial
Schur/block-diagonal bridge, and end-to-end correctness of Algorithm 6 (Eq. (7.7) and
`alg:parlett`, `arXiv.tex:1311–1356`) of Rongbiao Wang, JungHo Lee, and Lek-Heng Lim,
*Summing divergent matrix series* (`arXiv:2405.19713v2`, Numerische Mathematik, 2025), under
standard Lean axioms.

## Main declarations

* **Parlett recurrence and Sylvester uniqueness (Eq. (7.6))**: `parlett_recurrence`,
  `existsUnique_sylvester_of_disjoint_spectrum`.
* **Polynomial Schur / block-diagonal bridge**: `aeval_eq_conj_unitary`, `commute_aeval_self`,
  `isUpperTriangular_aeval`, `isBlockUpperTriangular_aeval`, `blockEntry_aeval_diag`,
  `seqTransformPoly`, `aeval_seqTransformPoly_eq_horner`,
  `aeval_seqTransformPoly_eq_seqTransform`.
* **Algorithm 6 end-to-end uniqueness and correctness**: `parlett_eq_aeval_of_sylvester`,
  `schur_parlett_end_to_end`.

## Source correspondence

Corresponds to Section 7.2 (`arXiv.tex:1311–1356`), including Equation (7.6) (`eq:Parlett`,
`arXiv.tex:1316–1317`, noting `1 ≤ i < j ≤ r` for `r` blocks), Equation (7.7) (`eq:FR`,
`arXiv.tex:1328–1330`), and Algorithm 6 (`alg:parlett`, `arXiv.tex:1336–1353`).

## Formalization notes

See `Papers/arxiv_2405_19713/README.md` (`## Formalization Notes`) for the index scope
`1 ≤ i < j ≤ r` in Eq. (7.6) (`arXiv.tex:1317`) and the diagonal-index clustering form of
Condition `(ii)` (`arXiv.tex:1322`). In `v2`, Eq. (7.7) (`arXiv.tex:1329`) and Algorithm 6
line 6 (`arXiv.tex:1344`) match `seqSeriesCoeff a c n k = a k * ∑ j ∈ Finset.Icc k n, c n j`.
-/

public section

namespace Papers.arxiv_2405_19713

open Matrix
open scoped Matrix.Norms.L2Operator Polynomial

section SchurParlett

/-! ### Parlett Recurrence and Sylvester Uniqueness -/

private lemma blockEntry_mul {d r : ℕ} (s : Fin r → ℕ) (hsum : ∑ i, s i = d)
    (R F : Matrix (Fin d) (Fin d) ℂ) (i j : Fin r) :
    blockEntry s hsum (R * F) i j =
      ∑ k : Fin r, blockEntry s hsum R i k * blockEntry s hsum F k j := by
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  ext a b
  rw [blockEntry_apply, Matrix.mul_apply, ← e.sum_comp, Fintype.sum_sigma, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [e, blockEntry_apply]

/-- Parlett's block upper-triangular Sylvester recurrence (Eq. (7.6), `eq:Parlett`,
`arXiv.tex:1306–1307`, for `1 ≤ i < j ≤ r`):
if `R` and `F` are block upper-triangular and commute (`R * F = F * R`), then for `i < j`:
`R_{ii} F_{ij} - F_{ij} R_{jj} = F_{ii} R_{ij} - R_{ij} F_{jj} +
  ∑_{k ∈ Ioo i j} (F_{ik} R_{kj} - R_{ik} F_{kj})`. -/
theorem parlett_recurrence {d r : ℕ} (s : Fin r → ℕ) (hsum : ∑ i, s i = d)
    (R F : Matrix (Fin d) (Fin d) ℂ)
    (hR : IsBlockUpperTriangular s hsum R)
    (hF : IsBlockUpperTriangular s hsum F)
    (hcomm : R * F = F * R) {i j : Fin r} (hij : i < j) :
    blockEntry s hsum R i i * blockEntry s hsum F i j -
        blockEntry s hsum F i j * blockEntry s hsum R j j =
      blockEntry s hsum F i i * blockEntry s hsum R i j -
        blockEntry s hsum R i j * blockEntry s hsum F j j +
        ∑ k ∈ Finset.Ioo i j,
          (blockEntry s hsum F i k * blockEntry s hsum R k j -
            blockEntry s hsum R i k * blockEntry s hsum F k j) := by
  rw [isBlockUpperTriangular_iff] at hR hF
  have hRF : blockEntry s hsum (R * F) i j =
      blockEntry s hsum R i i * blockEntry s hsum F i j +
        blockEntry s hsum R i j * blockEntry s hsum F j j +
        ∑ k ∈ Finset.Ioo i j, blockEntry s hsum R i k * blockEntry s hsum F k j := by
    rw [blockEntry_mul]
    have hsplit : ∑ k : Fin r, blockEntry s hsum R i k * blockEntry s hsum F k j =
        ∑ k ∈ insert i (insert j (Finset.Ioo i j)),
          blockEntry s hsum R i k * blockEntry s hsum F k j := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_Ioo, not_or, not_and, not_lt] at hk
      by_cases hki : k < i
      · rw [hR i k hki, Matrix.zero_mul]
      · have hjk : j < k := by
          have : i < k := lt_of_le_of_ne (not_lt.mp hki) (Ne.symm hk.1)
          exact lt_of_le_of_ne (hk.2.2 this) (Ne.symm hk.2.1)
        rw [hF k j hjk, Matrix.mul_zero]
    rw [hsplit, Finset.sum_insert, Finset.sum_insert]
    · abel
    · simp
    · simp [hij.ne]
  have hFR : blockEntry s hsum (F * R) i j =
      blockEntry s hsum F i i * blockEntry s hsum R i j +
        blockEntry s hsum F i j * blockEntry s hsum R j j +
        ∑ k ∈ Finset.Ioo i j, blockEntry s hsum F i k * blockEntry s hsum R k j := by
    rw [blockEntry_mul]
    have hsplit : ∑ k : Fin r, blockEntry s hsum F i k * blockEntry s hsum R k j =
        ∑ k ∈ insert i (insert j (Finset.Ioo i j)),
          blockEntry s hsum F i k * blockEntry s hsum R k j := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_Ioo, not_or, not_and, not_lt] at hk
      by_cases hki : k < i
      · rw [hF i k hki, Matrix.zero_mul]
      · have hjk : j < k := by
          have : i < k := lt_of_le_of_ne (not_lt.mp hki) (Ne.symm hk.1)
          exact lt_of_le_of_ne (hk.2.2 this) (Ne.symm hk.2.1)
        rw [hR k j hjk, Matrix.mul_zero]
    rw [hsplit, Finset.sum_insert, Finset.sum_insert]
    · abel
    · simp
    · simp [hij.ne]
  have heq : blockEntry s hsum (R * F) i j = blockEntry s hsum (F * R) i j := by rw [hcomm]
  rw [hRF, hFR] at heq
  rw [Finset.sum_sub_distrib]
  calc
    blockEntry s hsum R i i * blockEntry s hsum F i j -
        blockEntry s hsum F i j * blockEntry s hsum R j j
        = (blockEntry s hsum R i i * blockEntry s hsum F i j +
            blockEntry s hsum R i j * blockEntry s hsum F j j +
            ∑ k ∈ Finset.Ioo i j, blockEntry s hsum R i k * blockEntry s hsum F k j) -
          blockEntry s hsum R i j * blockEntry s hsum F j j -
          ∑ k ∈ Finset.Ioo i j, blockEntry s hsum R i k * blockEntry s hsum F k j -
          blockEntry s hsum F i j * blockEntry s hsum R j j := by abel
    _ = (blockEntry s hsum F i i * blockEntry s hsum R i j +
            blockEntry s hsum F i j * blockEntry s hsum R j j +
            ∑ k ∈ Finset.Ioo i j, blockEntry s hsum F i k * blockEntry s hsum R k j) -
          blockEntry s hsum R i j * blockEntry s hsum F j j -
          ∑ k ∈ Finset.Ioo i j, blockEntry s hsum R i k * blockEntry s hsum F k j -
          blockEntry s hsum F i j * blockEntry s hsum R j j := by rw [heq]
    _ = blockEntry s hsum F i i * blockEntry s hsum R i j -
          blockEntry s hsum R i j * blockEntry s hsum F j j +
          (∑ k ∈ Finset.Ioo i j, blockEntry s hsum F i k * blockEntry s hsum R k j -
            ∑ k ∈ Finset.Ioo i j, blockEntry s hsum R i k * blockEntry s hsum F k j) := by abel

private lemma sylvester_upperTriangular_inj {d₁ d₂ : ℕ}
    {T₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {T₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hT₁ : T₁.IsUpperTriangular) (hT₂ : T₂.IsUpperTriangular)
    (hdiag : ∀ i : Fin d₁, ∀ j : Fin d₂, T₁ i i ≠ T₂ j j)
    {Z : Matrix (Fin d₁) (Fin d₂) ℂ} (hZ : T₁ * Z - Z * T₂ = 0) :
    Z = 0 := by
  have heq : T₁ * Z = Z * T₂ := sub_eq_zero.mp hZ
  have hcol : ∀ j : ℕ, ∀ hj : j < d₂, ∀ i : Fin d₁, Z i ⟨j, hj⟩ = 0 := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ihj =>
      intro hj
      have hrow : ∀ r : ℕ, ∀ hr : r < d₁, Z ⟨d₁ - 1 - r, by omega⟩ ⟨j, hj⟩ = 0 := by
        intro r
        induction r using Nat.strongRecOn with
        | ind r ihr =>
          intro hr
          let i : Fin d₁ := ⟨d₁ - 1 - r, by omega⟩
          let j' : Fin d₂ := ⟨j, hj⟩
          have hentry := congr_fun (congr_fun heq i) j'
          have hL : (T₁ * Z) i j' = T₁ i i * Z i j' := by
            rw [Matrix.mul_apply, Finset.sum_eq_single i]
            · intro k _ hki
              rcases lt_or_gt_of_ne hki with hlt | hgt
              · rw [hT₁ hlt, zero_mul]
              · have hk_lt : d₁ - 1 - k.1 < r := by
                  have : (i : ℕ) < (k : ℕ) := hgt
                  dsimp only [i] at this
                  omega
                have hzk := ihr (d₁ - 1 - k.1) hk_lt (by omega)
                have hk_eq : (⟨d₁ - 1 - (d₁ - 1 - k.1), by omega⟩ : Fin d₁) = k := by
                  ext; dsimp only; omega
                rw [hk_eq] at hzk
                rw [hzk, mul_zero]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ i))
          have hR : (Z * T₂) i j' = Z i j' * T₂ j' j' := by
            rw [Matrix.mul_apply, Finset.sum_eq_single j']
            · intro l _ hlj
              rcases lt_or_gt_of_ne hlj with hlt | hgt
              · have hzl := ihj l.1 hlt l.2 i
                have hl_eq : (⟨l.1, l.2⟩ : Fin d₂) = l := Fin.eta l l.2
                rw [hl_eq] at hzl
                rw [hzl, zero_mul]
              · rw [hT₂ hgt, mul_zero]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ j'))
          rw [hL, hR] at hentry
          have hmul : (T₁ i i - T₂ j' j') * Z i j' = 0 := by
            calc
              (T₁ i i - T₂ j' j') * Z i j' = T₁ i i * Z i j' - Z i j' * T₂ j' j' := by ring
              _ = 0 := sub_eq_zero.mpr hentry
          exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hdiag i j'))
      intro i
      have hr : d₁ - 1 - i.1 < d₁ := by omega
      have hi_eq : (⟨d₁ - 1 - (d₁ - 1 - i.1), by omega⟩ : Fin d₁) = i := by
        ext; dsimp only; omega
      simpa only [hi_eq] using hrow (d₁ - 1 - i.1) hr
  ext i j
  exact hcol j.1 j.2 i

/-- Unique solvability of the complex Sylvester equation `A * Y - Y * B = C` whenever
`Disjoint (spectrum ℂ A) (spectrum ℂ B)` (`arXiv.tex:1309`), proved via Schur triangularization. -/
theorem existsUnique_sylvester_of_disjoint_spectrum {d₁ d₂ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ)
    (hdisj : Disjoint (spectrum ℂ A) (spectrum ℂ B)) (C : Matrix (Fin d₁) (Fin d₂) ℂ) :
    ∃! Y : Matrix (Fin d₁) (Fin d₂) ℂ, A * Y - Y * B = C := by
  obtain ⟨U, hU, hTA⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  obtain ⟨V, hV, hTB⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular B
  let T₁ := star U * A * U
  let T₂ := star V * B * V
  have hdiag : ∀ i : Fin d₁, ∀ j : Fin d₂, T₁ i i ≠ T₂ j j := by
    intro i j heq
    have hrootsA := Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hTA
    have hrootsB := Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hV hTB
    have hmemA : T₁ i i ∈ A.charpoly.roots := by
      rw [hrootsA, Multiset.mem_map]
      exact ⟨i, Finset.mem_univ_val i, rfl⟩
    have hmemB : T₂ j j ∈ B.charpoly.roots := by
      rw [hrootsB, Multiset.mem_map]
      exact ⟨j, Finset.mem_univ_val j, rfl⟩
    have hspecA : T₁ i i ∈ spectrum ℂ A :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
        ((Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mp hmemA)
    have hspecB : T₂ j j ∈ spectrum ℂ B :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
        ((Polynomial.mem_roots (Matrix.charpoly_monic B).ne_zero).mp hmemB)
    exact Set.disjoint_left.mp hdisj hspecA (heq ▸ hspecB)
  let L : Matrix (Fin d₁) (Fin d₂) ℂ →ₗ[ℂ] Matrix (Fin d₁) (Fin d₂) ℂ :=
    { toFun := fun Z ↦ T₁ * Z - Z * T₂
      map_add' := fun Z₁ Z₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c Z ↦ by simp [Matrix.mul_smul, Matrix.smul_mul, smul_sub] }
  have hinj : Function.Injective L := by
    intro Z₁ Z₂ hZ
    rw [← sub_eq_zero]
    have hsub : T₁ * (Z₁ - Z₂) - (Z₁ - Z₂) * T₂ = 0 := by
      change L (Z₁ - Z₂) = 0
      rw [map_sub, hZ, sub_self]
    exact sylvester_upperTriangular_inj hTA hTB hdiag hsub
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨Z, hZ⟩ := hsurj (star U * C * V)
  have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hV1 : V * star V = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  refine ⟨U * Z * star V, ?_, ?_⟩
  · have hA1 : U * T₁ = A * U := by
      calc
        U * (star U * A * U) = (U * star U) * (A * U) := by simp only [Matrix.mul_assoc]
        _ = A * U := by rw [hU1, Matrix.one_mul]
    have hB1 : T₂ * star V = star V * B := by
      calc
        (star V * B * V) * star V = (star V * B) * (V * star V) := by simp only [Matrix.mul_assoc]
        _ = star V * B := by rw [hV1, Matrix.mul_one]
    have hstep : A * (U * Z * star V) - (U * Z * star V) * B =
        U * (T₁ * Z - Z * T₂) * star V := by
      calc
        A * (U * Z * star V) - (U * Z * star V) * B
            = (A * U) * Z * star V - U * Z * (star V * B) := by simp only [Matrix.mul_assoc]
        _ = (U * T₁) * Z * star V - U * Z * (T₂ * star V) := by rw [← hA1, ← hB1]
        _ = U * (T₁ * Z - Z * T₂) * star V := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    change A * (U * Z * star V) - (U * Z * star V) * B = C
    rw [hstep, show T₁ * Z - Z * T₂ = L Z from rfl, hZ]
    calc
      U * (star U * C * V) * star V = (U * star U) * C * (V * star V) := by
          simp only [Matrix.mul_assoc]
      _ = C := by rw [hU1, hV1, Matrix.one_mul, Matrix.mul_one]
  · intro Y hY
    have hA2 : T₁ * star U = star U * A := by
      calc
        (star U * A * U) * star U = (star U * A) * (U * star U) := by simp only [Matrix.mul_assoc]
        _ = star U * A := by rw [hU1, Matrix.mul_one]
    have hB2 : V * T₂ = B * V := by
      calc
        V * (star V * B * V) = (V * star V) * (B * V) := by simp only [Matrix.mul_assoc]
        _ = B * V := by rw [hV1, Matrix.one_mul]
    have hLZ : L (star U * Y * V) = L Z := by
      rw [hZ]
      change T₁ * (star U * Y * V) - (star U * Y * V) * T₂ = star U * C * V
      rw [← hY]
      calc
        T₁ * (star U * Y * V) - (star U * Y * V) * T₂
            = (T₁ * star U) * (Y * V) - (star U * Y) * (V * T₂) := by
              simp only [Matrix.mul_assoc]
        _ = (star U * A) * (Y * V) - (star U * Y) * (B * V) := by rw [hA2, hB2]
        _ = star U * (A * Y - Y * B) * V := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    have hZeq : star U * Y * V = Z := hinj hLZ
    calc
      Y = (U * star U) * Y * (V * star V) := by rw [hU1, hV1, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * Y * V) * star V := by simp only [Matrix.mul_assoc]
      _ = U * Z * star V := by rw [hZeq]


/-! ### Polynomial Schur and Block-Diagonal Bridge -/

private lemma conj_unitary_pow {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin d) ℂ) (T : Matrix (Fin d) (Fin d) ℂ) (n : ℕ) :
    (Q * T * Qᴴ) ^ n = Q * T ^ n * Qᴴ := by
  have hQ1 : Q * Qᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ
  have hQ2 : Qᴴ * Q = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ
  induction n with
  | zero =>
    simp [hQ1]
  | succ n ih =>
    calc
      (Q * T * Qᴴ) ^ (n + 1) = (Q * T * Qᴴ) ^ n * (Q * T * Qᴴ) := pow_succ _ n
      _ = (Q * T ^ n * Qᴴ) * (Q * T * Qᴴ) := by rw [ih]
      _ = Q * T ^ n * (Qᴴ * Q) * T * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * (T ^ n * T) * Qᴴ := by rw [hQ2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Q * T ^ (n + 1) * Qᴴ := by rw [← pow_succ]

/-- Unitary Schur similarity of matrix polynomials:
`p(Q * T * Q^*) = Q * p(T) * Q^*` (`arXiv.tex:1303, 1315`). -/
theorem aeval_eq_conj_unitary {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin d) ℂ) (T : Matrix (Fin d) (Fin d) ℂ) (p : ℂ[X]) :
    Polynomial.aeval (Q * T * Qᴴ) p = Q * Polynomial.aeval T p * Qᴴ := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, ihp, ihq, Matrix.mul_add, Matrix.add_mul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, conj_unitary_pow hQ T n,
      Matrix.mul_smul, Matrix.smul_mul]

/-- Every matrix polynomial `p(T)` commutes with `T` (`arXiv.tex:1305`). -/
theorem commute_aeval_self {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ) (p : ℂ[X]) :
    T * Polynomial.aeval T p = Polynomial.aeval T p * T := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, Matrix.mul_add, Matrix.add_mul, ihp, ihq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    exact (Commute.pow_right rfl n).eq

private lemma isUpperTriangular_one_fin {d : ℕ} :
    (1 : Matrix (Fin d) (Fin d) ℂ).IsUpperTriangular := by
  intro i j hij
  change j < i at hij
  simp [hij.ne']

private lemma isUpperTriangular_mul_fin {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsUpperTriangular) (hB : B.IsUpperTriangular) :
    (A * B).IsUpperTriangular := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hki : k < i
  · rw [hA hki, zero_mul]
  · have hjk : j < k := lt_of_lt_of_le hij (not_lt.mp hki)
    rw [hB hjk, mul_zero]

private lemma isUpperTriangular_pow_fin {d : ℕ} {T : Matrix (Fin d) (Fin d) ℂ}
    (hT : T.IsUpperTriangular) (n : ℕ) :
    (T ^ n).IsUpperTriangular := by
  induction n with
  | zero => simpa using isUpperTriangular_one_fin
  | succ n ih =>
    rw [pow_succ]
    exact isUpperTriangular_mul_fin ih hT

/-- Any polynomial `p(T)` of an upper-triangular matrix `T` is upper triangular. -/
theorem isUpperTriangular_aeval {d : ℕ} {T : Matrix (Fin d) (Fin d) ℂ}
    (hT : T.IsUpperTriangular) (p : ℂ[X]) :
    (Polynomial.aeval T p).IsUpperTriangular := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    intro i j hij
    rw [map_add, Matrix.add_apply, ihp hij, ihq hij, add_zero]
  | monomial n a =>
    intro i j hij
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_apply, isUpperTriangular_pow_fin hT n hij, smul_zero]

/-- Any polynomial `p(T)` of an upper-triangular matrix `T` is block upper-triangular
(`arXiv.tex:1305`). -/
theorem isBlockUpperTriangular_aeval {d r : ℕ} (s : Fin r → ℕ) (hsum : ∑ i, s i = d)
    {T : Matrix (Fin d) (Fin d) ℂ} (hT : T.IsUpperTriangular) (p : ℂ[X]) :
    IsBlockUpperTriangular s hsum (Polynomial.aeval T p) :=
  isBlockUpperTriangular_of_isUpperTriangular s hsum (isUpperTriangular_aeval hT p)

private lemma blockEntry_one_diag {d r : ℕ} (s : Fin r → ℕ) (hsum : ∑ i, s i = d)
    (i : Fin r) :
    blockEntry s hsum (1 : Matrix (Fin d) (Fin d) ℂ) i i = 1 := by
  ext a b
  rw [blockEntry_apply, Matrix.one_apply, Matrix.one_apply]
  have heq : (finSigmaFinEquiv.trans (finCongr hsum)) ⟨i, a⟩ =
      (finSigmaFinEquiv.trans (finCongr hsum)) ⟨i, b⟩ ↔ a = b := by
    constructor
    · intro h
      have hpair := (finSigmaFinEquiv.trans (finCongr hsum)).injective h
      exact eq_of_heq (Sigma.mk.inj hpair).2
    · intro h; rw [h]
  by_cases hab : a = b
  · simp [hab]
  · have hne : (finSigmaFinEquiv.trans (finCongr hsum)) ⟨i, a⟩ ≠
        (finSigmaFinEquiv.trans (finCongr hsum)) ⟨i, b⟩ := fun h ↦ hab (heq.mp h)
    simp [hab]

private lemma blockEntry_mul_diag {d r : ℕ} (s : Fin r → ℕ) (hsum : ∑ i, s i = d)
    {A B : Matrix (Fin d) (Fin d) ℂ}
    (hA : IsBlockUpperTriangular s hsum A) (hB : IsBlockUpperTriangular s hsum B)
    (i : Fin r) :
    blockEntry s hsum (A * B) i i =
      blockEntry s hsum A i i * blockEntry s hsum B i i := by
  rw [isBlockUpperTriangular_iff] at hA hB
  rw [blockEntry_mul]
  rw [Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hA i k hlt, Matrix.zero_mul]
    · rw [hB k i hgt, Matrix.mul_zero]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ i))

private lemma blockEntry_pow_diag {d r : ℕ} (s : Fin r → ℕ) (hsum : ∑ i, s i = d)
    {T : Matrix (Fin d) (Fin d) ℂ} (hT : T.IsUpperTriangular) (n : ℕ) (i : Fin r) :
    blockEntry s hsum (T ^ n) i i = (blockEntry s hsum T i i) ^ n := by
  induction n with
  | zero => simpa using blockEntry_one_diag s hsum i
  | succ n ih =>
    rw [pow_succ, pow_succ,
      blockEntry_mul_diag s hsum
        (isBlockUpperTriangular_of_isUpperTriangular s hsum (isUpperTriangular_pow_fin hT n))
        (isBlockUpperTriangular_of_isUpperTriangular s hsum hT) i, ih]

/-- For an upper-triangular matrix `T`, the `(i, i)` diagonal block of `p(T)` equals `p(T_{ii})`
(`arXiv.tex:1305, 1318`). -/
theorem blockEntry_aeval_diag {d r : ℕ} (s : Fin r → ℕ) (hsum : ∑ i, s i = d)
    {T : Matrix (Fin d) (Fin d) ℂ} (hT : T.IsUpperTriangular) (p : ℂ[X]) (i : Fin r) :
    blockEntry s hsum (Polynomial.aeval T p) i i =
      Polynomial.aeval (blockEntry s hsum T i i) p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, map_add, ← ihp, ← ihq]
    ext a b
    simp only [blockEntry_apply, Matrix.add_apply]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      ← blockEntry_pow_diag s hsum hT n i]
    ext x y
    simp only [blockEntry_apply, Matrix.smul_apply]

/-- Truncated sequential power-series polynomial `∑_{k=0}^n b_{n,k} z^k` with coefficients
`b_{n,k} = seqSeriesCoeff a c n k = a_k ∑_{j=k}^n c_{n,j}` matching Eq. (7.7) (`eq:FR`,
`arXiv.tex:1329`). -/
noncomputable def seqTransformPoly (a : ℕ → ℂ) (c : ℕ → ℕ → ℂ) (n : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (seqSeriesCoeff a c n k) * Polynomial.X ^ k

/-- Evaluating `seqTransformPoly a c n` at `R` agrees with Algorithm 5 (`hornerMatEval`)
(Algorithm 6 line 6, `arXiv.tex:1344`). -/
theorem aeval_seqTransformPoly_eq_horner {d : ℕ} (a : ℕ → ℂ) (c : ℕ → ℕ → ℂ) (n : ℕ)
    (R : Matrix (Fin d) (Fin d) ℂ) :
    Polynomial.aeval R (seqTransformPoly a c n) =
      hornerMatEval (seqSeriesCoeff a c n) R n := by
  rw [seqTransformPoly, map_sum, hornerMatEval_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- Evaluating `seqTransformPoly a c n` at `X` equals the sequential transform
`∑_{k=0}^n (c_{n,k} I) S_k` of the matrix power series `∑_{j=0}^k a_j X^j`. -/
theorem aeval_seqTransformPoly_eq_seqTransform {d : ℕ} (a : ℕ → ℂ) (c : ℕ → ℕ → ℂ) (n : ℕ)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    Polynomial.aeval X (seqTransformPoly a c n) =
      ∑ k ∈ Finset.range (n + 1),
        (c n k • (1 : Matrix (Fin d) (Fin d) ℂ)) * partialSum (fun j ↦ a j • X ^ j) k := by
  rw [aeval_seqTransformPoly_eq_horner, hornerMatEval_eq_sum,
    sum_by_parts_scalar_powerSeries]

/-! ### Algorithm 6 End-to-End Uniqueness and Correctness -/

private lemma eq_of_forall_blockEntry_eq {d r : ℕ} (s : Fin r → ℕ) (hsum : ∑ i, s i = d)
    {F G : Matrix (Fin d) (Fin d) ℂ}
    (h : ∀ i j : Fin r, blockEntry s hsum F i j = blockEntry s hsum G i j) :
    F = G := by
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  ext u v
  obtain ⟨⟨i, a⟩, ha⟩ := e.surjective u
  obtain ⟨⟨j, b⟩, hb⟩ := e.surjective v
  rw [← ha, ← hb]
  simpa only [blockEntry_apply] using congr_fun (congr_fun (h i j) a) b

/-- Uniqueness of the bottom-up Parlett Sylvester solution (Eq. (7.6), Algorithm 6 lines 8–10,
`arXiv.tex:1316–1319, 1346–1350`): any block upper-triangular `F` with diagonal blocks
`F_{ii} = p(T_{ii})` satisfying Eq. `(7.6)` when distinct blocks have disjoint spectra equals
`p(T)`. -/
theorem parlett_eq_aeval_of_sylvester {d r : ℕ} (s : Fin r → ℕ) (hsum : ∑ i, s i = d)
    (T F : Matrix (Fin d) (Fin d) ℂ) (p : ℂ[X])
    (hT : T.IsUpperTriangular)
    (hF : IsBlockUpperTriangular s hsum F)
    (hdisj : ∀ i j : Fin r, i ≠ j →
      Disjoint (spectrum ℂ (blockEntry s hsum T i i))
        (spectrum ℂ (blockEntry s hsum T j j)))
    (hdiag : ∀ i : Fin r,
      blockEntry s hsum F i i = Polynomial.aeval (blockEntry s hsum T i i) p)
    (hsylv : ∀ i j : Fin r, i < j →
      blockEntry s hsum T i i * blockEntry s hsum F i j -
          blockEntry s hsum F i j * blockEntry s hsum T j j =
        blockEntry s hsum F i i * blockEntry s hsum T i j -
          blockEntry s hsum T i j * blockEntry s hsum F j j +
          ∑ k ∈ Finset.Ioo i j,
            (blockEntry s hsum F i k * blockEntry s hsum T k j -
              blockEntry s hsum T i k * blockEntry s hsum F k j)) :
    F = Polynomial.aeval T p := by
  let G : Matrix (Fin d) (Fin d) ℂ := Polynomial.aeval T p
  have hT_blk : IsBlockUpperTriangular s hsum T :=
    isBlockUpperTriangular_of_isUpperTriangular s hsum hT
  have hG_blk : IsBlockUpperTriangular s hsum G := isBlockUpperTriangular_aeval s hsum hT p
  have hTG_comm : T * G = G * T := commute_aeval_self T p
  have hG_sylv : ∀ i j : Fin r, i < j →
      blockEntry s hsum T i i * blockEntry s hsum G i j -
          blockEntry s hsum G i j * blockEntry s hsum T j j =
        blockEntry s hsum G i i * blockEntry s hsum T i j -
          blockEntry s hsum T i j * blockEntry s hsum G j j +
          ∑ k ∈ Finset.Ioo i j,
            (blockEntry s hsum G i k * blockEntry s hsum T k j -
              blockEntry s hsum T i k * blockEntry s hsum G k j) :=
    fun i j hij ↦ parlett_recurrence s hsum T G hT_blk hG_blk hTG_comm hij
  have hblocks : ∀ m : ℕ, ∀ i j : Fin r, (j : ℕ) - (i : ℕ) = m →
      blockEntry s hsum F i j = blockEntry s hsum G i j := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro i j hm
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hpos : 0 < m := by
          have hij' : (i : ℕ) < (j : ℕ) := hij
          omega
        have hdiag_i : blockEntry s hsum F i i = blockEntry s hsum G i i :=
          (hdiag i).trans (blockEntry_aeval_diag s hsum hT p i).symm
        have hdiag_j : blockEntry s hsum F j j = blockEntry s hsum G j j :=
          (hdiag j).trans (blockEntry_aeval_diag s hsum hT p j).symm
        have hsum_eq :
            ∑ k ∈ Finset.Ioo i j,
              (blockEntry s hsum F i k * blockEntry s hsum T k j -
                blockEntry s hsum T i k * blockEntry s hsum F k j) =
            ∑ k ∈ Finset.Ioo i j,
              (blockEntry s hsum G i k * blockEntry s hsum T k j -
                blockEntry s hsum T i k * blockEntry s hsum G k j) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Ioo] at hk
          have hik' : (i : ℕ) < (k : ℕ) := hk.1
          have hkj' : (k : ℕ) < (j : ℕ) := hk.2
          have hik : blockEntry s hsum F i k = blockEntry s hsum G i k :=
            ih ((k : ℕ) - (i : ℕ)) (by omega) i k rfl
          have hkj : blockEntry s hsum F k j = blockEntry s hsum G k j :=
            ih ((j : ℕ) - (k : ℕ)) (by omega) k j rfl
          rw [hik, hkj]
        have hrhs :
            blockEntry s hsum F i i * blockEntry s hsum T i j -
                blockEntry s hsum T i j * blockEntry s hsum F j j +
                ∑ k ∈ Finset.Ioo i j,
                  (blockEntry s hsum F i k * blockEntry s hsum T k j -
                    blockEntry s hsum T i k * blockEntry s hsum F k j) =
              blockEntry s hsum G i i * blockEntry s hsum T i j -
                blockEntry s hsum T i j * blockEntry s hsum G j j +
                ∑ k ∈ Finset.Ioo i j,
                  (blockEntry s hsum G i k * blockEntry s hsum T k j -
                    blockEntry s hsum T i k * blockEntry s hsum G k j) := by
          rw [hdiag_i, hdiag_j, hsum_eq]
        obtain ⟨_, _, huniq⟩ := existsUnique_sylvester_of_disjoint_spectrum
          (blockEntry s hsum T i i) (blockEntry s hsum T j j) (hdisj i j hij.ne)
          (blockEntry s hsum G i i * blockEntry s hsum T i j -
            blockEntry s hsum T i j * blockEntry s hsum G j j +
            ∑ k ∈ Finset.Ioo i j,
              (blockEntry s hsum G i k * blockEntry s hsum T k j -
                blockEntry s hsum T i k * blockEntry s hsum G k j))
        have hF_sol := (hsylv i j hij).trans hrhs
        have hG_sol := hG_sylv i j hij
        exact (huniq _ hF_sol).trans (huniq _ hG_sol).symm
      · exact (hdiag i).trans (blockEntry_aeval_diag s hsum hT p i).symm
      · rw [isBlockUpperTriangular_iff] at hF hG_blk
        rw [hF i j hji, hG_blk i j hji]
  exact eq_of_forall_blockEntry_eq s hsum fun i j ↦ hblocks ((j : ℕ) - (i : ℕ)) i j rfl

/-- End-to-end correctness of Algorithm 6 (Schur–Parlett with sequential summation,
`arXiv.tex:1336–1353`): for any `X : Matrix (Fin d) (Fin d) ℂ`, `δ > 0`, and sequential weights
`c`, there exists a `δ`-clustered Schur decomposition `X = Q T Q^*` (Conditions `(i)–(ii)`) and a
unique block upper-triangular Parlett solution `F` whose diagonal blocks are evaluated by
Algorithm 5 (`hornerMatEval`) with coefficients `seqSeriesCoeff a c n` and whose
superdiagonal blocks solve Eq. `(7.6)`, recovering `Q F Q^* = ∑_{k=0}^n (c_{n,k} I) S_k`. -/
theorem schur_parlett_end_to_end {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ)
    (n : ℕ) (a : ℕ → ℂ) (c : ℕ → ℕ → ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r : ℕ) (s : Fin r → ℕ) (hsum : ∑ i, s i = d)
      (Q : Matrix (Fin d) (Fin d) ℂ) (_ : Q ∈ Matrix.unitaryGroup (Fin d) ℂ)
      (T : Matrix (Fin d) (Fin d) ℂ),
      T.IsUpperTriangular ∧
      X = Q * T * Qᴴ ∧
      (∀ i : Fin r, 1 ≤ s i) ∧
      (∀ i j : Fin r, i ≠ j →
        ∀ lam ∈ spectrum ℂ (blockEntry s hsum T i i),
        ∀ mu ∈ spectrum ℂ (blockEntry s hsum T j j), δ < ‖lam - mu‖) ∧
      (∀ i : Fin r, 1 < s i →
        ∀ u : Fin (s i), ∃ v : Fin (s i), v ≠ u ∧
          ‖blockEntry s hsum T i i u u - blockEntry s hsum T i i v v‖ ≤ δ) ∧
      ∃! F : Matrix (Fin d) (Fin d) ℂ,
        IsBlockUpperTriangular s hsum F ∧
        (∀ i : Fin r,
          blockEntry s hsum F i i =
            hornerMatEval (seqSeriesCoeff a c n) (blockEntry s hsum T i i) n) ∧
        (∀ i j : Fin r, i < j →
          blockEntry s hsum T i i * blockEntry s hsum F i j -
              blockEntry s hsum F i j * blockEntry s hsum T j j =
            blockEntry s hsum F i i * blockEntry s hsum T i j -
              blockEntry s hsum T i j * blockEntry s hsum F j j +
              ∑ k ∈ Finset.Ioo i j,
                (blockEntry s hsum F i k * blockEntry s hsum T k j -
                  blockEntry s hsum T i k * blockEntry s hsum F k j)) ∧
        Q * F * Qᴴ =
          ∑ k ∈ Finset.range (n + 1),
            (c n k • (1 : Matrix (Fin d) (Fin d) ℂ)) *
              partialSum (fun j ↦ a j • X ^ j) k := by
  obtain ⟨r, s, hsum, Q, hQ, T, hT_tri, hX_T, hs_pos, hdisj, hcond1, hcond2⟩ :=
    exists_schur_clustered_partition X hδ
  let p : ℂ[X] := seqTransformPoly a c n
  let G : Matrix (Fin d) (Fin d) ℂ := Polynomial.aeval T p
  have hT_blk : IsBlockUpperTriangular s hsum T :=
    isBlockUpperTriangular_of_isUpperTriangular s hsum hT_tri
  have hG_blk : IsBlockUpperTriangular s hsum G := isBlockUpperTriangular_aeval s hsum hT_tri p
  have hG_diag : ∀ i : Fin r,
      blockEntry s hsum G i i =
        hornerMatEval (seqSeriesCoeff a c n) (blockEntry s hsum T i i) n := by
    intro i
    rw [blockEntry_aeval_diag s hsum hT_tri p i, aeval_seqTransformPoly_eq_horner]
  have hG_sylv : ∀ i j : Fin r, i < j →
      blockEntry s hsum T i i * blockEntry s hsum G i j -
          blockEntry s hsum G i j * blockEntry s hsum T j j =
        blockEntry s hsum G i i * blockEntry s hsum T i j -
          blockEntry s hsum T i j * blockEntry s hsum G j j +
          ∑ k ∈ Finset.Ioo i j,
            (blockEntry s hsum G i k * blockEntry s hsum T k j -
              blockEntry s hsum T i k * blockEntry s hsum G k j) :=
    fun i j hij ↦ parlett_recurrence s hsum T G hT_blk hG_blk (commute_aeval_self T p) hij
  have hQGQ : Q * G * Qᴴ =
      ∑ k ∈ Finset.range (n + 1),
        (c n k • (1 : Matrix (Fin d) (Fin d) ℂ)) *
          partialSum (fun j ↦ a j • X ^ j) k := by
    rw [← aeval_eq_conj_unitary hQ T p, ← hX_T, aeval_seqTransformPoly_eq_seqTransform]
  refine ⟨r, s, hsum, Q, hQ, T, hT_tri, hX_T, hs_pos, hcond1, hcond2,
    G, ⟨hG_blk, hG_diag, hG_sylv, hQGQ⟩, ?_⟩
  rintro F ⟨hF_blk, hF_diag, hF_sylv, _⟩
  refine parlett_eq_aeval_of_sylvester s hsum T F p hT_tri hF_blk hdisj ?_ hF_sylv
  intro i
  rw [hF_diag i, aeval_seqTransformPoly_eq_horner]

end SchurParlett

end Papers.arxiv_2405_19713
