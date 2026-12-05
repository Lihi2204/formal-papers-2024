module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew N. Glaudell, Neil J. Ross, John van
   de Wetering, Lia Yeh, "Exact Synthesis of Multiqutrit Clifford-Cyclotomic Circuits",
   arXiv:2405.08136, https://arxiv.org/abs/2405.08136, DOI: https://doi.org/10.4204/EPTCS.406.2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08136.RingsAndGroups

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generators for `U_n(ℤ[1/3, ω])` and Worst-Case Generator Complexity

This module formalizes Section 3 (`sec:generators`) and Lemma 6.1 (`lem:complexitybase`) of
Glaudell, Ross, van de Wetering, and Yeh, *Exact Synthesis of Multiqutrit Clifford-Cyclotomic
Circuits* (`arXiv:2405.08136`).

## Main definitions

* `matNegOne`, `matOmega`, `matSwap`, `matHadamard`: the primitive 1-, 2-, and 3-dimensional
  matrices `(-1)`, `(ω)`, `X`, and `H` (`def:matrices`).
* `levelMatrix`: the `m`-level matrix `M_{[x_1, …, x_m]}` (`def:onetwolevel`).
* `genNegOne`, `genOmega`, `genSwap`, `genHadamard`, `genSet`: the generating subset `S_n`
  of `U_n(ℤ[1/3, ω])` (`def:generators`).
* `IsUnitVec`: unit-vector predicate `∑ j, (u j)† * u j = 1`.

## Main results

* `hadamard_reduction`: reducing a triple of `λ`-nondivisible entries in `ℤ[ω]` to `λ`-divisible
  entries via `H`, `(ω)`, and `(-1)` (`lem:hadamardreduction`).
* `unit_vec_lde_zero`: a unit vector over `ℤ[1/3, ω]` with `lde = 0` has the form `±ω^x |j⟩`
  (`lem:base`).
* `lde_reduction_step`: any unit vector with `lde > 0` has its `lde` strictly lowered by a product
  of generators in `S_n` (`lem:step`).
* `column_reduction`: any unit vector over `ℤ[1/3, ω]` can be mapped to `|j⟩` by elements of `S_n`
  (`lem:column`).
* `memUnitaryCyclotomic_iff_genSet_prod`: `U ∈ U_n(ℤ[1/3, ω])` iff `U` is a product of elements
  of `S_n` (`prop:generation`).
* `complexity_base`: the synthesis algorithm of `prop:generation` expresses `U ∈ U_m(ℤ[1/3, ω])`
  with `ℓ = lde(U)` as a product of at most `8 * 2^m * ℓ + 4 * m` elements of `S_m` (hence
  `≤ 12 * 2^m * ℓ` when `1 ≤ ℓ`, `lem:complexitybase`).
-/

public section

namespace Papers.arxiv_2405_08136

open Matrix
open scoped BigOperators

/-! ### Section 3: Primitive Matrices and `m`-Level Matrices (`def:matrices`, `def:onetwolevel`) -/

/-- Definition 3.1 (`def:matrices`): the 1×1 matrix `(-1) = [-1]`. -/
@[expose] def matNegOne : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ -1

/-- Definition 3.1 (`def:matrices`): the 1×1 matrix `(ω) = [ω]`. -/
@[expose] noncomputable def matOmega : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ omega 1

/-- Definition 3.1 (`def:matrices`): the 2×2 swap matrix `X = [[0, 1], [1, 0]]`. -/
@[expose] def matSwap : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Entrywise formula for `matSwap`. -/
theorem matSwap_apply (i j : Fin 2) : matSwap i j = if i = j then 0 else 1 := rfl

/-- Definition 3.1 (`def:matrices`): the 3×3 qutrit Hadamard matrix
`H = (-ω^2 / λ) [[1, 1, 1], [1, ω, ω^2], [1, ω^2, ω]]`. -/
@[expose] noncomputable def matHadamard : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ (-omega 1 ^ 2 / lam) * omega 1 ^ (i.1 * j.1)

/-- Entrywise formula for `matHadamard`. -/
theorem matHadamard_apply (i j : Fin 3) :
    matHadamard i j = (-omega 1 ^ 2 / lam) * omega 1 ^ (i.1 * j.1) := rfl

/-- `matNegOne` is unitary. -/
theorem matNegOne_mem_unitaryGroup : matNegOne ∈ Matrix.unitaryGroup (Fin 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']; ext i j; fin_cases i; fin_cases j
  simp [matNegOne, Matrix.mul_apply, star_eq_conjTranspose]

/-- `matOmega` is unitary. -/
theorem matOmega_mem_unitaryGroup : matOmega ∈ Matrix.unitaryGroup (Fin 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']; ext i j; fin_cases i; fin_cases j
  simp only [star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
    matOmega, Matrix.of_apply, Complex.star_def, conj_omega_one, Matrix.one_apply, ↓reduceIte]
  rw [← pow_succ, omega_one_pow_three]

/-- `matSwap` is unitary. -/
theorem matSwap_mem_unitaryGroup : matSwap ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']; ext i j; fin_cases i <;> fin_cases j <;>
    simp [matSwap, Matrix.mul_apply, star_eq_conjTranspose]

/-- `matHadamard` is unitary. -/
theorem matHadamard_mem_unitaryGroup : matHadamard ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have h1 := one_add_omega_add_omega_sq; have h3 := omega_one_pow_three
  have hlam := conj_lam_mul_lam
  have hpref : starRingEnd ℂ (-omega 1 ^ 2 / lam) * (-omega 1 ^ 2 / lam) = (1 / 3 : ℂ) := by
    rw [map_div₀, map_neg, map_pow, conj_omega_one]
    have hcl : starRingEnd ℂ lam ≠ 0 := fun h ↦ by rw [h, zero_mul] at hlam; norm_num at hlam
    field_simp [lam_ne_zero, hcl]
    linear_combination -hlam + 3 * (omega 1 ^ 3 + 1) * h3
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [star_eq_conjTranspose, Matrix.conjTranspose_apply, matHadamard, Matrix.of_apply,
    Complex.star_def, map_mul, map_pow, conj_omega_one]
  have hfac : ∀ a b : ℂ, starRingEnd ℂ (-omega 1 ^ 2 / lam) * a * ((-omega 1 ^ 2 / lam) * b) =
      (1 / 3 : ℂ) * (a * b) := fun a b ↦ by linear_combination (a * b) * hpref
  simp_rw [hfac, ← mul_add]
  have hmp : ∀ a b : ℕ, (omega 1 ^ 2) ^ a * omega 1 ^ b = omega 1 ^ ((2 * a + b) % 3) :=
    fun a b ↦ by
      rw [← pow_mul, ← pow_add]
      conv_lhs => rw [← Nat.div_add_mod (2 * a + b) 3, pow_add, pow_mul, h3, one_pow, one_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte, Matrix.one_apply, hmp] <;>
    first | (norm_num; done) | (norm_num; linear_combination h1)

/-- `matHadamard` has `λ`-denominator exponent `1`. -/
theorem isMatDenomExp_matHadamard : IsMatDenomExp 1 matHadamard 1 := by
  rw [isMatDenomExp_iff]
  intro i j
  rw [isDenomExp_iff_mul_mem, pow_one, matHadamard, Matrix.of_apply]
  rw [show lam * (-omega 1 ^ 2 / lam * omega 1 ^ (i.1 * j.1)) =
    -omega 1 ^ 2 * omega 1 ^ (i.1 * j.1) by field_simp [lam_ne_zero]]
  exact mul_mem (neg_mem (pow_mem (omega_mem_cyclotomicInt 1) 2))
    (pow_mem (omega_mem_cyclotomicInt 1) _)

/-- Entries of `matNegOne` lie in `ℤ[ω]`. -/
theorem matNegOne_mem_cyclotomicInt (i j : Fin 1) : matNegOne i j ∈ cyclotomicInt 1 :=
  neg_mem (one_mem _)

/-- Entries of `matOmega` lie in `ℤ[ω]`. -/
theorem matOmega_mem_cyclotomicInt (i j : Fin 1) : matOmega i j ∈ cyclotomicInt 1 :=
  omega_mem_cyclotomicInt 1

/-- Entries of `matSwap` lie in `ℤ[ω]`. -/
theorem matSwap_mem_cyclotomicInt (i j : Fin 2) : matSwap i j ∈ cyclotomicInt 1 := by
  by_cases h : i = j <;> simp [matSwap, h]

/-- Entries of `matHadamard` lie in `ℤ[1/3, ω]`. -/
theorem matHadamard_mem_localizedCyclotomic (i j : Fin 3) :
    matHadamard i j ∈ localizedCyclotomic 1 := by
  obtain ⟨u, hu, heq⟩ := isDenomExp_iff.mp (isMatDenomExp_iff.mp isMatDenomExp_matHadamard i j)
  exact (mem_localizedCyclotomic_iff_lam le_rfl).mpr ⟨u, hu, 1, heq⟩

/-- Definition 3.2 (`def:onetwolevel`): given an `m × m` matrix `M` and strictly increasing
indices `x : Fin m ↪o Fin n` (encoding `0 ≤ x_1 < ⋯ < x_m ≤ n - 1`), `levelMatrix M x` is
the `n × n` `m`-level matrix `M_{[x_1, …, x_m]}`. -/
noncomputable def levelMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (x : Fin m ↪o Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    if hi : ∃ a, x a = i then
      if hj : ∃ b, x b = j then M hi.choose hj.choose else 0
    else if i = j then 1 else 0

/-- Evaluation of `levelMatrix M x` on indices `(x a, x b)` in the range of `x`. -/
theorem levelMatrix_apply_range {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (x : Fin m ↪o Fin n) (a b : Fin m) :
    levelMatrix M x (x a) (x b) = M a b := by
  have hi : ∃ a', x a' = x a := ⟨a, rfl⟩
  have hj : ∃ b', x b' = x b := ⟨b, rfl⟩
  simp only [levelMatrix, Matrix.of_apply, hi, hj, dite_true]
  rw [x.injective hi.choose_spec, x.injective hj.choose_spec]

/-- Evaluation of `levelMatrix M x` when the row index is outside `Set.range x`. -/
theorem levelMatrix_apply_of_not_mem_left {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (x : Fin m ↪o Fin n) {i : Fin n} (hi : i ∉ Set.range x) (j : Fin n) :
    levelMatrix M x i j = if i = j then 1 else 0 := by
  have hni : ¬ ∃ a, x a = i := hi
  simp [levelMatrix, hni]

/-- Evaluation of `levelMatrix M x` when the column index is outside `Set.range x`. -/
theorem levelMatrix_apply_of_not_mem_right {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (x : Fin m ↪o Fin n) (i : Fin n) {j : Fin n} (hj : j ∉ Set.range x) :
    levelMatrix M x i j = if i = j then 1 else 0 := by
  have hnj : ¬ ∃ b, x b = j := hj
  by_cases hi : ∃ a, x a = i
  · have hne : i ≠ j := by rintro rfl; exact hj hi
    simp [levelMatrix, hi, hnj, hne]
  · simp [levelMatrix, hi]

/-- Action of `levelMatrix M x` on a vector at index `x a`. -/
theorem levelMatrix_mulVec_range {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (x : Fin m ↪o Fin n) (v : Fin n → ℂ) (a : Fin m) :
    (levelMatrix M x *ᵥ v) (x a) = ∑ b : Fin m, M a b * v (x b) := by
  rw [Matrix.mulVec, dotProduct]
  have hsub : (∑ j : Fin n, levelMatrix M x (x a) j * v j) =
      ∑ j ∈ Finset.univ.image x, levelMatrix M x (x a) j * v j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    have hnot : j ∉ Set.range x := fun ⟨b, hb⟩ ↦
      hj (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩)
    rw [levelMatrix_apply_of_not_mem_right M x (x a) hnot]
    simp [show x a ≠ j from fun h ↦ hnot ⟨a, h⟩]
  rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ x.injective h)]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [levelMatrix_apply_range]

/-- Action of `levelMatrix M x` on a vector at an index outside `Set.range x`. -/
theorem levelMatrix_mulVec_of_not_mem {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (x : Fin m ↪o Fin n) (v : Fin n → ℂ) {i : Fin n} (hi : i ∉ Set.range x) :
    (levelMatrix M x *ᵥ v) i = v i := by
  rw [Matrix.mulVec, dotProduct]
  simp_rw [levelMatrix_apply_of_not_mem_left M x hi]
  simp

/-- `levelMatrix 1 x = 1`. -/
theorem levelMatrix_one {m n : ℕ} (x : Fin m ↪o Fin n) :
    levelMatrix (1 : Matrix (Fin m) (Fin m) ℂ) x = 1 := by
  ext i j
  by_cases hi : i ∈ Set.range x
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : j ∈ Set.range x
    · obtain ⟨b, rfl⟩ := hj
      rw [levelMatrix_apply_range]; simp [Matrix.one_apply, x.injective.eq_iff]
    · rw [levelMatrix_apply_of_not_mem_right _ _ _ hj]; simp [Matrix.one_apply]
  · rw [levelMatrix_apply_of_not_mem_left _ _ hi]; simp [Matrix.one_apply]

/-- `levelMatrix` preserves matrix multiplication. -/
theorem levelMatrix_mul {m n : ℕ} (M N : Matrix (Fin m) (Fin m) ℂ) (x : Fin m ↪o Fin n) :
    levelMatrix (M * N) x = levelMatrix M x * levelMatrix N x := by
  ext i j
  by_cases hi : i ∈ Set.range x
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : j ∈ Set.range x
    · obtain ⟨b, rfl⟩ := hj
      rw [levelMatrix_apply_range, Matrix.mul_apply, Matrix.mul_apply]
      have hsub : (∑ k : Fin n, levelMatrix M x (x a) k * levelMatrix N x k (x b)) =
          ∑ k ∈ Finset.univ.image x, levelMatrix M x (x a) k * levelMatrix N x k (x b) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
        have hnot : k ∉ Set.range x := fun ⟨c, hc⟩ ↦
          hk (Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩)
        rw [levelMatrix_apply_of_not_mem_right _ _ _ hnot]
        simp [show x a ≠ k from fun h ↦ hnot ⟨a, h⟩]
      rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ x.injective h)]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [levelMatrix_apply_range, levelMatrix_apply_range]
    · rw [levelMatrix_apply_of_not_mem_right _ _ _ hj, Matrix.mul_apply]
      have hne : x a ≠ j := fun h ↦ hj ⟨a, h⟩
      simp only [hne, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k ∈ Set.range x
      · rw [levelMatrix_apply_of_not_mem_right _ _ _ hj]
        simp [show k ≠ j from fun h ↦ hj (h ▸ hk)]
      · rw [levelMatrix_apply_of_not_mem_right _ _ _ hk]
        simp [show x a ≠ k from fun h ↦ hk ⟨a, h⟩]
  · rw [levelMatrix_apply_of_not_mem_left _ _ hi, Matrix.mul_apply]
    simp_rw [levelMatrix_apply_of_not_mem_left _ _ hi]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [levelMatrix_apply_of_not_mem_left _ _ hi]

/-- `levelMatrix` commutes with conjugate transpose. -/
theorem levelMatrix_conjTranspose {m n : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (x : Fin m ↪o Fin n) :
    (levelMatrix M x)ᴴ = levelMatrix Mᴴ x := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases hi : i ∈ Set.range x
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : j ∈ Set.range x
    · obtain ⟨b, rfl⟩ := hj
      rw [levelMatrix_apply_range, levelMatrix_apply_range, Matrix.conjTranspose_apply]
    · rw [levelMatrix_apply_of_not_mem_left _ _ hj, levelMatrix_apply_of_not_mem_right _ _ _ hj]
      have h : j ≠ x a := fun heq ↦ hj ⟨a, heq.symm⟩
      simp [h, Ne.symm h]
  · rw [levelMatrix_apply_of_not_mem_right _ _ _ hi, levelMatrix_apply_of_not_mem_left _ _ hi]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]

/-- `levelMatrix` preserves unitarity. -/
theorem levelMatrix_mem_unitaryGroup {m n : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin m) ℂ) (x : Fin m ↪o Fin n) :
    levelMatrix M x ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hM ⊢
  rw [star_eq_conjTranspose, levelMatrix_conjTranspose, ← levelMatrix_mul, ← star_eq_conjTranspose,
    hM, levelMatrix_one]

/-- `levelMatrix` preserves entrywise membership in `localizedCyclotomic k`. -/
theorem levelMatrix_mem_localizedCyclotomic {m n k : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : ∀ a b, M a b ∈ localizedCyclotomic k) (x : Fin m ↪o Fin n) :
    ∀ i j, levelMatrix M x i j ∈ localizedCyclotomic k := by
  intro i j
  by_cases hi : i ∈ Set.range x
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : j ∈ Set.range x
    · obtain ⟨b, rfl⟩ := hj; rw [levelMatrix_apply_range]; exact hM a b
    · rw [levelMatrix_apply_of_not_mem_right _ _ _ hj]; split_ifs <;> simp
  · rw [levelMatrix_apply_of_not_mem_left _ _ hi]; split_ifs <;> simp

/-- Order embedding of `Fin 1` into `Fin n` picking index `x`. -/
@[expose] def emb1 {n : ℕ} (x : Fin n) : Fin 1 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun _ ↦ x) fun a b hab ↦ by omega

/-- Order embedding of `Fin 2` into `Fin n` picking `x < y`. -/
@[expose] def emb2 {n : ℕ} (x y : Fin n) (hxy : x < y) : Fin 2 ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i ↦ if i.1 = 0 then x else y) fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all

/-- Evaluation of `emb2`. -/
theorem emb2_apply {n : ℕ} (x y : Fin n) (hxy : x < y) (i : Fin 2) :
    emb2 x y hxy i = if i.1 = 0 then x else y := rfl

/-- Order embedding of `Fin 3` into `Fin n` picking `x < y < z`. -/
@[expose] def emb3 {n : ℕ} (x y z : Fin n) (hxy : x < y) (hyz : y < z) : Fin 3 ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun i ↦ if i.1 = 0 then x else if i.1 = 1 then y else z) fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [lt_trans hxy hyz]

/-- Evaluation of `emb3`. -/
theorem emb3_apply {n : ℕ} (x y z : Fin n) (hxy : x < y) (hyz : y < z) (i : Fin 3) :
    emb3 x y z hxy hyz i = if i.1 = 0 then x else if i.1 = 1 then y else z := rfl

/-- The 1-level generator `(-1)_{[x]}`. -/
@[expose] noncomputable def genNegOne {n : ℕ} (x : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  levelMatrix matNegOne (emb1 x)

/-- Level-matrix form of `genNegOne`. -/
theorem genNegOne_eq_levelMatrix {n : ℕ} (x : Fin n) :
    genNegOne x = levelMatrix (Matrix.of fun _ _ ↦ (-1 : ℂ)) (emb1 x) := rfl

/-- The 1-level generator `(ω)_{[x]}`. -/
@[expose] noncomputable def genOmega {n : ℕ} (x : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  levelMatrix matOmega (emb1 x)

/-- Level-matrix form of `genOmega`. -/
theorem genOmega_eq_levelMatrix {n : ℕ} (x : Fin n) :
    genOmega x = levelMatrix (Matrix.of fun _ _ ↦ omega 1) (emb1 x) := rfl

/-- The 2-level generator `X_{[x, y]}` for `x < y`. -/
@[expose] noncomputable def genSwap {n : ℕ} (x y : Fin n) (hxy : x < y) :
    Matrix (Fin n) (Fin n) ℂ :=
  levelMatrix matSwap (emb2 x y hxy)

/-- Level-matrix form of `genSwap`. -/
theorem genSwap_eq_levelMatrix {n : ℕ} (x y : Fin n) (hxy : x < y) :
    genSwap x y hxy = levelMatrix matSwap (emb2 x y hxy) := rfl

/-- The 3-level generator `H_{[x, y, z]}` for `x < y < z`. -/
@[expose] noncomputable def genHadamard {n : ℕ} (x y z : Fin n) (hxy : x < y) (hyz : y < z) :
    Matrix (Fin n) (Fin n) ℂ :=
  levelMatrix matHadamard (emb3 x y z hxy hyz)

/-- Level-matrix form of `genHadamard`. -/
theorem genHadamard_eq_levelMatrix {n : ℕ} (x y z : Fin n) (hxy : x < y) (hyz : y < z) :
    genHadamard x y z hxy hyz = levelMatrix matHadamard (emb3 x y z hxy hyz) := rfl

/-- Definition 3.3 (`def:generators`): the generating subset
`S_n = { (-1)_{[x]}, (ω)_{[x]}, X_{[x, y]}, H_{[x, y, z]} }` of `U_n(ℤ[1/3, ω])`. -/
@[expose] def genSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  { G | (∃ x : Fin n, G = genNegOne x) ∨
        (∃ x : Fin n, G = genOmega x) ∨
        (∃ (x y : Fin n) (hxy : x < y), G = genSwap x y hxy) ∨
        (∃ (x y z : Fin n) (hxy : x < y) (hyz : y < z), G = genHadamard x y z hxy hyz) }

/-- Characterization of membership in `genSet n`. -/
theorem mem_genSet_iff {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ} :
    G ∈ genSet n ↔
      (∃ x : Fin n, G = genNegOne x) ∨
      (∃ x : Fin n, G = genOmega x) ∨
      (∃ (x y : Fin n) (hxy : x < y), G = genSwap x y hxy) ∨
      (∃ (x y z : Fin n) (hxy : x < y) (hyz : y < z), G = genHadamard x y z hxy hyz) :=
  Iff.rfl

/-- Every element of `S_n` belongs to `U_n(ℤ[1/3, ω])`. -/
theorem memUnitaryCyclotomic_of_mem_genSet {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G ∈ genSet n) : MemUnitaryCyclotomic n 1 G := by
  rw [memUnitaryCyclotomic_iff_and]
  rcases hG with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, y, hxy, rfl⟩ | ⟨x, y, z, hxy, hyz, rfl⟩
  · exact ⟨levelMatrix_mem_unitaryGroup matNegOne_mem_unitaryGroup _,
      levelMatrix_mem_localizedCyclotomic
        (fun a b ↦ cyclotomicInt_le_localizedCyclotomic 1 (matNegOne_mem_cyclotomicInt a b)) _⟩
  · exact ⟨levelMatrix_mem_unitaryGroup matOmega_mem_unitaryGroup _,
      levelMatrix_mem_localizedCyclotomic
        (fun a b ↦ cyclotomicInt_le_localizedCyclotomic 1 (matOmega_mem_cyclotomicInt a b)) _⟩
  · exact ⟨levelMatrix_mem_unitaryGroup matSwap_mem_unitaryGroup _,
      levelMatrix_mem_localizedCyclotomic
        (fun a b ↦ cyclotomicInt_le_localizedCyclotomic 1 (matSwap_mem_cyclotomicInt a b)) _⟩
  · exact ⟨levelMatrix_mem_unitaryGroup matHadamard_mem_unitaryGroup _,
      levelMatrix_mem_localizedCyclotomic matHadamard_mem_localizedCyclotomic _⟩

/-- Action of `genNegOne x` on a vector `v`. -/
theorem genNegOne_mulVec {n : ℕ} (x : Fin n) (v : Fin n → ℂ) (i : Fin n) :
    (genNegOne x *ᵥ v) i = if i = x then -v x else v i := by
  by_cases hi : i = x
  · subst hi; simpa [genNegOne, matNegOne, show emb1 i 0 = i from rfl, Fin.sum_univ_one] using
      levelMatrix_mulVec_range matNegOne (emb1 i) v 0
  · simp only [hi, ↓reduceIte]
    exact levelMatrix_mulVec_of_not_mem matNegOne (emb1 x) v fun ⟨_, ha⟩ ↦ hi ha.symm

/-- Action of `genOmega x` on a vector `v`. -/
theorem genOmega_mulVec {n : ℕ} (x : Fin n) (v : Fin n → ℂ) (i : Fin n) :
    (genOmega x *ᵥ v) i = if i = x then omega 1 * v x else v i := by
  by_cases hi : i = x
  · subst hi; simpa [genOmega, matOmega, show emb1 i 0 = i from rfl, Fin.sum_univ_one] using
      levelMatrix_mulVec_range matOmega (emb1 i) v 0
  · simp only [hi, ↓reduceIte]
    exact levelMatrix_mulVec_of_not_mem matOmega (emb1 x) v fun ⟨_, ha⟩ ↦ hi ha.symm

/-- Action of a power of `genOmega x` on a vector `v`. -/
theorem genOmega_pow_mulVec {n : ℕ} (x : Fin n) (m : ℕ) (v : Fin n → ℂ) (i : Fin n) :
    (genOmega x ^ m *ᵥ v) i = if i = x then omega 1 ^ m * v x else v i := by
  induction m with
  | zero => by_cases h : i = x <;> simp [h]
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, genOmega_mulVec]
    by_cases h : i = x
    · subst h; simp only [↓reduceIte, ih, pow_succ', mul_assoc]
    · simp only [h, ↓reduceIte, ih]

/-- Action of a power of `genNegOne x` on a vector `v`. -/
theorem genNegOne_pow_mulVec {n : ℕ} (x : Fin n) (m : ℕ) (v : Fin n → ℂ) (i : Fin n) :
    (genNegOne x ^ m *ᵥ v) i = if i = x then (-1 : ℂ) ^ m * v x else v i := by
  induction m with
  | zero => by_cases h : i = x <;> simp [h]
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, genNegOne_mulVec]
    by_cases h : i = x
    · subst h; simp only [↓reduceIte, ih, pow_succ']; ring
    · simp only [h, ↓reduceIte, ih]

/-- Action of `genSwap x y hxy` on a vector `v`. -/
theorem genSwap_mulVec {n : ℕ} (x y : Fin n) (hxy : x < y) (v : Fin n → ℂ) (i : Fin n) :
    (genSwap x y hxy *ᵥ v) i = if i = x then v y else if i = y then v x else v i := by
  by_cases hix : i = x
  · subst hix; simpa [genSwap, emb2, matSwap, Fin.sum_univ_two] using
      levelMatrix_mulVec_range matSwap (emb2 i y hxy) v 0
  · by_cases hiy : i = y
    · subst hiy; simpa [genSwap, emb2, matSwap, Fin.sum_univ_two, hix] using
        levelMatrix_mulVec_range matSwap (emb2 x i hxy) v 1
    · simp only [hix, hiy, ↓reduceIte]
      exact levelMatrix_mulVec_of_not_mem matSwap (emb2 x y hxy) v fun ⟨a, ha⟩ ↦ by
        fin_cases a <;> first | exact hix ha.symm | exact hiy ha.symm

/-- Action of `genHadamard x y z hxy hyz` on a vector `v` at `x`. -/
theorem genHadamard_mulVec_x {n : ℕ} (x y z : Fin n) (hxy : x < y) (hyz : y < z)
    (v : Fin n → ℂ) :
    (genHadamard x y z hxy hyz *ᵥ v) x = (-omega 1 ^ 2 / lam) * (v x + v y + v z) := by
  have h := levelMatrix_mulVec_range matHadamard (emb3 x y z hxy hyz) v 0
  simp only [Fin.sum_univ_three, emb3_apply, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
    Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at h
  rw [genHadamard, h]
  simp only [matHadamard, Matrix.of_apply, Fin.val_zero, zero_mul, pow_zero, mul_one]; ring

/-- Action of `genHadamard x y z hxy hyz` on a vector `v` at `y`. -/
theorem genHadamard_mulVec_y {n : ℕ} (x y z : Fin n) (hxy : x < y) (hyz : y < z)
    (v : Fin n → ℂ) :
    (genHadamard x y z hxy hyz *ᵥ v) y =
      (-omega 1 ^ 2 / lam) * (v x + omega 1 * v y + omega 1 ^ 2 * v z) := by
  have h := levelMatrix_mulVec_range matHadamard (emb3 x y z hxy hyz) v 1
  simp only [Fin.sum_univ_three, emb3_apply, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
    Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at h
  rw [genHadamard, h]
  simp only [matHadamard, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero,
    pow_zero, mul_one, one_mul, pow_one]; ring

/-- Action of `genHadamard x y z hxy hyz` on a vector `v` at `z`. -/
theorem genHadamard_mulVec_z {n : ℕ} (x y z : Fin n) (hxy : x < y) (hyz : y < z)
    (v : Fin n → ℂ) :
    (genHadamard x y z hxy hyz *ᵥ v) z =
      (-omega 1 ^ 2 / lam) * (v x + omega 1 ^ 2 * v y + omega 1 * v z) := by
  have h := levelMatrix_mulVec_range matHadamard (emb3 x y z hxy hyz) v 2
  simp only [Fin.sum_univ_three, emb3_apply, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
    Nat.one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at h
  have h4 : omega 1 ^ 4 = omega 1 := by linear_combination omega 1 * omega_one_pow_three
  rw [genHadamard, h]
  simp only [matHadamard, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero,
    pow_zero, mul_one]
  rw [h4]; ring

/-- Action of `genHadamard x y z hxy hyz` off `{x, y, z}`. -/
theorem genHadamard_mulVec_other {n : ℕ} (x y z : Fin n) (hxy : x < y) (hyz : y < z)
    (v : Fin n → ℂ) {i : Fin n} (hix : i ≠ x) (hiy : i ≠ y) (hiz : i ≠ z) :
    (genHadamard x y z hxy hyz *ᵥ v) i = v i :=
  levelMatrix_mulVec_of_not_mem matHadamard (emb3 x y z hxy hyz) v fun ⟨a, ha⟩ ↦ by
    fin_cases a <;> first | exact hix ha.symm | exact hiy ha.symm | exact hiz ha.symm

/-! ### Lemma 3.4 (`lem:hadamardreduction`): Hadamard Reduction on Triples -/

private theorem hadamard_div_lam_of_mod_three (s : cyclotomicInt 1)
    (hs : RingModEq (3 : cyclotomicInt 1) s 0) :
    ∃ u' : cyclotomicInt 1,
      (-omega 1 ^ 2 / lam) * (s : ℂ) = (u' : ℂ) ∧ RingModEq lamInt u' 0 := by
  obtain ⟨r, hr⟩ := ringModEq_iff.mp hs
  rw [sub_zero] at hr
  have hs_eq : (s : ℂ) = (r : ℂ) * 3 := by rw [hr]; push_cast; rfl
  let u' : cyclotomicInt 1 := r * omegaInt * lamInt
  refine ⟨u', ?_, ringModEq_iff.mpr ⟨r * omegaInt, by simp [u']⟩⟩
  have h3 := three_eq_neg_lam_sq_mul_omega_sq
  have hw3 := omega_one_pow_three
  have hu'_val : (u' : ℂ) = (r : ℂ) * omega 1 * lam := by simp [u']
  rw [hu'_val, hs_eq, h3]
  calc (-omega 1 ^ 2 / lam) * ((r : ℂ) * -(lam ^ 2 * omega 1 ^ 2))
      = (r : ℂ) * (omega 1 ^ 3 * omega 1) * (lam ^ 2 / lam) := by ring
    _ = (r : ℂ) * omega 1 * lam := by
        rw [hw3, one_mul, sq, mul_div_cancel_right₀ _ lam_ne_zero]

/-- Lemma 3.4 (`lem:hadamardreduction`): for `u₀, u₁, u₂ ∈ ℤ[ω]` not congruent to `0` modulo `λ`,
there exist `x₀, x₁, x₂ ∈ {0, 1, 2}` and `y₀, y₁, y₂ ∈ {0, 1}` such that
`H (ω)_{[0]}^{x₀} (ω)_{[1]}^{x₁} (ω)_{[2]}^{x₂} (-1)_{[0]}^{y₀} (-1)_{[1]}^{y₁} (-1)_{[2]}^{y₂} u`
has all three entries in `ℤ[ω]` and congruent to `0` modulo `λ`. -/
theorem hadamard_reduction (u : Fin 3 → cyclotomicInt 1)
    (hu : ∀ j : Fin 3, ¬ RingModEq lamInt (u j) 0) :
    ∃ (x : Fin 3 → Fin 3) (y : Fin 3 → Fin 2) (u' : Fin 3 → cyclotomicInt 1),
      (matHadamard *
        (genOmega 0 ^ (x 0).1 * genOmega 1 ^ (x 1).1 * genOmega 2 ^ (x 2).1) *
        (genNegOne 0 ^ (y 0).1 * genNegOne 1 ^ (y 1).1 * genNegOne 2 ^ (y 2).1)) *ᵥ
        (fun j ↦ (u j : ℂ)) = (fun j ↦ (u' j : ℂ)) ∧
      ∀ j : Fin 3, RingModEq lamInt (u' j) 0 := by
  have hex : ∀ j : Fin 3, ∃ (xj : Fin 3) (yj : Fin 2),
      RingModEq (3 : cyclotomicInt 1)
        (omegaInt ^ xj.1 * (-1 : cyclotomicInt 1) ^ yj.1 * u j) 1 := by
    intro j
    obtain ⟨sj, zj, hzj⟩ := (not_mod_lam_zero_iff_mod_three (u j)).mp (hu j)
    let xj : Fin 3 := ⟨(3 - zj.1) % 3, Nat.mod_lt _ (by norm_num)⟩
    let yj : Fin 2 := if sj then 0 else 1
    refine ⟨xj, yj, ringModEq_iff.mpr ?_⟩
    obtain ⟨r, hr⟩ := ringModEq_iff.mp hzj
    refine ⟨omegaInt ^ xj.1 * (-1 : cyclotomicInt 1) ^ yj.1 * r, ?_⟩
    have hmul : omegaInt ^ xj.1 * (-1 : cyclotomicInt 1) ^ yj.1 *
        ((if sj then (1 : cyclotomicInt 1) else -1) * omegaInt ^ zj.1) = 1 := by
      have hpow : omegaInt ^ (xj.1 + zj.1) = 1 := by
        apply Subtype.ext
        obtain ⟨q, hq⟩ : 3 ∣ xj.1 + zj.1 := by have hz := zj.2; simp only [xj]; omega
        simp only [Subring.coe_pow, coe_omegaInt, OneMemClass.coe_one, hq, pow_mul,
          omega_one_pow_three, one_pow]
      have hsign :
          (-1 : cyclotomicInt 1) ^ yj.1 * (if sj then (1 : cyclotomicInt 1) else -1) = 1 := by
        cases sj <;> simp [yj]
      calc omegaInt ^ xj.1 * (-1 : cyclotomicInt 1) ^ yj.1 *
            ((if sj then (1 : cyclotomicInt 1) else -1) * omegaInt ^ zj.1)
          = omegaInt ^ (xj.1 + zj.1) *
              ((-1 : cyclotomicInt 1) ^ yj.1 * (if sj then (1 : cyclotomicInt 1) else -1)) := by
              rw [pow_add]; ring
        _ = 1 := by rw [hpow, hsign, mul_one]
    have hsub := congrArg (fun t ↦ omegaInt ^ xj.1 * (-1 : cyclotomicInt 1) ^ yj.1 * t) hr
    rw [mul_sub, hmul] at hsub
    rw [hsub]; ring
  choose x y hxy using hex
  let v : Fin 3 → cyclotomicInt 1 :=
    fun j ↦ omegaInt ^ (x j).1 * (-1 : cyclotomicInt 1) ^ (y j).1 * u j
  have hdiag_apply :
      ((genOmega 0 ^ (x 0).1 * genOmega 1 ^ (x 1).1 * genOmega 2 ^ (x 2).1) *
        (genNegOne 0 ^ (y 0).1 * genNegOne 1 ^ (y 1).1 * genNegOne 2 ^ (y 2).1)) *ᵥ
        (fun j : Fin 3 ↦ (u j : ℂ)) = (fun j ↦ (v j : ℂ)) := by
    ext j
    simp only [← Matrix.mulVec_mulVec, genOmega_pow_mulVec, genNegOne_pow_mulVec]
    fin_cases j <;> simp [v, mul_assoc]
  have hsum_om : (1 : cyclotomicInt 1) + omegaInt + omegaInt ^ 2 = 0 :=
    Subtype.ext (by simpa using one_add_omega_add_omega_sq)
  obtain ⟨r0, hr0⟩ := ringModEq_iff.mp (hxy 0)
  obtain ⟨r1, hr1⟩ := ringModEq_iff.mp (hxy 1)
  obtain ⟨r2, hr2⟩ := ringModEq_iff.mp (hxy 2)
  have h0 : v 0 = 1 + r0 * 3 := eq_add_of_sub_eq' (by simpa [add_comm] using hr0)
  have h1 : v 1 = 1 + r1 * 3 := eq_add_of_sub_eq' (by simpa [add_comm] using hr1)
  have h2 : v 2 = 1 + r2 * 3 := eq_add_of_sub_eq' (by simpa [add_comm] using hr2)
  have hs0 : RingModEq (3 : cyclotomicInt 1) (v 0 + v 1 + v 2) 0 :=
    ringModEq_iff.mpr ⟨r0 + r1 + r2 + 1, by rw [sub_zero, h0, h1, h2]; ring⟩
  have hs1 : RingModEq (3 : cyclotomicInt 1) (v 0 + omegaInt * v 1 + omegaInt ^ 2 * v 2) 0 :=
    ringModEq_iff.mpr ⟨r0 + omegaInt * r1 + omegaInt ^ 2 * r2, by
      rw [sub_zero, h0, h1, h2]; linear_combination hsum_om⟩
  have hs2 : RingModEq (3 : cyclotomicInt 1) (v 0 + omegaInt ^ 2 * v 1 + omegaInt * v 2) 0 :=
    ringModEq_iff.mpr ⟨r0 + omegaInt ^ 2 * r1 + omegaInt * r2, by
      rw [sub_zero, h0, h1, h2]; linear_combination hsum_om⟩
  obtain ⟨u'0, hu'0_eq, hu'0_mod⟩ := hadamard_div_lam_of_mod_three _ hs0
  obtain ⟨u'1, hu'1_eq, hu'1_mod⟩ := hadamard_div_lam_of_mod_three _ hs1
  obtain ⟨u'2, hu'2_eq, hu'2_mod⟩ := hadamard_div_lam_of_mod_three _ hs2
  let u' : Fin 3 → cyclotomicInt 1 := ![u'0, u'1, u'2]
  refine ⟨x, y, u', ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hdiag_apply]
    ext j
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h4 : omega 1 ^ 4 = omega 1 := by
      calc omega 1 ^ 4 = omega 1 ^ 3 * omega 1 := by ring
        _ = omega 1 := by rw [omega_one_pow_three, one_mul]
    fin_cases j
    · simp only [Fin.zero_eta, matHadamard, Matrix.of_apply, Fin.val_zero, zero_mul, pow_zero,
        mul_one, u', Matrix.cons_val_zero]
      rw [← hu'0_eq]; simp only [Subring.coe_add]; ring
    · simp only [Fin.mk_one, matHadamard, Matrix.of_apply, Fin.val_one, Fin.val_zero, mul_zero,
        pow_zero, mul_one, one_mul, pow_one, Fin.val_two, u', Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [← hu'1_eq]; simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, coe_omegaInt]
      ring
    · have hu2 : u' 2 = u'2 := rfl
      simp only [Fin.reduceFinMk, matHadamard, Matrix.of_apply, Fin.val_two, Fin.val_zero, mul_zero,
        pow_zero, mul_one, Fin.val_one]
      rw [hu2, h4, ← hu'2_eq]
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, coe_omegaInt]; ring
  · intro j; fin_cases j <;> assumption

/-! ### Lemma 3.5 (`lem:base`): Unit Vectors of Least Denominator Exponent 0 -/

/-- A vector `u : Fin n → ℂ` is a unit vector iff `∑ j, (u j)† * u j = 1`. -/
def IsUnitVec {n : ℕ} (u : Fin n → ℂ) : Prop :=
  ∑ j : Fin n, starRingEnd ℂ (u j) * u j = 1

/-- Characterization of `IsUnitVec`. -/
theorem isUnitVec_iff {n : ℕ} {u : Fin n → ℂ} :
    IsUnitVec u ↔ ∑ j : Fin n, starRingEnd ℂ (u j) * u j = 1 :=
  Iff.rfl

/-- Unitary matrices preserve `IsUnitVec`. -/
theorem IsUnitVec.mulVec {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) {u : Fin n → ℂ} (hu : IsUnitVec u) :
    IsUnitVec (U *ᵥ u) := by
  rw [IsUnitVec] at hu ⊢
  have hstar : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using hU.1
  calc ∑ i : Fin n, starRingEnd ℂ ((U *ᵥ u) i) * (U *ᵥ u) i
      = ∑ i : Fin n, (∑ j : Fin n, starRingEnd ℂ (U i j) * starRingEnd ℂ (u j)) *
          (∑ k : Fin n, U i k * u k) :=
        Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    _ = ∑ j : Fin n, ∑ k : Fin n, (∑ i : Fin n, Uᴴ j i * U i k) * (starRingEnd ℂ (u j) * u k) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [Matrix.conjTranspose_apply, Complex.star_def]; ring
    _ = ∑ j : Fin n, ∑ k : Fin n, (1 : Matrix (Fin n) (Fin n) ℂ) j k *
          (starRingEnd ℂ (u j) * u k) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          rw [← Matrix.mul_apply, hstar]
    _ = ∑ j : Fin n, starRingEnd ℂ (u j) * u j :=
        Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.one_apply]
    _ = 1 := hu

/-- Columns of a unitary matrix are unit vectors. -/
theorem isUnitVec_col_of_mem_unitaryGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (j : Fin n) :
    IsUnitVec (fun i ↦ U i j) := by
  have h := congrFun (congrFun hU.1 j) j
  simpa [IsUnitVec, Matrix.mul_apply, star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.one_apply] using h

private theorem norm_int_eq_zero_iff {a b : ℤ} :
    a ^ 2 - a * b + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hb : b = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b])
    subst hb
    exact ⟨sq_eq_zero_iff.mp (by nlinarith), rfl⟩
  · rintro ⟨rfl, rfl⟩; norm_num

private theorem norm_int_eq_one_cases {a b : ℤ} (h : a ^ 2 - a * b + b ^ 2 = 1) :
    ∃ (s : Bool) (x : Fin 3),
      (a : ℂ) + (b : ℂ) * omega 1 = (if s then (1 : ℂ) else -1) * omega 1 ^ x.1 := by
  have hb_cases : b = -1 ∨ b = 0 ∨ b = 1 := by
    have : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg (2 * a - b)]
    omega
  have h1 := one_add_omega_add_omega_sq
  rcases hb_cases with rfl | rfl | rfl
  · rcases mul_eq_zero.mp (show a * (a + 1) = 0 by linarith) with rfl | h'
    · exact ⟨false, ⟨1, by norm_num⟩, by simp⟩
    · have : a = -1 := by omega
      subst this; exact ⟨true, ⟨2, by norm_num⟩, by simp; linear_combination -h1⟩
  · rcases mul_eq_zero.mp (show (a - 1) * (a + 1) = 0 by linarith) with h' | h'
    · have : a = 1 := by omega
      subst this; exact ⟨true, ⟨0, by norm_num⟩, by simp⟩
    · have : a = -1 := by omega
      subst this; exact ⟨false, ⟨0, by norm_num⟩, by simp⟩
  · rcases mul_eq_zero.mp (show a * (a - 1) = 0 by linarith) with rfl | h'
    · exact ⟨true, ⟨1, by norm_num⟩, by simp⟩
    · have : a = 1 := by omega
      subst this; exact ⟨false, ⟨2, by norm_num⟩, by simp; linear_combination h1⟩

/-- Lemma 3.5 (`lem:base`): if `u ∈ ℤ[1/3, ω]^n` is a unit vector with `lde(u) = 0`, then
`u = ±ω^x |j⟩` for some `x ∈ {0, 1, 2}` and `j : Fin n`. -/
theorem unit_vec_lde_zero {n : ℕ} {u : Fin n → ℂ} (hu_mem : ∀ i, u i ∈ localizedCyclotomic 1)
    (hu_unit : IsUnitVec u) (hlde : vecLde 1 u = 0) :
    ∃ (s : Bool) (x : Fin 3) (j : Fin n),
      u = fun i ↦ if i = j then (if s then (1 : ℂ) else -1) * omega 1 ^ x.1 else 0 := by
  have hint : ∀ i, u i ∈ cyclotomicInt 1 := fun i ↦ by
    have h := isVecDenomExp_iff.mp (isVecDenomExp_vecLde le_rfl hu_mem) i
    rw [hlde, isDenomExp_iff_mul_mem, pow_zero, one_mul] at h; exact h
  let c : Fin n → ℤ × ℤ := fun i ↦ coordsOne ⟨u i, hint i⟩
  have hc : ∀ i, u i = ((c i).1 : ℂ) + ((c i).2 : ℂ) * omega 1 := fun i ↦
    coordsOne_spec ⟨u i, hint i⟩
  let N : Fin n → ℤ := fun i ↦ (c i).1 ^ 2 - (c i).1 * (c i).2 + (c i).2 ^ 2
  have hN_nonneg : ∀ i, 0 ≤ N i := fun i ↦ by
    nlinarith [sq_nonneg (2 * (c i).1 - (c i).2), sq_nonneg (c i).2]
  have hsum_int : (∑ i : Fin n, N i) = 1 := by
    have hC : ((∑ i : Fin n, N i : ℤ) : ℂ) = 1 := by
      rw [Int.cast_sum]
      calc (∑ i : Fin n, (N i : ℂ))
          = ∑ i : Fin n, starRingEnd ℂ (u i) * u i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hc i, norm_cyclotomicInt_one]
        _ = 1 := hu_unit
    exact_mod_cast hC
  have hex_pos : ∃ j : Fin n, N j ≠ 0 := by
    by_contra hall; push Not at hall; simp [hall] at hsum_int
  obtain ⟨j, hj_ne⟩ := hex_pos
  have hj_ge : 1 ≤ N j := by have := hN_nonneg j; omega
  have hrest_ge : 0 ≤ ∑ i ∈ Finset.univ.erase j, N i := Finset.sum_nonneg fun i _ ↦ hN_nonneg i
  have hsplit : N j + ∑ i ∈ Finset.univ.erase j, N i = 1 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ j)]; exact hsum_int
  have hj_eq : N j = 1 := by omega
  have hrest_eq : ∑ i ∈ Finset.univ.erase j, N i = 0 := by omega
  have hother : ∀ i : Fin n, i ≠ j → N i = 0 := fun i hij ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ hN_nonneg k)).mp hrest_eq i
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  obtain ⟨s, x, hsx⟩ := norm_int_eq_one_cases hj_eq
  refine ⟨s, x, j, ?_⟩
  ext i
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; rw [hc i, hsx]
  · simp only [hij, ↓reduceIte]
    rw [hc i]
    have ⟨ha, hb⟩ := norm_int_eq_zero_iff.mp (hother i hij)
    simp [ha, hb]

/-! ### Lemma 3.6 (`lem:step`): Decreasing Least Denominator Exponent -/

private theorem card_nondiv_mod_three {n : ℕ} {u : Fin n → ℂ} (hu_unit : IsUnitVec u)
    {ℓ : ℕ} (hℓ : 0 < ℓ) (hden : IsVecDenomExp 1 u ℓ)
    [DecidablePred fun i : Fin n ↦ ¬ RingModEq lamInt ⟨lam ^ ℓ * u i,
      isDenomExp_iff_mul_mem.mp (isVecDenomExp_iff.mp hden i)⟩ 0] :
    3 ∣ (Finset.univ.filter (fun i : Fin n ↦
      ¬ RingModEq lamInt ⟨lam ^ ℓ * u i,
        isDenomExp_iff_mul_mem.mp (isVecDenomExp_iff.mp hden i)⟩ 0)).card := by
  let v : Fin n → cyclotomicInt 1 :=
    fun i ↦ ⟨lam ^ ℓ * u i, isDenomExp_iff_mul_mem.mp (isVecDenomExp_iff.mp hden i)⟩
  have hsum_val : (∑ i : Fin n, conjSubring 1 (v i) * v i) = (3 : cyclotomicInt 1) ^ ℓ := by
    apply Subtype.ext
    rw [show ((∑ i : Fin n, conjSubring 1 (v i) * v i : cyclotomicInt 1) : ℂ) =
        ∑ i : Fin n, ((conjSubring 1 (v i) * v i : cyclotomicInt 1) : ℂ) from
        map_sum (cyclotomicInt 1).subtype _ _, Subring.coe_pow]
    have hnorm : ∀ i, ((conjSubring 1 (v i) * v i : cyclotomicInt 1) : ℂ) =
        (3 : ℂ) ^ ℓ * (starRingEnd ℂ (u i) * u i) := fun i ↦ by
      simp only [Subring.coe_mul, coe_conjSubring, v, map_mul, map_pow]
      calc (starRingEnd ℂ lam) ^ ℓ * starRingEnd ℂ (u i) * (lam ^ ℓ * u i)
          = (starRingEnd ℂ lam * lam) ^ ℓ * (starRingEnd ℂ (u i) * u i) := by rw [mul_pow]; ring
        _ = (3 : ℂ) ^ ℓ * (starRingEnd ℂ (u i) * u i) := by rw [conj_lam_mul_lam]
    simp_rw [hnorm, ← Finset.mul_sum, isUnitVec_iff.mp hu_unit, mul_one]; rfl
  have h3_mod : modLamHom (3 : cyclotomicInt 1) = 0 := by rw [map_ofNat]; decide
  have hsum_mod : ∑ i : Fin n, modLamHom (conjSubring 1 (v i) * v i) = 0 := by
    rw [← map_sum, hsum_val, map_pow, h3_mod, zero_pow (Nat.ne_of_gt hℓ)]
  have hterm : ∀ i : Fin n,
      modLamHom (conjSubring 1 (v i) * v i) = if ¬ RingModEq lamInt (v i) 0 then 1 else 0 := by
    intro i
    by_cases hmod : RingModEq lamInt (v i) 0
    · simp only [hmod, not_true_eq_false, ↓reduceIte]
      have h0 : modLamHom (v i) = 0 := (modLamHom_eq_zero_iff (v i)).mpr
        (Ideal.Quotient.eq_zero_iff_mem.mp
          ((ringModEq_iff_mk_eq lamInt (v i) 0).mp hmod |>.trans (map_zero _)))
      rw [map_mul, h0, mul_zero]
    · simp only [hmod, not_false_eq_true, ↓reduceIte]
      obtain ⟨s, x, hx⟩ := (not_mod_lam_zero_iff_mod_three (v i)).mp hmod
      obtain ⟨r, hr⟩ := ringModEq_iff.mp hx
      let e : cyclotomicInt 1 := (if s then (1 : cyclotomicInt 1) else -1) * omegaInt ^ x.1
      have hv_eq : v i = e + r * 3 := by change v i - e = r * 3 at hr; rw [← hr]; ring
      have he_norm : conjSubring 1 e * e = 1 := by
        apply Subtype.ext
        simp only [e, Subring.coe_mul, coe_conjSubring, Subring.coe_pow, coe_omegaInt,
          OneMemClass.coe_one, map_mul, map_pow, conj_omega_one]
        have hs : starRingEnd ℂ (if s then (1 : ℂ) else -1) * (if s then (1 : ℂ) else -1) = 1 := by
          cases s <;> simp
        have hw : (omega 1 ^ 2) ^ x.1 * omega 1 ^ x.1 = 1 := by
          rw [← mul_pow, ← pow_succ, omega_one_pow_three, one_pow]
        have hif : (((if s then (1 : cyclotomicInt 1) else -1) : cyclotomicInt 1) : ℂ) =
            if s then (1 : ℂ) else -1 := by cases s <;> simp
        rw [hif]; linear_combination (omega 1 ^ 2) ^ x.1 * omega 1 ^ x.1 * hs + hw
      have h3c : conjSubring 1 3 = 3 := map_ofNat (conjSubring 1) 3
      have hconj_v : conjSubring 1 (v i) = conjSubring 1 e + conjSubring 1 r * 3 := by
        rw [hv_eq, map_add, map_mul (conjSubring 1) r 3, h3c]
      have hprod : conjSubring 1 (v i) * v i =
          1 + 3 * (conjSubring 1 e * r + conjSubring 1 r * e + conjSubring 1 r * r * 3) := by
        rw [hconj_v, hv_eq]
        linear_combination he_norm
      rw [hprod, map_add, map_one, map_mul, h3_mod, zero_mul, add_zero]
  have hcard_zmod :
      ((Finset.univ.filter (fun i : Fin n ↦ ¬ RingModEq lamInt (v i) 0)).card : ZMod 3) = 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    simpa [hterm] using hsum_mod
  exact (ZMod.natCast_eq_zero_iff _ 3).mp hcard_zmod

private theorem reduce_triple_step {n : ℕ} (x y z : Fin n) (hxy : x < y) (hyz : y < z)
    {u : Fin n → ℂ} {ℓ : ℕ} (hden : IsVecDenomExp 1 u (ℓ + 1))
    (hx : ¬ RingModEq lamInt
      ⟨lam ^ (ℓ + 1) * u x, isDenomExp_iff_mul_mem.mp (isVecDenomExp_iff.mp hden x)⟩ 0)
    (hy : ¬ RingModEq lamInt
      ⟨lam ^ (ℓ + 1) * u y, isDenomExp_iff_mul_mem.mp (isVecDenomExp_iff.mp hden y)⟩ 0)
    (hz : ¬ RingModEq lamInt
      ⟨lam ^ (ℓ + 1) * u z, isDenomExp_iff_mul_mem.mp (isVecDenomExp_iff.mp hden z)⟩ 0) :
    ∃ gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ gs, G ∈ genSet n) ∧
      gs.length ≤ 10 ∧
      (∀ (w : Fin n → ℂ) (i : Fin n), i ≠ x → i ≠ y → i ≠ z → (gs.prod *ᵥ w) i = w i) ∧
      (∀ (w₁ w₂ : Fin n → ℂ), w₁ x = w₂ x → w₁ y = w₂ y → w₁ z = w₂ z →
        (gs.prod *ᵥ w₁) x = (gs.prod *ᵥ w₂) x ∧
        (gs.prod *ᵥ w₁) y = (gs.prod *ᵥ w₂) y ∧
        (gs.prod *ᵥ w₁) z = (gs.prod *ᵥ w₂) z) ∧
      (∀ (w : Fin n → ℂ) (L : ℕ), IsDenomExp 1 (w x) L → IsDenomExp 1 (w y) L →
        IsDenomExp 1 (w z) L →
        IsDenomExp 1 ((gs.prod *ᵥ w) x) (L + 1) ∧
        IsDenomExp 1 ((gs.prod *ᵥ w) y) (L + 1) ∧
        IsDenomExp 1 ((gs.prod *ᵥ w) z) (L + 1)) ∧
      (IsDenomExp 1 ((gs.prod *ᵥ u) x) ℓ ∧
       IsDenomExp 1 ((gs.prod *ᵥ u) y) ℓ ∧
       IsDenomExp 1 ((gs.prod *ᵥ u) z) ℓ) := by
  let v3 : Fin 3 → cyclotomicInt 1 :=
    ![⟨lam ^ (ℓ + 1) * u x, isDenomExp_iff_mul_mem.mp (isVecDenomExp_iff.mp hden x)⟩,
      ⟨lam ^ (ℓ + 1) * u y, isDenomExp_iff_mul_mem.mp (isVecDenomExp_iff.mp hden y)⟩,
      ⟨lam ^ (ℓ + 1) * u z, isDenomExp_iff_mul_mem.mp (isVecDenomExp_iff.mp hden z)⟩]
  have hv3 : ∀ j : Fin 3, ¬ RingModEq lamInt (v3 j) 0 := fun j ↦ by fin_cases j <;> assumption
  obtain ⟨eO, eN, u', hred, hu'_mod⟩ := hadamard_reduction v3 hv3
  let gs : List (Matrix (Fin n) (Fin n) ℂ) :=
    [genHadamard x y z hxy hyz] ++
    List.replicate (eO 0).1 (genOmega x) ++ List.replicate (eO 1).1 (genOmega y) ++
    List.replicate (eO 2).1 (genOmega z) ++ List.replicate (eN 0).1 (genNegOne x) ++
    List.replicate (eN 1).1 (genNegOne y) ++ List.replicate (eN 2).1 (genNegOne z)
  have hmem : ∀ G ∈ gs, G ∈ genSet n := by
    intro G hG
    simp only [gs, List.mem_append, List.mem_singleton, List.mem_replicate] at hG
    rcases hG with ((((((rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨x, y, z, hxy, hyz, rfl⟩))
    all_goals first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (Or.inl ⟨_, rfl⟩)
  have hlen : gs.length ≤ 10 := by
    simp only [gs, List.length_append, List.length_singleton, List.length_replicate]
    have := (eO 0).2; have := (eO 1).2; have := (eO 2).2
    have := (eN 0).2; have := (eN 1).2; have := (eN 2).2
    omega
  have hprod : gs.prod =
      genHadamard x y z hxy hyz *
      (genOmega x ^ (eO 0).1 * genOmega y ^ (eO 1).1 * genOmega z ^ (eO 2).1) *
      (genNegOne x ^ (eN 0).1 * genNegOne y ^ (eN 1).1 * genNegOne z ^ (eN 2).1) := by
    simp only [gs, List.prod_append, List.prod_singleton, List.prod_replicate, Matrix.mul_assoc]
  have hne_xy : x ≠ y := ne_of_lt hxy
  have hne_xz : x ≠ z := ne_of_lt (lt_trans hxy hyz)
  have hne_yz : y ≠ z := ne_of_lt hyz
  let D : Matrix (Fin n) (Fin n) ℂ :=
    (genOmega x ^ (eO 0).1 * genOmega y ^ (eO 1).1 * genOmega z ^ (eO 2).1) *
    (genNegOne x ^ (eN 0).1 * genNegOne y ^ (eN 1).1 * genNegOne z ^ (eN 2).1)
  have hD_x : ∀ w : Fin n → ℂ, (D *ᵥ w) x = omega 1 ^ (eO 0).1 * (-1 : ℂ) ^ (eN 0).1 * w x :=
    fun w ↦ by simp only [D, ← Matrix.mulVec_mulVec, genOmega_pow_mulVec, genNegOne_pow_mulVec,
      ↓reduceIte, hne_xy, hne_xz, mul_assoc]
  have hD_y : ∀ w : Fin n → ℂ, (D *ᵥ w) y = omega 1 ^ (eO 1).1 * (-1 : ℂ) ^ (eN 1).1 * w y :=
    fun w ↦ by simp only [D, ← Matrix.mulVec_mulVec, genOmega_pow_mulVec, genNegOne_pow_mulVec,
      ↓reduceIte, hne_xy.symm, hne_yz, mul_assoc]
  have hD_z : ∀ w : Fin n → ℂ, (D *ᵥ w) z = omega 1 ^ (eO 2).1 * (-1 : ℂ) ^ (eN 2).1 * w z :=
    fun w ↦ by simp only [D, ← Matrix.mulVec_mulVec, genOmega_pow_mulVec, genNegOne_pow_mulVec,
      ↓reduceIte, hne_xz.symm, hne_yz.symm, mul_assoc]
  have hD_other : ∀ (w : Fin n → ℂ) (i : Fin n), i ≠ x → i ≠ y → i ≠ z → (D *ᵥ w) i = w i :=
    fun w i hix hiy hiz ↦ by simp only [D, ← Matrix.mulVec_mulVec, genOmega_pow_mulVec,
      genNegOne_pow_mulVec, hix, hiy, hiz, ↓reduceIte]
  have hprod_eq : ∀ w : Fin n → ℂ, gs.prod *ᵥ w = genHadamard x y z hxy hyz *ᵥ (D *ᵥ w) :=
    fun w ↦ by rw [hprod, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  refine ⟨gs, hmem, hlen, fun w i hix hiy hiz ↦ by
    rw [hprod_eq, genHadamard_mulVec_other _ _ _ _ _ _ hix hiy hiz, hD_other w i hix hiy hiz],
    fun w₁ w₂ hwx hwy hwz ↦ ⟨
      by rw [hprod_eq, hprod_eq, genHadamard_mulVec_x, genHadamard_mulVec_x,
        hD_x, hD_x, hD_y, hD_y, hD_z, hD_z, hwx, hwy, hwz],
      by rw [hprod_eq, hprod_eq, genHadamard_mulVec_y, genHadamard_mulVec_y,
        hD_x, hD_x, hD_y, hD_y, hD_z, hD_z, hwx, hwy, hwz],
      by rw [hprod_eq, hprod_eq, genHadamard_mulVec_z, genHadamard_mulVec_z,
        hD_x, hD_x, hD_y, hD_y, hD_z, hD_z, hwx, hwy, hwz]⟩, ?_, ?_⟩
  · intro w L hwx hwy hwz
    have hmul_u : ∀ (a : ℂ) (p q : ℕ), IsDenomExp 1 a L →
        IsDenomExp 1 (omega 1 ^ p * (-1 : ℂ) ^ q * a) L := fun a p q ha ↦ by
      rw [isDenomExp_iff_mul_mem] at ha ⊢
      rw [show lam ^ L * (omega 1 ^ p * (-1 : ℂ) ^ q * a) =
        omega 1 ^ p * (-1 : ℂ) ^ q * (lam ^ L * a) by ring]
      exact mul_mem (mul_mem (pow_mem (omega_mem_cyclotomicInt 1) _)
        (pow_mem (neg_mem (one_mem _)) _)) ha
    have hDx : IsDenomExp 1 ((D *ᵥ w) x) L := by rw [hD_x]; exact hmul_u _ _ _ hwx
    have hDy : IsDenomExp 1 ((D *ᵥ w) y) L := by rw [hD_y]; exact hmul_u _ _ _ hwy
    have hDz : IsDenomExp 1 ((D *ᵥ w) z) L := by rw [hD_z]; exact hmul_u _ _ _ hwz
    have hH_pref : IsDenomExp 1 (-omega 1 ^ 2 / lam) 1 := by
      rw [isDenomExp_iff_mul_mem, pow_one, mul_div_cancel₀ _ lam_ne_zero]
      exact neg_mem (pow_mem (omega_mem_cyclotomicInt 1) 2)
    have hmul_om : ∀ (a : ℂ) (k : ℕ), IsDenomExp 1 a L → IsDenomExp 1 (omega 1 ^ k * a) L :=
      fun a k ha ↦ by simpa using hmul_u a k 0 ha
    refine ⟨?_, ?_, ?_⟩
    · rw [hprod_eq, genHadamard_mulVec_x, add_comm L 1]
      exact hH_pref.mul ((hDx.add hDy).add hDz)
    · rw [hprod_eq, genHadamard_mulVec_y, add_comm L 1]
      exact hH_pref.mul ((hDx.add (by simpa using hmul_om _ 1 hDy)).add (hmul_om _ 2 hDz))
    · rw [hprod_eq, genHadamard_mulVec_z, add_comm L 1]
      exact hH_pref.mul ((hDx.add (hmul_om _ 2 hDy)).add (by simpa using hmul_om _ 1 hDz))
  · have hscale : ∀ i : Fin n, lam ^ (ℓ + 1) * (gs.prod *ᵥ u) i =
        (gs.prod *ᵥ (fun k ↦ lam ^ (ℓ + 1) * u k)) i := fun i ↦ by
      simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
    let D3 : Matrix (Fin 3) (Fin 3) ℂ :=
      (genOmega (0 : Fin 3) ^ (eO 0).1 * genOmega (1 : Fin 3) ^ (eO 1).1 *
        genOmega (2 : Fin 3) ^ (eO 2).1) *
      (genNegOne (0 : Fin 3) ^ (eN 0).1 * genNegOne (1 : Fin 3) ^ (eN 1).1 *
        genNegOne (2 : Fin 3) ^ (eN 2).1)
    have hD3 : ∀ (a : Fin 3),
        (D3 *ᵥ (fun j : Fin 3 ↦ (v3 j : ℂ))) a =
        (D *ᵥ (fun k ↦ lam ^ (ℓ + 1) * u k)) (emb3 x y z hxy hyz a) := by
      intro a
      fin_cases a
      · change (D3 *ᵥ (fun j : Fin 3 ↦ (v3 j : ℂ))) 0 = (D *ᵥ (fun k ↦ lam ^ (ℓ + 1) * u k)) x
        simp only [D3, ← Matrix.mulVec_mulVec, genOmega_pow_mulVec, genNegOne_pow_mulVec,
          ↓reduceIte, Fin.zero_ne_one, Fin.reduceEq, hD_x, v3, Matrix.cons_val_zero, mul_assoc]
      · change (D3 *ᵥ (fun j : Fin 3 ↦ (v3 j : ℂ))) 1 = (D *ᵥ (fun k ↦ lam ^ (ℓ + 1) * u k)) y
        have hv1 : v3 1 = ⟨lam ^ (ℓ + 1) * u y, _⟩ := rfl
        simp only [D3, ← Matrix.mulVec_mulVec, genOmega_pow_mulVec, genNegOne_pow_mulVec,
          ↓reduceIte, Fin.reduceEq, hD_y, hv1, mul_assoc]
      · change (D3 *ᵥ (fun j : Fin 3 ↦ (v3 j : ℂ))) 2 = (D *ᵥ (fun k ↦ lam ^ (ℓ + 1) * u k)) z
        have hv2 : v3 2 = ⟨lam ^ (ℓ + 1) * u z, _⟩ := rfl
        simp only [D3, ← Matrix.mulVec_mulVec, genOmega_pow_mulVec, genNegOne_pow_mulVec,
          ↓reduceIte, Fin.reduceEq, hD_z, hv2, mul_assoc]
    have hmatch : ∀ (a : Fin 3),
        (gs.prod *ᵥ (fun k ↦ lam ^ (ℓ + 1) * u k)) (emb3 x y z hxy hyz a) = (u' a : ℂ) := by
      intro a
      rw [hprod_eq, genHadamard, levelMatrix_mulVec_range]
      have hred_a := congrFun hred a
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct] at hred_a
      rw [← hred_a]
      exact Finset.sum_congr rfl fun b _ ↦ by rw [hD3 b]
    have hdiv : ∀ (a : Fin 3), IsDenomExp 1 ((gs.prod *ᵥ u) (emb3 x y z hxy hyz a)) ℓ := by
      intro a
      rw [isDenomExp_iff_mul_mem]
      obtain ⟨r, hr⟩ := ringModEq_iff.mp (hu'_mod a)
      rw [sub_zero] at hr
      have hu'_eq : (u' a : ℂ) = (r : ℂ) * lam := by simpa using congrArg Subtype.val hr
      have hmul_eq : lam * (lam ^ ℓ * (gs.prod *ᵥ u) (emb3 x y z hxy hyz a)) = lam * (r : ℂ) := by
        calc lam * (lam ^ ℓ * (gs.prod *ᵥ u) (emb3 x y z hxy hyz a))
            = lam ^ (ℓ + 1) * (gs.prod *ᵥ u) (emb3 x y z hxy hyz a) := by rw [pow_succ']; ring
          _ = (u' a : ℂ) := by rw [hscale, hmatch a]
          _ = lam * (r : ℂ) := by rw [hu'_eq, mul_comm]
      rw [mul_left_cancel₀ lam_ne_zero hmul_eq]
      exact r.2
    exact ⟨hdiv 0, hdiv 1, hdiv 2⟩

private theorem lde_reduction_step_tracked {n : ℕ} (k₀ : ℕ) {u : Fin n → ℂ}
    (hu_unit : IsUnitVec u)
    (hvanish : ∀ i : Fin n, i.1 < k₀ → u i = 0) {ℓ : ℕ} (hden : IsVecDenomExp 1 u (ℓ + 1)) :
    ∃ gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ gs, G ∈ genSet n) ∧
      gs.length ≤ 4 * (n - k₀) ∧
      (∀ (w : Fin n → ℂ) (i : Fin n), i.1 < k₀ → (gs.prod *ᵥ w) i = w i) ∧
      (∀ (w : Fin n → ℂ) (L : ℕ), IsVecDenomExp 1 w L → IsVecDenomExp 1 (gs.prod *ᵥ w) (L + 1)) ∧
      IsVecDenomExp 1 (gs.prod *ᵥ u) ℓ := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    ¬ RingModEq lamInt
      ⟨lam ^ (ℓ + 1) * u i, isDenomExp_iff_mul_mem.mp (isVecDenomExp_iff.mp hden i)⟩ 0
  have hS_sub : ∀ i ∈ S, k₀ ≤ i.1 := by
    intro i hi
    by_contra hlt
    have hu0 : u i = 0 := hvanish i (by omega)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi (ringModEq_iff.mpr ⟨0, Subtype.ext (by simp [hu0])⟩)
  have hS_card_le : S.card ≤ n - k₀ := by
    calc S.card ≤ (Finset.range (n - k₀)).card :=
          Finset.card_le_card_of_injOn (fun i : Fin n ↦ i.1 - k₀)
            (fun i hi ↦ Finset.mem_range.mpr (by dsimp only; have := hS_sub i hi; omega))
            (fun i hi j hj hij ↦ Fin.ext (by
              dsimp only at hij; have := hS_sub i hi; have := hS_sub j hj; omega))
      _ = n - k₀ := Finset.card_range _
  have hS_dvd : 3 ∣ S.card := card_nondiv_mod_three hu_unit (Nat.succ_pos ℓ) hden
  have hind : ∀ (q : ℕ) (L_idx : List (Fin n)),
      L_idx.length = 3 * q → L_idx.Pairwise (· < ·) → (∀ i ∈ L_idx, i ∈ S) →
      ∃ gs : List (Matrix (Fin n) (Fin n) ℂ),
        (∀ G ∈ gs, G ∈ genSet n) ∧
        gs.length ≤ 10 * q ∧
        (∀ (w : Fin n → ℂ) (i : Fin n), i ∉ L_idx → (gs.prod *ᵥ w) i = w i) ∧
        (∀ (w : Fin n → ℂ) (L : ℕ), IsVecDenomExp 1 w L →
          ∀ i ∈ L_idx, IsDenomExp 1 ((gs.prod *ᵥ w) i) (L + 1)) ∧
        (∀ i ∈ L_idx, IsDenomExp 1 ((gs.prod *ᵥ u) i) ℓ) := by
    intro q
    induction q with
    | zero =>
      intro L_idx hlen _ _
      cases L_idx with
      | nil =>
        exact ⟨[], by simp, by simp, fun _ _ _ ↦ by simp,
          fun _ _ _ _ h ↦ absurd h List.not_mem_nil,
          fun _ h ↦ absurd h List.not_mem_nil⟩
      | cons _ _ => simp at hlen
    | succ q ih =>
      intro L_idx hlen hpw hsubL
      match L_idx with
      | x :: y :: z :: rest =>
        have hlen_rest : rest.length = 3 * q := by simp at hlen; omega
        rw [List.pairwise_cons] at hpw; obtain ⟨hx_lt, hpw1⟩ := hpw
        rw [List.pairwise_cons] at hpw1; obtain ⟨hy_lt, hpw2⟩ := hpw1
        rw [List.pairwise_cons] at hpw2; obtain ⟨hz_lt, hpw_rest⟩ := hpw2
        have hxS : x ∈ S := hsubL x (by simp)
        have hyS : y ∈ S := hsubL y (by simp)
        have hzS : z ∈ S := hsubL z (by simp)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxS hyS hzS
        obtain ⟨gs₁, hmem₁, hlen₁, hfix₁, hloc₁, hinc₁, hred₁⟩ :=
          reduce_triple_step x y z (hx_lt y (by simp)) (hy_lt z (by simp)) hden hxS hyS hzS
        obtain ⟨gs₂, hmem₂, hlen₂, hfix₂, hinc₂, hred₂⟩ :=
          ih rest hlen_rest hpw_rest (fun i hi ↦ hsubL i (by simp [hi]))
        have hx_not_rest : x ∉ rest := fun h ↦ lt_irrefl x (hx_lt x (by simp [h]))
        have hy_not_rest : y ∉ rest := fun h ↦ lt_irrefl y (hy_lt y (by simp [h]))
        have hz_not_rest : z ∉ rest := fun h ↦ lt_irrefl z (hz_lt z (by simp [h]))
        have hrest_ne : ∀ i ∈ rest, i ≠ x ∧ i ≠ y ∧ i ≠ z := fun i hi ↦
          ⟨ne_of_gt (hx_lt i (by simp [hi])), ne_of_gt (hy_lt i (by simp [hi])),
            ne_of_gt (hz_lt i hi)⟩
        refine ⟨gs₁ ++ gs₂, ?_, by rw [List.length_append]; omega, ?_, ?_, ?_⟩
        · intro G hG
          rcases List.mem_append.mp hG with h1 | h2
          · exact hmem₁ G h1
          · exact hmem₂ G h2
        · intro w i hi
          simp only [List.mem_cons, not_or] at hi
          rw [List.prod_append, ← Matrix.mulVec_mulVec,
            hfix₁ _ i hi.1 hi.2.1 hi.2.2.1, hfix₂ w i hi.2.2.2]
        · intro w L hw i hi
          rw [List.prod_append, ← Matrix.mulVec_mulVec]
          have h1 := hinc₁ (gs₂.prod *ᵥ w) L
            (by rw [hfix₂ w x hx_not_rest]; exact isVecDenomExp_iff.mp hw x)
            (by rw [hfix₂ w y hy_not_rest]; exact isVecDenomExp_iff.mp hw y)
            (by rw [hfix₂ w z hz_not_rest]; exact isVecDenomExp_iff.mp hw z)
          rcases List.mem_cons.mp hi with rfl | hi1
          · exact h1.1
          · rcases List.mem_cons.mp hi1 with rfl | hi2
            · exact h1.2.1
            · rcases List.mem_cons.mp hi2 with rfl | hi3
              · exact h1.2.2
              · have ⟨hix, hiy, hiz⟩ := hrest_ne i hi3
                rw [hfix₁ _ i hix hiy hiz]; exact hinc₂ w L hw i hi3
        · intro i hi
          rw [List.prod_append, ← Matrix.mulVec_mulVec]
          have hloc_u := hloc₁ (gs₂.prod *ᵥ u) u
            (hfix₂ u x hx_not_rest) (hfix₂ u y hy_not_rest) (hfix₂ u z hz_not_rest)
          rcases List.mem_cons.mp hi with rfl | hi1
          · rw [hloc_u.1]; exact hred₁.1
          · rcases List.mem_cons.mp hi1 with rfl | hi2
            · rw [hloc_u.2.1]; exact hred₁.2.1
            · rcases List.mem_cons.mp hi2 with rfl | hi3
              · rw [hloc_u.2.2]; exact hred₁.2.2
              · have ⟨hix, hiy, hiz⟩ := hrest_ne i hi3
                rw [hfix₁ _ i hix hiy hiz]; exact hred₂ i hi3
      | [] => simp at hlen
      | [_] | [_, _] => simp at hlen; omega
  obtain ⟨q, hq⟩ := hS_dvd
  let L_idx := S.sort (· ≤ ·)
  have hL_len : L_idx.length = 3 * q := by rw [Finset.length_sort, hq]
  have hL_pw : L_idx.Pairwise (· < ·) :=
    ((Finset.pairwise_sort S (· ≤ ·)).and (Finset.sort_nodup S (· ≤ ·))).imp
      fun h ↦ lt_of_le_of_ne h.1 h.2
  have hL_mem : ∀ i : Fin n, i ∈ L_idx ↔ i ∈ S := fun _ ↦ Finset.mem_sort (· ≤ ·)
  obtain ⟨gs, hmem, hlen, hfix, hinc, hred⟩ :=
    hind q L_idx hL_len hL_pw (fun i hi ↦ (hL_mem i).mp hi)
  refine ⟨gs, hmem, by omega, ?_, ?_, ?_⟩
  · intro w i hi
    exact hfix w i fun hmemL ↦ by have := hS_sub i ((hL_mem i).mp hmemL); omega
  · intro w L hw
    rw [isVecDenomExp_iff]
    intro i
    by_cases hi : i ∈ L_idx
    · exact hinc w L hw i hi
    · rw [hfix w i hi]; exact (isVecDenomExp_iff.mp hw i).mono le_rfl (Nat.le_succ L)
  · rw [isVecDenomExp_iff]
    intro i
    by_cases hi : i ∈ L_idx
    · exact hred i hi
    · rw [hfix u i hi]
      have hnotS : i ∉ S := fun h ↦ hi ((hL_mem i).mpr h)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotS
      obtain ⟨r, hr⟩ := ringModEq_iff.mp hnotS
      rw [sub_zero] at hr
      have hu_eq : lam ^ (ℓ + 1) * u i = (r : ℂ) * lam := by simpa using congrArg Subtype.val hr
      rw [isDenomExp_iff_mul_mem]
      have hmul : lam * (lam ^ ℓ * u i) = lam * (r : ℂ) := by
        calc lam * (lam ^ ℓ * u i) = lam ^ (ℓ + 1) * u i := by rw [pow_succ']; ring
          _ = lam * (r : ℂ) := by rw [hu_eq, mul_comm]
      rw [mul_left_cancel₀ lam_ne_zero hmul]
      exact r.2

/-- Lemma 3.6 (`lem:step`): if `u ∈ ℤ[1/3, ω]^n` is a unit vector with `lde(u) > 0`, then there
exist generators `G₀, …, G_q ∈ S_n` such that `lde(G_q ⋯ G₀ u) < lde(u)`. -/
theorem lde_reduction_step {n : ℕ} {u : Fin n → ℂ} (hu_mem : ∀ i, u i ∈ localizedCyclotomic 1)
    (hu_unit : IsUnitVec u) (hpos : 0 < vecLde 1 u) :
    ∃ gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ gs, G ∈ genSet n) ∧ vecLde 1 (gs.prod *ᵥ u) < vecLde 1 u := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, vecLde 1 u = ℓ + 1 := ⟨vecLde 1 u - 1, by omega⟩
  have hden : IsVecDenomExp 1 u (ℓ + 1) := hℓ ▸ isVecDenomExp_vecLde le_rfl hu_mem
  obtain ⟨gs, hmem, _, _, _, hred⟩ :=
    lde_reduction_step_tracked 0 hu_unit (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hden
  refine ⟨gs, hmem, ?_⟩
  have hle : vecLde 1 (gs.prod *ᵥ u) ≤ ℓ := vecLde_le hred
  omega

/-! ### Lemma 3.7 (`lem:column`): Reducing a Unit Vector to a Computational Basis Vector -/

/-- A product of elements of `S_n` belongs to `U_n(ℤ[1/3, ω])`. -/
theorem memUnitaryCyclotomic_list_prod {n : ℕ} {gs : List (Matrix (Fin n) (Fin n) ℂ)}
    (hgs : ∀ G ∈ gs, G ∈ genSet n) : MemUnitaryCyclotomic n 1 gs.prod := by
  rw [memUnitaryCyclotomic_iff_and]
  induction gs with
  | nil =>
    refine ⟨one_mem _, fun i j ↦ ?_⟩
    by_cases h : i = j <;> simp [h]
  | cons G gs ih =>
    have hG :=
      memUnitaryCyclotomic_iff_and.mp (memUnitaryCyclotomic_of_mem_genSet (hgs G (by simp)))
    have hrest := ih (fun M hM ↦ hgs M (by simp [hM]))
    refine ⟨mul_mem hG.1 hrest.1, fun i j ↦ ?_⟩
    rw [List.prod_cons, Matrix.mul_apply]
    exact sum_mem fun k _ ↦ mul_mem (hG.2 i k) (hrest.2 k j)

private theorem column_reduction_base_tracked {n : ℕ} (k₀ : ℕ) {u : Fin n → ℂ}
    (hu_mem : ∀ i, u i ∈ localizedCyclotomic 1) (hu_unit : IsUnitVec u)
    (hvanish : ∀ i : Fin n, i.1 < k₀ → u i = 0) (hden0 : IsVecDenomExp 1 u 0)
    (j : Fin n) (hj : k₀ ≤ j.1) :
    ∃ gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ gs, G ∈ genSet n) ∧
      gs.length ≤ 4 ∧
      (∀ (w : Fin n → ℂ) (i : Fin n), i.1 < k₀ → (gs.prod *ᵥ w) i = w i) ∧
      (∀ (w : Fin n → ℂ) (L : ℕ), IsVecDenomExp 1 w L → IsVecDenomExp 1 (gs.prod *ᵥ w) L) ∧
      gs.prod *ᵥ u = Pi.single j 1 := by
  have hlde0 : vecLde 1 u = 0 := Nat.eq_zero_of_le_zero (vecLde_le hden0)
  obtain ⟨s, x, j', hu_eq⟩ := unit_vec_lde_zero hu_mem hu_unit hlde0
  have hj'_ge : k₀ ≤ j'.1 := by
    by_contra hlt
    have h0 := hvanish j' (by omega)
    rw [hu_eq] at h0; simp only [↓reduceIte] at h0
    have hne : (if s then (1 : ℂ) else -1) * omega 1 ^ x.1 ≠ 0 :=
      mul_ne_zero (by cases s <;> norm_num) (pow_ne_zero _ (omega_ne_zero 1))
    exact hne h0
  let invX : ℕ := (3 - x.1) % 3
  have hinvX_le : invX ≤ 2 := by have := Nat.mod_lt (3 - x.1) (by norm_num : 0 < 3); omega
  let negCnt : ℕ := if s then 0 else 1
  let swapList : List (Matrix (Fin n) (Fin n) ℂ) :=
    if hlt : j < j' then [genSwap j j' hlt]
    else if hgt : j' < j then [genSwap j' j hgt]
    else []
  let gs : List (Matrix (Fin n) (Fin n) ℂ) :=
    swapList ++ List.replicate invX (genOmega j') ++ List.replicate negCnt (genNegOne j')
  have hmem : ∀ G ∈ gs, G ∈ genSet n := by
    intro G hG
    simp only [gs, List.mem_append, List.mem_replicate] at hG
    rcases hG with (hsw | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · dsimp only [swapList] at hsw
      split_ifs at hsw with h1 h2
      · rw [List.mem_singleton.mp hsw]; exact Or.inr (Or.inr (Or.inl ⟨j, j', h1, rfl⟩))
      · rw [List.mem_singleton.mp hsw]; exact Or.inr (Or.inr (Or.inl ⟨j', j, h2, rfl⟩))
      · simp at hsw
    · exact Or.inr (Or.inl ⟨j', rfl⟩)
    · exact Or.inl ⟨j', rfl⟩
  have hlen : gs.length ≤ 4 := by
    have hsw_len : swapList.length ≤ 1 := by dsimp only [swapList]; split_ifs <;> simp
    have hneg_le : negCnt ≤ 1 := by dsimp only [negCnt]; split_ifs <;> omega
    simp only [gs, List.length_append, List.length_replicate]; omega
  have hsw_mulVec : ∀ (w : Fin n → ℂ) (i : Fin n),
      (swapList.prod *ᵥ w) i = if i = j then w j' else if i = j' then w j else w i := by
    intro w i; dsimp only [swapList]
    by_cases h1 : j < j'
    · simp only [h1, ↓reduceDIte, List.prod_singleton, genSwap_mulVec]
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : j' < j
      · simp only [h2, ↓reduceDIte, List.prod_singleton, genSwap_mulVec]
        by_cases hij : i = j
        · subst hij; simp [ne_of_gt h2]
        · by_cases hij' : i = j'
          · subst hij'; simp [hij]
          · simp [hij, hij']
      · simp only [h2, ↓reduceDIte, List.prod_nil, Matrix.one_mulVec]
        have heq : j = j' := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
        subst heq; by_cases hij : i = j <;> simp [hij]
  have hprod_eq : gs.prod = swapList.prod * genOmega j' ^ invX * genNegOne j' ^ negCnt := by
    simp only [gs, List.prod_append, List.prod_replicate]
  refine ⟨gs, hmem, hlen, ?_, ?_, ?_⟩
  · intro w i hi
    have hij : i ≠ j := fun h ↦ by subst h; omega
    have hij' : i ≠ j' := fun h ↦ by subst h; omega
    rw [hprod_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsw_mulVec]
    simp only [hij, hij', ↓reduceIte, genOmega_pow_mulVec, genNegOne_pow_mulVec]
  · intro w L hw
    have hmul_c : ∀ (c : ℂ), c ∈ cyclotomicInt 1 → ∀ (v : Fin n → ℂ), IsVecDenomExp 1 v L →
        ∀ k, IsDenomExp 1 (if k = j' then c * v j' else v k) L := fun c hc v hv k ↦ by
      split_ifs
      · rw [isDenomExp_iff_mul_mem, show lam ^ L * (c * v j') = c * (lam ^ L * v j') by ring]
        exact mul_mem hc (isDenomExp_iff_mul_mem.mp (isVecDenomExp_iff.mp hv j'))
      · exact isVecDenomExp_iff.mp hv k
    have hN : IsVecDenomExp 1 (genNegOne j' ^ negCnt *ᵥ w) L :=
      isVecDenomExp_iff.mpr fun k ↦ by
        rw [genNegOne_pow_mulVec]
        exact hmul_c _ (pow_mem (neg_mem (one_mem _)) _) w hw k
    have hO : IsVecDenomExp 1 (genOmega j' ^ invX *ᵥ (genNegOne j' ^ negCnt *ᵥ w)) L :=
      isVecDenomExp_iff.mpr fun k ↦ by
        rw [genOmega_pow_mulVec]
        exact hmul_c _ (pow_mem (omega_mem_cyclotomicInt 1) _) _ hN k
    rw [hprod_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact isVecDenomExp_iff.mpr fun k ↦ by
      rw [hsw_mulVec]; split_ifs <;> exact isVecDenomExp_iff.mp hO _
  · ext i
    rw [hprod_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsw_mulVec]
    have hphase : omega 1 ^ invX * (-1 : ℂ) ^ negCnt *
        ((if s then (1 : ℂ) else -1) * omega 1 ^ x.1) = 1 := by
      have hpow : omega 1 ^ (invX + x.1) = 1 := by
        obtain ⟨q, hq⟩ : 3 ∣ invX + x.1 := by have := x.2; simp only [invX]; omega
        rw [hq, pow_mul, omega_one_pow_three, one_pow]
      have hsign : (-1 : ℂ) ^ negCnt * (if s then (1 : ℂ) else -1) = 1 := by
        cases s <;> simp [negCnt]
      calc omega 1 ^ invX * (-1 : ℂ) ^ negCnt * ((if s then (1 : ℂ) else -1) * omega 1 ^ x.1)
          = omega 1 ^ (invX + x.1) * ((-1 : ℂ) ^ negCnt * (if s then (1 : ℂ) else -1)) := by
              rw [pow_add]; ring
        _ = 1 := by rw [hpow, hsign, mul_one]
    have hmid : ∀ k : Fin n,
        (genOmega j' ^ invX *ᵥ (genNegOne j' ^ negCnt *ᵥ u)) k = if k = j' then 1 else 0 := by
      intro k
      by_cases hk : k = j'
      · subst hk
        simp only [genOmega_pow_mulVec, genNegOne_pow_mulVec, hu_eq, ↓reduceIte]
        rw [← mul_assoc]; exact hphase
      · simp only [genOmega_pow_mulVec, genNegOne_pow_mulVec, hu_eq, hk, ↓reduceIte]
    rw [hmid j', hmid j, hmid i]
    by_cases hij : i = j
    · subst hij; simp [Pi.single_eq_same]
    · by_cases hij' : i = j'
      · subst hij'; simp [hij, Ne.symm hij]
      · simp [hij, hij']

private theorem column_reduction_tracked {n : ℕ} (k₀ : ℕ) (ℓ : ℕ) :
    ∀ {u : Fin n → ℂ},
      (∀ i, u i ∈ localizedCyclotomic 1) → IsUnitVec u →
      (∀ i : Fin n, i.1 < k₀ → u i = 0) → IsVecDenomExp 1 u ℓ →
      ∀ (j : Fin n), k₀ ≤ j.1 →
      ∃ gs : List (Matrix (Fin n) (Fin n) ℂ),
        (∀ G ∈ gs, G ∈ genSet n) ∧
        gs.length ≤ 4 * (n - k₀) * ℓ + 4 ∧
        (∀ (w : Fin n → ℂ) (i : Fin n), i.1 < k₀ → (gs.prod *ᵥ w) i = w i) ∧
        (∀ (w : Fin n → ℂ) (L : ℕ), IsVecDenomExp 1 w L → IsVecDenomExp 1 (gs.prod *ᵥ w) (L + ℓ)) ∧
        gs.prod *ᵥ u = Pi.single j 1 := by
  induction ℓ with
  | zero =>
    intro u hu_mem hu_unit hvan hden j hj
    simpa using column_reduction_base_tracked k₀ hu_mem hu_unit hvan hden j hj
  | succ ℓ ih =>
    intro u hu_mem hu_unit hvan hden j hj
    obtain ⟨gs₁, hmem₁, hlen₁, hfix₁, hinc₁, hred₁⟩ :=
      lde_reduction_step_tracked k₀ hu_unit hvan hden
    have hU₁ := memUnitaryCyclotomic_iff_and.mp (memUnitaryCyclotomic_list_prod hmem₁)
    have hu₁_mem : ∀ i, (gs₁.prod *ᵥ u) i ∈ localizedCyclotomic 1 := fun i ↦ by
      rw [Matrix.mulVec, dotProduct]; exact sum_mem fun k _ ↦ mul_mem (hU₁.2 i k) (hu_mem k)
    obtain ⟨gs₂, hmem₂, hlen₂, hfix₂, hinc₂, hres₂⟩ :=
      ih hu₁_mem (hu_unit.mulVec hU₁.1) (fun i hi ↦ by rw [hfix₁ u i hi, hvan i hi]) hred₁ j hj
    refine ⟨gs₂ ++ gs₁, ?_, ?_, ?_, ?_, ?_⟩
    · intro G hG
      rcases List.mem_append.mp hG with h2 | h1
      · exact hmem₂ G h2
      · exact hmem₁ G h1
    · rw [List.length_append]
      have hmul : 4 * (n - k₀) * (ℓ + 1) = 4 * (n - k₀) * ℓ + 4 * (n - k₀) := by ring
      omega
    · intro w i hi
      rw [List.prod_append, ← Matrix.mulVec_mulVec, hfix₂ _ i hi, hfix₁ w i hi]
    · intro w L hw
      rw [List.prod_append, ← Matrix.mulVec_mulVec, show L + (ℓ + 1) = (L + 1) + ℓ by omega]
      exact hinc₂ _ (L + 1) (hinc₁ w L hw)
    · rw [List.prod_append, ← Matrix.mulVec_mulVec, hres₂]

/-- Lemma 3.7 (`lem:column`): for any unit vector `u ∈ ℤ[1/3, ω]^n` and `j : Fin n`, there exist
generators `G₀, …, G_q ∈ S_n` such that `G_q ⋯ G₀ u = |j⟩`. -/
theorem column_reduction {n : ℕ} {u : Fin n → ℂ} (hu_mem : ∀ i, u i ∈ localizedCyclotomic 1)
    (hu_unit : IsUnitVec u) (j : Fin n) :
    ∃ gs : List (Matrix (Fin n) (Fin n) ℂ),
      (∀ G ∈ gs, G ∈ genSet n) ∧ gs.prod *ᵥ u = Pi.single j 1 := by
  obtain ⟨gs, hmem, _, _, _, hres⟩ :=
    column_reduction_tracked 0 (vecLde 1 u) hu_mem hu_unit
      (fun _ h ↦ absurd h (Nat.not_lt_zero _))
      (isVecDenomExp_vecLde le_rfl hu_mem) j (Nat.zero_le _)
  exact ⟨gs, hmem, hres⟩

/-! ### Proposition 3.8 (`prop:generation`) & Lemma 6.1 (`lem:complexitybase`) -/

private theorem unitary_col_vanish_of_prev_cols_eq_single {m : ℕ}
    {W : Matrix (Fin m) (Fin m) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin m) ℂ) {k : ℕ}
    (hprev : ∀ c : Fin m, c.1 < k → (fun r ↦ W r c) = Pi.single c 1)
    {c r : Fin m} (hc : k ≤ c.1) (hr : r.1 < k) : W r c = 0 := by
  have hrc : r ≠ c := fun h ↦ by subst h; omega
  have horth := congrFun (congrFun hW.1 r) c
  rw [Matrix.mul_apply, Matrix.one_apply] at horth
  simp only [hrc, ↓reduceIte] at horth
  have hcol_r : ∀ i : Fin m, W i r = if i = r then 1 else 0 := fun i ↦ by
    simpa [Pi.single_apply] using congrFun (hprev r hr) i
  have hsum : ∑ i : Fin m, starRingEnd ℂ (W i r) * W i c = W r c := by
    rw [Finset.sum_eq_single r]
    · rw [hcol_r r]; simp
    · intro i _ hir; rw [hcol_r i]; simp [hir]
    · intro h; exact absurd (Finset.mem_univ r) h
  simpa [star_eq_conjTranspose, Matrix.conjTranspose_apply, hsum] using horth

private theorem sum_pow_two_mul_sub_le (m : ℕ) :
    (∑ i ∈ Finset.range m, 2 ^ i * (m - i)) ≤ 2 * 2 ^ m := by
  have hgeom : ∀ t : ℕ, (∑ i ∈ Finset.range t, 2 ^ i) + 1 = 2 ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t iht => rw [Finset.sum_range_succ, pow_succ]; omega
  have hind : ∀ k : ℕ, (∑ i ∈ Finset.range k, 2 ^ i * (k - i)) + k + 2 = 2 * 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hshift : (∑ i ∈ Finset.range k, 2 ^ i * (k + 1 - i)) =
          (∑ i ∈ Finset.range k, 2 ^ i * (k - i)) + ∑ i ∈ Finset.range k, 2 ^ i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ by
          have := Finset.mem_range.mp hi; rw [show k + 1 - i = (k - i) + 1 by omega]; ring
      have hg := hgeom k
      rw [hshift, show k + 1 - k = 1 by omega, mul_one, pow_succ]; omega
  have := hind m; omega

/-- Lemma 6.1 (`lem:complexitybase`) — exact worst-case bound for the synthesis algorithm of
Proposition 3.8 (`prop:generation`): every `U ∈ U_m(ℤ[1/3, ω])` with `ℓ = lde(U)` can be written
as a product of at most `8 * 2^m * ℓ + 4 * m` elements of `S_m`. -/
theorem synthesis_genSet_bound {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : MemUnitaryCyclotomic m 1 U) :
    ∃ gs : List (Matrix (Fin m) (Fin m) ℂ),
      (∀ G ∈ gs, G ∈ genSet m) ∧
      gs.prod = U ∧
      gs.length ≤ 8 * 2 ^ m * matLde 1 U + 4 * m := by
  have hU' := memUnitaryCyclotomic_iff_and.mp hU
  let ℓ := matLde 1 U
  have hUh_unit : Uᴴ ∈ Matrix.unitaryGroup (Fin m) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; simpa [star_eq_conjTranspose] using hU'.1.1
  have hUh_mem : ∀ i j, Uᴴ i j ∈ localizedCyclotomic 1 :=
    fun i j ↦ conj_mem_localizedCyclotomic (hU'.2 j i)
  have hUh_den : IsMatDenomExp 1 Uᴴ ℓ := by
    rw [show ℓ = matLde 1 Uᴴ from (matLde_conjTranspose le_rfl hU'.2).symm]
    exact isMatDenomExp_matLde le_rfl hUh_mem
  have hind : ∀ k : ℕ, k ≤ m →
      ∃ gs : List (Matrix (Fin m) (Fin m) ℂ),
        (∀ G ∈ gs, G ∈ genSet m) ∧
        gs.length ≤ 4 * ℓ * (∑ i ∈ Finset.range k, 2 ^ i * (m - i)) + 4 * k ∧
        (∀ c : Fin m, c.1 < k → (fun r ↦ (gs.prod * Uᴴ) r c) = Pi.single c 1) ∧
        (∀ c : Fin m, k ≤ c.1 → IsVecDenomExp 1 (fun r ↦ (gs.prod * Uᴴ) r c) (2 ^ k * ℓ)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], by simp, by simp, fun _ h ↦ absurd h (Nat.not_lt_zero _),
        fun c _ ↦ isVecDenomExp_iff.mpr fun r ↦ by simpa using isMatDenomExp_iff.mp hUh_den r c⟩
    | succ k ih =>
      intro hkm
      obtain ⟨gs₁, hmem₁, hlen₁, hprev₁, hden₁⟩ := ih (by omega)
      let W : Matrix (Fin m) (Fin m) ℂ := gs₁.prod * Uᴴ
      have hgs₁_U := memUnitaryCyclotomic_iff_and.mp (memUnitaryCyclotomic_list_prod hmem₁)
      have hW_unit : W ∈ Matrix.unitaryGroup (Fin m) ℂ := mul_mem hgs₁_U.1 hUh_unit
      have hW_mem : ∀ i j, W i j ∈ localizedCyclotomic 1 := fun i j ↦ by
        dsimp only [W]; rw [Matrix.mul_apply]
        exact sum_mem fun r _ ↦ mul_mem (hgs₁_U.2 i r) (hUh_mem r j)
      let ck : Fin m := ⟨k, by omega⟩
      obtain ⟨gs₂, hmem₂, hlen₂, hfix₂, hinc₂, hres₂⟩ :=
        column_reduction_tracked k (2 ^ k * ℓ) (fun r ↦ hW_mem r ck)
          (isUnitVec_col_of_mem_unitaryGroup hW_unit ck)
          (fun r hr ↦ unitary_col_vanish_of_prev_cols_eq_single hW_unit hprev₁ le_rfl hr)
          (hden₁ ck le_rfl) ck le_rfl
      refine ⟨gs₂ ++ gs₁, ?_, ?_, ?_, ?_⟩
      · intro G hG
        rcases List.mem_append.mp hG with h2 | h1
        · exact hmem₂ G h2
        · exact hmem₁ G h1
      · rw [List.length_append, Finset.sum_range_succ]
        have hmul : 4 * ℓ * ((∑ i ∈ Finset.range k, 2 ^ i * (m - i)) + 2 ^ k * (m - k)) =
            4 * ℓ * (∑ i ∈ Finset.range k, 2 ^ i * (m - i)) + 4 * (m - k) * (2 ^ k * ℓ) := by ring
        omega
      · intro c hc
        have hcol : (fun r ↦ ((gs₂ ++ gs₁).prod * Uᴴ) r c) = gs₂.prod *ᵥ (fun r ↦ W r c) := by
          ext r; rw [List.prod_append, Matrix.mul_assoc]
          change (gs₂.prod * W) r c = (gs₂.prod *ᵥ fun r ↦ W r c) r
          rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        rw [hcol]
        by_cases hck : c.1 < k
        · rw [hprev₁ c hck]
          ext r
          by_cases hr : r.1 < k
          · exact hfix₂ (Pi.single c 1) r hr
          · have hgs₂_unit := (memUnitaryCyclotomic_iff_and.mp
              (memUnitaryCyclotomic_list_prod hmem₂)).1
            have hcol_norm : IsUnitVec (gs₂.prod *ᵥ Pi.single c 1) := by
              have hsc : IsUnitVec (Pi.single c (1 : ℂ)) := by
                rw [← hprev₁ c hck]; exact isUnitVec_col_of_mem_unitaryGroup hW_unit c
              exact hsc.mulVec hgs₂_unit
            have hc_entry : (gs₂.prod *ᵥ Pi.single c 1) c = 1 := by
              rw [hfix₂ (Pi.single c 1) c hck, Pi.single_eq_same]
            have hsum_zero :
                ∑ i ∈ Finset.univ.erase c,
                  starRingEnd ℂ ((gs₂.prod *ᵥ Pi.single c 1) i) *
                    (gs₂.prod *ᵥ Pi.single c 1) i = 0 := by
              have h1 : starRingEnd ℂ ((gs₂.prod *ᵥ Pi.single c 1) c) *
                  (gs₂.prod *ᵥ Pi.single c 1) c +
                  ∑ i ∈ Finset.univ.erase c,
                    starRingEnd ℂ ((gs₂.prod *ᵥ Pi.single c 1) i) *
                      (gs₂.prod *ᵥ Pi.single c 1) i = 1 := by
                rw [Finset.add_sum_erase Finset.univ
                  (fun i ↦ starRingEnd ℂ ((gs₂.prod *ᵥ Pi.single c 1) i) *
                    (gs₂.prod *ᵥ Pi.single c 1) i) (Finset.mem_univ c)]
                exact hcol_norm
              rw [hc_entry, map_one, one_mul] at h1; linear_combination h1
            have hre_nonneg : ∀ i : Fin m,
                0 ≤ (starRingEnd ℂ ((gs₂.prod *ᵥ Pi.single c 1) i) *
                  (gs₂.prod *ᵥ Pi.single c 1) i).re := fun i ↦ by
              simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
              nlinarith [sq_nonneg ((gs₂.prod *ᵥ Pi.single c 1) i).re,
                sq_nonneg ((gs₂.prod *ᵥ Pi.single c 1) i).im]
            have hsum_re :
                ∑ i ∈ Finset.univ.erase c,
                  (starRingEnd ℂ ((gs₂.prod *ᵥ Pi.single c 1) i) *
                    (gs₂.prod *ᵥ Pi.single c 1) i).re = 0 := by
              simpa [map_sum] using congrArg Complex.re hsum_zero
            have hrc : r ≠ c := fun h ↦ by subst h; omega
            have hr_re0 : (starRingEnd ℂ ((gs₂.prod *ᵥ Pi.single c 1) r) *
                (gs₂.prod *ᵥ Pi.single c 1) r).re = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hre_nonneg i)).mp hsum_re r
                (Finset.mem_erase.mpr ⟨hrc, Finset.mem_univ r⟩)
            simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
              sub_neg_eq_add] at hr_re0
            have hre0 : ((gs₂.prod *ᵥ Pi.single c 1) r).re = 0 :=
              sq_eq_zero_iff.mp (by nlinarith)
            have him0 : ((gs₂.prod *ᵥ Pi.single c 1) r).im = 0 :=
              sq_eq_zero_iff.mp (by nlinarith)
            rw [Pi.single_eq_of_ne hrc]
            exact Complex.ext hre0 him0
        · have hceq : c = ck := Fin.ext (by dsimp only [ck]; omega)
          subst hceq; exact hres₂
      · intro c hc
        have hcol : (fun r ↦ ((gs₂ ++ gs₁).prod * Uᴴ) r c) = gs₂.prod *ᵥ (fun r ↦ W r c) := by
          ext r; rw [List.prod_append, Matrix.mul_assoc]
          change (gs₂.prod * W) r c = (gs₂.prod *ᵥ fun r ↦ W r c) r
          rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        rw [hcol, show 2 ^ (k + 1) * ℓ = 2 ^ k * ℓ + 2 ^ k * ℓ by rw [pow_succ]; ring]
        exact hinc₂ (fun r ↦ W r c) (2 ^ k * ℓ) (hden₁ c (by omega))
  obtain ⟨gs, hmem, hlen, hcols, _⟩ := hind m le_rfl
  have hid : gs.prod * Uᴴ = 1 := by
    ext r c
    simpa [Pi.single_apply, Matrix.one_apply] using congrFun (hcols c c.2) r
  have hprod_eq : gs.prod = U := by
    have hU_inv : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using hU'.1.1
    calc gs.prod = gs.prod * (Uᴴ * U) := by rw [hU_inv, Matrix.mul_one]
      _ = (gs.prod * Uᴴ) * U := by rw [Matrix.mul_assoc]
      _ = U := by rw [hid, Matrix.one_mul]
  have hbound : 4 * ℓ * (∑ i ∈ Finset.range m, 2 ^ i * (m - i)) ≤ 8 * 2 ^ m * ℓ :=
    calc 4 * ℓ * (∑ i ∈ Finset.range m, 2 ^ i * (m - i))
        ≤ 4 * ℓ * (2 * 2 ^ m) := Nat.mul_le_mul_left _ (sum_pow_two_mul_sub_le m)
      _ = 8 * 2 ^ m * ℓ := by ring
  refine ⟨gs, hmem, hprod_eq, by dsimp only [ℓ] at hlen hbound; omega⟩

/-- Proposition 3.8 (`prop:generation`): an `n × n` matrix `U` belongs to `U_n(ℤ[1/3, ω])` if
and only if `U` can be written as a product of elements of `S_n`. -/
theorem memUnitaryCyclotomic_iff_genSet_prod {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    MemUnitaryCyclotomic n 1 U ↔
      ∃ gs : List (Matrix (Fin n) (Fin n) ℂ), (∀ G ∈ gs, G ∈ genSet n) ∧ gs.prod = U := by
  constructor
  · intro hU
    obtain ⟨gs, hmem, hprod, _⟩ := synthesis_genSet_bound hU
    exact ⟨gs, hmem, hprod⟩
  · rintro ⟨gs, hmem, rfl⟩
    exact memUnitaryCyclotomic_list_prod hmem

/-- Lemma 6.1 (`lem:complexitybase`): for `U ∈ U_m(ℤ[1/3, ω])` with `ℓ = lde(U) ≥ 1`, the
synthesis algorithm of Proposition 3.8 expresses `U` as a product of at most `12 * 2^m * ℓ`
elements of `S_m` (i.e. `O(2^m ℓ)` in the worst case); and for all `ℓ ∈ ℕ`, at most
`12 * 2^m * (ℓ + 1)` elements. -/
theorem complexity_base {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : MemUnitaryCyclotomic m 1 U) :
    ∃ gs : List (Matrix (Fin m) (Fin m) ℂ),
      (∀ G ∈ gs, G ∈ genSet m) ∧
      gs.prod = U ∧
      gs.length ≤ 12 * 2 ^ m * (matLde 1 U + 1) ∧
      (1 ≤ matLde 1 U → gs.length ≤ 12 * 2 ^ m * matLde 1 U) := by
  obtain ⟨gs, hmem, hprod, hlen⟩ := synthesis_genSet_bound hU
  have hm_le : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
  refine ⟨gs, hmem, hprod, ?_, ?_⟩
  · calc gs.length ≤ 8 * 2 ^ m * matLde 1 U + 4 * m := hlen
      _ ≤ 8 * 2 ^ m * matLde 1 U + 4 * 2 ^ m := by omega
      _ ≤ 12 * 2 ^ m * (matLde 1 U + 1) := by nlinarith
  · intro h1
    have h4m : 4 * m ≤ 4 * 2 ^ m * matLde 1 U := by nlinarith
    calc gs.length ≤ 8 * 2 ^ m * matLde 1 U + 4 * m := hlen
      _ ≤ 8 * 2 ^ m * matLde 1 U + 4 * 2 ^ m * matLde 1 U := by omega
      _ = 12 * 2 ^ m * matLde 1 U := by ring

end Papers.arxiv_2405_08136
