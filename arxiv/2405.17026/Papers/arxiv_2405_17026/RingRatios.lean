module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, "Word maps, polynomial maps
and image ratios", arXiv:2405.17026 (v1), https://arxiv.org/abs/2405.17026v1. Original paper
copyright (c) 2024 Saikat Panja, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See Papers/arxiv_2405_17026/README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2405_17026.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2405_17026.MatrixPower

/-!
# Image Ratios of Power Maps on Finite Rings and $\mathbb{F}_2$-Algebras

This module formalizes the image-ratio computations and topological density theorem for power maps
$x \mapsto x^{2^a}$ on finite associative $\mathbb{F}_2$-algebras, following Section 3 of Saikat
Panja, *"Word maps, polynomial maps and image ratios"* (`arXiv:2405.17026v1`).

## Main declarations

- **Power-map image ratios on $2 \times 2$ matrices in characteristic $2$**
  (`namespace Polynomial`):
  - `Polynomial.imageRatio_X_pow_two_pow_matrix_fin_two`: for any finite field $F$ of
    characteristic $2$ and $a \ge 1$, the image ratio of $X^{2^a}$ on $\mathrm{M}_2(F)$ equals
    $1 - 1/|F| + 1/|F|^3$.
  - `Polynomial.imageRatio_X_pow_two_pow_matrix_galoisField_two`,
    `Polynomial.imageRatio_X_sq_matrix_galoisField_two`: specializations to
    $\mathrm{M}_2(\mathbb{F}_{2^r})$ ($r \ge 1$), giving $1 - 1/2^r + 1/2^{3r}$.
  - `Polynomial.imageRatio_X_sq_matrix_zmod_two`,
    `Polynomial.imageRatio_X_sq_matrix_galoisField_two_ne`: exact value $5/8$ on
    $\mathrm{M}_2(\mathbb{F}_2)$ and strict inequality $\mu(X^2, \mathrm{M}_2(\mathbb{F}_{2^r}))
    \ne 1 - 1/2^r$ for every $r \ge 1$.
- **Finite rings $(\mathbb{Z}/4\mathbb{Z})^n$ versus finite $\mathbb{F}_2$-algebras**
  (`namespace ZMod`, `namespace Polynomial`):
  - `ZMod.isEmpty_algebra_two_four`: $\mathbb{Z}/4\mathbb{Z}$ carries no $\mathbb{F}_2$-algebra
    structure.
  - `Polynomial.imageRatio_X_sq_pi_zmod_four`: as a finite $\mathbb{Z}$-algebra,
    $(\mathbb{Z}/4\mathbb{Z})^n$ has squaring image ratio $1/2^n$.
  - `Polynomial.imageRatio_X_pow_two_pow_pi_dualNumber_zmod_two`: in the category of finite
    $\mathbb{F}_2$-algebras, the product $\mathbb{F}_2[\varepsilon]^n$ of dual-number algebras
    achieves image ratio $1/2^n$ for every $X^{2^a}$ with $a \ge 1$.
- **Topological density of power-map image ratios over finite $\mathbb{F}_2$-algebras**
  (`namespace Polynomial`, `namespace FreeAlgebra`):
  - `Polynomial.closure_imageRatioSet_X_pow_two_pow_of_one_le`,
    `FreeAlgebra.closure_imageRatioSet_ι_pow_two_pow_of_one_le`:
    $\overline{\mathrm{R}(x^{2^a})} = [0, 1]$ for all $a \ge 1$.
  - `Polynomial.closure_imageRatioSet_X_pow_two_pow`,
    `FreeAlgebra.closure_imageRatioSet_ι_pow_two_pow`:
    $\overline{\mathrm{R}(x^{2^a})} = [0, 1]$ for all $a \ge 2$.

## Source correspondence

Anchored to `sec-power-ring.tex` (`\label{sec:ratio-ring}`):

- Matrix ring image ratio on $\mathrm{M}_2(2^r)$ (lines 20–25):
  `Polynomial.imageRatio_X_pow_two_pow_matrix_fin_two`,
  `Polynomial.imageRatio_X_pow_two_pow_matrix_galoisField_two`,
  `Polynomial.imageRatio_X_sq_matrix_galoisField_two`,
  `Polynomial.imageRatio_X_sq_matrix_zmod_two`,
  `Polynomial.imageRatio_X_sq_matrix_galoisField_two_ne`.
- Image ratio $1/2^n$ on finite rings and finite $\mathbb{F}_2$-algebras (line 26):
  `ZMod.isEmpty_algebra_two_four`,
  `Polynomial.imageRatio_X_sq_pi_zmod_four`,
  `Polynomial.imageRatio_X_pow_two_pow_pi_dualNumber_zmod_two`.
- Main density theorem (`\label{thm:main-ring}`, lines 3, 27–29):
  `Polynomial.closure_imageRatioSet_X_pow_two_pow_of_one_le`,
  `FreeAlgebra.closure_imageRatioSet_ι_pow_two_pow_of_one_le`,
  `Polynomial.closure_imageRatioSet_X_pow_two_pow`,
  `FreeAlgebra.closure_imageRatioSet_ι_pow_two_pow`.
-/

public section

namespace Papers.arxiv_2405_17026

/-! ### 1. Exact Power-Map Image Ratios on $2 \times 2$ Matrices in Characteristic $2$ -/

namespace Polynomial

section MatrixFinTwoCharTwo

/-- For any finite field $F$ of characteristic $2$ carrying a $\mathrm{ZMod}\ 2$-algebra structure
and any $a \ge 1$, the image ratio of $X^{2^a} \in (\mathrm{ZMod}\ 2)[X]$ on $\mathrm{M}_2(F)$
equals $1 - 1/|F| + 1/|F|^3$. -/
theorem imageRatio_X_pow_two_pow_matrix_fin_two
    {F : Type*} [Field F] [Finite F] [CharP F 2] [Algebra (ZMod 2) F]
    {a : ℕ} (ha : 1 ≤ a) :
    imageRatio (Polynomial.X ^ (2 ^ a) : Polynomial (ZMod 2)) (Matrix (Fin 2) (Fin 2) F) =
      1 - 1 / (Nat.card F : ℝ) + 1 / (Nat.card F : ℝ) ^ 3 := by
  have hmat : Nat.card (Matrix (Fin 2) (Fin 2) F) = Nat.card F ^ 4 := by
    change Nat.card (Fin 2 → Fin 2 → F) = Nat.card F ^ 4
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin]
    ring
  have hqpos : (0 : ℝ) < (Nat.card F : ℝ) := by
    exact_mod_cast Nat.card_pos (α := F)
  have hqne : (Nat.card F : ℝ) ≠ 0 := hqpos.ne'
  have hq3_le_q4 : Nat.card F ^ 3 ≤ Nat.card F ^ 4 := by
    exact Nat.pow_le_pow_right Nat.card_pos (by decide)
  rw [Polynomial.imageRatio_def, Polynomial.wordImage_X_pow,
    Matrix.natCard_range_pow_two_pow_fin_two ha, hmat, Nat.cast_add, Nat.cast_sub hq3_le_q4]
  push_cast
  field_simp [hqne]

/-- For integers $a \ge 1$ and $r \ge 1$, the image ratio of $X^{2^a} \in (\mathrm{ZMod}\ 2)[X]$ on
$\mathrm{M}_2(\mathrm{GaloisField}\ 2\ r)$ equals $1 - 1/2^r + 1/2^{3r}$. -/
theorem imageRatio_X_pow_two_pow_matrix_galoisField_two
    {a r : ℕ} (ha : 1 ≤ a) (hr : 1 ≤ r) :
    imageRatio (Polynomial.X ^ (2 ^ a) : Polynomial (ZMod 2))
        (Matrix (Fin 2) (Fin 2) (GaloisField 2 r)) =
      1 - 1 / (2 : ℝ) ^ r + 1 / (2 : ℝ) ^ (3 * r) := by
  rw [imageRatio_X_pow_two_pow_matrix_fin_two ha, GaloisField.card 2 r (Nat.ne_of_gt hr)]
  push_cast
  rw [← pow_mul, mul_comm r 3]

/-- For every integer $r \ge 1$, the image ratio of the squaring polynomial
$X^2 \in (\mathrm{ZMod}\ 2)[X]$ on $\mathrm{M}_2(\mathrm{GaloisField}\ 2\ r)$ equals
$1 - 1/2^r + 1/2^{3r}$. -/
theorem imageRatio_X_sq_matrix_galoisField_two {r : ℕ} (hr : 1 ≤ r) :
    imageRatio (Polynomial.X ^ 2 : Polynomial (ZMod 2))
        (Matrix (Fin 2) (Fin 2) (GaloisField 2 r)) =
      1 - 1 / (2 : ℝ) ^ r + 1 / (2 : ℝ) ^ (3 * r) := by
  simpa using imageRatio_X_pow_two_pow_matrix_galoisField_two (a := 1) le_rfl hr

/-- On $\mathrm{M}_2(\mathrm{ZMod}\ 2)$, the squaring polynomial $X^2 \in (\mathrm{ZMod}\ 2)[X]$
has image ratio $5/8$. -/
theorem imageRatio_X_sq_matrix_zmod_two :
    imageRatio (Polynomial.X ^ 2 : Polynomial (ZMod 2)) (Matrix (Fin 2) (Fin 2) (ZMod 2)) =
      5 / 8 := by
  have h := imageRatio_X_pow_two_pow_matrix_fin_two (F := ZMod 2) (a := 1) le_rfl
  rw [pow_one, Nat.card_zmod] at h
  rw [h]
  norm_num

/-- For every integer $r \ge 1$, the image ratio of $X^2 \in (\mathrm{ZMod}\ 2)[X]$ on
$\mathrm{M}_2(\mathrm{GaloisField}\ 2\ r)$ is strictly different from $1 - 1/2^r$. -/
theorem imageRatio_X_sq_matrix_galoisField_two_ne {r : ℕ} (hr : 1 ≤ r) :
    imageRatio (Polynomial.X ^ 2 : Polynomial (ZMod 2))
        (Matrix (Fin 2) (Fin 2) (GaloisField 2 r)) ≠
      1 - 1 / (2 : ℝ) ^ r := by
  rw [imageRatio_X_sq_matrix_galoisField_two hr]
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (3 * r) := by positivity
  linarith

end MatrixFinTwoCharTwo

end Polynomial

/-! ### 2. Finite Rings $(\mathbb{Z}/4\mathbb{Z})^n$ versus Finite $\mathbb{F}_2$-Algebras -/

namespace ZMod

/-- There is no $\mathrm{ZMod}\ 2$-algebra structure on $\mathrm{ZMod}\ 4$, since $1 + 1 = 0$ in
$\mathrm{ZMod}\ 2$ whereas $1 + 1 = 2 \ne 0$ in $\mathrm{ZMod}\ 4$. -/
theorem isEmpty_algebra_two_four : IsEmpty (Algebra (ZMod 2) (ZMod 4)) := by
  refine ⟨fun inst ↦ ?_⟩
  let _ := inst
  have h0 : algebraMap (ZMod 2) (ZMod 4) ((1 : ZMod 2) + 1) = 0 := by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, map_zero]
  rw [map_add, map_one] at h0
  exact absurd h0 (by decide)

end ZMod

namespace Polynomial

section ZModFourAndDualNumber

private lemma natCard_range_sq_zmod_four :
    Nat.card (Set.range fun x : ZMod 4 ↦ x ^ 2) = 2 := by
  have heq : (Set.range fun x : ZMod 4 ↦ x ^ 2) = ({0, 1} : Set (ZMod 4)) := by
    ext y
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert y
    decide
  rw [heq]
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  rw [Nat.card_coe_set_eq, Set.ncard_pair h01]

private lemma imageRatio_X_sq_zmod_four :
    imageRatio (Polynomial.X ^ 2 : Polynomial ℤ) (ZMod 4) = 1 / 2 := by
  rw [Polynomial.imageRatio_def, Polynomial.wordImage_X_pow, natCard_range_sq_zmod_four,
    Nat.card_zmod]
  norm_num

/-- As a finite $\mathbb{Z}$-algebra, the product $(\mathrm{ZMod}\ 4)^n$ has squaring image ratio
$1/2^n$. -/
theorem imageRatio_X_sq_pi_zmod_four (n : ℕ) :
    imageRatio (Polynomial.X ^ 2 : Polynomial ℤ) (Fin n → ZMod 4) = 1 / (2 : ℝ) ^ n := by
  rw [Polynomial.imageRatio_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    imageRatio_X_sq_zmod_four, one_div_pow]

private lemma dualNumber_zmod_two_sq (x : DualNumber (ZMod 2)) :
    x ^ 2 = TrivSqZeroExt.inl x.fst := by
  apply TrivSqZeroExt.ext
  · rw [sq, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl]
    generalize x.fst = c
    revert c
    decide
  · rw [sq, DualNumber.snd_mul, TrivSqZeroExt.snd_inl]
    generalize x.fst = c
    generalize x.snd = d
    revert c d
    decide

private lemma dualNumber_zmod_two_pow_two_pow {a : ℕ} (ha : 1 ≤ a) (x : DualNumber (ZMod 2)) :
    x ^ (2 ^ a) = TrivSqZeroExt.inl x.fst := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, a = k + 1 := ⟨a - 1, by omega⟩
  clear ha
  induction k with
  | zero => simpa using dualNumber_zmod_two_sq x
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, dualNumber_zmod_two_sq, TrivSqZeroExt.fst_inl]

private lemma natCard_range_pow_two_pow_dualNumber_zmod_two {a : ℕ} (ha : 1 ≤ a) :
    Nat.card (Set.range fun x : DualNumber (ZMod 2) ↦ x ^ (2 ^ a)) = 2 := by
  have hrange : (Set.range fun x : DualNumber (ZMod 2) ↦ x ^ (2 ^ a)) =
      Set.range (TrivSqZeroExt.inl : ZMod 2 → DualNumber (ZMod 2)) := by
    ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.fst, (dualNumber_zmod_two_pow_two_pow ha x).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨TrivSqZeroExt.inl c, by rw [dualNumber_zmod_two_pow_two_pow ha, TrivSqZeroExt.fst_inl]⟩
  rw [hrange, Nat.card_range_of_injective TrivSqZeroExt.inl_injective, Nat.card_zmod]

private lemma natCard_dualNumber_zmod_two : Nat.card (DualNumber (ZMod 2)) = 4 := by
  have heq : DualNumber (ZMod 2) ≃ ZMod 2 × ZMod 2 :=
    { toFun := fun x ↦ (x.fst, x.snd)
      invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
      left_inv := fun x ↦ by
        apply TrivSqZeroExt.ext <;> simp
      right_inv := fun ⟨a, b⟩ ↦ by
        apply Prod.ext <;> simp }
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_zmod]

private lemma imageRatio_X_pow_two_pow_dualNumber_zmod_two {a : ℕ} (ha : 1 ≤ a) :
    imageRatio (Polynomial.X ^ (2 ^ a) : Polynomial (ZMod 2)) (DualNumber (ZMod 2)) = 1 / 2 := by
  rw [Polynomial.imageRatio_def, Polynomial.wordImage_X_pow,
    natCard_range_pow_two_pow_dualNumber_zmod_two ha, natCard_dualNumber_zmod_two]
  norm_num

/-- In the category of finite $\mathrm{ZMod}\ 2$-algebras, the product
$(\mathrm{DualNumber}\ (\mathrm{ZMod}\ 2))^n$ achieves image ratio $1/2^n$ for $X^{2^a}$ for every
$a \ge 1$. -/
theorem imageRatio_X_pow_two_pow_pi_dualNumber_zmod_two {a : ℕ} (ha : 1 ≤ a) (n : ℕ) :
    imageRatio (Polynomial.X ^ (2 ^ a) : Polynomial (ZMod 2)) (Fin n → DualNumber (ZMod 2)) =
      1 / (2 : ℝ) ^ n := by
  rw [Polynomial.imageRatio_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    imageRatio_X_pow_two_pow_dualNumber_zmod_two ha, one_div_pow]

end ZModFourAndDualNumber

/-! ### 3. Topological Density of Power-Map Image Ratios over Finite $\mathbb{F}_2$-Algebras -/

section Density

/-- For every integer $a \ge 1$, the set of image ratios of $X^{2^a} \in (\mathrm{ZMod}\ 2)[X]$
over finite associative $\mathrm{ZMod}\ 2$-algebras is dense in $[0, 1]$. -/
theorem closure_imageRatioSet_X_pow_two_pow_of_one_le {a : ℕ} (ha : 1 ≤ a) :
    closure (imageRatioSet (Polynomial.X ^ (2 ^ a) : Polynomial (ZMod 2))) = Set.Icc 0 1 := by
  let p : Polynomial (ZMod 2) := Polynomial.X ^ (2 ^ a)
  let u : ℕ → ℝ := fun n ↦ imageRatio p (Matrix (Fin 2) (Fin 2) (GaloisField 2 (n + 1)))
  have hu_eq : ∀ n : ℕ, u n = 1 - 1 / (2 : ℝ) ^ (n + 1) + 1 / (2 : ℝ) ^ (3 * (n + 1)) :=
    fun n ↦ imageRatio_X_pow_two_pow_matrix_galoisField_two ha (Nat.succ_pos n)
  have hu_mem : ∀ n : ℕ, u n ∈ imageRatioSet p :=
    fun n ↦ imageRatio_mem_imageRatioSet p
  have hu_lt : ∀ n : ℕ, u n < 1 := by
    intro n
    rw [hu_eq n]
    have hpow_lt : (2 : ℝ) ^ (n + 1) < (2 : ℝ) ^ (3 * (n + 1)) := by
      have hexp : n + 1 < 3 * (n + 1) := by omega
      exact pow_lt_pow_right₀ one_lt_two hexp
    have hdiv_lt : 1 / (2 : ℝ) ^ (3 * (n + 1)) < 1 / (2 : ℝ) ^ (n + 1) :=
      one_div_lt_one_div_of_lt (by positivity) hpow_lt
    linarith
  have hhalf_lt : (1 / 2 : ℝ) < 1 := by norm_num
  have h1_lim : Filter.Tendsto (fun n : ℕ ↦ 1 / (2 : ℝ) ^ (n + 1)) Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf_lt).comp
      (Filter.tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, one_div_pow] using h
  have h3_lim : Filter.Tendsto (fun n : ℕ ↦ 1 / (2 : ℝ) ^ (3 * (n + 1))) Filter.atTop (nhds 0) := by
    have hpow : (fun n : ℕ ↦ 1 / (2 : ℝ) ^ (3 * (n + 1))) =
        fun n ↦ (1 / (2 : ℝ) ^ (n + 1)) ^ 3 := by
      ext n
      rw [one_div_pow, ← pow_mul, mul_comm (n + 1) 3]
    rw [hpow]
    simpa [zero_pow (by decide : 3 ≠ 0)] using (h1_lim.pow 3)
  have hu_lim : Filter.Tendsto u Filter.atTop (nhds 1) := by
    have hsum : Filter.Tendsto
        (fun n : ℕ ↦ 1 - 1 / (2 : ℝ) ^ (n + 1) + 1 / (2 : ℝ) ^ (3 * (n + 1)))
        Filter.atTop (nhds (1 - 0 + 0)) :=
      (tendsto_const_nhds.sub h1_lim).add h3_lim
    rw [sub_zero, add_zero] at hsum
    exact hsum.congr fun n ↦ (hu_eq n).symm
  exact Set.closure_eq_Icc_of_mul_mem_of_tendsto_one
    (imageRatioSet_subset_Icc p) Polynomial.mul_mem_imageRatioSet hu_mem hu_lt hu_lim

/-- For every integer $a \ge 2$, the set of image ratios of $X^{2^a} \in (\mathrm{ZMod}\ 2)[X]$
over finite associative $\mathrm{ZMod}\ 2$-algebras is dense in $[0, 1]$. -/
theorem closure_imageRatioSet_X_pow_two_pow {a : ℕ} (ha : 2 ≤ a) :
    closure (imageRatioSet (Polynomial.X ^ (2 ^ a) : Polynomial (ZMod 2))) = Set.Icc 0 1 :=
  closure_imageRatioSet_X_pow_two_pow_of_one_le (le_trans (by decide) ha)

end Density

end Polynomial

namespace FreeAlgebra

/-- For any generator `x : α` and any integer $a \ge 1$, the set of image ratios of
`(FreeAlgebra.ι (ZMod 2) x) ^ (2 ^ a)` over finite associative $\mathrm{ZMod}\ 2$-algebras is dense
in $[0, 1]$. -/
theorem closure_imageRatioSet_ι_pow_two_pow_of_one_le {α : Type*} (x : α)
    {a : ℕ} (ha : 1 ≤ a) :
    closure (imageRatioSet (FreeAlgebra.ι (ZMod 2) x ^ (2 ^ a))) = Set.Icc 0 1 := by
  rw [FreeAlgebra.imageRatioSet_ι_pow]
  exact Polynomial.closure_imageRatioSet_X_pow_two_pow_of_one_le ha

/-- For any generator `x : α` and any integer $a \ge 2$, the set of image ratios of
`(FreeAlgebra.ι (ZMod 2) x) ^ (2 ^ a)` over finite associative $\mathrm{ZMod}\ 2$-algebras is dense
in $[0, 1]$. -/
theorem closure_imageRatioSet_ι_pow_two_pow {α : Type*} (x : α) {a : ℕ} (ha : 2 ≤ a) :
    closure (imageRatioSet (FreeAlgebra.ι (ZMod 2) x ^ (2 ^ a))) = Set.Icc 0 1 :=
  closure_imageRatioSet_ι_pow_two_pow_of_one_le x (le_trans (by decide) ha)

end FreeAlgebra

end Papers.arxiv_2405_17026

end
