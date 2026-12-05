module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningxin Zhang, "Characteristic Polynomials
   of Deformations of Coxeter Arrangements Via Levels of Regions", arXiv:2411.03756,
   https://arxiv.org/abs/2411.03756, DOI: https://doi.org/10.1007/s00454-026-00826-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03756.TypeB

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Type $B_n$ Zaslavsky Consistency and Type $B_2$ Benchmark Example

Formalization of Remark 1.5 (Zaslavsky consistency at $t = -1$ for the Type $B_n$ level expansion)
and Example 1.6 (`\label{subfig:B}`, the four-line non-degenerate Type $B_2$ deformation in
$\mathbb{R}^2$ with characteristic polynomial $t^2 - 4t + 5$, region count $10$, region level
counts $r_2 = 8$, $r_1 = 0$, $r_0 = 2$, and binomial expansion
$8\binom{(t-1)/2}{2} + 2\binom{(t-1)/2}{0}$) from `arXiv:2411.03756` (Ningxin Zhang,
*Characteristic Polynomials of Deformations of Coxeter Arrangements Via Levels of Regions*).

## Main declarations

- **Zaslavsky consistency (Remark 1.5)**: `zaslavsky_consistency_typeB`.
- **Type $B_2$ benchmark (Example 1.6)**: `exampleTypeBTwoArr`,
  `isNondegTypeBDeformation_exampleTypeBTwoArr`, `charPolySet_exampleTypeBTwoArr`,
  `regionCount_exampleTypeBTwoArr`, `regionLevelCount_exampleTypeBTwoArr`,
  `charPolyRat_exampleTypeBTwoArr`.
-/

public section

namespace Papers.arxiv_2411_03756

open scoped Finset Polynomial
open HyperplaneArrangement
open Module (finrank)

section RemarkAndExample

private lemma poly_eval_finset_sum {R : Type*} [CommRing R] (s : Finset ℕ) (f : ℕ → Polynomial R)
    (x : R) :
    (∑ k ∈ s, f k).eval x = ∑ k ∈ s, (f k).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- **Remark 1.5**: Evaluating the Type `B_n` level expansion at `t = -1` recovers Zaslavsky's
formula `(-1)^n r(\mathcal{B})`. -/
theorem zaslavsky_consistency_typeB {n : ℕ}
    (B : Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n)))) :
    (∑ k ∈ Finset.range (n + 1),
      ((-1 : ℚ) ^ (n - k) * (regionLevelCount B k : ℚ)) • halfSubOneChoosePoly k).eval (-1) =
      (-1 : ℚ) ^ n * (regionCount B : ℚ) := by
  rw [poly_eval_finset_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (((-1 : ℚ) ^ (n - k) * (regionLevelCount B k : ℚ)) • halfSubOneChoosePoly k).eval (-1) =
        (-1 : ℚ) ^ n * (regionLevelCount B k : ℚ) := by
    intro k hk
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      halfSubOneChoosePoly_eval_neg_one]
    calc
      ((-1 : ℚ) ^ (n - k) * (regionLevelCount B k : ℚ)) * (-1 : ℚ) ^ k
        = ((-1 : ℚ) ^ (n - k) * (-1 : ℚ) ^ k) * (regionLevelCount B k : ℚ) := by ring
      _ = (-1 : ℚ) ^ (n - k + k) * (regionLevelCount B k : ℚ) := by rw [← pow_add]
      _ = (-1 : ℚ) ^ n * (regionLevelCount B k : ℚ) := by rw [Nat.sub_add_cancel hk_le]
  have hsum : ∑ k ∈ Finset.range (n + 1), regionLevelCount B k = regionCount B := by
    simpa [finrank_euclideanSpace_fin] using sum_regionLevelCount B
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum, hsum]

private noncomputable def exampleTypeBTwoLine (k : Fin 4) :
    AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 2)) :=
  match k with
  | 0 => typeBCoordHyperplane 2 0 0
  | 1 => typeBDiffHyperplane 2 0 1 (by decide) 0
  | 2 => typeBCoordHyperplane 2 1 0
  | 3 => typeBSumHyperplane 2 0 1 (by decide) 1

/-- The four-line arrangement `\mathcal{B} = \{x_0 = 0,\, x_0 - x_1 = 0,\, x_1 = 0,\,
x_0 + x_1 = 1\}` in `EuclideanSpace ℝ (Fin 2)` from Example 1.6. -/
noncomputable def exampleTypeBTwoArr :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact Finset.univ.image exampleTypeBTwoLine

/-- `exampleTypeBTwoArr` is a genuine non-degenerate Type `B_2` deformation. -/
theorem isNondegTypeBDeformation_exampleTypeBTwoArr :
    IsNondegTypeBDeformation exampleTypeBTwoArr := by
  classical
  rw [isNondegTypeBDeformation_iff, isTypeBDeformation_iff]
  refine ⟨fun H hH ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hH
    fin_cases k
    · exact Or.inl ⟨0, 0, rfl⟩
    · exact Or.inr (Or.inl ⟨0, 1, by decide, 0, rfl⟩)
    · exact Or.inl ⟨1, 0, rfl⟩
    · exact Or.inr (Or.inr ⟨0, 1, by decide, 1, rfl⟩)
  · fin_cases i
    · exact ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
    · exact ⟨0, Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩⟩
  · fin_cases i <;> fin_cases j <;> dsimp only
    · exact (hij rfl).elim
    · exact ⟨0, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩⟩
    · refine ⟨0, ?_⟩
      change typeBDiffHyperplane 2 1 0 hij 0 ∈ exampleTypeBTwoArr
      have hswap : typeBDiffHyperplane 2 1 0 hij 0 =
          typeBDiffHyperplane 2 0 1 (by decide) 0 := by
        simpa using typeBDiffHyperplane_swap (by decide : (0 : Fin 2) ≠ 1) 0
      rw [hswap]
      exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    · exact (hij rfl).elim
  · fin_cases i <;> fin_cases j <;> dsimp only
    · exact (hij rfl).elim
    · exact ⟨1, Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩⟩
    · refine ⟨1, ?_⟩
      change typeBSumHyperplane 2 1 0 hij 1 ∈ exampleTypeBTwoArr
      have hswap : typeBSumHyperplane 2 1 0 hij 1 =
          typeBSumHyperplane 2 0 1 (by decide) 1 := by
        simpa using typeBSumHyperplane_swap (by decide : (0 : Fin 2) ≠ 1) 1
      rw [hswap]
      exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
    · exact (hij rfl).elim

private lemma isRationalArrangement_exampleTypeBTwoArr :
    IsRationalArrangement exampleTypeBTwoArr := by
  classical
  rw [isRationalArrangement_iff]
  intro H hH
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hH
  fin_cases k
  · dsimp [exampleTypeBTwoLine]; rw [typeBCoordHyperplane_eq_mkOfIntEq]
    exact isRationalHyperplane_mkOfIntEq _ 0
  · dsimp [exampleTypeBTwoLine]; rw [typeBDiffHyperplane_eq_mkOfIntEq]
    exact isRationalHyperplane_mkOfIntEq _ 0
  · dsimp [exampleTypeBTwoLine]; rw [typeBCoordHyperplane_eq_mkOfIntEq]
    exact isRationalHyperplane_mkOfIntEq _ 0
  · dsimp [exampleTypeBTwoLine]
    have heq : typeBSumHyperplane 2 0 1 (by decide) 1 =
        mkOfIntEq (by decide : (![1, 1] : Fin 2 → ℤ) ≠ 0) 1 := by
      ext x; rw [mem_typeBSumHyperplane_iff, mem_mkOfIntEq_iff, Fin.sum_univ_two]; simp
    rw [heq]; exact isRationalHyperplane_mkOfIntEq _ 1

private lemma modComplement_exampleTypeBTwoArr_iff
    (p : ℕ) [Fact p.Prime] (x : Fin 2 → ZMod p) :
    x ∈ modComplement (ZMod p) exampleTypeBTwoArr ↔
      x 0 ≠ 0 ∧ x 0 ≠ x 1 ∧ x 1 ≠ 0 ∧ x 0 + x 1 ≠ 1 := by
  classical
  have h1 : IsUnit ((1 : ℕ) : ZMod p) := by simp
  have h0 : modHyperplane (ZMod p) (exampleTypeBTwoLine 0) = {y : Fin 2 → ZMod p | y 0 = 0} := by
    ext y; exact mem_modHyperplane_typeBCoord 0 y
  have h1' : modHyperplane (ZMod p) (exampleTypeBTwoLine 1) =
      {y : Fin 2 → ZMod p | y 0 = y 1} := by
    ext y; exact mem_modHyperplane_typeBDiff (by decide : (0 : Fin 2) ≠ 1) y
  have h2 : modHyperplane (ZMod p) (exampleTypeBTwoLine 2) = {y : Fin 2 → ZMod p | y 1 = 0} := by
    ext y; exact mem_modHyperplane_typeBCoord 1 y
  have h3 : modHyperplane (ZMod p) (exampleTypeBTwoLine 3) =
      {y : Fin 2 → ZMod p | y 0 + y 1 = 1} := by
    ext y
    have heq : exampleTypeBTwoLine 3 = mkOfIntEq (by decide : (![1, 1] : Fin 2 → ℤ) ≠ 0) 1 := by
      ext z; dsimp [exampleTypeBTwoLine]
      rw [mem_typeBSumHyperplane_iff, mem_mkOfIntEq_iff, Fin.sum_univ_two]; simp
    have hg : intEqGcd (![1, 1] : Fin 2 → ℤ) 1 = 1 :=
      intEqGcd_eq_one_of_natAbs_eq_one (i := 0) (by decide) 1
    have hg_unit : IsUnit ((intEqGcd (![1, 1] : Fin 2 → ℤ) 1 : ℕ) : ZMod p) := by
      rw [hg]; exact h1
    rw [heq, mem_modHyperplane_of_isIntDefiningEq_of_isUnit (ZMod p)
      (isIntDefiningEq_mkOfIntEq _ 1) hg_unit, Fin.sum_univ_two]
    simp
  rw [mem_modComplement_iff]
  simp only [exampleTypeBTwoArr, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index]
  constructor
  · intro h
    have hx0 : x ∉ modHyperplane (ZMod p) (exampleTypeBTwoLine 0) := h _ 0 rfl
    have hx1 : x ∉ modHyperplane (ZMod p) (exampleTypeBTwoLine 1) := h _ 1 rfl
    have hx2 : x ∉ modHyperplane (ZMod p) (exampleTypeBTwoLine 2) := h _ 2 rfl
    have hx3 : x ∉ modHyperplane (ZMod p) (exampleTypeBTwoLine 3) := h _ 3 rfl
    rw [h0] at hx0; rw [h1'] at hx1; rw [h2] at hx2; rw [h3] at hx3
    exact ⟨hx0, hx1, hx2, hx3⟩
  · rintro ⟨hx0, hx1, hx2, hx3⟩ H k rfl
    fin_cases k
    · change x ∉ modHyperplane (ZMod p) (exampleTypeBTwoLine 0); rw [h0]; exact hx0
    · change x ∉ modHyperplane (ZMod p) (exampleTypeBTwoLine 1); rw [h1']; exact hx1
    · change x ∉ modHyperplane (ZMod p) (exampleTypeBTwoLine 2); rw [h2]; exact hx2
    · change x ∉ modHyperplane (ZMod p) (exampleTypeBTwoLine 3); rw [h3]; exact hx3

private lemma card_modComplement_exampleTypeBTwoArr
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    Nat.card (modComplement (ZMod p) exampleTypeBTwoArr) = (p - 2) * (p - 2) + 1 := by
  classical
  have h2ne : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  let half : ZMod p := (2 : ZMod p)⁻¹
  have hhalf2 : (2 : ZMod p) * half = 1 := mul_inv_cancel₀ h2ne
  have hhalf_ne0 : half ≠ 0 := inv_ne_zero h2ne
  have hhalf_ne1 : half ≠ 1 := by
    intro h
    rw [h, mul_one] at hhalf2
    exact one_ne_zero (sub_eq_zero.mp (by linear_combination hhalf2))
  rw [natCard_modComplement_eq_card_filter]
  let forbid : ZMod p → Finset (ZMod p) := fun y ↦ {0, y, 1 - y}
  have hfilter :
      (Finset.univ.filter fun x : Fin 2 → ZMod p ↦ x ∈ modComplement (ZMod p) exampleTypeBTwoArr) =
        (Finset.univ.erase (0 : ZMod p)).biUnion fun y ↦
          (Finset.univ \ forbid y).image fun x₀ ↦ ![x₀, y] := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      modComplement_exampleTypeBTwoArr_iff, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image,
      Finset.mem_sdiff, forbid, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun ⟨hx0, hx01, hx1, hsum⟩ ↦ ⟨x 1, ⟨hx1, trivial⟩, x 0,
      ⟨hx0, hx01, fun h ↦ hsum (by linear_combination h)⟩, ?_⟩, ?_⟩
    · ext i; fin_cases i <;> rfl
    · rintro ⟨y, ⟨hy0, -⟩, x₀, ⟨hx00, hx0y, hx01y⟩, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa using hx00
      · simpa using hx0y
      · simpa using hy0
      · intro h
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
        exact hx01y (by linear_combination h)
  rw [hfilter, Finset.card_biUnion]
  · have hinner : ∀ y ∈ Finset.univ.erase (0 : ZMod p),
        ((Finset.univ \ forbid y).image fun x₀ ↦ ![x₀, y]).card =
          p - (forbid y).card := by
      intro y _
      rw [Finset.card_image_of_injective _ (fun a b h ↦ congrFun h 0),
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
    rw [Finset.sum_congr rfl hinner]
    have hforbid_one : (forbid (1 : ZMod p)).card = 2 := by
      have hset : forbid (1 : ZMod p) = {0, 1} := by
        ext z; simp [forbid, or_comm]
      rw [hset, Finset.card_pair h10.symm]
    have hforbid_half : (forbid half).card = 2 := by
      have hsub : (1 : ZMod p) - half = half := by linear_combination -hhalf2
      have hset : forbid half = {0, half} := by
        ext z; simp [forbid, hsub]
      rw [hset, Finset.card_pair hhalf_ne0.symm]
    have hforbid_other : ∀ y ∈ ((Finset.univ.erase (0 : ZMod p)).erase (1 : ZMod p)).erase half,
        (forbid y).card = 3 := by
      intro y hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
      rcases hy with ⟨hy_half, hy1, hy0⟩
      have h0y : (0 : ZMod p) ∉ ({y, 1 - y} : Finset (ZMod p)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hy0.symm, fun h ↦ hy1 (sub_eq_zero.mp (by linear_combination h : y - 1 = 0))⟩
      have hy_1y : y ≠ 1 - y := fun h ↦ hy_half (by
        have h2y : (2 : ZMod p) * y = 1 := by linear_combination h
        calc
          y = ((2 : ZMod p) * half) * y := by rw [hhalf2, one_mul]
          _ = half * ((2 : ZMod p) * y) := by ring
          _ = half := by rw [h2y, mul_one])
      change (insert (0 : ZMod p) ({y, 1 - y} : Finset (ZMod p))).card = 3
      rw [Finset.card_insert_of_notMem h0y, Finset.card_pair hy_1y]
    let S₀ := Finset.univ.erase (0 : ZMod p)
    let S₁ := S₀.erase (1 : ZMod p)
    let S₂ := S₁.erase half
    have h1_mem : (1 : ZMod p) ∈ S₀ := Finset.mem_erase.mpr ⟨h10, Finset.mem_univ _⟩
    have hhalf_mem : half ∈ S₁ :=
      Finset.mem_erase.mpr ⟨hhalf_ne1, Finset.mem_erase.mpr ⟨hhalf_ne0, Finset.mem_univ _⟩⟩
    have hsplit1 : ∑ y ∈ S₀, (p - (forbid y).card) =
        (p - (forbid 1).card) + ∑ y ∈ S₁, (p - (forbid y).card) :=
      (Finset.add_sum_erase S₀ (fun y ↦ p - (forbid y).card) h1_mem).symm
    have hsplit2 : ∑ y ∈ S₁, (p - (forbid y).card) =
        (p - (forbid half).card) + ∑ y ∈ S₂, (p - (forbid y).card) :=
      (Finset.add_sum_erase S₁ (fun y ↦ p - (forbid y).card) hhalf_mem).symm
    have hcard_S₂ : S₂.card = p - 3 := by
      have hc0 : S₀.card = p - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      have hc1 : S₁.card = p - 2 := by
        rw [Finset.card_erase_of_mem h1_mem, hc0]; omega
      rw [Finset.card_erase_of_mem hhalf_mem, hc1]; omega
    rw [hsplit1, hsplit2, Finset.sum_congr rfl fun y hy ↦ by rw [hforbid_other y hy],
      Finset.sum_const, smul_eq_mul, hcard_S₂, hforbid_one, hforbid_half]
    zify [hp3, (by omega : 2 ≤ p)]
    ring
  · intro y₁ _ y₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨a₂, _, hEq⟩ := Finset.mem_image.mp hx₂
    exact hne (congrFun hEq 1).symm

/-- Characteristic polynomial `\chi_{\mathcal{B}}(t) = t^2 - 4t + 5` of Example 1.6. -/
theorem charPolySet_exampleTypeBTwoArr :
    charPolySet exampleTypeBTwoArr = Polynomial.X ^ 2 - 4 * Polynomial.X + 5 := by
  refine charPolySet_eq_of_forall_prime_ge isRationalArrangement_exampleTypeBTwoArr
    (N₀ := 3) fun p hp h3 ↦ ?_
  rw [card_modComplement_exampleTypeBTwoArr p h3]
  zify [h3, (by omega : 2 ≤ p)]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

/-- Total number of regions `r(\mathcal{B}) = 10` of Example 1.6. -/
theorem regionCount_exampleTypeBTwoArr :
    regionCount exampleTypeBTwoArr = 10 := by
  have hz := zaslavsky_region_count exampleTypeBTwoArr
  rw [charPolySet_exampleTypeBTwoArr] at hz
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat] at hz
  omega

/-- Region level counts of Example 1.6: `r_2 = 8`, `r_1 = 0`, `r_0 = 2`,
and `r_k = 0` for `k ≥ 3`. -/
theorem regionLevelCount_exampleTypeBTwoArr (k : ℕ) :
    regionLevelCount exampleTypeBTwoArr k =
      if k = 2 then 8 else if k = 0 then 2 else 0 := by
  have hexp := charPolyRat_eq_of_isNondegTypeBDeformation exampleTypeBTwoArr
    isNondegTypeBDeformation_exampleTypeBTwoArr
  have hchar : charPolyRat exampleTypeBTwoArr =
      Polynomial.X ^ 2 - 4 * Polynomial.X + 5 := by
    rw [charPolyRat_def, charPolySet_exampleTypeBTwoArr]
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_ofNat]
  have heq : (Polynomial.X ^ 2 - 4 * Polynomial.X + 5 : Polynomial ℚ) =
      ∑ j ∈ Finset.range 3,
        ((-1 : ℚ) ^ (2 - j) * (regionLevelCount exampleTypeBTwoArr j : ℚ)) •
          halfSubOneChoosePoly j :=
    hchar.symm.trans hexp
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at heq
  have hev : ∀ m : ℕ, ((2 * (m : ℚ) + 1) ^ 2 - 4 * (2 * (m : ℚ) + 1) + 5) =
      (regionLevelCount exampleTypeBTwoArr 0 : ℚ) -
        (regionLevelCount exampleTypeBTwoArr 1 : ℚ) * (m : ℚ) +
        (regionLevelCount exampleTypeBTwoArr 2 : ℚ) * (Nat.choose m 2 : ℚ) := by
    intro m
    have ev := congrArg (Polynomial.eval (2 * (m : ℚ) + 1)) heq
    have hhalf : (2 : ℚ)⁻¹ * (2 * (m : ℚ) + 1 - 1) = (m : ℚ) := by ring
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_smul, smul_eq_mul,
      halfSubOneChoosePoly_eval, hhalf, choosePoly_eval_nat] at ev
    norm_num at ev
    linarith
  have ev0 := hev 0
  have ev1 := hev 1
  have ev2 := hev 2
  norm_num [Nat.choose] at ev0 ev1 ev2
  have hr0q : (regionLevelCount exampleTypeBTwoArr 0 : ℚ) = 2 := by linarith
  have hr1q : (regionLevelCount exampleTypeBTwoArr 1 : ℚ) = 0 := by linarith
  have hr2q : (regionLevelCount exampleTypeBTwoArr 2 : ℚ) = 8 := by linarith
  have hr0 : regionLevelCount exampleTypeBTwoArr 0 = 2 := by exact_mod_cast hr0q
  have hr1 : regionLevelCount exampleTypeBTwoArr 1 = 0 := by exact_mod_cast hr1q
  have hr2 : regionLevelCount exampleTypeBTwoArr 2 = 8 := by exact_mod_cast hr2q
  rcases eq_or_ne k 2 with rfl | hk2
  · simpa using hr2
  · rcases eq_or_ne k 0 with rfl | hk0
    · simpa [hk2] using hr0
    · rcases eq_or_ne k 1 with rfl | hk1
      · simpa [hk2, hk0] using hr1
      · have hgt : 2 < k := by omega
        have hzero : regionLevelCount exampleTypeBTwoArr k = 0 :=
          regionLevelCount_eq_zero_of_gt exampleTypeBTwoArr
            (by rw [finrank_euclideanSpace_fin]; exact hgt)
        simp [hk2, hk0, hzero]

/-- Binomial characteristic polynomial `\chi_{\mathcal{B}}(t) = 8\binom{(t-1)/2}{2} +
2\binom{(t-1)/2}{0}` of Example 1.6. -/
theorem charPolyRat_exampleTypeBTwoArr :
    charPolyRat exampleTypeBTwoArr =
      (8 : ℚ) • halfSubOneChoosePoly 2 + (2 : ℚ) • halfSubOneChoosePoly 0 := by
  rw [charPolyRat_eq_of_isNondegTypeBDeformation exampleTypeBTwoArr
    isNondegTypeBDeformation_exampleTypeBTwoArr]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    regionLevelCount_exampleTypeBTwoArr]
  norm_num
  abel

end RemarkAndExample

end Papers.arxiv_2411_03756
