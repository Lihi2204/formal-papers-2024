module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sally Andria, Jacqueline Rojas, and
Wállace Mangueira, "Maximal number of Skew lines on Fermat Surfaces", arXiv:2403.15666 (v1),
https://arxiv.org/abs/2403.15666v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv-2403.15666/README.md.
-/
public import Papers.arxiv_2403_15666.Defs

import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Intersection Relations and Modular Index Fibrations on Fermat Surfaces

Pairwise intersection and disjointness criteria among the explicit projective lines `L^s_{k,i}`
(`s = 0, 1, 2`) on the complex Fermat surface `F_d ⊆ ℙ³(ℂ)`, together with row/column bijectivity,
fiber cardinalities, and diagonal skew-line decompositions for the modular index maps `ψ_d` and
`φ_{d,±}`, following Sally Andria, Jacqueline Rojas, and Wállace Mangueira, *Maximal number of Skew
lines on Fermat Surfaces* (`arXiv:2403.15666v1`).

## Main declarations

- **Intersections involving `L^0`**:
  `nonempty_inter_fermatLine0_fermatLine0_iff`, `disjoint_fermatLine0_fermatLine0_iff`,
  `nonempty_inter_fermatLine0_fermatLine1_iff`,
  `nonempty_inter_fermatLine0_fermatLine1_iff_phiRevMinusMap`,
  `disjoint_fermatLine0_fermatLine1_iff`,
  `fermatLine0_inter_fermatLine1_eq_empty_of_sub_modEq_three`,
  `exists_fermatLine0_inter_fermatLine1_eq_empty_of_sub_modEq_three`,
  `nonempty_inter_fermatLine0_fermatLine2_iff`,
  `nonempty_inter_fermatLine0_fermatLine2_iff_phiPlusMap`,
  `disjoint_fermatLine0_fermatLine2_iff`.
- **Intersections within and between `L^1` and `L^2`**:
  `nonempty_inter_fermatLine1_fermatLine1_iff`, `disjoint_fermatLine1_fermatLine1_iff`,
  `nonempty_inter_fermatLine2_fermatLine2_iff`, `disjoint_fermatLine2_fermatLine2_iff`,
  `nonempty_inter_fermatLine1_fermatLine2_iff`, `disjoint_fermatLine1_fermatLine2_iff`,
  `neg_one_pow_of_odd`, `nonempty_inter_fermatLine1_fermatLine2_neg_one_iff`,
  `disjoint_fermatLine1_fermatLine2_neg_one_iff`, `exists_fin_pow_eq_neg_of_odd`,
  `fermatLine1_inter_fermatLine2_eq_empty_of_even`,
  `disjoint_fermatLine1_fermatLine2_of_even`.
- **Modular index bijections, fiber sizes, and diagonal skew families**:
  `bijective_psiMap_fst`, `bijective_phiPlusMap_fst`, `bijective_phiMinusMap_fst`,
  `bijective_phiRevMinusMap_fst`, `bijective_phiPlusMap_snd`, `bijective_phiMinusMap_snd`,
  `bijective_phiRevMinusMap_snd`, `bijective_psiMap_snd_of_odd`, `ncard_fiber_psiMap`,
  `ncard_fiber_phiPlusMap`, `ncard_fiber_phiMinusMap`, `ncard_fiber_phiRevMinusMap`,
  `isSkewFamilyIn_diagFamily0Plus`, `ncard_diagFamily0Plus`,
  `isSkewFamilyIn_diagFamily0Minus`, `ncard_diagFamily0Minus`,
  `isSkewFamilyIn_diagFamily12`, `ncard_diagFamily12`.

## Source correspondence

- Section 1, `\label{PropIntersecoesLs}`:
  - Item (a), `s = 0`: `nonempty_inter_fermatLine0_fermatLine0_iff`,
    `disjoint_fermatLine0_fermatLine0_iff`.
  - Item (a), `s = 1`: `nonempty_inter_fermatLine0_fermatLine1_iff`,
    `nonempty_inter_fermatLine0_fermatLine1_iff_phiRevMinusMap`,
    `disjoint_fermatLine0_fermatLine1_iff`,
    `fermatLine0_inter_fermatLine1_eq_empty_of_sub_modEq_three`,
    `exists_fermatLine0_inter_fermatLine1_eq_empty_of_sub_modEq_three`.
  - Item (a), `s = 2`: `nonempty_inter_fermatLine0_fermatLine2_iff`,
    `nonempty_inter_fermatLine0_fermatLine2_iff_phiPlusMap`,
    `disjoint_fermatLine0_fermatLine2_iff`.
  - Item (b): `nonempty_inter_fermatLine1_fermatLine1_iff`,
    `disjoint_fermatLine1_fermatLine1_iff`, `nonempty_inter_fermatLine2_fermatLine2_iff`,
    `disjoint_fermatLine2_fermatLine2_iff`, `nonempty_inter_fermatLine1_fermatLine2_iff`,
    `disjoint_fermatLine1_fermatLine2_iff`.
  - Item (c): `neg_one_pow_of_odd`, `nonempty_inter_fermatLine1_fermatLine2_neg_one_iff`,
    `disjoint_fermatLine1_fermatLine2_neg_one_iff`, `exists_fin_pow_eq_neg_of_odd`.
  - Item (d): `fermatLine1_inter_fermatLine2_eq_empty_of_even`,
    `disjoint_fermatLine1_fermatLine2_of_even`.
- Section 2, `\label{PropPsiPhis}`:
  - Items (a)–(c): `bijective_psiMap_fst`, `bijective_phiPlusMap_fst`,
    `bijective_phiMinusMap_fst`, `bijective_phiRevMinusMap_fst`, `bijective_phiPlusMap_snd`,
    `bijective_phiMinusMap_snd`, `bijective_phiRevMinusMap_snd`, `bijective_psiMap_snd_of_odd`.
  - Item (d): `ncard_fiber_psiMap`, `ncard_fiber_phiPlusMap`, `ncard_fiber_phiMinusMap`,
    `ncard_fiber_phiRevMinusMap`.
  - Item (e): `isSkewFamilyIn_diagFamily0Plus`, `ncard_diagFamily0Plus`,
    `isSkewFamilyIn_diagFamily0Minus`, `ncard_diagFamily0Minus`,
    `isSkewFamilyIn_diagFamily12`, `ncard_diagFamily12`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2403_15666

/-! ### Part 1: Pairwise intersections of explicit lines on `F_d` -/

section LineIntersections

private lemma ne_zero_of_isPrimitiveRoot_pos {d : ℕ} (hd : 0 < d) {η : ℂ}
    (hη : IsPrimitiveRoot η d) : η ≠ 0 := by
  rintro rfl
  have h1 := hη.pow_eq_one
  rw [zero_pow hd.ne'] at h1
  exact zero_ne_one h1

private lemma pow_eq_pow_iff_modEq {d : ℕ} (hd : 0 < d) {η : ℂ} (hη : IsPrimitiveRoot η d)
    (m n : ℕ) : η ^ m = η ^ n ↔ (m : ℤ) ≡ (n : ℤ) [ZMOD (d : ℤ)] := by
  have hη0 : η ≠ 0 := ne_zero_of_isPrimitiveRoot_pos hd hη
  rcases le_total m n with hmn | hnm
  · have hpow : η ^ m = η ^ n ↔ η ^ (n - m) = 1 := by
      conv_lhs => rw [← Nat.add_sub_of_le hmn, pow_add]
      exact ⟨fun h ↦ mul_left_cancel₀ (pow_ne_zero m hη0) (by simpa using h.symm),
        fun h ↦ by simp [h]⟩
    rw [hpow, hη.pow_eq_one_iff_dvd, Int.modEq_iff_dvd, ← Int.natCast_dvd_natCast,
      Int.ofNat_sub hmn]
  · have hpow : η ^ m = η ^ n ↔ η ^ (m - n) = 1 := by
      conv_lhs => rw [← Nat.add_sub_of_le hnm, pow_add]
      exact ⟨fun h ↦ mul_left_cancel₀ (pow_ne_zero n hη0) (by simpa using h),
        fun h ↦ by simp [h]⟩
    rw [hpow, hη.pow_eq_one_iff_dvd, Int.modEq_comm, Int.modEq_iff_dvd,
      ← Int.natCast_dvd_natCast, Int.ofNat_sub hnm]

private lemma vec_eq_zero_of_coords_zero {x : Fin 4 → ℂ} (h0 : x 0 = 0) (h1 : x 1 = 0)
    (h2 : x 2 = 0) (h3 : x 3 = 0) : x = 0 := by
  ext c; fin_cases c <;> assumption

/-- Two first-family lines `fermatLine0 η a b` and `fermatLine0 η k i` (`a, b, k, i : Fin d`) with
`IsPrimitiveRoot η d` intersect if and only if `a = k` or `b = i`. -/
theorem nonempty_inter_fermatLine0_fermatLine0_iff {d : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η d)
    (a b k i : Fin d) :
    (fermatLine0 η a b ∩ fermatLine0 η k i).Nonempty ↔ a = k ∨ b = i := by
  rw [fermatLine0_def, fermatLine0_def, nonempty_inter_projectivization_iff]
  simp only [mem_fermatLine0Submodule_iff]
  constructor
  · rintro ⟨x, hx0, ⟨hx1b, hx3a⟩, ⟨hx1i, hx3k⟩⟩
    by_cases hx2 : x 2 = 0
    · have hx0' : x 0 ≠ 0 := fun h0 ↦ hx0 (vec_eq_zero_of_coords_zero h0
        (by simp [hx1b, h0]) hx2 (by simp [hx3a, hx2]))
      have hbi : η ^ (b : ℕ) = η ^ (i : ℕ) := mul_right_cancel₀ hx0' (hx1b.symm.trans hx1i)
      exact Or.inr (Fin.ext (hη.pow_inj b.isLt i.isLt hbi))
    · have hak : η ^ (a : ℕ) = η ^ (k : ℕ) := mul_right_cancel₀ hx2 (hx3a.symm.trans hx3k)
      exact Or.inl (Fin.ext (hη.pow_inj a.isLt k.isLt hak))
  · rintro (rfl | rfl)
    · refine ⟨![0, 0, 1, η ^ (a : ℕ)], fun h ↦ one_ne_zero (congrFun h 2), ?_, ?_⟩ <;> simp
    · refine ⟨![1, η ^ (b : ℕ), 0, 0], fun h ↦ one_ne_zero (congrFun h 0), ?_, ?_⟩ <;> simp

/-- Two first-family lines `fermatLine0 η a b` and `fermatLine0 η k i` (`a, b, k, i : Fin d`) with
`IsPrimitiveRoot η d` are disjoint if and only if `a ≠ k` and `b ≠ i`. -/
theorem disjoint_fermatLine0_fermatLine0_iff {d : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η d)
    (a b k i : Fin d) :
    Disjoint (fermatLine0 η a b) (fermatLine0 η k i) ↔ a ≠ k ∧ b ≠ i := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    nonempty_inter_fermatLine0_fermatLine0_iff hη, not_or]

/-- For `IsPrimitiveRoot η d` and `a, b, k, i : Fin d`, the lines `fermatLine0 η a b` and
`fermatLine1 η k i` intersect if and only if `(a : ℤ) - (b : ℤ) ≡ (k : ℤ) [ZMOD (d : ℤ)]`. -/
theorem nonempty_inter_fermatLine0_fermatLine1_iff {d : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η d)
    (a b k i : Fin d) :
    (fermatLine0 η a b ∩ fermatLine1 η k i).Nonempty ↔
      ((a : ℤ) - (b : ℤ)) ≡ (k : ℤ) [ZMOD (d : ℤ)] := by
  have hcong : η ^ ((a : ℕ) + (i : ℕ)) = η ^ ((b : ℕ) + ((k : ℕ) + (i : ℕ))) ↔
      ((a : ℤ) - (b : ℤ)) ≡ (k : ℤ) [ZMOD (d : ℤ)] := by
    rw [pow_eq_pow_iff_modEq a.pos hη, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
    push_cast
    exact eq_iff_iff.mp (congrArg ((d : ℤ) ∣ ·) (by ring))
  rw [fermatLine0_def, fermatLine1_def, nonempty_inter_projectivization_iff, ← hcong]
  simp only [mem_fermatLine0Submodule_iff, mem_fermatLine1Submodule_iff]
  constructor
  · rintro ⟨x, hx0, ⟨hx1b, hx3a⟩, ⟨hx0k, hx1i⟩⟩
    have hx2 : x 2 ≠ 0 := fun h2 ↦ hx0 (vec_eq_zero_of_coords_zero
      (by simp [hx0k, h2]) (by simp [hx1i, hx3a, h2]) h2 (by simp [hx3a, h2]))
    apply mul_right_cancel₀ hx2
    calc
      η ^ ((a : ℕ) + (i : ℕ)) * x 2 = η ^ (i : ℕ) * (η ^ (a : ℕ) * x 2) := by
        rw [pow_add]; ring
      _ = x 1 := by rw [← hx3a, ← hx1i]
      _ = η ^ (b : ℕ) * (η ^ ((k : ℕ) + (i : ℕ)) * x 2) := by rw [hx1b, hx0k]
      _ = η ^ ((b : ℕ) + ((k : ℕ) + (i : ℕ))) * x 2 := by rw [pow_add]; ring
  · intro hpow
    refine ⟨![η ^ ((k : ℕ) + (i : ℕ)), η ^ ((a : ℕ) + (i : ℕ)), 1, η ^ (a : ℕ)],
      fun h ↦ one_ne_zero (congrFun h 2), ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨by rw [hpow, pow_add], by ring⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨by ring, by rw [pow_add]; ring⟩

/-- For `[NeZero d]`, `IsPrimitiveRoot η d`, and `a, b, k, i : Fin d`, `fermatLine0 η a b` and
`fermatLine1 η k i` intersect if and only if `phiRevMinusMap d (a, b) = k`. -/
theorem nonempty_inter_fermatLine0_fermatLine1_iff_phiRevMinusMap {d : ℕ} [NeZero d] {η : ℂ}
    (hη : IsPrimitiveRoot η d) (a b k i : Fin d) :
    (fermatLine0 η a b ∩ fermatLine1 η k i).Nonempty ↔ phiRevMinusMap d (a, b) = k := by
  rw [nonempty_inter_fermatLine0_fermatLine1_iff hη]
  conv_rhs => rw [phiRevMinusMap_def, ← modRem_fin d k, modRem_eq_iff_modEq]

/-- For `[NeZero d]`, `IsPrimitiveRoot η d`, and `a, b, k, i : Fin d`, `fermatLine0 η a b` and
`fermatLine1 η k i` are disjoint if and only if `phiRevMinusMap d (a, b) ≠ k`. -/
theorem disjoint_fermatLine0_fermatLine1_iff {d : ℕ} [NeZero d] {η : ℂ}
    (hη : IsPrimitiveRoot η d) (a b k i : Fin d) :
    Disjoint (fermatLine0 η a b) (fermatLine1 η k i) ↔ phiRevMinusMap d (a, b) ≠ k := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    nonempty_inter_fermatLine0_fermatLine1_iff_phiRevMinusMap hη]

/-- On the cubic Fermat surface (`d = 3`) for any primitive cube root of unity `η`, the indices
`(a, b, k, i) = (0, 1, 1, 0)` satisfy `(b : ℤ) - (a : ℤ) ≡ (k : ℤ) [ZMOD 3]` while
`fermatLine0 η 0 1` and `fermatLine1 η 1 0` have empty intersection. -/
theorem fermatLine0_inter_fermatLine1_eq_empty_of_sub_modEq_three
    {η : ℂ} (hη : IsPrimitiveRoot η 3) :
    (((1 : Fin 3) : ℤ) - ((0 : Fin 3) : ℤ) ≡ ((1 : Fin 3) : ℤ) [ZMOD (3 : ℤ)]) ∧
      fermatLine0 η (0 : Fin 3) (1 : Fin 3) ∩ fermatLine1 η (1 : Fin 3) (0 : Fin 3) = ∅ := by
  refine ⟨by decide, ?_⟩
  rw [← Set.not_nonempty_iff_eq_empty, nonempty_inter_fermatLine0_fermatLine1_iff hη]
  decide

/-- There exists a primitive cube root of unity `η : ℂ` witnessing that
`(a, b, k, i) = (0, 1, 1, 0)` satisfies `(b : ℤ) - (a : ℤ) ≡ (k : ℤ) [ZMOD 3]` while
`fermatLine0 η 0 1 ∩ fermatLine1 η 1 0 = ∅`. -/
theorem exists_fermatLine0_inter_fermatLine1_eq_empty_of_sub_modEq_three :
    ∃ η : ℂ, IsPrimitiveRoot η 3 ∧
      (((1 : Fin 3) : ℤ) - ((0 : Fin 3) : ℤ) ≡ ((1 : Fin 3) : ℤ) [ZMOD (3 : ℤ)]) ∧
        fermatLine0 η (0 : Fin 3) (1 : Fin 3) ∩ fermatLine1 η (1 : Fin 3) (0 : Fin 3) = ∅ := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_complex (by decide : 1 ≤ 3)
  exact ⟨η, hη, fermatLine0_inter_fermatLine1_eq_empty_of_sub_modEq_three hη⟩

/-- For `IsPrimitiveRoot η d`, `v ≠ 0`, and `a, b, k, i : Fin d`, the lines `fermatLine0 η a b`
and `fermatLine2 η v k i` intersect if and only if `(b : ℤ) + (a : ℤ) ≡ (k : ℤ) [ZMOD (d : ℤ)]`. -/
theorem nonempty_inter_fermatLine0_fermatLine2_iff {d : ℕ} {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) (a b k i : Fin d) :
    (fermatLine0 η a b ∩ fermatLine2 η v k i).Nonempty ↔
      ((b : ℤ) + (a : ℤ)) ≡ (k : ℤ) [ZMOD (d : ℤ)] := by
  have hcong : η ^ ((b : ℕ) + ((a : ℕ) + (i : ℕ))) = η ^ ((k : ℕ) + (i : ℕ)) ↔
      ((b : ℤ) + (a : ℤ)) ≡ (k : ℤ) [ZMOD (d : ℤ)] := by
    rw [pow_eq_pow_iff_modEq a.pos hη, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
    push_cast
    exact eq_iff_iff.mp (congrArg ((d : ℤ) ∣ ·) (by ring))
  rw [fermatLine0_def, fermatLine2_def, nonempty_inter_projectivization_iff, ← hcong]
  simp only [mem_fermatLine0Submodule_iff, mem_fermatLine2Submodule_iff]
  constructor
  · rintro ⟨x, hx0, ⟨hx1b, hx3a⟩, ⟨hx0i, hx1k⟩⟩
    have hx2 : x 2 ≠ 0 := fun h2 ↦ hx0 (vec_eq_zero_of_coords_zero
      (by simp [hx0i, hx3a, h2]) (by simp [hx1k, h2]) h2 (by simp [hx3a, h2]))
    apply mul_left_cancel₀ hv
    apply mul_right_cancel₀ hx2
    calc
      v * η ^ ((b : ℕ) + ((a : ℕ) + (i : ℕ))) * x 2
          = η ^ (b : ℕ) * (v * η ^ (i : ℕ) * (η ^ (a : ℕ) * x 2)) := by
            rw [pow_add, pow_add]; ring
      _ = x 1 := by rw [← hx3a, ← hx0i, ← hx1b]
      _ = v * η ^ ((k : ℕ) + (i : ℕ)) * x 2 := hx1k
  · intro hpow
    refine ⟨![v * η ^ ((a : ℕ) + (i : ℕ)), v * η ^ ((k : ℕ) + (i : ℕ)), 1, η ^ (a : ℕ)],
      fun h ↦ one_ne_zero (congrFun h 2), ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨by rw [← hpow, pow_add]; ring, by ring⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨by rw [pow_add]; ring, by ring⟩

/-- For `[NeZero d]`, `IsPrimitiveRoot η d`, `v ≠ 0`, and `a, b, k, i : Fin d`, `fermatLine0 η a b`
and `fermatLine2 η v k i` intersect if and only if `phiPlusMap d (a, b) = k`. -/
theorem nonempty_inter_fermatLine0_fermatLine2_iff_phiPlusMap {d : ℕ} [NeZero d] {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) (a b k i : Fin d) :
    (fermatLine0 η a b ∩ fermatLine2 η v k i).Nonempty ↔ phiPlusMap d (a, b) = k := by
  rw [nonempty_inter_fermatLine0_fermatLine2_iff hη hv]
  conv_rhs => rw [phiPlusMap_def, ← modRem_fin d k, modRem_eq_iff_modEq]

/-- For `[NeZero d]`, `IsPrimitiveRoot η d`, `v ≠ 0`, and `a, b, k, i : Fin d`, `fermatLine0 η a b`
and `fermatLine2 η v k i` are disjoint if and only if `phiPlusMap d (a, b) ≠ k`. -/
theorem disjoint_fermatLine0_fermatLine2_iff {d : ℕ} [NeZero d] {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) (a b k i : Fin d) :
    Disjoint (fermatLine0 η a b) (fermatLine2 η v k i) ↔ phiPlusMap d (a, b) ≠ k := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    nonempty_inter_fermatLine0_fermatLine2_iff_phiPlusMap hη hv]

/-- Two second-family lines `fermatLine1 η k i` and `fermatLine1 η t j` (`k, i, t, j : Fin d`) with
`IsPrimitiveRoot η d` intersect iff `(k : ℤ) + (i : ℤ) ≡ (t : ℤ) + (j : ℤ) [ZMOD (d : ℤ)]` or
`i = j`. -/
theorem nonempty_inter_fermatLine1_fermatLine1_iff {d : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η d)
    (k i t j : Fin d) :
    (fermatLine1 η k i ∩ fermatLine1 η t j).Nonempty ↔
      (((k : ℤ) + (i : ℤ)) ≡ ((t : ℤ) + (j : ℤ)) [ZMOD (d : ℤ)]) ∨ i = j := by
  have hcong : η ^ ((k : ℕ) + (i : ℕ)) = η ^ ((t : ℕ) + (j : ℕ)) ↔
      ((k : ℤ) + (i : ℤ)) ≡ ((t : ℤ) + (j : ℤ)) [ZMOD (d : ℤ)] := by
    rw [pow_eq_pow_iff_modEq k.pos hη]; push_cast; rfl
  rw [fermatLine1_def, fermatLine1_def, nonempty_inter_projectivization_iff, ← hcong]
  simp only [mem_fermatLine1Submodule_iff]
  constructor
  · rintro ⟨x, hx0, ⟨hx0ki, hx1i⟩, ⟨hx0tj, hx1j⟩⟩
    by_cases hx2 : x 2 = 0
    · have hx3 : x 3 ≠ 0 := fun h3 ↦ hx0 (vec_eq_zero_of_coords_zero
        (by simp [hx0ki, hx2]) (by simp [hx1i, h3]) hx2 h3)
      have hij : η ^ (i : ℕ) = η ^ (j : ℕ) := mul_right_cancel₀ hx3 (hx1i.symm.trans hx1j)
      exact Or.inr (Fin.ext (hη.pow_inj i.isLt j.isLt hij))
    · exact Or.inl (mul_right_cancel₀ hx2 (hx0ki.symm.trans hx0tj))
  · rintro (hpow | rfl)
    · refine ⟨![η ^ ((k : ℕ) + (i : ℕ)), 0, 1, 0], fun h ↦ one_ne_zero (congrFun h 2), ?_, ?_⟩
      · simp
      · simp [hpow]
    · refine ⟨![0, η ^ (i : ℕ), 0, 1], fun h ↦ one_ne_zero (congrFun h 3), ?_, ?_⟩ <;> simp

/-- For `[NeZero d]` and `IsPrimitiveRoot η d`, `fermatLine1 η k i` and `fermatLine1 η t j` are
disjoint if and only if `phiPlusMap d (k, i) ≠ phiPlusMap d (t, j)` and `i ≠ j`. -/
theorem disjoint_fermatLine1_fermatLine1_iff {d : ℕ} [NeZero d] {η : ℂ}
    (hη : IsPrimitiveRoot η d) (k i t j : Fin d) :
    Disjoint (fermatLine1 η k i) (fermatLine1 η t j) ↔
      phiPlusMap d (k, i) ≠ phiPlusMap d (t, j) ∧ i ≠ j := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    nonempty_inter_fermatLine1_fermatLine1_iff hη, not_or, ne_eq, phiPlusMap_eq_iff_modEq,
    add_comm (i : ℤ) (k : ℤ), add_comm (j : ℤ) (t : ℤ)]

/-- Two third-family lines `fermatLine2 η v k i` and `fermatLine2 η v t j` (`k, i, t, j : Fin d`)
with `IsPrimitiveRoot η d` and `v ≠ 0` intersect iff
`(k : ℤ) + (i : ℤ) ≡ (t : ℤ) + (j : ℤ) [ZMOD (d : ℤ)]` or `i = j`. -/
theorem nonempty_inter_fermatLine2_fermatLine2_iff {d : ℕ} {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) (k i t j : Fin d) :
    (fermatLine2 η v k i ∩ fermatLine2 η v t j).Nonempty ↔
      (((k : ℤ) + (i : ℤ)) ≡ ((t : ℤ) + (j : ℤ)) [ZMOD (d : ℤ)]) ∨ i = j := by
  have hcong : η ^ ((k : ℕ) + (i : ℕ)) = η ^ ((t : ℕ) + (j : ℕ)) ↔
      ((k : ℤ) + (i : ℤ)) ≡ ((t : ℤ) + (j : ℤ)) [ZMOD (d : ℤ)] := by
    rw [pow_eq_pow_iff_modEq k.pos hη]; push_cast; rfl
  rw [fermatLine2_def, fermatLine2_def, nonempty_inter_projectivization_iff, ← hcong]
  simp only [mem_fermatLine2Submodule_iff]
  constructor
  · rintro ⟨x, hx0, ⟨hx0i, hx1ki⟩, ⟨hx0j, hx1tj⟩⟩
    by_cases hx2 : x 2 = 0
    · have hx3 : x 3 ≠ 0 := fun h3 ↦ hx0 (vec_eq_zero_of_coords_zero
        (by simp [hx0i, h3]) (by simp [hx1ki, hx2]) hx2 h3)
      have hij : η ^ (i : ℕ) = η ^ (j : ℕ) :=
        mul_left_cancel₀ hv (mul_right_cancel₀ hx3 (hx0i.symm.trans hx0j))
      exact Or.inr (Fin.ext (hη.pow_inj i.isLt j.isLt hij))
    · exact Or.inl (mul_left_cancel₀ hv (mul_right_cancel₀ hx2 (hx1ki.symm.trans hx1tj)))
  · rintro (hpow | rfl)
    · refine ⟨![0, v * η ^ ((k : ℕ) + (i : ℕ)), 1, 0],
        fun h ↦ one_ne_zero (congrFun h 2), ?_, ?_⟩
      · simp
      · simp [hpow]
    · refine ⟨![v * η ^ (i : ℕ), 0, 0, 1], fun h ↦ one_ne_zero (congrFun h 3), ?_, ?_⟩ <;> simp

/-- For `[NeZero d]`, `IsPrimitiveRoot η d`, and `v ≠ 0`, `fermatLine2 η v k i` and
`fermatLine2 η v t j` are disjoint iff `phiPlusMap d (k, i) ≠ phiPlusMap d (t, j)` and `i ≠ j`. -/
theorem disjoint_fermatLine2_fermatLine2_iff {d : ℕ} [NeZero d] {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) (k i t j : Fin d) :
    Disjoint (fermatLine2 η v k i) (fermatLine2 η v t j) ↔
      phiPlusMap d (k, i) ≠ phiPlusMap d (t, j) ∧ i ≠ j := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    nonempty_inter_fermatLine2_fermatLine2_iff hη hv, not_or, ne_eq, phiPlusMap_eq_iff_modEq,
    add_comm (i : ℤ) (k : ℤ), add_comm (j : ℤ) (t : ℤ)]

/-- For `IsPrimitiveRoot η d`, `v ≠ 0`, and `k, i, t, j : Fin d`, `fermatLine1 η k i` and
`fermatLine2 η v t j` intersect iff
`v ^ 2 * η ^ ((t : ℕ) + 2 * (j : ℕ)) = η ^ ((k : ℕ) + 2 * (i : ℕ))`. -/
theorem nonempty_inter_fermatLine1_fermatLine2_iff {d : ℕ} {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) (k i t j : Fin d) :
    (fermatLine1 η k i ∩ fermatLine2 η v t j).Nonempty ↔
      v ^ 2 * η ^ ((t : ℕ) + 2 * (j : ℕ)) = η ^ ((k : ℕ) + 2 * (i : ℕ)) := by
  have hη0 : η ≠ 0 := ne_zero_of_isPrimitiveRoot_pos k.pos hη
  rw [fermatLine1_def, fermatLine2_def, nonempty_inter_projectivization_iff]
  simp only [mem_fermatLine1Submodule_iff, mem_fermatLine2Submodule_iff]
  constructor
  · rintro ⟨x, hx0, ⟨hx0ki, hx1i⟩, ⟨hx0j, hx1tj⟩⟩
    have hx2 : x 2 ≠ 0 := by
      intro h2
      have h0 : x 0 = 0 := by simp [hx0ki, h2]
      have h3 : x 3 = 0 := by
        have hmul : v * η ^ (j : ℕ) * x 3 = 0 := by rw [← hx0j, h0]
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hv (pow_ne_zero _ hη0))
      exact hx0 (vec_eq_zero_of_coords_zero h0 (by simp [hx1i, h3]) h2 h3)
    apply mul_right_cancel₀ hx2
    calc
      v ^ 2 * η ^ ((t : ℕ) + 2 * (j : ℕ)) * x 2
          = v * η ^ (j : ℕ) * (v * η ^ ((t : ℕ) + (j : ℕ)) * x 2) := by
            rw [show (t : ℕ) + 2 * (j : ℕ) = ((t : ℕ) + (j : ℕ)) + (j : ℕ) by omega,
              pow_add]
            ring
      _ = v * η ^ (j : ℕ) * (η ^ (i : ℕ) * x 3) := by rw [← hx1tj, hx1i]
      _ = η ^ (i : ℕ) * (v * η ^ (j : ℕ) * x 3) := by ring
      _ = η ^ (i : ℕ) * (η ^ ((k : ℕ) + (i : ℕ)) * x 2) := by rw [← hx0j, hx0ki]
      _ = η ^ ((k : ℕ) + 2 * (i : ℕ)) * x 2 := by
        rw [show (k : ℕ) + 2 * (i : ℕ) = (i : ℕ) + ((k : ℕ) + (i : ℕ)) by omega, pow_add]
        ring
  · intro hpow
    refine ⟨![η ^ ((k : ℕ) + (i : ℕ)) * (v * η ^ (j : ℕ)),
        η ^ (i : ℕ) * η ^ ((k : ℕ) + (i : ℕ)), v * η ^ (j : ℕ), η ^ ((k : ℕ) + (i : ℕ))],
      fun h ↦ pow_ne_zero ((k : ℕ) + (i : ℕ)) hη0 (congrFun h 3), ?_, ?_⟩
    · simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨by ring, ?_⟩
      calc
        η ^ (i : ℕ) * η ^ ((k : ℕ) + (i : ℕ)) = η ^ ((k : ℕ) + 2 * (i : ℕ)) := by
          rw [← pow_add]; congr 1; omega
        _ = v ^ 2 * η ^ ((t : ℕ) + 2 * (j : ℕ)) := hpow.symm
        _ = v * η ^ ((t : ℕ) + (j : ℕ)) * (v * η ^ (j : ℕ)) := by
          rw [show (t : ℕ) + 2 * (j : ℕ) = ((t : ℕ) + (j : ℕ)) + (j : ℕ) by omega, pow_add]
          ring

/-- For `IsPrimitiveRoot η d`, `v ≠ 0`, and `k, i, t, j : Fin d`, `fermatLine1 η k i` and
`fermatLine2 η v t j` are disjoint iff
`v ^ 2 * η ^ ((t : ℕ) + 2 * (j : ℕ)) ≠ η ^ ((k : ℕ) + 2 * (i : ℕ))`. -/
theorem disjoint_fermatLine1_fermatLine2_iff {d : ℕ} {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) (k i t j : Fin d) :
    Disjoint (fermatLine1 η k i) (fermatLine2 η v t j) ↔
      v ^ 2 * η ^ ((t : ℕ) + 2 * (j : ℕ)) ≠ η ^ ((k : ℕ) + 2 * (i : ℕ)) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    nonempty_inter_fermatLine1_fermatLine2_iff hη hv]

/-- For odd `d`, `-1 : ℂ` satisfies `(-1) ^ d = -1`. -/
theorem neg_one_pow_of_odd {d : ℕ} (hd : Odd d) : (-1 : ℂ) ^ d = -1 :=
  hd.neg_one_pow

/-- For `IsPrimitiveRoot η d` and `k, i, t, j : Fin d`, the lines `fermatLine1 η k i` and
`fermatLine2 η (-1) t j` intersect iff
`(k : ℤ) + 2 * (i : ℤ) ≡ (t : ℤ) + 2 * (j : ℤ) [ZMOD (d : ℤ)]`. -/
theorem nonempty_inter_fermatLine1_fermatLine2_neg_one_iff {d : ℕ} {η : ℂ}
    (hη : IsPrimitiveRoot η d) (k i t j : Fin d) :
    (fermatLine1 η k i ∩ fermatLine2 η (-1) t j).Nonempty ↔
      ((k : ℤ) + 2 * (i : ℤ)) ≡ ((t : ℤ) + 2 * (j : ℤ)) [ZMOD (d : ℤ)] := by
  rw [nonempty_inter_fermatLine1_fermatLine2_iff hη (by norm_num : (-1 : ℂ) ≠ 0),
    show (-1 : ℂ) ^ 2 = 1 by norm_num, one_mul, eq_comm, pow_eq_pow_iff_modEq k.pos hη]
  push_cast
  rfl

/-- For `[NeZero d]`, `IsPrimitiveRoot η d`, and `k, i, t, j : Fin d`, `fermatLine1 η k i` and
`fermatLine2 η (-1) t j` are disjoint if and only if `psiMap d (k, i) ≠ psiMap d (t, j)`. -/
theorem disjoint_fermatLine1_fermatLine2_neg_one_iff {d : ℕ} [NeZero d] {η : ℂ}
    (hη : IsPrimitiveRoot η d) (k i t j : Fin d) :
    Disjoint (fermatLine1 η k i) (fermatLine2 η (-1) t j) ↔
      psiMap d (k, i) ≠ psiMap d (t, j) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    nonempty_inter_fermatLine1_fermatLine2_neg_one_iff hη, ne_eq, psiMap_eq_iff_modEq]

/-- For odd `d`, `IsPrimitiveRoot η d`, and `v ^ d = -1`, there exists `m : Fin d` such that
`v = -η ^ (m : ℕ)`. -/
theorem exists_fin_pow_eq_neg_of_odd {d : ℕ} (hd : Odd d) {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) : ∃ m : Fin d, v = -η ^ (m : ℕ) := by
  have : NeZero d := ⟨hd.pos.ne'⟩
  have hnv : (-v) ^ d = 1 := by
    rw [neg_eq_neg_one_mul, mul_pow, neg_one_pow_of_odd hd, hv]
    norm_num
  obtain ⟨m, hm_lt, hm_eq⟩ := hη.eq_pow_of_pow_eq_one hnv
  exact ⟨⟨m, hm_lt⟩, by linear_combination hm_eq⟩

/-- When `d` is even, `η ^ d = 1`, and `v ^ d = -1`, `fermatLine1 η k i` and `fermatLine2 η v k j`
have empty intersection for all `k, i, j : ℕ`. -/
theorem fermatLine1_inter_fermatLine2_eq_empty_of_even {d : ℕ} (hd : Even d) {η v : ℂ}
    (hη : η ^ d = 1) (hv : v ^ d = -1) (k i j : ℕ) :
    fermatLine1 η k i ∩ fermatLine2 η v k j = ∅ := by
  have hd0 : d ≠ 0 := by rintro rfl; norm_num at hv
  have hv0 : v ≠ 0 := by rintro rfl; rw [zero_pow hd0] at hv; norm_num at hv
  have hη0 : η ≠ 0 := by rintro rfl; rw [zero_pow hd0] at hη; norm_num at hη
  rw [← Set.not_nonempty_iff_eq_empty, fermatLine1_def, fermatLine2_def,
    nonempty_inter_projectivization_iff]
  simp only [mem_fermatLine1Submodule_iff, mem_fermatLine2Submodule_iff]
  rintro ⟨x, hx0, ⟨hx0ki, hx1i⟩, ⟨hx0j, hx1kj⟩⟩
  have hx2 : x 2 ≠ 0 := by
    intro h2
    have h0 : x 0 = 0 := by simp [hx0ki, h2]
    have h3 : x 3 = 0 := by
      have hmul : v * η ^ j * x 3 = 0 := by rw [← hx0j, h0]
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hv0 (pow_ne_zero _ hη0))
    exact hx0 (vec_eq_zero_of_coords_zero h0 (by simp [hx1i, h3]) h2 h3)
  have hrel : v ^ 2 * η ^ (k + 2 * j) = η ^ (k + 2 * i) := by
    apply mul_right_cancel₀ hx2
    calc
      v ^ 2 * η ^ (k + 2 * j) * x 2
          = v * η ^ j * (v * η ^ (k + j) * x 2) := by
            rw [show k + 2 * j = (k + j) + j by omega, pow_add]; ring
      _ = v * η ^ j * (η ^ i * x 3) := by rw [← hx1kj, hx1i]
      _ = η ^ i * (v * η ^ j * x 3) := by ring
      _ = η ^ i * (η ^ (k + i) * x 2) := by rw [← hx0j, hx0ki]
      _ = η ^ (k + 2 * i) * x 2 := by
        rw [show k + 2 * i = i + (k + i) by omega, pow_add]; ring
  have hsq : v ^ 2 * η ^ (2 * j) = η ^ (2 * i) := by
    apply mul_left_cancel₀ (pow_ne_zero k hη0)
    calc
      η ^ k * (v ^ 2 * η ^ (2 * j)) = v ^ 2 * η ^ (k + 2 * j) := by rw [pow_add]; ring
      _ = η ^ (k + 2 * i) := hrel
      _ = η ^ k * η ^ (2 * i) := pow_add η k (2 * i)
  obtain ⟨r, hr⟩ := hd
  have hd_eq : 2 * r = d := by omega
  have hpow := congrArg (· ^ r) hsq
  have hlhs : (v ^ 2 * η ^ (2 * j)) ^ r = -1 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * j * r = (2 * r) * j by ring, hd_eq, pow_mul,
      hv, hη, one_pow, mul_one]
  have hrhs : (η ^ (2 * i)) ^ r = 1 := by
    rw [← pow_mul, show 2 * i * r = (2 * r) * i by ring, hd_eq, pow_mul, hη, one_pow]
  rw [hlhs, hrhs] at hpow
  norm_num at hpow

/-- When `d` is even, `η ^ d = 1`, and `v ^ d = -1`, `fermatLine1 η k i` and `fermatLine2 η v k j`
are disjoint for all `k, i, j : ℕ`. -/
theorem disjoint_fermatLine1_fermatLine2_of_even {d : ℕ} (hd : Even d) {η v : ℂ}
    (hη : η ^ d = 1) (hv : v ^ d = -1) (k i j : ℕ) :
    Disjoint (fermatLine1 η k i) (fermatLine2 η v k j) :=
  Set.disjoint_iff_inter_eq_empty.mpr
    (fermatLine1_inter_fermatLine2_eq_empty_of_even hd hη hv k i j)

end LineIntersections

/-! ### Part 2: Row/column bijections, fiber cardinalities, and diagonal skew families -/

section ModularFibrations

private lemma bijective_of_zmod_conj {d : ℕ} [NeZero d] {f : Fin d → Fin d}
    {g g' : ZMod d → ZMod d} (hleft : ∀ z, g' (g z) = z) (hright : ∀ z, g (g' z) = z)
    (hfg : ∀ x : Fin d, finEquivZMod d (f x) = g (finEquivZMod d x)) :
    Function.Bijective f := by
  have hg : Function.Bijective g := ⟨fun a b h ↦ by rw [← hleft a, h, hleft b],
    fun y ↦ ⟨g' y, hright y⟩⟩
  have hfeq : f = (finEquivZMod d).symm ∘ g ∘ finEquivZMod d :=
    funext fun x ↦ ((finEquivZMod d).eq_symm_apply).mpr (hfg x)
  rw [hfeq]
  exact (finEquivZMod d).symm.bijective.comp (hg.comp (finEquivZMod d).bijective)

/-- For `[NeZero d]` and fixed `i : Fin d`, `k ↦ psiMap d (k, i)` is a bijection on `Fin d`. -/
theorem bijective_psiMap_fst (d : ℕ) [NeZero d] (i : Fin d) :
    Function.Bijective (fun k : Fin d ↦ psiMap d (k, i)) :=
  bijective_of_zmod_conj (g := fun z ↦ z + 2 * (i : ZMod d))
    (g' := fun z ↦ z - 2 * (i : ZMod d)) (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun k ↦ by rw [finEquivZMod_psiMap, finEquivZMod_apply])

/-- For `[NeZero d]` and fixed `i : Fin d`, `k ↦ phiPlusMap d (k, i)` is a bijection on `Fin d`. -/
theorem bijective_phiPlusMap_fst (d : ℕ) [NeZero d] (i : Fin d) :
    Function.Bijective (fun k : Fin d ↦ phiPlusMap d (k, i)) :=
  bijective_of_zmod_conj (g := fun z ↦ (i : ZMod d) + z)
    (g' := fun z ↦ z - (i : ZMod d)) (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun k ↦ by rw [finEquivZMod_phiPlusMap, finEquivZMod_apply])

/-- For `[NeZero d]` and fixed `i : Fin d`, `k ↦ phiMinusMap d (k, i)` is a bijection on `Fin d`. -/
theorem bijective_phiMinusMap_fst (d : ℕ) [NeZero d] (i : Fin d) :
    Function.Bijective (fun k : Fin d ↦ phiMinusMap d (k, i)) :=
  bijective_of_zmod_conj (g := fun z ↦ (i : ZMod d) - z)
    (g' := fun z ↦ (i : ZMod d) - z) (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun k ↦ by rw [finEquivZMod_phiMinusMap, finEquivZMod_apply])

/-- For `[NeZero d]` and fixed `i : Fin d`, `k ↦ phiRevMinusMap d (k, i)` is a bijection on
`Fin d`. -/
theorem bijective_phiRevMinusMap_fst (d : ℕ) [NeZero d] (i : Fin d) :
    Function.Bijective (fun k : Fin d ↦ phiRevMinusMap d (k, i)) :=
  bijective_of_zmod_conj (g := fun z ↦ z - (i : ZMod d))
    (g' := fun z ↦ z + (i : ZMod d)) (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun k ↦ by rw [finEquivZMod_phiRevMinusMap, finEquivZMod_apply])

/-- For `[NeZero d]` and fixed `k : Fin d`, `i ↦ phiPlusMap d (k, i)` is a bijection on `Fin d`. -/
theorem bijective_phiPlusMap_snd (d : ℕ) [NeZero d] (k : Fin d) :
    Function.Bijective (fun i : Fin d ↦ phiPlusMap d (k, i)) :=
  bijective_of_zmod_conj (g := fun z ↦ z + (k : ZMod d))
    (g' := fun z ↦ z - (k : ZMod d)) (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun i ↦ by rw [finEquivZMod_phiPlusMap, finEquivZMod_apply])

/-- For `[NeZero d]` and fixed `k : Fin d`, `i ↦ phiMinusMap d (k, i)` is a bijection on `Fin d`. -/
theorem bijective_phiMinusMap_snd (d : ℕ) [NeZero d] (k : Fin d) :
    Function.Bijective (fun i : Fin d ↦ phiMinusMap d (k, i)) :=
  bijective_of_zmod_conj (g := fun z ↦ z - (k : ZMod d))
    (g' := fun z ↦ z + (k : ZMod d)) (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun i ↦ by rw [finEquivZMod_phiMinusMap, finEquivZMod_apply])

/-- For `[NeZero d]` and fixed `k : Fin d`, `i ↦ phiRevMinusMap d (k, i)` is a bijection on
`Fin d`. -/
theorem bijective_phiRevMinusMap_snd (d : ℕ) [NeZero d] (k : Fin d) :
    Function.Bijective (fun i : Fin d ↦ phiRevMinusMap d (k, i)) :=
  bijective_of_zmod_conj (g := fun z ↦ (k : ZMod d) - z)
    (g' := fun z ↦ (k : ZMod d) - z) (fun _ ↦ by ring) (fun _ ↦ by ring)
    (fun i ↦ by rw [finEquivZMod_phiRevMinusMap, finEquivZMod_apply])

/-- For odd `d` (`[NeZero d]`) and fixed `k : Fin d`, `i ↦ psiMap d (k, i)` is a bijection on
`Fin d`. -/
theorem bijective_psiMap_snd_of_odd {d : ℕ} [NeZero d] (hd : Odd d) (k : Fin d) :
    Function.Bijective (fun i : Fin d ↦ psiMap d (k, i)) := by
  obtain ⟨r, hr⟩ := hd
  have hzero : ((2 * r + 1 : ℕ) : ZMod d) = 0 := by rw [← hr, ZMod.natCast_self]
  push_cast at hzero
  have hinv : (2 : ZMod d) * (-(r : ZMod d)) = 1 := by linear_combination -hzero
  exact bijective_of_zmod_conj
    (g := fun z ↦ (k : ZMod d) + 2 * z)
    (g' := fun z ↦ (-(r : ZMod d)) * (z - (k : ZMod d)))
    (fun z ↦ by linear_combination z * hinv)
    (fun z ↦ by linear_combination (z - (k : ZMod d)) * hinv)
    (fun i ↦ by rw [finEquivZMod_psiMap, finEquivZMod_apply])

private lemma ncard_fiber_of_bijective_fst {d : ℕ} {F : Fin d × Fin d → Fin d}
    (hF : ∀ i : Fin d, Function.Bijective (fun k : Fin d ↦ F (k, i))) (u : Fin d) :
    (F ⁻¹' {u}).ncard = d := by
  let sec : Fin d → Fin d × Fin d := fun i ↦ (Function.surjInv (hF i).2 u, i)
  have hsec_inj : Function.Injective sec := fun i₁ i₂ h ↦ (Prod.mk.inj h).2
  have hrange : Set.range sec = F ⁻¹' {u} := by
    ext ⟨k, i⟩
    simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff, sec, Prod.mk.injEq]
    refine ⟨?_, fun hku ↦ ⟨i, ?_, rfl⟩⟩
    · rintro ⟨j, rfl, rfl⟩
      exact Function.surjInv_eq (hF j).2 u
    · exact (hF i).1 ((Function.surjInv_eq (hF i).2 u).trans hku.symm)
  rw [← hrange, Set.ncard_range_of_injective hsec_inj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Every fiber `psiMap d ⁻¹' {u}` (`[NeZero d]`) has cardinality `d`. -/
theorem ncard_fiber_psiMap (d : ℕ) [NeZero d] (u : Fin d) :
    (psiMap d ⁻¹' {u}).ncard = d :=
  ncard_fiber_of_bijective_fst (bijective_psiMap_fst d) u

/-- Every fiber `phiPlusMap d ⁻¹' {u}` (`[NeZero d]`) has cardinality `d`. -/
theorem ncard_fiber_phiPlusMap (d : ℕ) [NeZero d] (u : Fin d) :
    (phiPlusMap d ⁻¹' {u}).ncard = d :=
  ncard_fiber_of_bijective_fst (bijective_phiPlusMap_fst d) u

/-- Every fiber `phiMinusMap d ⁻¹' {u}` (`[NeZero d]`) has cardinality `d`. -/
theorem ncard_fiber_phiMinusMap (d : ℕ) [NeZero d] (u : Fin d) :
    (phiMinusMap d ⁻¹' {u}).ncard = d :=
  ncard_fiber_of_bijective_fst (bijective_phiMinusMap_fst d) u

/-- Every fiber `phiRevMinusMap d ⁻¹' {u}` (`[NeZero d]`) has cardinality `d`. -/
theorem ncard_fiber_phiRevMinusMap (d : ℕ) [NeZero d] (u : Fin d) :
    (phiRevMinusMap d ⁻¹' {u}).ncard = d :=
  ncard_fiber_of_bijective_fst (bijective_phiRevMinusMap_fst d) u

private lemma image_fiber_eq {α β γ : Type*} (F : α → β) (L : α → γ) (u : β) :
    {y : γ | ∃ p : α, F p = u ∧ y = L p} = L '' (F ⁻¹' {u}) := by
  ext y
  simp [eq_comm]

/-- For `[NeZero d]` and `IsPrimitiveRoot η d`, the anti-diagonal fiber family
`diagFamily0Plus d η u` is a skew subfamily of `fermatFamily0 d η`. -/
theorem isSkewFamilyIn_diagFamily0Plus {d : ℕ} [NeZero d] {η : ℂ}
    (hη : IsPrimitiveRoot η d) (u : Fin d) :
    IsSkewFamilyIn (fermatFamily0 d η) (diagFamily0Plus d η u) := by
  rw [isSkewFamilyIn_iff]
  refine ⟨diagFamily0Plus_subset_fermatFamily0 d η u, ?_⟩
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
  obtain ⟨⟨k₁, i₁⟩, hp₁, rfl⟩ := mem_diagFamily0Plus_iff.mp hℓ₁
  obtain ⟨⟨k₂, i₂⟩, hp₂, rfl⟩ := mem_diagFamily0Plus_iff.mp hℓ₂
  dsimp only at hne ⊢
  rw [disjoint_fermatLine0_fermatLine0_iff hη]
  refine ⟨fun hk ↦ ?_, fun hi ↦ ?_⟩
  · subst hk
    have hi := (bijective_phiPlusMap_snd d k₁).1 (hp₁.trans hp₂.symm)
    subst hi; exact hne rfl
  · subst hi
    have hk := (bijective_phiPlusMap_fst d i₁).1 (hp₁.trans hp₂.symm)
    subst hk; exact hne rfl

/-- For `[NeZero d]` and `IsPrimitiveRoot η d`, `diagFamily0Plus d η u` has cardinality `d`. -/
theorem ncard_diagFamily0Plus {d : ℕ} [NeZero d] {η : ℂ}
    (hη : IsPrimitiveRoot η d) (u : Fin d) :
    (diagFamily0Plus d η u).ncard = d := by
  rw [diagFamily0Plus_def, image_fiber_eq (phiPlusMap d) (fun p ↦ fermatLine0 η p.1 p.2) u,
    Set.ncard_image_of_injective _ (fermatLine0_injective hη), ncard_fiber_phiPlusMap]

/-- For `[NeZero d]` and `IsPrimitiveRoot η d`, the diagonal fiber family
`diagFamily0Minus d η u` is a skew subfamily of `fermatFamily0 d η`. -/
theorem isSkewFamilyIn_diagFamily0Minus {d : ℕ} [NeZero d] {η : ℂ}
    (hη : IsPrimitiveRoot η d) (u : Fin d) :
    IsSkewFamilyIn (fermatFamily0 d η) (diagFamily0Minus d η u) := by
  rw [isSkewFamilyIn_iff]
  refine ⟨diagFamily0Minus_subset_fermatFamily0 d η u, ?_⟩
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
  obtain ⟨⟨k₁, i₁⟩, hp₁, rfl⟩ := mem_diagFamily0Minus_iff.mp hℓ₁
  obtain ⟨⟨k₂, i₂⟩, hp₂, rfl⟩ := mem_diagFamily0Minus_iff.mp hℓ₂
  dsimp only at hne ⊢
  rw [disjoint_fermatLine0_fermatLine0_iff hη]
  refine ⟨fun hk ↦ ?_, fun hi ↦ ?_⟩
  · subst hk
    have hi := (bijective_phiMinusMap_snd d k₁).1 (hp₁.trans hp₂.symm)
    subst hi; exact hne rfl
  · subst hi
    have hk := (bijective_phiMinusMap_fst d i₁).1 (hp₁.trans hp₂.symm)
    subst hk; exact hne rfl

/-- For `[NeZero d]` and `IsPrimitiveRoot η d`, `diagFamily0Minus d η u` has cardinality `d`. -/
theorem ncard_diagFamily0Minus {d : ℕ} [NeZero d] {η : ℂ}
    (hη : IsPrimitiveRoot η d) (u : Fin d) :
    (diagFamily0Minus d η u).ncard = d := by
  rw [diagFamily0Minus_def, image_fiber_eq (phiMinusMap d) (fun p ↦ fermatLine0 η p.1 p.2) u,
    Set.ncard_image_of_injective _ (fermatLine0_injective hη), ncard_fiber_phiMinusMap]

/-- For `s = 1` or `s = 2`, `[NeZero d]`, `IsPrimitiveRoot η d`, and `v ≠ 0`, the fiber family
`diagFamily12 s d η v u` is a skew subfamily of `fermatFamily s d η v`. -/
theorem isSkewFamilyIn_diagFamily12 {s : Fin 3} (hs : s = 1 ∨ s = 2) {d : ℕ} [NeZero d] {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) (u : Fin d) :
    IsSkewFamilyIn (fermatFamily s d η v) (diagFamily12 s d η v u) := by
  rw [isSkewFamilyIn_iff]
  refine ⟨diagFamily12_subset_fermatFamily s d η v u, ?_⟩
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
  obtain ⟨⟨k₁, i₁⟩, hp₁, rfl⟩ := mem_diagFamily12_iff.mp hℓ₁
  obtain ⟨⟨k₂, i₂⟩, hp₂, rfl⟩ := mem_diagFamily12_iff.mp hℓ₂
  dsimp only at hne ⊢
  have hi_ne : i₁ ≠ i₂ := by
    rintro rfl
    have hk := (bijective_psiMap_fst d i₁).1 (hp₁.trans hp₂.symm)
    subst hk; exact hne rfl
  have hphi_ne : phiPlusMap d (k₁, i₁) ≠ phiPlusMap d (k₂, i₂) := by
    intro hphi
    have hpsi_z : (k₁ : ZMod d) + 2 * (i₁ : ZMod d) = (k₂ : ZMod d) + 2 * (i₂ : ZMod d) := by
      simpa using congrArg (finEquivZMod d) (hp₁.trans hp₂.symm)
    have hphi_z : (i₁ : ZMod d) + (k₁ : ZMod d) = (i₂ : ZMod d) + (k₂ : ZMod d) := by
      simpa using congrArg (finEquivZMod d) hphi
    have hi_z : finEquivZMod d i₁ = finEquivZMod d i₂ := by
      rw [finEquivZMod_apply, finEquivZMod_apply]
      linear_combination hpsi_z - hphi_z
    exact hi_ne ((finEquivZMod d).injective hi_z)
  rcases hs with rfl | rfl
  · simpa [disjoint_fermatLine1_fermatLine1_iff hη] using ⟨hphi_ne, hi_ne⟩
  · simpa [disjoint_fermatLine2_fermatLine2_iff hη hv] using ⟨hphi_ne, hi_ne⟩

/-- For `[NeZero d]`, `IsPrimitiveRoot η d`, and `v ≠ 0`, `diagFamily12 s d η v u` has cardinality
`d` for every `s : Fin 3` and `u : Fin d`. -/
theorem ncard_diagFamily12 (s : Fin 3) {d : ℕ} [NeZero d] {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) (u : Fin d) :
    (diagFamily12 s d η v u).ncard = d := by
  rw [diagFamily12_def, image_fiber_eq (psiMap d) (fun p ↦ fermatLine s η v p.1 p.2) u,
    Set.ncard_image_of_injective _ (fermatLine_injective s hη hv), ncard_fiber_psiMap]

end ModularFibrations

end Papers.arxiv_2403_15666
