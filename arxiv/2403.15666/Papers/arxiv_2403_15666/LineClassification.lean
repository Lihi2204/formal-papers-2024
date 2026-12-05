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

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Classification of Lines on Fermat Surfaces

Complete classification and cardinality of projective lines on the smooth complex projective Fermat
surface `F_d ⊆ ℙ³(ℂ)` cut out by `x^d - y^d - z^d + w^d = 0` for `3 ≤ d`, following Section 1 of
Sally Andria, Jacqueline Rojas, and Wállace Mangueira, *Maximal number of Skew lines on Fermat
Surfaces* (`arXiv:2403.15666v1`).

Stratifying `fermatLines d` by incidence with the reference coordinate line `refLineXY = Z(x, y)`
partitions the lines on `F_d` into those meeting `Z(x, y)` (forming `fermatFamily0 d η`) and those
disjoint from `Z(x, y)` (forming the disjoint union `fermatFamily1 d η ∪ fermatFamily2 d η v`),
yielding `fermatLines d = fermatFamily0 d η ∪ fermatFamily1 d η ∪ fermatFamily2 d η v` and exact
cardinality `(fermatLines d).ncard = 3 * d ^ 2`.

## Main declarations

- **Incidence with `refLineXY = Z(x, y)`**: `nonempty_inter_fermatLine0_refLineXY`,
  `disjoint_fermatLine1_refLineXY`, `disjoint_fermatLine2_refLineXY`.
- **Pairwise disjointness of the families `L^0`, `L^1`, `L^2`**:
  `disjoint_fermatFamily0_fermatFamily1`, `disjoint_fermatFamily0_fermatFamily2`,
  `disjoint_fermatFamily1_fermatFamily2`, `pairwiseDisjoint_fermatFamily`.
- **Stratification by `refLineXY`**: `fermatFamily0_eq_setOf_inter_refLineXY`,
  `fermatFamily1_union_fermatFamily2_eq_setOf_disjoint_refLineXY`.
- **Classification, finiteness, and exact line count**: `fermatLines_eq_union`,
  `fermatLines_eq_iUnion_fermatFamily`, `finite_fermatLines`, `ncard_fermatLines`.

## Source correspondence

- Section 1 (`Lines on Fermat surfaces`, `\label{prop:3d2lines}`):
  `nonempty_inter_fermatLine0_refLineXY`, `disjoint_fermatLine1_refLineXY`,
  `disjoint_fermatLine2_refLineXY`, `disjoint_fermatFamily0_fermatFamily1`,
  `disjoint_fermatFamily0_fermatFamily2`, `disjoint_fermatFamily1_fermatFamily2`,
  `pairwiseDisjoint_fermatFamily`, `fermatFamily0_eq_setOf_inter_refLineXY`,
  `fermatFamily1_union_fermatFamily2_eq_setOf_disjoint_refLineXY`, `fermatLines_eq_union`,
  `fermatLines_eq_iUnion_fermatFamily`, `finite_fermatLines`, `ncard_fermatLines`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2403_15666

/-! ### Part 1: Incidence of explicit lines with `refLineXY` -/

section IncidenceRefLineXY

/-- Every first-family line `fermatLine0 η k i` meets the reference coordinate line
`refLineXY = Z(x, y)` (for instance at `[0 : 0 : 1 : η ^ k]`). -/
theorem nonempty_inter_fermatLine0_refLineXY (η : ℂ) (k i : ℕ) :
    (fermatLine0 η k i ∩ refLineXY).Nonempty := by
  rw [fermatLine0_def, refLineXY_def, nonempty_inter_projectivization_iff]
  refine ⟨![0, 0, 1, η ^ k], fun h ↦ one_ne_zero (congrFun h 2), ?_,
    mem_refLineXYSubmodule_iff.mpr ⟨rfl, rfl⟩⟩
  rw [mem_fermatLine0Submodule_iff]
  simp

/-- When `η ≠ 0`, every second-family line `fermatLine1 η k i` is disjoint from `refLineXY`. -/
theorem disjoint_fermatLine1_refLineXY {η : ℂ} (hη : η ≠ 0) (k i : ℕ) :
    Disjoint (fermatLine1 η k i) refLineXY := by
  rw [fermatLine1_def, refLineXY_def, disjoint_projectivization_iff, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
  rw [mem_fermatLine1Submodule_iff] at hx1
  rw [mem_refLineXYSubmodule_iff] at hx2
  have hx20 : x 2 = 0 :=
    (mul_eq_zero.mp (hx2.1.symm.trans hx1.1).symm).resolve_left (pow_ne_zero _ hη)
  have hx30 : x 3 = 0 :=
    (mul_eq_zero.mp (hx2.2.symm.trans hx1.2).symm).resolve_left (pow_ne_zero _ hη)
  ext j; fin_cases j <;> [exact hx2.1; exact hx2.2; exact hx20; exact hx30]

/-- When `η ≠ 0` and `v ≠ 0`, every third-family line `fermatLine2 η v k i` is disjoint from
`refLineXY`. -/
theorem disjoint_fermatLine2_refLineXY {η v : ℂ} (hη : η ≠ 0) (hv : v ≠ 0) (k i : ℕ) :
    Disjoint (fermatLine2 η v k i) refLineXY := by
  rw [fermatLine2_def, refLineXY_def, disjoint_projectivization_iff, Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
  rw [mem_fermatLine2Submodule_iff] at hx1
  rw [mem_refLineXYSubmodule_iff] at hx2
  have hx30 : x 3 = 0 := (mul_eq_zero.mp (hx2.1.symm.trans hx1.1).symm).resolve_left
    (mul_ne_zero hv (pow_ne_zero _ hη))
  have hx20 : x 2 = 0 := (mul_eq_zero.mp (hx2.2.symm.trans hx1.2).symm).resolve_left
    (mul_ne_zero hv (pow_ne_zero _ hη))
  ext j; fin_cases j <;> [exact hx2.1; exact hx2.2; exact hx20; exact hx30]

end IncidenceRefLineXY

/-! ### Part 2: Pairwise disjointness of the line families `L^0`, `L^1`, `L^2` -/

section DisjointFamilies

/-- The first and second Fermat line families `fermatFamily0 d η` and `fermatFamily1 d η` share no
common line. -/
theorem disjoint_fermatFamily0_fermatFamily1 (d : ℕ) (η : ℂ) :
    Disjoint (fermatFamily0 d η) (fermatFamily1 d η) := by
  rw [Set.disjoint_left]
  intro ℓ h0 h1
  obtain ⟨p, rfl⟩ := mem_fermatFamily0_iff.mp h0
  obtain ⟨q, hq⟩ := mem_fermatFamily1_iff.mp h1
  rw [fermatLine0_def, fermatLine1_def, projectivization_coe_eq_iff, Submodule.ext_iff] at hq
  have hmem := (hq (![1, η ^ (p.2 : ℕ), 0, 0] : Fin 4 → ℂ)).mp
    (mem_fermatLine0Submodule_iff.mpr ⟨by simp, by simp⟩)
  rw [mem_fermatLine1Submodule_iff] at hmem
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using hmem.1)

/-- The first and third Fermat line families `fermatFamily0 d η` and `fermatFamily2 d η v` share no
common line. -/
theorem disjoint_fermatFamily0_fermatFamily2 (d : ℕ) (η v : ℂ) :
    Disjoint (fermatFamily0 d η) (fermatFamily2 d η v) := by
  rw [Set.disjoint_left]
  intro ℓ h0 h2
  obtain ⟨p, rfl⟩ := mem_fermatFamily0_iff.mp h0
  obtain ⟨q, hq⟩ := mem_fermatFamily2_iff.mp h2
  rw [fermatLine0_def, fermatLine2_def, projectivization_coe_eq_iff, Submodule.ext_iff] at hq
  have hmem := (hq (![1, η ^ (p.2 : ℕ), 0, 0] : Fin 4 → ℂ)).mp
    (mem_fermatLine0Submodule_iff.mpr ⟨by simp, by simp⟩)
  rw [mem_fermatLine2Submodule_iff] at hmem
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using hmem.1)

/-- When `η ^ d = 1` and `v ^ d = -1`, the second and third Fermat line families
`fermatFamily1 d η` and `fermatFamily2 d η v` share no common line. -/
theorem disjoint_fermatFamily1_fermatFamily2 {d : ℕ} {η v : ℂ} (hη : η ^ d = 1) (hv : v ^ d = -1) :
    Disjoint (fermatFamily1 d η) (fermatFamily2 d η v) := by
  rw [Set.disjoint_left]
  intro ℓ h1 h2
  obtain ⟨p, rfl⟩ := mem_fermatFamily1_iff.mp h1
  obtain ⟨q, hq⟩ := mem_fermatFamily2_iff.mp h2
  rw [fermatLine1_def, fermatLine2_def, projectivization_coe_eq_iff, Submodule.ext_iff] at hq
  have hmem := (hq ![η ^ ((p.1 : ℕ) + (p.2 : ℕ)), η ^ (p.2 : ℕ), 1, 1]).mp
    (mem_fermatLine1Submodule_iff.mpr ⟨by simp, by simp⟩)
  rw [mem_fermatLine2Submodule_iff] at hmem
  have heq : η ^ (p.2 : ℕ) = v * η ^ ((q.1 : ℕ) + (q.2 : ℕ)) := by simpa using hmem.2
  have hpow : (η ^ (p.2 : ℕ)) ^ d = (v * η ^ ((q.1 : ℕ) + (q.2 : ℕ))) ^ d := congrArg (· ^ d) heq
  rw [← pow_mul, mul_comm (p.2 : ℕ) d, pow_mul, hη, one_pow, mul_pow, hv, ← pow_mul,
    mul_comm ((q.1 : ℕ) + (q.2 : ℕ)) d, pow_mul, hη, one_pow, mul_one] at hpow
  norm_num at hpow

/-- When `η ^ d = 1` and `v ^ d = -1`, the three Fermat line families `fermatFamily s d η v`
(`s : Fin 3`) are pairwise disjoint. -/
theorem pairwiseDisjoint_fermatFamily {d : ℕ} {η v : ℂ} (hη : η ^ d = 1) (hv : v ^ d = -1) :
    (Set.univ : Set (Fin 3)).PairwiseDisjoint (fun s ↦ fermatFamily s d η v) := by
  intro s₁ _ s₂ _ hne
  change Disjoint (fermatFamily s₁ d η v) (fermatFamily s₂ d η v)
  fin_cases s₁ <;> fin_cases s₂ <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, fermatFamily_zero, fermatFamily_one,
      fermatFamily_two]
  · exact (hne rfl).elim
  · exact disjoint_fermatFamily0_fermatFamily1 d η
  · exact disjoint_fermatFamily0_fermatFamily2 d η v
  · exact (disjoint_fermatFamily0_fermatFamily1 d η).symm
  · exact (hne rfl).elim
  · exact disjoint_fermatFamily1_fermatFamily2 hη hv
  · exact (disjoint_fermatFamily0_fermatFamily2 d η v).symm
  · exact (disjoint_fermatFamily1_fermatFamily2 hη hv).symm
  · exact (hne rfl).elim

end DisjointFamilies

/-! ### Part 3: Stratification of `fermatLines d` by `refLineXY` -/

section Stratification

private lemma eq_of_le_of_finrank_two {W₀ W : Submodule ℂ (Fin 4 → ℂ)}
    (h₀ : IsProjectiveLine (W₀.projectivization : Set (ℙ ℂ (Fin 4 → ℂ))))
    (hW : Module.finrank ℂ W = 2) (hle : W₀ ≤ W) : W₀ = W := by
  obtain ⟨W', hW'2, hW'eq⟩ := isProjectiveLine_iff.mp h₀
  have hfin₀ : Module.finrank ℂ W₀ = 2 := by rwa [projectivization_coe_eq_iff.mp hW'eq]
  exact Submodule.eq_of_le_of_finrank_eq hle (hfin₀.trans hW.symm)

private lemma exists_fin_pow_eq_of_pow_eq_one {d : ℕ} (hd : 1 ≤ d) {η z : ℂ}
    (hη : IsPrimitiveRoot η d) (hz : z ^ d = 1) : ∃ k : Fin d, η ^ (k : ℕ) = z := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨k, hk, rfl⟩ := hη.eq_pow_of_pow_eq_one hz
  exact ⟨⟨k, hk⟩, rfl⟩

private lemma ne_zero_of_pow_eq_one {d : ℕ} (hd : d ≠ 0) {z : ℂ} (hz : z ^ d = 1) : z ≠ 0 := by
  rintro rfl
  rw [zero_pow hd] at hz
  norm_num at hz

private lemma ne_zero_of_pow_eq_neg_one {d : ℕ} {v : ℂ} (hv : v ^ d = -1) : v ≠ 0 := by
  rintro rfl
  rcases eq_or_ne d 0 with rfl | hd
  · norm_num at hv
  · rw [zero_pow hd] at hv; norm_num at hv

private lemma coeff_C_add_C_mul_X_pow (a c : ℂ) {d m : ℕ} (hm : m ≤ d) :
    ((Polynomial.C a + Polynomial.C c * Polynomial.X) ^ d).coeff m =
      c ^ m * a ^ (d - m) * (d.choose m : ℂ) := by
  rw [add_comm, add_pow, ← Polynomial.lcoeff_apply (R := ℂ), map_sum]
  have hterm (j : ℕ) :
      (Polynomial.lcoeff ℂ m) ((Polynomial.C c * Polynomial.X) ^ j * Polynomial.C a ^ (d - j) *
        (d.choose j : Polynomial ℂ)) =
        if m = j then c ^ j * a ^ (d - j) * (d.choose j : ℂ) else 0 := by
    rw [Polynomial.lcoeff_apply]
    have hpoly : (Polynomial.C c * Polynomial.X) ^ j * Polynomial.C a ^ (d - j) *
        (d.choose j : Polynomial ℂ) =
        Polynomial.C (c ^ j * a ^ (d - j) * (d.choose j : ℂ)) * Polynomial.X ^ j := by
      calc
        (Polynomial.C c * Polynomial.X) ^ j * Polynomial.C a ^ (d - j) *
            (d.choose j : Polynomial ℂ)
          = (Polynomial.C (c ^ j) * Polynomial.C (a ^ (d - j)) * Polynomial.C (d.choose j : ℂ)) *
              Polynomial.X ^ j := by
            rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, Polynomial.C_eq_natCast]; ring
        _ = Polynomial.C (c ^ j * a ^ (d - j) * (d.choose j : ℂ)) * Polynomial.X ^ j := by
            rw [← Polynomial.C_mul, ← Polynomial.C_mul]
    rw [hpoly, Polynomial.coeff_C_mul_X_pow]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega))]

/-- For `2 ≤ d` and a primitive `d`-th root of unity `η`, the first family `fermatFamily0 d η`
consists precisely of the lines on `fermatSurface d` that meet `refLineXY = Z(x, y)`. -/
theorem fermatFamily0_eq_setOf_inter_refLineXY {d : ℕ} (hd : 2 ≤ d) {η : ℂ}
    (hη : IsPrimitiveRoot η d) :
    fermatFamily0 d η = {ℓ ∈ fermatLines d | (ℓ ∩ refLineXY).Nonempty} := by
  ext ℓ
  refine ⟨fun h0 ↦ ?_, fun ⟨hℓ, hinter⟩ ↦ ?_⟩
  · obtain ⟨p, rfl⟩ := mem_fermatFamily0_iff.mp h0
    exact ⟨fermatLine0_mem_fermatLines hη.pow_eq_one p.1 p.2,
      nonempty_inter_fermatLine0_refLineXY η p.1 p.2⟩
  · have hℓ' := hℓ
    obtain ⟨hLine, hSurf⟩ := mem_fermatLines_iff.mp hℓ
    obtain ⟨W, hW2, rfl⟩ := isProjectiveLine_iff.mp hLine
    rw [projectivization_subset_fermatSurface_iff] at hSurf
    rw [refLineXY_def, nonempty_inter_projectivization_iff] at hinter
    obtain ⟨p, hp0, hpW, hpRef⟩ := hinter
    rw [mem_refLineXYSubmodule_iff] at hpRef
    have hp_surf := hSurf p hpW
    rw [hpRef.1, hpRef.2, zero_pow (by omega : d ≠ 0), sub_self, zero_sub] at hp_surf
    have hp2 : p 2 ≠ 0 := by
      intro hp20
      rw [hp20, zero_pow (by omega : d ≠ 0), neg_zero, zero_add] at hp_surf
      have hp30 : p 3 = 0 := eq_zero_of_pow_eq_zero hp_surf
      apply hp0; ext j; fin_cases j <;> [exact hpRef.1; exact hpRef.2; exact hp20; exact hp30]
    let p' : Fin 4 → ℂ := (p 2)⁻¹ • p
    have hp'W : p' ∈ W := W.smul_mem (p 2)⁻¹ hpW
    have hp'0 : p' 0 = 0 := by simp [p', hpRef.1]
    have hp'1 : p' 1 = 0 := by simp [p', hpRef.2]
    have hp'2 : p' 2 = 1 := inv_mul_cancel₀ hp2
    have hw0_pow : p' 3 ^ d = 1 := by
      have h := hSurf p' hp'W
      rw [hp'0, hp'1, hp'2, zero_pow (by omega : d ≠ 0), one_pow] at h
      linear_combination h
    obtain ⟨k, hk⟩ := exists_fin_pow_eq_of_pow_eq_one (by omega) hη hw0_pow
    have hp'_eq : p' = ![0, 0, 1, η ^ (k : ℕ)] := by
      ext j; fin_cases j <;> [exact hp'0; exact hp'1; exact hp'2; exact hk.symm]
    have hnot_le : ¬ W ≤ refLineXYSubmodule := by
      intro hle
      have hWref : W = refLineXYSubmodule := by
        obtain ⟨W', hW'2, hW'eq⟩ := isProjectiveLine_iff.mp isProjectiveLine_refLineXY
        have hfinRef : Module.finrank ℂ refLineXYSubmodule = 2 := by
          rwa [projectivization_coe_eq_iff.mp (refLineXY_def.symm.trans hW'eq)]
        exact Submodule.eq_of_le_of_finrank_eq hle (hW2.trans hfinRef.symm)
      rw [hWref, ← refLineXY_def] at hℓ'
      exact not_refLineXY_mem_fermatLines (by omega) hℓ'
    rw [IsConcreteLE.not_le_iff_exists] at hnot_le
    obtain ⟨q, hqW, hqRef⟩ := hnot_le
    rw [mem_refLineXYSubmodule_iff] at hqRef
    let q' : Fin 4 → ℂ := q - (q 2) • p'
    have hq'W : q' ∈ W := W.sub_mem hqW (W.smul_mem (q 2) hp'W)
    let α := q' 0
    let β := q' 1
    let γ := q' 3
    have hq'0 : q' 0 = q 0 := by simp [q', hp'0]
    have hq'1 : q' 1 = q 1 := by simp [q', hp'1]
    have hq'2 : q' 2 = 0 := by simp [q', hp'2]
    have hαβ : ¬ (α = 0 ∧ β = 0) := by rwa [← hq'0, ← hq'1] at hqRef
    let P : Polynomial ℂ :=
      Polynomial.C (α ^ d - β ^ d) - Polynomial.X ^ d +
        (Polynomial.C γ + Polynomial.C (η ^ (k : ℕ)) * Polynomial.X) ^ d
    have hPeval : ∀ u : ℂ, P.eval u = 0 := by
      intro u
      have hu := hSurf (q' + u • p') (W.add_mem hq'W (W.smul_mem u hp'W))
      have hc0 : (q' + u • p') 0 = α := by simp [α, hp'0]
      have hc1 : (q' + u • p') 1 = β := by simp [β, hp'1]
      have hc2 : (q' + u • p') 2 = u := by simp [hq'2, hp'2]
      have hc3 : (q' + u • p') 3 = γ + η ^ (k : ℕ) * u := by simp [γ, hp'_eq, mul_comm]
      rw [hc0, hc1, hc2, hc3] at hu
      simpa [P] using hu
    have hP0 : P = 0 := Polynomial.funext fun u ↦ by rw [hPeval u, Polynomial.eval_zero]
    have hcoeff : P.coeff (d - 1) = 0 := by rw [hP0, Polynomial.coeff_zero]
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
      Polynomial.coeff_X_pow, ite_eq_right (by omega : d - 1 ≠ 0),
      ite_eq_right (by omega : d - 1 ≠ d), sub_zero, zero_add,
      coeff_C_add_C_mul_X_pow γ (η ^ (k : ℕ)) (by omega : d - 1 ≤ d)] at hcoeff
    have hsub1 : d - (d - 1) = 1 := by omega
    rw [hsub1, pow_one, Nat.choose_symm (by omega : 1 ≤ d), Nat.choose_one_right] at hcoeff
    have hη0 : η ≠ 0 := hη.ne_zero (by omega)
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hγ0 : γ = 0 := by
      rcases mul_eq_zero.mp hcoeff with h1 | h2
      · exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (pow_ne_zero _ hη0))
      · exact (hd0 h2).elim
    have hαd : α ^ d = β ^ d := by
      have h0 := hPeval 0
      simp only [P, hγ0, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero,
        zero_pow (by omega : d ≠ 0), sub_zero] at h0
      exact sub_eq_zero.mp h0
    have hα0 : α ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega : d ≠ 0)] at hαd
      exact hαβ ⟨h0, eq_zero_of_pow_eq_zero hαd.symm⟩
    have hβα : (β / α) ^ d = 1 := by rw [div_pow, ← hαd, div_self (pow_ne_zero _ hα0)]
    obtain ⟨i, hi⟩ := exists_fin_pow_eq_of_pow_eq_one (by omega) hη hβα
    have hβ_eq : β = η ^ (i : ℕ) * α := by rw [hi, div_mul_cancel₀ _ hα0]
    let q'' : Fin 4 → ℂ := α⁻¹ • q'
    have hq''W : q'' ∈ W := W.smul_mem α⁻¹ hq'W
    have hq''_eq : q'' = ![1, η ^ (i : ℕ), 0, 0] := by
      ext j; fin_cases j
      · exact inv_mul_cancel₀ hα0
      · change α⁻¹ * β = η ^ (i : ℕ); rw [hβ_eq, mul_comm (η ^ (i : ℕ)) α, inv_mul_cancel_left₀ hα0]
      · simp [q'', hq'2]
      · change α⁻¹ * γ = 0; simp [hγ0]
    have hle : fermatLine0Submodule η k i ≤ W := by
      intro x hx
      rw [mem_fermatLine0Submodule_iff] at hx
      have hxeq : x = x 0 • q'' + x 2 • p' := by
        ext j; fin_cases j <;> simp [hq''_eq, hp'_eq, hx.1, hx.2, mul_comm]
      rw [hxeq]
      exact W.add_mem (W.smul_mem _ hq''W) (W.smul_mem _ hp'W)
    have hWeq : fermatLine0Submodule η k i = W :=
      eq_of_le_of_finrank_two (fermatLine0_def η k i ▸ isProjectiveLine_fermatLine0 η k i) hW2 hle
    exact mem_fermatFamily0_iff.mpr
      ⟨(k, i), by rw [fermatLine0_def, projectivization_coe_eq_iff, hWeq]⟩

private lemma eq_cases_of_disjoint_refLineXY_poly {d : ℕ} (hd : 3 ≤ d) {α β γ δ : ℂ}
    (hαβ : α ^ d - β ^ d = 1) (hδγ : δ ^ d - γ ^ d = 1)
    (hpoly : ∀ t : ℂ, (α + γ * t) ^ d - (β + δ * t) ^ d - 1 + t ^ d = 0) :
    (α ^ d = 1 ∧ β = 0 ∧ γ = 0 ∧ δ ^ d = 1) ∨
      (α = 0 ∧ β ^ d = -1 ∧ γ ^ d = -1 ∧ δ = 0) := by
  let Q : Polynomial ℂ :=
    (Polynomial.C α + Polynomial.C γ * Polynomial.X) ^ d -
      (Polynomial.C β + Polynomial.C δ * Polynomial.X) ^ d - 1 + Polynomial.X ^ d
  have hQ0 : Q = 0 := Polynomial.funext fun t ↦ by simpa [Q] using hpoly t
  have hQ1 : Q.coeff 1 = 0 := by rw [hQ0, Polynomial.coeff_zero]
  have hQ2 : Q.coeff 2 = 0 := by rw [hQ0, Polynomial.coeff_zero]
  simp only [Q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_X_pow, ite_eq_right (by omega : (1 : ℕ) ≠ 0),
    ite_eq_right (by omega : 1 ≠ d), coeff_C_add_C_mul_X_pow α γ (by omega : 1 ≤ d),
    coeff_C_add_C_mul_X_pow β δ (by omega : 1 ≤ d), sub_zero, add_zero, pow_one] at hQ1
  simp only [Q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
    Polynomial.coeff_X_pow, ite_eq_right (by omega : (2 : ℕ) ≠ 0),
    ite_eq_right (by omega : 2 ≠ d), coeff_C_add_C_mul_X_pow α γ (by omega : 2 ≤ d),
    coeff_C_add_C_mul_X_pow β δ (by omega : 2 ≤ d), sub_zero, add_zero] at hQ2
  have hc1_ne : (d.choose 1 : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
  have hc2_ne : (d.choose 2 : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
  have heq1 : α ^ (d - 1) * γ = β ^ (d - 1) * δ := by
    have h : (γ * α ^ (d - 1) - δ * β ^ (d - 1)) * (d.choose 1 : ℂ) = 0 := by
      linear_combination hQ1
    linear_combination (mul_eq_zero.mp h).resolve_right hc1_ne
  have heq2 : α ^ (d - 2) * γ ^ 2 = β ^ (d - 2) * δ ^ 2 := by
    have h : (γ ^ 2 * α ^ (d - 2) - δ ^ 2 * β ^ (d - 2)) * (d.choose 2 : ℂ) = 0 := by
      linear_combination hQ2
    linear_combination (mul_eq_zero.mp h).resolve_right hc2_ne
  have hα_split : α ^ (d - 1) = α ^ (d - 2) * α := by rw [← pow_succ]; congr 1; omega
  have hβ_split : β ^ (d - 1) = β ^ (d - 2) * β := by rw [← pow_succ]; congr 1; omega
  have hfac : β ^ (d - 2) * δ * (β * γ - α * δ) = 0 := by
    calc
      β ^ (d - 2) * δ * (β * γ - α * δ)
        = (β ^ (d - 2) * β) * δ * γ - α * (β ^ (d - 2) * δ ^ 2) := by ring
      _ = β ^ (d - 1) * δ * γ - α * (α ^ (d - 2) * γ ^ 2) := by rw [← hβ_split, ← heq2]
      _ = (α ^ (d - 1) * γ) * γ - (α ^ (d - 2) * α) * γ ^ 2 := by rw [heq1]; ring
      _ = α ^ (d - 1) * γ ^ 2 - α ^ (d - 1) * γ ^ 2 := by rw [← hα_split]; ring
      _ = 0 := sub_self _
  have hβ0_or_δ0 : β = 0 ∨ δ = 0 := by
    rcases mul_eq_zero.mp hfac with hβδ | hdet
    · rcases mul_eq_zero.mp hβδ with hβp | hδ0
      · exact Or.inl (eq_zero_of_pow_eq_zero hβp)
      · exact Or.inr hδ0
    · have hdet' : α * δ = β * γ := (sub_eq_zero.mp hdet).symm
      have hαd_split : α ^ d = α ^ (d - 1) * α := by rw [← pow_succ]; congr 1; omega
      have hβd_split : β ^ d = β ^ (d - 1) * β := by rw [← pow_succ]; congr 1; omega
      have hγ0 : γ = 0 := by
        calc
          γ = (α ^ d - β ^ d) * γ := by rw [hαβ, one_mul]
          _ = (α ^ (d - 1) * γ) * α - β ^ (d - 1) * (β * γ) := by
            rw [hαd_split, hβd_split]; ring
          _ = (β ^ (d - 1) * δ) * α - β ^ (d - 1) * (α * δ) := by rw [heq1, hdet']
          _ = 0 := by ring
      have hδ1 : δ ^ d = 1 := by rw [hγ0, zero_pow (by omega : d ≠ 0), sub_zero] at hδγ; exact hδγ
      have hδ0 : δ ≠ 0 := ne_zero_of_pow_eq_one (by omega) hδ1
      have hβp : β ^ (d - 1) = 0 := by
        rw [hγ0, mul_zero] at heq1
        exact (mul_eq_zero.mp heq1.symm).resolve_right hδ0
      exact Or.inl (eq_zero_of_pow_eq_zero hβp)
  rcases hβ0_or_δ0 with hβ0 | hδ0
  · left
    have hα1 : α ^ d = 1 := by rw [hβ0, zero_pow (by omega : d ≠ 0), sub_zero] at hαβ; exact hαβ
    have hα0 : α ≠ 0 := ne_zero_of_pow_eq_one (by omega) hα1
    have hγ0 : γ = 0 := by
      rw [hβ0, zero_pow (by omega : d - 1 ≠ 0), zero_mul] at heq1
      exact (mul_eq_zero.mp heq1).resolve_left (pow_ne_zero _ hα0)
    have hδ1 : δ ^ d = 1 := by rw [hγ0, zero_pow (by omega : d ≠ 0), sub_zero] at hδγ; exact hδγ
    exact ⟨hα1, hβ0, hγ0, hδ1⟩
  · right
    have hγ1 : γ ^ d = -1 := by
      rw [hδ0, zero_pow (by omega : d ≠ 0), zero_sub] at hδγ; linear_combination -hδγ
    have hγ_ne : γ ≠ 0 := ne_zero_of_pow_eq_neg_one hγ1
    have hα0 : α = 0 := by
      rw [hδ0, mul_zero] at heq1
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp heq1).resolve_right hγ_ne)
    have hβ1 : β ^ d = -1 := by
      rw [hα0, zero_pow (by omega : d ≠ 0), zero_sub] at hαβ; linear_combination -hαβ
    exact ⟨hα0, hβ1, hγ1, hδ0⟩

/-- For `3 ≤ d`, a primitive `d`-th root of unity `η`, and `v ^ d = -1`, the union
`fermatFamily1 d η ∪ fermatFamily2 d η v` consists precisely of the lines on `fermatSurface d`
disjoint from `refLineXY = Z(x, y)`. -/
theorem fermatFamily1_union_fermatFamily2_eq_setOf_disjoint_refLineXY {d : ℕ} (hd : 3 ≤ d)
    {η v : ℂ} (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) :
    fermatFamily1 d η ∪ fermatFamily2 d η v = {ℓ ∈ fermatLines d | Disjoint ℓ refLineXY} := by
  have hη0 : η ≠ 0 := hη.ne_zero (by omega)
  have hv0 : v ≠ 0 := ne_zero_of_pow_eq_neg_one hv
  ext ℓ
  refine ⟨fun h12 ↦ ?_, fun ⟨hℓ, hdisj⟩ ↦ ?_⟩
  · rcases h12 with h1 | h2
    · obtain ⟨p, rfl⟩ := mem_fermatFamily1_iff.mp h1
      exact ⟨fermatLine1_mem_fermatLines hη.pow_eq_one p.1 p.2,
        disjoint_fermatLine1_refLineXY hη0 p.1 p.2⟩
    · obtain ⟨p, rfl⟩ := mem_fermatFamily2_iff.mp h2
      exact ⟨fermatLine2_mem_fermatLines hη.pow_eq_one hv p.1 p.2,
        disjoint_fermatLine2_refLineXY hη0 hv0 p.1 p.2⟩
  · obtain ⟨hLine, hSurf⟩ := mem_fermatLines_iff.mp hℓ
    obtain ⟨W, hW2, rfl⟩ := isProjectiveLine_iff.mp hLine
    rw [projectivization_subset_fermatSurface_iff] at hSurf
    rw [refLineXY_def, disjoint_projectivization_iff] at hdisj
    let π : W →ₗ[ℂ] ℂ × ℂ :=
      ((LinearMap.proj (R := ℂ) (0 : Fin 4)).prod (LinearMap.proj (R := ℂ) (1 : Fin 4))).comp
        W.subtype
    have hker : LinearMap.ker π = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker, Prod.ext_iff] at hx
      have hxRef : (x : Fin 4 → ℂ) ∈ W ⊓ refLineXYSubmodule :=
        Submodule.mem_inf.mpr ⟨x.2, mem_refLineXYSubmodule_iff.mpr hx⟩
      rw [hdisj, Submodule.mem_bot] at hxRef
      exact Subtype.ext hxRef
    have hfin : Module.finrank ℂ W = Module.finrank ℂ (ℂ × ℂ) := by
      rw [hW2, Module.finrank_prod, Module.finrank_self]
    have hsurj : Function.Surjective π :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp
        (LinearMap.ker_eq_bot.mp hker)
    obtain ⟨⟨u₁, hu₁W⟩, hu₁⟩ := hsurj (1, 0)
    obtain ⟨⟨u₂, hu₂W⟩, hu₂⟩ := hsurj (0, 1)
    rw [Prod.ext_iff] at hu₁ hu₂
    change u₁ 0 = 1 ∧ u₁ 1 = 0 at hu₁
    change u₂ 0 = 0 ∧ u₂ 1 = 1 at hu₂
    let α := u₁ 2
    let β := u₁ 3
    let γ := u₂ 2
    let δ := u₂ 3
    have hαβ : α ^ d - β ^ d = 1 := by
      have h := hSurf u₁ hu₁W
      rw [hu₁.1, hu₁.2, one_pow, zero_pow (by omega : d ≠ 0)] at h; linear_combination -h
    have hδγ : δ ^ d - γ ^ d = 1 := by
      have h := hSurf u₂ hu₂W
      rw [hu₂.1, hu₂.2, one_pow, zero_pow (by omega : d ≠ 0)] at h; linear_combination h
    have hpoly : ∀ t : ℂ, (α + γ * t) ^ d - (β + δ * t) ^ d - 1 + t ^ d = 0 := by
      intro t
      have ht := hSurf (u₁ + t • u₂) (W.add_mem hu₁W (W.smul_mem t hu₂W))
      have hc0 : (u₁ + t • u₂) 0 = 1 := by simp [hu₁.1, hu₂.1]
      have hc1 : (u₁ + t • u₂) 1 = t := by simp [hu₁.2, hu₂.2]
      have hc2 : (u₁ + t • u₂) 2 = α + γ * t := by simp [α, γ, mul_comm]
      have hc3 : (u₁ + t • u₂) 3 = β + δ * t := by simp [β, δ, mul_comm]
      rw [hc0, hc1, hc2, hc3, one_pow] at ht
      linear_combination -ht
    rcases eq_cases_of_disjoint_refLineXY_poly hd hαβ hδγ hpoly with
      ⟨hα1, hβ0, hγ0, hδ1⟩ | ⟨hα0, hβ1, hγ1, hδ0⟩
    · left
      have hα_ne : α ≠ 0 := ne_zero_of_pow_eq_one (by omega) hα1
      have hδ_ne : δ ≠ 0 := ne_zero_of_pow_eq_one (by omega) hδ1
      obtain ⟨i, hi⟩ := exists_fin_pow_eq_of_pow_eq_one (by omega) hη
        (by rw [inv_pow, hδ1, inv_one] : δ⁻¹ ^ d = 1)
      obtain ⟨k, hk⟩ := exists_fin_pow_eq_of_pow_eq_one (by omega) hη
        (by rw [mul_pow, inv_pow, hα1, hδ1, inv_one, one_mul] : (α⁻¹ * δ) ^ d = 1)
      have hki : η ^ ((k : ℕ) + (i : ℕ)) = α⁻¹ := by
        rw [pow_add, hk, hi, mul_assoc, mul_inv_cancel₀ hδ_ne, mul_one]
      let w₁ : Fin 4 → ℂ := α⁻¹ • u₁
      let w₂ : Fin 4 → ℂ := δ⁻¹ • u₂
      have hw₁W : w₁ ∈ W := W.smul_mem _ hu₁W
      have hw₂W : w₂ ∈ W := W.smul_mem _ hu₂W
      have hw₁_eq : w₁ = ![η ^ ((k : ℕ) + (i : ℕ)), 0, 1, 0] := by
        ext j; fin_cases j
        · simp [w₁, hu₁.1, hki]
        · simp [w₁, hu₁.2]
        · exact inv_mul_cancel₀ hα_ne
        · change α⁻¹ * β = 0; simp [hβ0]
      have hw₂_eq : w₂ = ![0, η ^ (i : ℕ), 0, 1] := by
        ext j; fin_cases j
        · simp [w₂, hu₂.1]
        · simp [w₂, hu₂.2, hi]
        · change δ⁻¹ * γ = 0; simp [hγ0]
        · exact inv_mul_cancel₀ hδ_ne
      have hle : fermatLine1Submodule η k i ≤ W := by
        intro x hx
        rw [mem_fermatLine1Submodule_iff] at hx
        have hxeq : x = x 2 • w₁ + x 3 • w₂ := by
          ext j; fin_cases j <;> simp [hw₁_eq, hw₂_eq, hx.1, hx.2, mul_comm]
        rw [hxeq]
        exact W.add_mem (W.smul_mem _ hw₁W) (W.smul_mem _ hw₂W)
      have hWeq : fermatLine1Submodule η k i = W :=
        eq_of_le_of_finrank_two (fermatLine1_def η k i ▸ isProjectiveLine_fermatLine1 η k i)
          hW2 hle
      exact mem_fermatFamily1_iff.mpr
        ⟨(k, i), by rw [fermatLine1_def, projectivization_coe_eq_iff, hWeq]⟩
    · right
      have hγ_ne : γ ≠ 0 := ne_zero_of_pow_eq_neg_one hγ1
      have hβ_ne : β ≠ 0 := ne_zero_of_pow_eq_neg_one hβ1
      obtain ⟨i, hi⟩ := exists_fin_pow_eq_of_pow_eq_one (by omega) hη
        (by rw [div_pow, inv_pow, hβ1, hv, inv_neg, inv_one, div_self (by norm_num)] :
          (β⁻¹ / v) ^ d = 1)
      obtain ⟨k, hk⟩ := exists_fin_pow_eq_of_pow_eq_one (by omega) hη
        (by rw [div_pow, hβ1, hγ1, div_self (by norm_num)] : (β / γ) ^ d = 1)
      have hvi : v * η ^ (i : ℕ) = β⁻¹ := by rw [hi, mul_div_cancel₀ _ hv0]
      have hvki : v * η ^ ((k : ℕ) + (i : ℕ)) = γ⁻¹ := by
        rw [pow_add, mul_left_comm v, hvi, hk]; field_simp
      let w₁ : Fin 4 → ℂ := γ⁻¹ • u₂
      let w₂ : Fin 4 → ℂ := β⁻¹ • u₁
      have hw₁W : w₁ ∈ W := W.smul_mem _ hu₂W
      have hw₂W : w₂ ∈ W := W.smul_mem _ hu₁W
      have hw₁_eq : w₁ = ![0, v * η ^ ((k : ℕ) + (i : ℕ)), 1, 0] := by
        ext j; fin_cases j
        · simp [w₁, hu₂.1]
        · simp [w₁, hu₂.2, hvki]
        · exact inv_mul_cancel₀ hγ_ne
        · change γ⁻¹ * δ = 0; simp [hδ0]
      have hw₂_eq : w₂ = ![v * η ^ (i : ℕ), 0, 0, 1] := by
        ext j; fin_cases j
        · simp [w₂, hu₁.1, hvi]
        · simp [w₂, hu₁.2]
        · change β⁻¹ * α = 0; simp [hα0]
        · exact inv_mul_cancel₀ hβ_ne
      have hle : fermatLine2Submodule η v k i ≤ W := by
        intro x hx
        rw [mem_fermatLine2Submodule_iff] at hx
        have hxeq : x = x 2 • w₁ + x 3 • w₂ := by
          ext j; fin_cases j <;> simp [hw₁_eq, hw₂_eq, hx.1, hx.2, mul_comm]
        rw [hxeq]
        exact W.add_mem (W.smul_mem _ hw₁W) (W.smul_mem _ hw₂W)
      have hWeq : fermatLine2Submodule η v k i = W :=
        eq_of_le_of_finrank_two (fermatLine2_def η v k i ▸ isProjectiveLine_fermatLine2 η v k i)
          hW2 hle
      exact mem_fermatFamily2_iff.mpr
        ⟨(k, i), by rw [fermatLine2_def, projectivization_coe_eq_iff, hWeq]⟩

end Stratification

/-! ### Part 4: Full line classification and cardinality `3 * d ^ 2` -/

section ClassificationAndCard

/-- For `3 ≤ d`, a primitive `d`-th root of unity `η`, and `v ^ d = -1`, every line on
`fermatSurface d` belongs to `fermatFamily0 d η`, `fermatFamily1 d η`, or `fermatFamily2 d η v`. -/
theorem fermatLines_eq_union {d : ℕ} (hd : 3 ≤ d) {η v : ℂ} (hη : IsPrimitiveRoot η d)
    (hv : v ^ d = -1) :
    fermatLines d = fermatFamily0 d η ∪ fermatFamily1 d η ∪ fermatFamily2 d η v := by
  rw [Set.union_assoc, fermatFamily0_eq_setOf_inter_refLineXY (by omega) hη,
    fermatFamily1_union_fermatFamily2_eq_setOf_disjoint_refLineXY hd hη hv]
  ext ℓ
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.disjoint_iff_inter_eq_empty]
  rcases (ℓ ∩ refLineXY).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · simp [hne, hne.ne_empty]

/-- Indexed-union form of the classification of `fermatLines d` across `fermatFamily s d η v`
(`s : Fin 3`) for `3 ≤ d`, `IsPrimitiveRoot η d`, and `v ^ d = -1`. -/
theorem fermatLines_eq_iUnion_fermatFamily {d : ℕ} (hd : 3 ≤ d) {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) :
    fermatLines d = ⋃ s : Fin 3, fermatFamily s d η v := by
  rw [fermatLines_eq_union hd hη hv]
  ext ℓ
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with (h0 | h1) | h2
    · exact Set.mem_iUnion.mpr ⟨0, by simpa using h0⟩
    · exact Set.mem_iUnion.mpr ⟨1, by simpa using h1⟩
    · exact Set.mem_iUnion.mpr ⟨2, by simpa using h2⟩
  · obtain ⟨s, hs⟩ := Set.mem_iUnion.mp h
    fin_cases s
    · exact Or.inl (Or.inl (by simpa using hs))
    · exact Or.inl (Or.inr (by simpa using hs))
    · exact Or.inr (by simpa using hs)

/-- For `3 ≤ d`, the set `fermatLines d` of projective lines on `fermatSurface d` is finite. -/
theorem finite_fermatLines {d : ℕ} (hd : 3 ≤ d) : (fermatLines d).Finite := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_complex (d := d) (by omega)
  obtain ⟨v, hv⟩ := exists_pow_eq_neg_one_complex (d := d) (by omega)
  rw [fermatLines_eq_iUnion_fermatFamily hd hη hv]
  exact Set.finite_iUnion fun s ↦ finite_fermatFamily s d η v

/-- For `3 ≤ d`, the degree-`d` Fermat surface `fermatSurface d` contains `3 * d ^ 2` projective
lines. -/
theorem ncard_fermatLines {d : ℕ} (hd : 3 ≤ d) : (fermatLines d).ncard = 3 * d ^ 2 := by
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_complex (d := d) (by omega)
  obtain ⟨v, hv⟩ := exists_pow_eq_neg_one_complex (d := d) (by omega)
  have hv0 : v ≠ 0 := ne_zero_of_pow_eq_neg_one hv
  have hd01 : Disjoint (fermatFamily0 d η) (fermatFamily1 d η) :=
    disjoint_fermatFamily0_fermatFamily1 d η
  have hd012 : Disjoint (fermatFamily0 d η ∪ fermatFamily1 d η) (fermatFamily2 d η v) :=
    Disjoint.union_left (disjoint_fermatFamily0_fermatFamily2 d η v)
      (disjoint_fermatFamily1_fermatFamily2 hη.pow_eq_one hv)
  rw [fermatLines_eq_union hd hη hv,
    Set.ncard_union_eq hd012 ((finite_fermatFamily0 d η).union (finite_fermatFamily1 d η))
      (finite_fermatFamily2 d η v),
    Set.ncard_union_eq hd01 (finite_fermatFamily0 d η) (finite_fermatFamily1 d η),
    ncard_fermatFamily0 hη, ncard_fermatFamily1 hη, ncard_fermatFamily2 hη hv0]
  ring

end ClassificationAndCard

end Papers.arxiv_2403_15666
