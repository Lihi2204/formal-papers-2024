module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Chen, Jiawei He, Zhiman Wu, "Schur
   rings over free Abelian group of rank two", arXiv:2402.00383,
   https://arxiv.org/abs/2402.00383, DOI: https://doi.org/10.1016/j.jalgebra.2024.07.042.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00383.Defs
public import Papers.arxiv_2402_00383.BasicSetB
public import Papers.arxiv_2402_00383.Case1And2Early
public import Papers.arxiv_2402_00383.Subcase25

/-!
# Main Classification Theorem for Schur Rings over `ℤ × ℤ`

This module assembles the complete proof of Theorem 1.1 of Chen--He--Wu (*Schur rings over Free
Abelian Group of Rank Two*, `arXiv:2402.00383`):

- `theorem_1_1_sharp`: Every Schur ring `A` over `Z2 = ⟨a⟩ × ⟨b⟩` over a characteristic-zero
  field `F` for which `⟨a^k⟩` (`k ≠ 0`) is an `A`-subgroup belongs to one of the seven realized
  families `(i)`--`(vii)` (`typeI`, `typeII`, `typeIIIa`/`typeIIIb`, `typeIV`, `typeV n`,
  `typeVI n`, `typeVII n` with `n ≠ 0`), and every such Schur ring is traditional.
- `theorem_1_1_classification`: The literal eight-case disjunction of Theorem 1.1 (with the
  claimed eighth family `typeVIIIPartition n` vacuous by `not_exists_typeVIII_schurRing`).
- `theorem_1_1_all_traditional`: Every Schur ring satisfying the hypothesis of Theorem 1.1 is
  traditional.
- `not_isTrivial_Z2` and `not_isWedgeProduct_Z2`: No Schur ring over `Z2` is trivial or a wedge
  product.
- `theorem_1_1_types_realized` and `theorem_1_1_types_distinct`: Non-vacuity and pairwise
  distinctness of all seven realized families (and both factor orderings of type `(iii)`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_00383

open Algebra (SchurRing)
open Algebra.SchurRing

/-! ### Factor Symmetry for Type `(iii)` and Obstructions on `ℤ × ℤ` -/

/-- Swapping the two cyclic factors of `Z2 = 𝒵 × 𝒵` maps `typeIIIa F = 𝔽[𝒵] ⊗ 𝔽[𝒵]^±` to
`typeIIIb F = 𝔽[𝒵]^± ⊗ 𝔽[𝒵]`. -/
theorem theorem_1_1_typeIII_swap (F : Type*) [Field F] :
    SchurRing.mapEquiv (MulEquiv.prodComm (M := Z) (N := Z)) (typeIIIa F) = typeIIIb F := by
  apply schurRing_eq_of_forall_basicSet
  intro i j
  let e : Z2 ≃* Z2 := MulEquiv.prodComm (M := Z) (N := Z)
  have he : e (elem j i) = elem i j := by
    ext <;> simp [e, elem_def]
  rw [← he, SchurRing.mapEquiv_basicSet_apply, typeIIIa_basicSet, he, typeIIIb_basicSet]
  ext x
  rcases elem_surjective x with ⟨i', j', rfl⟩
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Equiv.toEmbedding_apply,
    MulEquiv.coe_toEquiv]
  constructor
  · rintro ⟨y, rfl | rfl, hy⟩
    · left
      have h1 : e (elem j i) = elem i j := he
      rw [h1] at hy
      exact hy.symm
    · right
      have h2 : e (elem j (-i)) = elem (-i) j := by ext <;> simp [e, elem_def]
      rw [h2] at hy
      exact hy.symm
  · rintro (h | h)
    · exact ⟨elem j i, Or.inl rfl, by rw [he, h]⟩
    · refine ⟨elem j (-i), Or.inr rfl, ?_⟩
      have h2 : e (elem j (-i)) = elem (-i) j := by ext <;> simp [e, elem_def]
      rw [h2, h]

/-- No Schur ring over `Z2` is trivial, because `Z2` is infinite. -/
theorem not_isTrivial_Z2 {F : Type*} [Field F] (A : SchurRing F Z2) : ¬ A.IsTrivial :=
  SchurRing.not_isTrivial_of_infinite A

/-- No Schur ring over `Z2` is a wedge product, because `Z2` has no nontrivial finite subgroups. -/
theorem not_isWedgeProduct_Z2 {F : Type*} [Field F] (A : SchurRing F Z2) : ¬ A.IsWedgeProduct :=
  SchurRing.not_isWedgeProduct_of_torsionFree A z2_torsionFree

/-! ### Theorem 1.1: Sharp Seven-Family Classification and Traditionality -/

/-- **Theorem 1.1 (sharp classification and traditionality)**: Let `A` be a Schur ring over
`Z2 = ⟨a⟩ × ⟨b⟩` over a characteristic-zero field `F`. If there exists `k ≠ 0` such that `⟨a^k⟩`
is an `A`-subgroup, then `A` belongs to one of the seven realized families `(i)`--`(vii)` (with
type `(iii)` occurring as `typeIIIa F = 𝔽[⟨a⟩] ⊗ 𝔽[⟨b⟩]^±` or `typeIIIb F = 𝔽[⟨a⟩]^± ⊗ 𝔽[⟨b⟩]`),
and `A` is traditional.

In particular, Subcase 2.4 (`D = {a^n b⁻¹, b}` with `⟨a⟩` symmetric) is impossible and the claimed
eighth family `typeVIIIPartition n` of Theorem 1.1 `(viii)` does not yield a Schur ring over any
field of characteristic zero (`not_exists_typeVIII_schurRing`). -/
theorem theorem_1_1_sharp {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2)
    (hA : ∃ k : ℤ, k ≠ 0 ∧ A.IsASubgroup (Subgroup.zpowers (genA ^ k))) :
    (A = typeI F ∨
      A = typeII F ∨
      A = typeIIIa F ∨
      A = typeIIIb F ∨
      A = typeIV F ∨
      (∃ n : ℤ, n ≠ 0 ∧ A = typeV F n) ∨
      (∃ n : ℤ, n ≠ 0 ∧ A = typeVI F n) ∨
      (∃ n : ℤ, n ≠ 0 ∧ A = typeVII F n)) ∧
    A.IsTraditional := by
  rcases hA with ⟨k, hk, hAk⟩
  have hAa : A.IsASubgroup (Subgroup.zpowers genA) :=
    isASubgroup_zpowers_genA_of_zpow A hk hAk
  have hB5 := theorem_3_1_basicSet_genB A hk hAk
  dsimp only at hB5
  rcases basicSet_genA_dichotomy A hAa with hC1 | hC2
  · have hA_all : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0} :=
      basicSet_genA_zpow_singleton A hC1
    rcases hB5 with hD | hD | ⟨i₀, hi₀, hD⟩ | ⟨i₁, hi₁, hD⟩ | ⟨i₂, hi₂, hD⟩
    · have hEq : A = typeI F := subcase_1_1 A hA_all hD
      exact ⟨Or.inl hEq, hEq ▸ typeI_isTraditional F⟩
    · have hEq : A = typeIIIa F := subcase_1_2 A hA_all hD
      exact ⟨Or.inr (Or.inr (Or.inl hEq)), hEq ▸ typeIIIa_isTraditional F⟩
    · exact absurd hD (case1_not_iii A hA_all hi₀)
    · have hEq : A = typeV F i₁ := subcase_1_3 A hA_all hD
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i₁, hi₁, hEq⟩))))),
        hEq ▸ typeV_isTraditional F i₁⟩
    · exact absurd hD (case1_not_v A hA_all hi₂)
  · have hA_all : ∀ i : ℤ, A.basicSet (elem i 0) = {elem i 0, elem (-i) 0} :=
      basicSet_genA_zpow_pair A hC2
    rcases hB5 with hD | hD | ⟨i₀, hi₀, hD⟩ | ⟨i₁, hi₁, hD⟩ | ⟨i₂, hi₂, hD⟩
    · have hEq : A = typeIIIb F := subcase_2_1 A hA_all hD
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hEq))), hEq ▸ typeIIIb_isTraditional F⟩
    · rcases subcase_2_2 A hA_all hD with hEq | hEq
      · exact ⟨Or.inr (Or.inl hEq), hEq ▸ typeII_isTraditional F⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hEq)))), hEq ▸ typeIV_isTraditional F⟩
    · have hEq : A = typeVI F i₀ := subcase_2_3 A hA_all hi₀ hD
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i₀, hi₀, hEq⟩)))))),
        hEq ▸ typeVI_isTraditional F i₀⟩
    · exact absurd hD (subcase_2_4_impossible A hA_all hi₁)
    · have hEq : A = typeVII F i₂ := subcase_2_5_classification A hA_all hi₂ hD
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i₂, hi₂, hEq⟩)))))),
        hEq ▸ typeVII_isTraditional F i₂⟩

/-- **Theorem 1.1 (literal classification disjunction)**: Every Schur ring over `Z2` over a field
of characteristic zero having `⟨a^k⟩` (`k ≠ 0`) as an `A`-subgroup satisfies the eight-case
disjunction of Theorem 1.1 (the eighth disjunct is vacuous by `not_exists_typeVIII_schurRing`). -/
theorem theorem_1_1_classification {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2)
    (hA : ∃ k : ℤ, k ≠ 0 ∧ A.IsASubgroup (Subgroup.zpowers (genA ^ k))) :
    A = typeI F ∨
      A = typeII F ∨
      A = typeIIIa F ∨
      A = typeIIIb F ∨
      A = typeIV F ∨
      (∃ n : ℤ, n ≠ 0 ∧ A = typeV F n) ∨
      (∃ n : ℤ, n ≠ 0 ∧ A = typeVI F n) ∨
      (∃ n : ℤ, n ≠ 0 ∧ A = typeVII F n) ∨
      (∃ n : ℤ, n ≠ 0 ∧ A.basicSets = typeVIIIPartition n) := by
  rcases (theorem_1_1_sharp A hA).1 with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))

/-- Every Schur ring over `Z2` over a characteristic-zero field admitting a nontrivial `A`-subgroup
`⟨a^k⟩` (`k ≠ 0`) is traditional. -/
theorem theorem_1_1_all_traditional {F : Type*} [Field F] [CharZero F]
    (A : SchurRing F Z2)
    (hA : ∃ k : ℤ, k ≠ 0 ∧ A.IsASubgroup (Subgroup.zpowers (genA ^ k))) :
    A.IsTraditional :=
  (theorem_1_1_sharp A hA).2

/-! ### Non-Vacuity and Pairwise Distinctness of All Seven Realized Families -/

/-- Non-vacuity witness: over any field `F` and for any `n : ℤ`, every one of the seven realized
families (including both factor orderings `typeIIIa` and `typeIIIb`) satisfies the standing
hypothesis of Theorem 1.1 (with `k = 1 ≠ 0`) and is traditional. -/
theorem theorem_1_1_types_realized (F : Type*) [Field F] (n : ℤ) :
    (∃ k : ℤ, k ≠ 0 ∧ (typeI F).IsASubgroup (Subgroup.zpowers (genA ^ k))) ∧
    (∃ k : ℤ, k ≠ 0 ∧ (typeII F).IsASubgroup (Subgroup.zpowers (genA ^ k))) ∧
    (∃ k : ℤ, k ≠ 0 ∧ (typeIIIa F).IsASubgroup (Subgroup.zpowers (genA ^ k))) ∧
    (∃ k : ℤ, k ≠ 0 ∧ (typeIIIb F).IsASubgroup (Subgroup.zpowers (genA ^ k))) ∧
    (∃ k : ℤ, k ≠ 0 ∧ (typeIV F).IsASubgroup (Subgroup.zpowers (genA ^ k))) ∧
    (∃ k : ℤ, k ≠ 0 ∧ (typeV F n).IsASubgroup (Subgroup.zpowers (genA ^ k))) ∧
    (∃ k : ℤ, k ≠ 0 ∧ (typeVI F n).IsASubgroup (Subgroup.zpowers (genA ^ k))) ∧
    (∃ k : ℤ, k ≠ 0 ∧ (typeVII F n).IsASubgroup (Subgroup.zpowers (genA ^ k))) ∧
    (typeI F).IsTraditional ∧ (typeII F).IsTraditional ∧ (typeIIIa F).IsTraditional ∧
    (typeIIIb F).IsTraditional ∧ (typeIV F).IsTraditional ∧ (typeV F n).IsTraditional ∧
    (typeVI F n).IsTraditional ∧ (typeVII F n).IsTraditional := by
  refine ⟨⟨1, one_ne_zero, by simpa using typeI_isASubgroup_genA F⟩,
    ⟨1, one_ne_zero, by simpa using typeII_isASubgroup_genA F⟩,
    ⟨1, one_ne_zero, by simpa using typeIIIa_isASubgroup_genA F⟩,
    ⟨1, one_ne_zero, by simpa using typeIIIb_isASubgroup_genA F⟩,
    ⟨1, one_ne_zero, by simpa using typeIV_isASubgroup_genA F⟩,
    ⟨1, one_ne_zero, by simpa using typeV_isASubgroup_genA F n⟩,
    ⟨1, one_ne_zero, by simpa using typeVI_isASubgroup_genA F n⟩,
    ⟨1, one_ne_zero, by simpa using typeVII_isASubgroup_genA F n⟩,
    typeI_isTraditional F, typeII_isTraditional F, typeIIIa_isTraditional F,
    typeIIIb_isTraditional F, typeIV_isTraditional F, typeV_isTraditional F n,
    typeVI_isTraditional F n, typeVII_isTraditional F n⟩

/-- Private helper: two Schur rings with distinct basic sets at `elem i j` are distinct. -/
private theorem ne_of_basicSet_ne {F : Type*} [Field F] {A B : SchurRing F Z2}
    (i j : ℤ) (h : A.basicSet (elem i j) ≠ B.basicSet (elem i j)) : A ≠ B := by
  intro hEq
  exact h (congrArg (fun S ↦ S.basicSet (elem i j)) hEq)

/-- For any field `F` and nonzero `n : ℤ`, the eight Schur rings `typeI F`, `typeII F`,
`typeIIIa F`, `typeIIIb F`, `typeIV F`, `typeV F n`, `typeVI F n`, and `typeVII F n` are
pairwise distinct. -/
theorem theorem_1_1_types_distinct (F : Type*) [Field F] {n : ℤ} (hn : n ≠ 0) :
    List.Pairwise (· ≠ ·)
      [typeI F, typeII F, typeIIIa F, typeIIIb F, typeIV F,
        typeV F n, typeVI F n, typeVII F n] := by
  have hmem_ne : ∀ {A B : SchurRing F Z2} (i j x y : ℤ),
      elem x y ∈ A.basicSet (elem i j) → elem x y ∉ B.basicSet (elem i j) → A ≠ B := by
    intro A B i j x y h1 h2
    exact ne_of_basicSet_ne i j (fun hEq ↦ h2 (hEq ▸ h1))
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, fun _ h ↦ h.elim, List.Pairwise.nil⟩⟩
  -- typeI vs rest
  · exact (hmem_ne 1 0 (-1) 0 (by simp) (by simp)).symm
  · exact (hmem_ne 0 1 0 (-1) (by simp) (by simp)).symm
  · exact (hmem_ne 1 0 (-1) 0 (by simp) (by simp)).symm
  · exact (hmem_ne 1 0 (-1) 0 (by simp) (by simp)).symm
  · exact (hmem_ne 0 1 n (-1) (by simp) (by simp)).symm
  · exact (hmem_ne 1 0 (-1) 0 (by simp) (by simp)).symm
  · exact (hmem_ne 1 0 (-1) 0 (by simp) (by simp)).symm
  -- typeII vs {typeIIIa, typeIIIb, typeIV, typeV, typeVI, typeVII}
  · exact hmem_ne 1 0 (-1) 0 (by simp) (by simp)
  · exact hmem_ne 0 1 0 (-1) (by simp) (by simp)
  · exact (hmem_ne 1 1 1 (-1) (by simp) (by simp)).symm
  · exact hmem_ne 1 0 (-1) 0 (by simp) (by simp)
  · exact hmem_ne 0 1 0 (-1) (by simp) (by simp)
  · exact (hmem_ne 0 1 n 1 (by simp) (by simp [hn])).symm
  -- typeIIIa vs {typeIIIb, typeIV, typeV, typeVI, typeVII}
  · exact hmem_ne 0 1 0 (-1) (by simp) (by simp)
  · exact (hmem_ne 1 0 (-1) 0 (by simp) (by simp)).symm
  · exact hmem_ne 0 1 0 (-1) (by simp) (by simp [hn.symm])
  · exact hmem_ne 0 1 0 (-1) (by simp) (by simp)
  · exact (hmem_ne 1 0 (-1) 0 (by simp) (by simp)).symm
  -- typeIIIb vs {typeIV, typeV, typeVI, typeVII}
  · exact (hmem_ne 0 1 0 (-1) (by simp) (by simp)).symm
  · exact hmem_ne 1 0 (-1) 0 (by simp) (by simp)
  · exact (hmem_ne 0 1 n 1 (by simp) (by simp [hn])).symm
  · exact (hmem_ne 0 1 0 (-1) (by simp) (by simp)).symm
  -- typeIV vs {typeV, typeVI, typeVII}
  · exact hmem_ne 1 0 (-1) 0 (by simp) (by simp)
  · exact hmem_ne 0 1 0 (-1) (by simp) (by simp)
  · exact (hmem_ne 0 1 n 1 (by simp) (by simp [hn])).symm
  -- typeV vs {typeVI, typeVII}
  · exact (hmem_ne 1 0 (-1) 0 (by simp) (by simp)).symm
  · exact (hmem_ne 1 0 (-1) 0 (by simp) (by simp)).symm
  -- typeVI vs typeVII
  · exact (hmem_ne 0 1 0 (-1) (by simp) (by simp)).symm

end Papers.arxiv_2402_00383
