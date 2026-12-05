module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahir Bilen Can, Naufil Sakran,
   "Irreducible Unipotent Numerical Monoids", arXiv:2407.06319,
   https://arxiv.org/abs/2407.06319. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06319.Irreducibility
public import Papers.arxiv_2407_06319.MonoidExamples

/-!
# Strongly Symmetric, Pseudo-Symmetric, and Non-Vacuity Examples

This module formalizes the two remaining Section 8 examples (`F:S2` and `E:conversefails` /
`F:S22`) of Mahir Bilen Can and Naufil Sakran, *Irreducible Unipotent Numerical Monoids*,
`arXiv:2407.06319`, together with a joint intended-domain non-vacuity theorem covering all
irreducibility and symmetry classes in `P(3, ℕ)` and `U(3, ℕ)`. All results are proved under
standard Lean axioms.

## Main declarations

* `S_FS2`, `mem_S_FS2`, `gaps_S_FS2`, `example_F_S2`: the strongly symmetric irreducible monoid
  from Example `F:S2` with minimal generating set `{p3 0 1, p3 2 0, p3 1 4, p3 5 0}`, genus `8`,
  and Frobenius set `{p3 3 3}`, proved irreducible via `theorem_intro_T5`.
* `S_FS22`, `mem_S_FS22`, `gaps_S_FS22`, `example_E_conversefails`: the strongly
  pseudo-symmetric irreducible monoid from Example `E:conversefails` (`F:S22`), with genus `5`,
  Frobenius set `{p3 2 2}`, and gap `p3 1 1` showing failure of the converse of Theorem
  `T:irreducibility`.
* `nonvacuity_irreducible_examples`: joint non-vacuity and separation check witnessing
  `IsUnipotentNumericalMonoid`, `IsIrreducible`, `IsSymmetric`, `IsStronglySymmetric`,
  `IsPseudoSymmetric`, `IsStronglyPseudoSymmetric`, and non-abelian `IsIrreducible` on concrete
  proper rank-3 monoids.

## Source correspondence

Formalizes Examples `F:S2` and `E:conversefails` (`F:S22`) of Section `S:Irreducibility` in
Mahir Bilen Can and Naufil Sakran, *Irreducible Unipotent Numerical Monoids*, `arXiv:2407.06319`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_06319

open Matrix TauCeti
open scoped Pointwise

/-! ### Private Parabolic Helpers -/

private theorem exists_nat_p3_ex {A : upperUnitriangularGroup (Fin 3) ℤ}
    (hA : A ∈ natPoints (parabolicSubgroup 3)) : ∃ a b : ℕ, A = p3 a b := by
  rcases mem_natPoints.mp hA with ⟨hAP, hAU⟩
  have h := mem_unipotentNatMonoid.mp hAU
  refine ⟨(entry A 0 1).toNat, (entry A 0 2).toNat, ?_⟩
  conv_lhs => rw [eq_p3 hAP]
  simp [Int.toNat_of_nonneg (h 0 1), Int.toNat_of_nonneg (h 0 2)]

private theorem p3_nat_mul_ex (a₁ b₁ a₂ b₂ : ℕ) :
    p3 a₁ b₁ * p3 a₂ b₂ = p3 ((a₁ + a₂ : ℕ) : ℤ) ((b₁ + b₂ : ℕ) : ℤ) := by
  rw [p3_mul]; push_cast; rfl

private theorem p3_nat_mem_natPoints (a b : ℕ) :
    p3 a b ∈ natPoints (parabolicSubgroup 3) :=
  (p3_mem_natPoints_parabolic a b).mpr ⟨Int.natCast_nonneg _, Int.natCast_nonneg _⟩

private theorem p3_nat_ne_one_iff (a b : ℕ) :
    p3 a b ≠ 1 ↔ a ≠ 0 ∨ b ≠ 0 := by
  rw [← p3_one, ne_eq, p3_inj]
  omega

private noncomputable def parabolicSdiffEx (E : Set (upperUnitriangularGroup (Fin 3) ℤ))
    (h1 : (1 : upperUnitriangularGroup (Fin 3) ℤ) ∉ E)
    (hmul : ∀ a₁ b₁ a₂ b₂ : ℕ, p3 a₁ b₁ ∉ E → p3 a₂ b₂ ∉ E →
      p3 (a₁ + a₂ : ℕ) (b₁ + b₂ : ℕ) ∉ E) :
    Submonoid (upperUnitriangularGroup (Fin 3) ℤ) where
  carrier := (natPoints (parabolicSubgroup 3) : Set (upperUnitriangularGroup (Fin 3) ℤ)) \ E
  one_mem' := ⟨(natPoints _).one_mem, h1⟩
  mul_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    refine ⟨mul_mem hA hB, ?_⟩
    rcases exists_nat_p3_ex hA with ⟨a₁, b₁, rfl⟩
    rcases exists_nat_p3_ex hB with ⟨a₂, b₂, rfl⟩
    rw [p3_nat_mul_ex]
    exact hmul a₁ b₁ a₂ b₂ hA' hB'

private theorem gaps_parabolicSdiffEx {E : Set (upperUnitriangularGroup (Fin 3) ℤ)}
    (hE : E ⊆ (natPoints (parabolicSubgroup 3) : Set _)) {h1 hmul} :
    gaps (parabolicSubgroup 3) (parabolicSdiffEx E h1 hmul) = E := by
  ext A
  simp only [mem_gaps]
  refine ⟨fun ⟨hAN, hnot⟩ ↦ ?_, fun hAE ↦ ⟨hE hAE, fun h ↦ h.2 hAE⟩⟩
  by_contra hnotE
  exact hnot ⟨hAN, hnotE⟩

private theorem unm_parabolicSdiffEx {E : Set (upperUnitriangularGroup (Fin 3) ℤ)}
    (hE : E.Finite) {h1 hmul} :
    IsUnipotentNumericalMonoid (parabolicSubgroup 3) (parabolicSdiffEx E h1 hmul) := by
  have hSle : parabolicSdiffEx E h1 hmul ≤ natPoints (parabolicSubgroup 3) := fun _ h ↦ h.1
  have hfin : ((natPoints (parabolicSubgroup 3) : Set (upperUnitriangularGroup (Fin 3) ℤ)) \
      (parabolicSdiffEx E h1 hmul : Set _)).Finite :=
    hE.subset fun _ ⟨hAN, hnot⟩ ↦ by by_contra hnotE; exact hnot ⟨hAN, hnotE⟩
  exact ⟨hSle, hfin, fg_of_finite_gaps (fg_natPoints_parabolicSubgroup 3) hSle hfin⟩

private theorem ncard_p3_image_of_nodup {L : List (ℕ × ℕ)} (hnodup : L.Nodup) :
    ((fun t : ℕ × ℕ ↦ p3 t.1 t.2) '' {t | t ∈ L}).ncard = L.length := by
  have hinj : Function.Injective (fun t : ℕ × ℕ ↦ p3 t.1 t.2) := fun x y h ↦ by
    rw [p3_inj] at h
    exact Prod.ext (by omega) (by omega)
  have hset : {t : ℕ × ℕ | t ∈ L} = (L.toFinset : Set (ℕ × ℕ)) := by ext t; simp
  rw [Set.ncard_image_of_injective _ hinj, hset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup hnodup]

/-! ### Example `F:S2` -/

private theorem four_le_of_not_mem_setG_FS2 {a b : ℕ}
    (h : p3 a b ∉
      ({p3 1 0, p3 1 1, p3 1 2, p3 1 3, p3 3 0, p3 3 1, p3 3 2, p3 3 3} : Set _))
    (ha : a = 1 ∨ a = 3) : 4 ≤ b := by
  by_contra hlt
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> exact h (by simp)

/-- The irreducible strongly symmetric monoid `S_FS2` in `P(3, ℕ)` from Example `F:S2`, with
gaps `{p3 1 0, p3 1 1, p3 1 2, p3 1 3, p3 3 0, p3 3 1, p3 3 2, p3 3 3}`. -/
noncomputable def S_FS2 : Submonoid (upperUnitriangularGroup (Fin 3) ℤ) :=
  parabolicSdiffEx
    {p3 1 0, p3 1 1, p3 1 2, p3 1 3, p3 3 0, p3 3 1, p3 3 2, p3 3 3}
    (by simp [← p3_one])
    (fun a₁ b₁ a₂ b₂ h1 h2 hmem ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, p3_inj] at hmem
      rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ |
          ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        (have ha' : (a₁ = 1 ∨ a₁ = 3) ∨ (a₂ = 1 ∨ a₂ = 3) := by omega
         rcases ha' with h | h
         · have := four_le_of_not_mem_setG_FS2 h1 h; omega
         · have := four_le_of_not_mem_setG_FS2 h2 h; omega))

theorem mem_S_FS2 {A : upperUnitriangularGroup (Fin 3) ℤ} :
    A ∈ S_FS2 ↔ A ∈ natPoints (parabolicSubgroup 3) ∧
      A ∉ ({p3 1 0, p3 1 1, p3 1 2, p3 1 3, p3 3 0, p3 3 1, p3 3 2, p3 3 3} : Set _) :=
  Iff.rfl

theorem gaps_S_FS2 :
    gaps (parabolicSubgroup 3) S_FS2 =
      {p3 1 0, p3 1 1, p3 1 2, p3 1 3, p3 3 0, p3 3 1, p3 3 2, p3 3 3} :=
  gaps_parabolicSdiffEx <| by
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact (p3_mem_natPoints_parabolic _ _).mpr (by omega)

/-- Example `F:S2`: `S_FS2` is an irreducible, strongly symmetric unipotent numerical monoid in
`P(3, ℕ)` with minimal generating set `{p3 0 1, p3 2 0, p3 1 4, p3 5 0}`, genus `8`, and
Frobenius set `{p3 3 3}`, proved irreducible via `theorem_intro_T5`. -/
theorem example_F_S2 :
    IsUnipotentNumericalMonoid (parabolicSubgroup 3) S_FS2 ∧
      minGenSet S_FS2 = {p3 0 1, p3 2 0, p3 1 4, p3 5 0} ∧
      leftFrobenius (parabolicSubgroup 3) (S_FS2 : Set _) = {p3 3 3} ∧
      twoSidedFrobenius (parabolicSubgroup 3) (S_FS2 : Set _) = {p3 3 3} ∧
      genus (parabolicSubgroup 3) S_FS2 = 8 ∧
      IsIrreducible (parabolicSubgroup 3) S_FS2 ∧
      IsStronglySymmetric (parabolicSubgroup 3) S_FS2 := by
  have hS : IsUnipotentNumericalMonoid (parabolicSubgroup 3) S_FS2 :=
    unm_parabolicSdiffEx (Set.toFinite _)
  have hgaps := gaps_S_FS2
  have hmem_int : ∀ {a b : ℤ}, 0 ≤ a → 0 ≤ b → (a = 0 ∨ a = 2 ∨ 4 ≤ a ∨ 4 ≤ b) →
      p3 a b ∈ S_FS2 := by
    intro a b ha hb hab
    refine (mem_S_FS2).mpr ⟨(p3_mem_natPoints_parabolic a b).mpr ⟨ha, hb⟩, fun h ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, p3_inj] at h
    rcases h with h | h | h | h | h | h | h | h <;> omega
  have hMinGen : minGenSet S_FS2 = {p3 0 1, p3 2 0, p3 1 4, p3 5 0} := by
    have hsplit : ∀ {a₁ b₁ a₂ b₂ : ℕ}, p3 a₁ b₁ ∈ S_FS2 → p3 a₂ b₂ ∈ S_FS2 →
        (a₁ ≠ 0 ∨ b₁ ≠ 0) → (a₂ ≠ 0 ∨ b₂ ≠ 0) →
        p3 (a₁ + a₂ : ℕ) (b₁ + b₂ : ℕ) ∈ starSet (S_FS2 : Set _) * starSet (S_FS2 : Set _) := by
      intro a₁ b₁ a₂ b₂ h1 h2 hnz1 hnz2
      rw [← p3_nat_mul_ex]
      exact Set.mem_mul.mpr ⟨p3 a₁ b₁, mem_starSet.mpr ⟨h1, (p3_nat_ne_one_iff _ _).mpr hnz1⟩,
        p3 a₂ b₂, mem_starSet.mpr ⟨h2, (p3_nat_ne_one_iff _ _).mpr hnz2⟩, rfl⟩
    ext A
    simp only [mem_minGenSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hAS, hA1, hnot⟩
      rcases exists_nat_p3_ex hAS.1 with ⟨a, b, rfl⟩
      rw [p3_nat_ne_one_iff] at hA1
      have hAnotG := ((mem_S_FS2).mp hAS).2
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ 6 ≤ a) with
        rfl | rfl | rfl | rfl | rfl | rfl | ha6
      · rcases (by omega : b = 1 ∨ 2 ≤ b) with rfl | hb2
        · exact Or.inl rfl
        · exfalso; apply hnot
          have heq : p3 (0 : ℕ) (b : ℕ) = p3 (0 + 0 : ℕ) (1 + (b - 1) : ℕ) := by
            rw [p3_inj]; omega
          rw [heq]
          exact hsplit (a₁ := 0) (b₁ := 1) (a₂ := 0) (b₂ := b - 1)
            (hmem_int (by omega) (by omega) (by omega))
            (hmem_int (by omega) (by omega) (by omega)) (by omega) (by omega)
      · have hb4 := four_le_of_not_mem_setG_FS2 hAnotG (Or.inl rfl)
        rcases (by omega : b = 4 ∨ 5 ≤ b) with rfl | hb5
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exfalso; apply hnot
          have heq : p3 (1 : ℕ) (b : ℕ) = p3 (1 + 0 : ℕ) (4 + (b - 4) : ℕ) := by
            rw [p3_inj]; omega
          rw [heq]
          exact hsplit (hmem_int (by omega) (by omega) (by omega))
            (hmem_int (by omega) (by omega) (by omega)) (by omega) (by omega)
      · rcases (by omega : b = 0 ∨ 1 ≤ b) with rfl | hb1
        · exact Or.inr (Or.inl rfl)
        · exfalso; apply hnot
          simpa using hsplit (a₁ := 2) (b₁ := 0) (a₂ := 0) (b₂ := b)
            (hmem_int (by omega) (by omega) (by omega))
            (hmem_int (by omega) (by omega) (by omega)) (by omega) (by omega)
      · have hb4 := four_le_of_not_mem_setG_FS2 hAnotG (Or.inr rfl)
        exfalso; apply hnot
        have heq : p3 (3 : ℕ) (b : ℕ) = p3 (2 + 1 : ℕ) (0 + b : ℕ) := by rw [p3_inj]; omega
        rw [heq]
        exact hsplit (hmem_int (by omega) (by omega) (by omega))
          (hmem_int (by omega) (by omega) (by omega)) (by omega) (by omega)
      · exfalso; apply hnot
        have heq : p3 (4 : ℕ) (b : ℕ) = p3 (2 + 2 : ℕ) (0 + b : ℕ) := by rw [p3_inj]; omega
        rw [heq]
        exact hsplit (hmem_int (by omega) (by omega) (by omega))
          (hmem_int (by omega) (by omega) (by omega)) (by omega) (by omega)
      · rcases (by omega : b = 0 ∨ 1 ≤ b) with rfl | hb1
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exfalso; apply hnot
          simpa using hsplit (a₁ := 5) (b₁ := 0) (a₂ := 0) (b₂ := b)
            (hmem_int (by omega) (by omega) (by omega))
            (hmem_int (by omega) (by omega) (by omega)) (by omega) (by omega)
      · exfalso; apply hnot
        have heq : p3 (a : ℕ) (b : ℕ) = p3 (2 + (a - 2) : ℕ) (0 + b : ℕ) := by
          rw [p3_inj]; omega
        rw [heq]
        exact hsplit (hmem_int (by omega) (by omega) (by omega))
          (hmem_int (by omega) (by omega) (by omega)) (by omega) (by omega)
    · rintro (rfl | rfl | rfl | rfl)
      · refine ⟨hmem_int (by omega) (by omega) (by omega), fun h ↦ ?_, fun hmul ↦ ?_⟩
        · rw [← p3_one, p3_inj] at h; omega
        · rcases Set.mem_mul.mp hmul with ⟨X, hX, Y, hY, hXY⟩
          rcases mem_starSet.mp hX with ⟨hXS, hX1⟩
          rcases mem_starSet.mp hY with ⟨hYS, hY1⟩
          rcases exists_nat_p3_ex hXS.1 with ⟨x₁, y₁, rfl⟩
          rcases exists_nat_p3_ex hYS.1 with ⟨x₂, y₂, rfl⟩
          rw [p3_nat_ne_one_iff] at hX1 hY1
          rw [p3_nat_mul_ex, p3_inj] at hXY
          omega
      · refine ⟨hmem_int (by omega) (by omega) (by omega), fun h ↦ ?_, fun hmul ↦ ?_⟩
        · rw [← p3_one, p3_inj] at h; omega
        · rcases Set.mem_mul.mp hmul with ⟨X, hX, Y, hY, hXY⟩
          rcases mem_starSet.mp hX with ⟨hXS, hX1⟩
          rcases mem_starSet.mp hY with ⟨hYS, hY1⟩
          rcases exists_nat_p3_ex hXS.1 with ⟨x₁, y₁, rfl⟩
          rcases exists_nat_p3_ex hYS.1 with ⟨x₂, y₂, rfl⟩
          rw [p3_nat_ne_one_iff] at hX1 hY1
          rw [p3_nat_mul_ex, p3_inj] at hXY
          have hx1 : x₁ = 1 ∧ y₁ = 0 := by omega
          exact ((mem_S_FS2).mp hXS).2 (by rw [hx1.1, hx1.2]; simp)
      · refine ⟨hmem_int (by omega) (by omega) (by omega), fun h ↦ ?_, fun hmul ↦ ?_⟩
        · rw [← p3_one, p3_inj] at h; omega
        · rcases Set.mem_mul.mp hmul with ⟨X, hX, Y, hY, hXY⟩
          rcases mem_starSet.mp hX with ⟨hXS, hX1⟩
          rcases mem_starSet.mp hY with ⟨hYS, hY1⟩
          rcases exists_nat_p3_ex hXS.1 with ⟨x₁, y₁, rfl⟩
          rcases exists_nat_p3_ex hYS.1 with ⟨x₂, y₂, rfl⟩
          rw [p3_nat_ne_one_iff] at hX1 hY1
          rw [p3_nat_mul_ex, p3_inj] at hXY
          rcases (by omega : x₁ = 1 ∨ x₂ = 1) with hx1 | hx2
          · have := four_le_of_not_mem_setG_FS2 ((mem_S_FS2).mp hXS).2 (Or.inl hx1); omega
          · have := four_le_of_not_mem_setG_FS2 ((mem_S_FS2).mp hYS).2 (Or.inl hx2); omega
      · refine ⟨hmem_int (by omega) (by omega) (by omega), fun h ↦ ?_, fun hmul ↦ ?_⟩
        · rw [← p3_one, p3_inj] at h; omega
        · rcases Set.mem_mul.mp hmul with ⟨X, hX, Y, hY, hXY⟩
          rcases mem_starSet.mp hX with ⟨hXS, hX1⟩
          rcases mem_starSet.mp hY with ⟨hYS, hY1⟩
          rcases exists_nat_p3_ex hXS.1 with ⟨x₁, y₁, rfl⟩
          rcases exists_nat_p3_ex hYS.1 with ⟨x₂, y₂, rfl⟩
          rw [p3_nat_ne_one_iff] at hX1 hY1
          rw [p3_nat_mul_ex, p3_inj] at hXY
          have hy : y₁ = 0 ∧ y₂ = 0 := by omega
          rcases (by omega : (x₁ = 1 ∨ x₁ = 3) ∨ (x₂ = 1 ∨ x₂ = 3)) with hx | hx
          · have := four_le_of_not_mem_setG_FS2 ((mem_S_FS2).mp hXS).2 hx; omega
          · have := four_le_of_not_mem_setG_FS2 ((mem_S_FS2).mp hYS).2 hx; omega
  have hFl : leftFrobenius (parabolicSubgroup 3) (S_FS2 : Set _) = {p3 3 3} := by
    ext A
    simp only [mem_leftFrobenius, SetLike.mem_coe, mem_S_FS2, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hAN, hnot, hL⟩
      have hmem : A ∈ gaps (parabolicSubgroup 3) S_FS2 := mem_gaps.mpr ⟨hAN, hnot⟩
      rw [hgaps] at hmem
      have hmul_mem : ∀ x y : ℕ, 0 < x + y → A * p3 x y ∈ S_FS2 := fun x y hpos ↦
        hL (p3 x y) (mem_starSet.mpr ⟨p3_nat_mem_natPoints x y,
          (p3_nat_ne_one_iff x y).mpr (by omega)⟩)
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso; have h := ((mem_S_FS2).mp (hmul_mem 2 0 (by omega))).2
        rw [p3_mul] at h; exact h (by simp)
      · exfalso; have h := ((mem_S_FS2).mp (hmul_mem 2 0 (by omega))).2
        rw [p3_mul] at h; exact h (by simp)
      · exfalso; have h := ((mem_S_FS2).mp (hmul_mem 2 0 (by omega))).2
        rw [p3_mul] at h; exact h (by simp)
      · exfalso; have h := ((mem_S_FS2).mp (hmul_mem 2 0 (by omega))).2
        rw [p3_mul] at h; exact h (by simp)
      · exfalso; have h := ((mem_S_FS2).mp (hmul_mem 0 1 (by omega))).2
        rw [p3_mul] at h; exact h (by simp)
      · exfalso; have h := ((mem_S_FS2).mp (hmul_mem 0 1 (by omega))).2
        rw [p3_mul] at h; exact h (by simp)
      · exfalso; have h := ((mem_S_FS2).mp (hmul_mem 0 1 (by omega))).2
        rw [p3_mul] at h; exact h (by simp)
      · rfl
    · rintro rfl
      refine ⟨p3_nat_mem_natPoints 3 3, fun h ↦ h.2 (by simp), fun X hX ↦ ?_⟩
      rcases mem_starSet.mp hX with ⟨hXN, hX1⟩
      rcases exists_nat_p3_ex hXN with ⟨x, y, rfl⟩
      rw [p3_nat_ne_one_iff] at hX1
      rw [p3_mul]
      refine (mem_S_FS2).mpr ⟨(p3_mem_natPoints_parabolic _ _).mpr (by omega), fun h ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, p3_inj] at h
      rcases h with h | h | h | h | h | h | h | h <;> omega
  have hFt : twoSidedFrobenius (parabolicSubgroup 3) (S_FS2 : Set _) = {p3 3 3} := by
    have hcomm : ∀ A ∈ S_FS2, ∀ B ∈ S_FS2, A * B = B * A := fun A hA B hB ↦
      parabolicSubgroup_comm (mem_natPoints.mp hA.1).1 (mem_natPoints.mp hB.1).1
    rw [twoSidedFrobenius_eq_leftFrobenius_of_comm hS hcomm, hFl]
  have hgenus : genus (parabolicSubgroup 3) S_FS2 = 8 := by
    let L : List (ℕ × ℕ) := [(1, 0), (1, 1), (1, 2), (1, 3), (3, 0), (3, 1), (3, 2), (3, 3)]
    have himg : gaps (parabolicSubgroup 3) S_FS2 =
        (fun t : ℕ × ℕ ↦ p3 t.1 t.2) '' {t | t ∈ L} := by
      rw [hgaps]
      ext A
      simp only [L, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
        Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨(1, 0), Or.inl rfl, rfl⟩
        · exact ⟨(1, 1), Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨(1, 2), Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨(1, 3), Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
        · exact ⟨(3, 0), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
        · exact ⟨(3, 1), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl⟩
        · exact ⟨(3, 2), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), rfl⟩
        · exact ⟨(3, 3), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), rfl⟩
      · rintro ⟨_, h, rfl⟩
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [genus_def, himg, ncard_p3_image_of_nodup (by decide)]
    decide
  have hcomp : ∀ A ∈ gaps (parabolicSubgroup 3) S_FS2,
      ∃ B ∈ S_FS2, A * B = p3 3 3 ∧ B * A = p3 3 3 := by
    intro A hA
    rw [hgaps] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨p3 2 3, hmem_int (by omega) (by omega) (by omega), by simp, by simp⟩
    · exact ⟨p3 2 2, hmem_int (by omega) (by omega) (by omega), by simp, by simp⟩
    · exact ⟨p3 2 1, hmem_int (by omega) (by omega) (by omega), by simp, by simp⟩
    · exact ⟨p3 2 0, hmem_int (by omega) (by omega) (by omega), by simp, by simp⟩
    · exact ⟨p3 0 3, hmem_int (by omega) (by omega) (by omega), by simp, by simp⟩
    · exact ⟨p3 0 2, hmem_int (by omega) (by omega) (by omega), by simp, by simp⟩
    · exact ⟨p3 0 1, hmem_int (by omega) (by omega) (by omega), by simp, by simp⟩
    · exact ⟨p3 0 0, hmem_int (by omega) (by omega) (by omega), by simp, by simp⟩
  have hIrr : IsIrreducible (parabolicSubgroup 3) S_FS2 := by
    refine theorem_intro_T5 hS (Or.inl ⟨by rw [hFl, Set.ncard_singleton], fun A hA ↦ ?_⟩)
    rcases hcomp A hA with ⟨B, hBS, hAB, _⟩
    exact ⟨p3 3 3, by rw [hFl]; rfl, A, rfl, B, hBS, hAB⟩
  have hSSym : IsStronglySymmetric (parabolicSubgroup 3) S_FS2 := by
    refine (isStronglySymmetric_def _ _).mpr ⟨hIrr, fun A hA ↦ ?_⟩
    rcases hcomp A hA with ⟨B, hBS, hAB, hBA⟩
    exact ⟨p3 3 3, ⟨by rw [hFt]; rfl, A, rfl, B, hBS, hAB⟩, B, hBS, A, rfl, hBA⟩
  exact ⟨hS, hMinGen, hFl, hFt, hgenus, hIrr, hSSym⟩

/-! ### Example `E:conversefails` / `F:S22` -/

private theorem mem_S_FS22_cases {a b : ℕ}
    (h : p3 a b ∉ ({p3 0 1, p3 0 2, p3 1 0, p3 1 1, p3 2 2} : Set _)) :
    (a = 0 → b = 0 ∨ 3 ≤ b) ∧ (a = 1 → 2 ≤ b) ∧ (a = 2 → b ≠ 2) := by
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_, fun ha hb ↦ ?_⟩
  · by_contra hlt
    rcases (by omega : b = 1 ∨ b = 2) with rfl | rfl <;> subst ha <;> exact h (by simp)
  · by_contra hlt
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> subst ha <;> exact h (by simp)
  · subst ha hb; exact h (by simp)

/-- The irreducible strongly pseudo-symmetric monoid `S_FS22` in `P(3, ℕ)` from Example
`E:conversefails` (`F:S22`), with gaps `{p3 0 1, p3 0 2, p3 1 0, p3 1 1, p3 2 2}`. -/
noncomputable def S_FS22 : Submonoid (upperUnitriangularGroup (Fin 3) ℤ) :=
  parabolicSdiffEx
    {p3 0 1, p3 0 2, p3 1 0, p3 1 1, p3 2 2}
    (by simp [← p3_one])
    (fun a₁ b₁ a₂ b₂ h1 h2 hmem ↦ by
      have c1 := mem_S_FS22_cases h1
      have c2 := mem_S_FS22_cases h2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, p3_inj] at hmem
      rcases hmem with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have ha1 : a₁ = 0 := by omega
        have ha2 : a₂ = 0 := by omega
        have := c1.1 ha1; have := c2.1 ha2; omega
      · have ha1 : a₁ = 0 := by omega
        have ha2 : a₂ = 0 := by omega
        have := c1.1 ha1; have := c2.1 ha2; omega
      · have : b₁ = 0 := by omega
        have : b₂ = 0 := by omega
        rcases (by omega : (a₁ = 1 ∧ a₂ = 0) ∨ (a₁ = 0 ∧ a₂ = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have := c1.2.1 rfl; omega
        · have := c2.2.1 rfl; omega
      · rcases (by omega : (a₁ = 0 ∧ a₂ = 1) ∨ (a₁ = 1 ∧ a₂ = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have := c1.1 rfl; have := c2.2.1 rfl; omega
        · have := c1.2.1 rfl; have := c2.1 rfl; omega
      · rcases (by omega : (a₁ = 0 ∧ a₂ = 2) ∨ (a₁ = 1 ∧ a₂ = 1) ∨ (a₁ = 2 ∧ a₂ = 0)) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h0 := c1.1 rfl; have h22 := c2.2.2 rfl; omega
        · have := c1.2.1 rfl; have := c2.2.1 rfl; omega
        · have h0 := c2.1 rfl; have h22 := c1.2.2 rfl; omega)

theorem mem_S_FS22 {A : upperUnitriangularGroup (Fin 3) ℤ} :
    A ∈ S_FS22 ↔ A ∈ natPoints (parabolicSubgroup 3) ∧
      A ∉ ({p3 0 1, p3 0 2, p3 1 0, p3 1 1, p3 2 2} : Set _) :=
  Iff.rfl

theorem gaps_S_FS22 :
    gaps (parabolicSubgroup 3) S_FS22 = {p3 0 1, p3 0 2, p3 1 0, p3 1 1, p3 2 2} :=
  gaps_parabolicSdiffEx <| by
    rintro _ (rfl | rfl | rfl | rfl | rfl) <;>
      exact (p3_mem_natPoints_parabolic _ _).mpr (by omega)

/-- Example `E:conversefails` (`F:S22`): `S_FS22` is an irreducible, strongly pseudo-symmetric
unipotent numerical monoid in `P(3, ℕ)` with genus `5` and `F_t(S_FS22) = {p3 2 2}` for which
the gap `p3 1 1` violates the gap-hit condition of Theorem `T:irreducibility`. -/
theorem example_E_conversefails :
    IsUnipotentNumericalMonoid (parabolicSubgroup 3) S_FS22 ∧
      genus (parabolicSubgroup 3) S_FS22 = 5 ∧
      twoSidedFrobenius (parabolicSubgroup 3) (S_FS22 : Set _) = {p3 2 2} ∧
      ¬ ((twoSidedFrobenius (parabolicSubgroup 3) (S_FS22 : Set _) ∩
            ({p3 1 1} * (S_FS22 : Set _))).Nonempty ∨
          (twoSidedFrobenius (parabolicSubgroup 3) (S_FS22 : Set _) ∩
            ((S_FS22 : Set _) * {p3 1 1})).Nonempty) ∧
      IsIrreducible (parabolicSubgroup 3) S_FS22 ∧
      IsStronglyPseudoSymmetric (parabolicSubgroup 3) S_FS22 := by
  have hS : IsUnipotentNumericalMonoid (parabolicSubgroup 3) S_FS22 :=
    unm_parabolicSdiffEx (Set.toFinite _)
  have hgaps := gaps_S_FS22
  have hmem_int : ∀ {a b : ℤ}, 0 ≤ a → 0 ≤ b →
      ((2 ≤ a ∧ (a ≠ 2 ∨ b ≠ 2)) ∨ (a = 1 ∧ 2 ≤ b) ∨ (a = 0 ∧ (b = 0 ∨ 3 ≤ b))) →
      p3 a b ∈ S_FS22 := by
    intro a b ha hb hab
    refine (mem_S_FS22).mpr ⟨(p3_mem_natPoints_parabolic a b).mpr ⟨ha, hb⟩, fun h ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, p3_inj] at h
    rcases h with h | h | h | h | h <;> omega
  have hgenus : genus (parabolicSubgroup 3) S_FS22 = 5 := by
    let L : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 0), (1, 1), (2, 2)]
    have himg : gaps (parabolicSubgroup 3) S_FS22 =
        (fun t : ℕ × ℕ ↦ p3 t.1 t.2) '' {t | t ∈ L} := by
      rw [hgaps]
      ext A
      simp only [L, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image,
        Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨(0, 1), Or.inl rfl, rfl⟩
        · exact ⟨(0, 2), Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨(1, 0), Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨(1, 1), Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
        · exact ⟨(2, 2), Or.inr (Or.inr (Or.inr (Or.inr rfl))), rfl⟩
      · rintro ⟨_, h, rfl⟩
        rcases h with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [genus_def, himg, ncard_p3_image_of_nodup (by decide)]
    decide
  have hFl : leftFrobenius (parabolicSubgroup 3) (S_FS22 : Set _) = {p3 2 2} := by
    ext A
    simp only [mem_leftFrobenius, SetLike.mem_coe, mem_S_FS22, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hAN, hnot, hL⟩
      have hmem : A ∈ gaps (parabolicSubgroup 3) S_FS22 := mem_gaps.mpr ⟨hAN, hnot⟩
      rw [hgaps] at hmem
      have hmul_mem : ∀ x y : ℕ, 0 < x + y → A * p3 x y ∈ S_FS22 := fun x y hpos ↦
        hL (p3 x y) (mem_starSet.mpr ⟨p3_nat_mem_natPoints x y,
          (p3_nat_ne_one_iff x y).mpr (by omega)⟩)
      rcases hmem with rfl | rfl | rfl | rfl | rfl
      · exfalso; have h := ((mem_S_FS22).mp (hmul_mem 0 1 (by omega))).2
        rw [p3_mul] at h; exact h (by simp)
      · exfalso; have h := ((mem_S_FS22).mp (hmul_mem 2 0 (by omega))).2
        rw [p3_mul] at h; exact h (by simp)
      · exfalso; have h := ((mem_S_FS22).mp (hmul_mem 0 1 (by omega))).2
        rw [p3_mul] at h; exact h (by simp)
      · exfalso; have h := ((mem_S_FS22).mp (hmul_mem 1 1 (by omega))).2
        rw [p3_mul] at h; exact h (by simp)
      · rfl
    · rintro rfl
      refine ⟨p3_nat_mem_natPoints 2 2, fun h ↦ h.2 (by simp), fun X hX ↦ ?_⟩
      rcases mem_starSet.mp hX with ⟨hXN, hX1⟩
      rcases exists_nat_p3_ex hXN with ⟨x, y, rfl⟩
      rw [p3_nat_ne_one_iff] at hX1
      rw [p3_mul]
      refine (mem_S_FS22).mpr ⟨(p3_mem_natPoints_parabolic _ _).mpr (by omega), fun h ↦ ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, p3_inj] at h
      rcases h with h | h | h | h | h <;> omega
  have hFt : twoSidedFrobenius (parabolicSubgroup 3) (S_FS22 : Set _) = {p3 2 2} := by
    have hcomm : ∀ A ∈ S_FS22, ∀ B ∈ S_FS22, A * B = B * A := fun A hA B hB ↦
      parabolicSubgroup_comm (mem_natPoints.mp hA.1).1 (mem_natPoints.mp hB.1).1
    rw [twoSidedFrobenius_eq_leftFrobenius_of_comm hS hcomm, hFl]
  have hnohit :
      ¬ ((twoSidedFrobenius (parabolicSubgroup 3) (S_FS22 : Set _) ∩
            ({p3 1 1} * (S_FS22 : Set _))).Nonempty ∨
          (twoSidedFrobenius (parabolicSubgroup 3) (S_FS22 : Set _) ∩
            ((S_FS22 : Set _) * {p3 1 1})).Nonempty) := by
    rw [hFt]
    rintro (⟨C, hC, hmul⟩ | ⟨C, hC, hmul⟩)
    · rw [Set.mem_singleton_iff] at hC
      rcases Set.mem_mul.mp hmul with ⟨A, hA, B, hBS, hEq⟩
      rw [Set.mem_singleton_iff] at hA
      subst hC hA
      rcases exists_nat_p3_ex hBS.1 with ⟨b₁, b₂, rfl⟩
      rw [p3_mul, p3_inj] at hEq
      have hb : b₁ = 1 ∧ b₂ = 1 := by omega
      exact ((mem_S_FS22).mp hBS).2 (by rw [hb.1, hb.2]; simp)
    · rw [Set.mem_singleton_iff] at hC
      rcases Set.mem_mul.mp hmul with ⟨B, hBS, A, hA, hEq⟩
      rw [Set.mem_singleton_iff] at hA
      subst hC hA
      rcases exists_nat_p3_ex hBS.1 with ⟨b₁, b₂, rfl⟩
      rw [p3_mul, p3_inj] at hEq
      have hb : b₁ = 1 ∧ b₂ = 1 := by omega
      exact ((mem_S_FS22).mp hBS).2 (by rw [hb.1, hb.2]; simp)
  have hIrr : IsIrreducible (parabolicSubgroup 3) S_FS22 := by
    refine (isIrreducible_iff_maximal_disjoint_twoSidedFrobenius hS
      (by rw [hFt, Set.ncard_singleton])).mpr fun T hT hST hDisj ↦ ?_
    by_contra hne
    have hex : ∃ A ∈ T, A ∉ S_FS22 := by
      by_contra hall; push Not at hall; exact hne (le_antisymm hall hST)
    rcases hex with ⟨A, hAT, hAnotS⟩
    have h22notT : p3 2 2 ∉ T := Set.disjoint_left.mp hDisj (by rw [hFt]; rfl)
    have hAgap : A ∈ gaps (parabolicSubgroup 3) S_FS22 := mem_gaps.mpr ⟨hT.le_natPoints hAT, hAnotS⟩
    rw [hgaps] at hAgap
    rcases hAgap with rfl | rfl | rfl | rfl | rfl
    · exact h22notT (by
        have hmul : p3 0 1 * p3 2 1 ∈ T :=
          T.mul_mem hAT (hST (hmem_int (by omega) (by omega) (by omega)))
        simpa using hmul)
    · exact h22notT (by
        have hmul : p3 0 2 * p3 2 0 ∈ T :=
          T.mul_mem hAT (hST (hmem_int (by omega) (by omega) (by omega)))
        simpa using hmul)
    · exact h22notT (by
        have hmul : p3 1 0 * p3 1 2 ∈ T :=
          T.mul_mem hAT (hST (hmem_int (by omega) (by omega) (by omega)))
        simpa using hmul)
    · exact h22notT (by simpa using T.mul_mem hAT hAT)
    · exact h22notT hAT
  have hSPSym : IsStronglyPseudoSymmetric (parabolicSubgroup 3) S_FS22 := by
    refine (isStronglyPseudoSymmetric_def _ _).mpr ⟨hIrr, p3 1 1, ?_, ?_, fun A hA ↦ ?_⟩
    · rw [hgaps]; simp
    · rw [hFt, p3_mul]; simp
    · rcases hA with ⟨hAgap, hAne⟩
      rw [hgaps] at hAgap
      rw [hFt]
      rcases hAgap with rfl | rfl | rfl | rfl | rfl
      · exact ⟨p3 2 2, ⟨rfl, p3 0 1, rfl, p3 2 1,
          hmem_int (by omega) (by omega) (by omega), by simp⟩,
          p3 2 1, hmem_int (by omega) (by omega) (by omega), p3 0 1, rfl, by simp⟩
      · exact ⟨p3 2 2, ⟨rfl, p3 0 2, rfl, p3 2 0,
          hmem_int (by omega) (by omega) (by omega), by simp⟩,
          p3 2 0, hmem_int (by omega) (by omega) (by omega), p3 0 2, rfl, by simp⟩
      · exact ⟨p3 2 2, ⟨rfl, p3 1 0, rfl, p3 1 2,
          hmem_int (by omega) (by omega) (by omega), by simp⟩,
          p3 1 2, hmem_int (by omega) (by omega) (by omega), p3 1 0, rfl, by simp⟩
      · exact absurd rfl hAne
      · exact ⟨p3 2 2, ⟨rfl, p3 2 2, rfl, 1, S_FS22.one_mem, mul_one _⟩,
          1, S_FS22.one_mem, p3 2 2, rfl, one_mul _⟩
  exact ⟨hS, hgenus, hFt, hnohit, hIrr, hSPSym⟩

/-! ### Non-Vacuity Verification -/

/-- Joint intended-domain non-vacuity and separation check: `S_FS2` witnesses
`IsUnipotentNumericalMonoid`, `IsIrreducible`, `IsSymmetric`, and `IsStronglySymmetric` in
`P(3, ℕ)`; `S_FS22` witnesses `IsIrreducible`, `IsPseudoSymmetric`, `IsStronglyPseudoSymmetric`,
and `¬ IsSymmetric` in `P(3, ℕ)`; and `S_subtle1` witnesses non-abelian `IsIrreducible` in
`U(3, ℕ)`. -/
theorem nonvacuity_irreducible_examples :
    (IsUnipotentNumericalMonoid (parabolicSubgroup 3) S_FS2 ∧
      IsIrreducible (parabolicSubgroup 3) S_FS2 ∧
      IsSymmetric (parabolicSubgroup 3) S_FS2 ∧
      IsStronglySymmetric (parabolicSubgroup 3) S_FS2 ∧
      S_FS2 ≠ natPoints (parabolicSubgroup 3)) ∧
    (IsUnipotentNumericalMonoid (parabolicSubgroup 3) S_FS22 ∧
      IsIrreducible (parabolicSubgroup 3) S_FS22 ∧
      IsPseudoSymmetric (parabolicSubgroup 3) S_FS22 ∧
      IsStronglyPseudoSymmetric (parabolicSubgroup 3) S_FS22 ∧
      ¬ IsSymmetric (parabolicSubgroup 3) S_FS22 ∧
      S_FS22 ≠ natPoints (parabolicSubgroup 3)) ∧
    (IsUnipotentNumericalMonoid ⊤ S_subtle1 ∧
      IsIrreducible ⊤ S_subtle1 ∧
      S_subtle1 ≠ natPoints ⊤ ∧
      ∃ X ∈ S_subtle1, ∃ Y ∈ S_subtle1, X * Y ≠ Y * X) := by
  rcases example_F_S2 with ⟨hS2, _, _, _, _, hIrr2, hSSym2⟩
  rcases example_E_conversefails with ⟨hS22, _, _, hnohit, hIrr22, hSPSym22⟩
  rcases example_E_subtleexample1 with ⟨hSub1, hgaps1, hIrr1, _, _, _, _, _⟩
  have hne2 : S_FS2 ≠ natPoints (parabolicSubgroup 3) := fun hEq ↦ by
    have h10 : p3 1 0 ∈ natPoints (parabolicSubgroup 3) := p3_nat_mem_natPoints 1 0
    rw [← hEq] at h10
    exact ((mem_S_FS2).mp h10).2 (by simp)
  have hne22 : S_FS22 ≠ natPoints (parabolicSubgroup 3) := fun hEq ↦ by
    have h11 : p3 1 1 ∈ natPoints (parabolicSubgroup 3) := p3_nat_mem_natPoints 1 1
    rw [← hEq] at h11
    exact ((mem_S_FS22).mp h11).2 (by simp)
  have hnotSym22 : ¬ IsSymmetric (parabolicSubgroup 3) S_FS22 := fun hSym ↦ by
    have h11gap : p3 1 1 ∈ gaps (parabolicSubgroup 3) S_FS22 := by rw [gaps_S_FS22]; simp
    exact hnohit (((isSymmetric_def _ _).mp hSym).2 (p3 1 1) h11gap)
  have hneSub1 : S_subtle1 ≠ natPoints ⊤ := fun hEq ↦ by
    have h001 : u3 0 0 1 ∈ gaps ⊤ S_subtle1 := by rw [hgaps1]; simp
    exact (mem_gaps.mp h001).2 (hEq ▸ (mem_gaps.mp h001).1)
  have hnoncomm : ∃ X ∈ S_subtle1, ∃ Y ∈ S_subtle1, X * Y ≠ Y * X := by
    refine ⟨u3 1 1 0, (u3_nat_mem_S_subtle1_iff 1 1 0).mpr (by decide),
      u3 0 1 1, (u3_nat_mem_S_subtle1_iff 0 1 1).mpr (by decide), ?_⟩
    rw [u3_mul, u3_mul, ne_eq, u3_inj]
    decide
  exact ⟨⟨hS2, hIrr2, hSSym2.isSymmetric, hSSym2, hne2⟩,
    ⟨hS22, hIrr22, hSPSym22.isPseudoSymmetric, hSPSym22, hnotSym22, hne22⟩,
    ⟨hSub1, hIrr1, hneSub1, hnoncomm⟩⟩

end Papers.arxiv_2407_06319
