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

public import Papers.arxiv_2411_03756.TypeA

/-!
# Applications to Catalan-Type, Semiorder-Type, and $m$-Catalan Arrangements

Formalization of Section 3.3 ("Applications of main results") of `arXiv:2411.03756` (Ningxin Zhang,
*Characteristic Polynomials of Deformations of Coxeter Arrangements Via Levels of Regions*):
- **Arrangement families**: general shift-set deformations $\bar{\mathcal{A}}_n$, Catalan-type
  arrangements $\mathcal{C}_{n,A}$, semiorder-type arrangements $\mathcal{C}^*_{n,A}$, and
  $m$-Catalan arrangements $\mathcal{C}_{n,[m]}$.
- **Characteristic polynomial expansions (Theorem 3.3)**: derived directly
  as corollaries of the general type $A_{n-1}$ expansion
  (`charPolyRat_eq_of_isNondegTypeADeformation`) for every nonempty parameter set $A$ (and every
  $A$ in the Catalan-type case).

Theorem 3.4 and the unconditional characteristic polynomial of the $m$-Catalan arrangement
$\mathcal{C}_{n,[m]}$ are formalized in `Papers.arxiv_2411_03756.MCatalanLevels`.

## Main declarations

- **Arrangement constructions**: `barArrangement`, `catalanTypeArrangement`,
  `semiorderTypeArrangement`, `mCatalanArrangement`, `mem_mCatalanArrangement_iff`.
- **Non-degeneracy and Theorem 3.3**:
  `isNondegTypeADeformation_barArrangement`, `isNondegTypeADeformation_catalanTypeArrangement`,
  `isNondegTypeADeformation_semiorderTypeArrangement`,
  `isNondegTypeADeformation_mCatalanArrangement`, `charPolyRat_barArrangement`,
  `charPolyRat_catalanTypeArrangement`, `charPolyRat_semiorderTypeArrangement`.

## Source correspondence

- `main.tex` Section 3.3 (lines 403–437):
  definitions of $\mathcal{C}_{n,A}$, $\mathcal{C}^*_{n,A}$, $\bar{\mathcal{A}}_n$, and
  Theorem 3.3.

## Formalization notes

The tacit nonemptiness $A \neq \emptyset$ in Theorem 3.3 is stated explicitly as a hypothesis.
-/

public section

namespace Papers.arxiv_2411_03756

open scoped Finset Polynomial
open HyperplaneArrangement
open Module (finrank)

/-! ### 1. Shift-set, Catalan-type, semiorder-type, and $m$-Catalan arrangements -/

section Arrangements

variable (n : ℕ)

/-- The general shift-set arrangement
`\bar{\mathcal{A}}_n = \{x_i - x_j = a \mid i \ne j,\; a \in A\}` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def barArrangement (A : Finset ℝ) :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) := by
  classical
  exact (((Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2)).attach) ×ˢ A).image
    fun q ↦ typeAHyperplane n q.1.1.1 q.1.1.2
      ((Finset.mem_filter (p := fun p : Fin n × Fin n ↦ p.1 ≠ p.2)).mp q.1.2).2 q.2

@[simp, grind =]
theorem mem_barArrangement_iff {A : Finset ℝ}
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} :
    H ∈ barArrangement n A ↔
      ∃ (i j : Fin n) (hij : i ≠ j) (a : ℝ), a ∈ A ∧ H = typeAHyperplane n i j hij a := by
  classical
  rw [barArrangement, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨⟨i, j⟩, hp⟩, a⟩, hmem, rfl⟩
    have hij : i ≠ j :=
      ((Finset.mem_filter (p := fun p : Fin n × Fin n ↦ p.1 ≠ p.2)).mp hp).2
    exact ⟨i, j, hij, a, (Finset.mem_product.mp hmem).2, rfl⟩
  · rintro ⟨i, j, hij, a, haA, rfl⟩
    have hp : (i, j) ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) :=
      (Finset.mem_filter (p := fun p : Fin n × Fin n ↦ p.1 ≠ p.2)).mpr ⟨Finset.mem_univ _, hij⟩
    exact ⟨⟨⟨(i, j), hp⟩, a⟩, Finset.mem_product.mpr ⟨Finset.mem_attach _ _, haA⟩, rfl⟩

/-- Symmetrized shift set `\{0\} \cup \{a, -a \mid a \in A\}` used in `\mathcal{C}_{n,A}`. -/
noncomputable def catalanShiftSet (A : Finset ℝ) : Finset ℝ := by
  classical
  exact insert 0 (A ∪ A.image Neg.neg)

/-- Symmetrized nonzero shift set `\{a, -a \mid a \in A\}` used in `\mathcal{C}^*_{n,A}`. -/
noncomputable def semiorderShiftSet (A : Finset ℝ) : Finset ℝ := by
  classical
  exact A ∪ A.image Neg.neg

/-- The Catalan-type arrangement
`\mathcal{C}_{n,A} = \{x_i - x_j = 0, \pm a \mid i \ne j,\; a \in A\}` in `ℝⁿ`. -/
noncomputable def catalanTypeArrangement (A : Finset ℝ) :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) :=
  barArrangement n (catalanShiftSet A)

/-- The semiorder-type arrangement
`\mathcal{C}^*_{n,A} = \{x_i - x_j = \pm a \mid i \ne j,\; a \in A\}` in `ℝⁿ`. -/
noncomputable def semiorderTypeArrangement (A : Finset ℝ) :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) :=
  barArrangement n (semiorderShiftSet A)

/-- The `m`-Catalan arrangement `\mathcal{C}_{n,[m]}` with
`[m] = \{1, 2, \dots, m\} \subseteq \mathbb{R}`. -/
noncomputable def mCatalanArrangement (m : ℕ) :
    Finset (AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))) :=
  catalanTypeArrangement n ((Finset.Icc 1 m).image Nat.cast)

@[simp, grind =]
theorem mem_catalanTypeArrangement_iff {A : Finset ℝ}
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} :
    H ∈ catalanTypeArrangement n A ↔
      ∃ (i j : Fin n) (hij : i ≠ j) (a : ℝ),
        (a = 0 ∨ a ∈ A ∨ -a ∈ A) ∧ H = typeAHyperplane n i j hij a := by
  classical
  rw [catalanTypeArrangement, mem_barArrangement_iff]
  constructor
  · rintro ⟨i, j, hij, a, ha, rfl⟩
    simp only [catalanShiftSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at ha
    refine ⟨i, j, hij, a, ?_, rfl⟩
    rcases ha with rfl | haA | ⟨b, hbA, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl haA)
    · exact Or.inr (Or.inr (by simpa using hbA))
  · rintro ⟨i, j, hij, a, ha, rfl⟩
    refine ⟨i, j, hij, a, ?_, rfl⟩
    simp only [catalanShiftSet, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    rcases ha with rfl | haA | hnaA
    · exact Or.inl rfl
    · exact Or.inr (Or.inl haA)
    · exact Or.inr (Or.inr ⟨-a, hnaA, neg_neg a⟩)

@[simp, grind =]
theorem mem_semiorderTypeArrangement_iff {A : Finset ℝ}
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} :
    H ∈ semiorderTypeArrangement n A ↔
      ∃ (i j : Fin n) (hij : i ≠ j) (a : ℝ),
        (a ∈ A ∨ -a ∈ A) ∧ H = typeAHyperplane n i j hij a := by
  classical
  rw [semiorderTypeArrangement, mem_barArrangement_iff]
  constructor
  · rintro ⟨i, j, hij, a, ha, rfl⟩
    simp only [semiorderShiftSet, Finset.mem_union, Finset.mem_image] at ha
    refine ⟨i, j, hij, a, ?_, rfl⟩
    rcases ha with haA | ⟨b, hbA, rfl⟩
    · exact Or.inl haA
    · exact Or.inr (by simpa using hbA)
  · rintro ⟨i, j, hij, a, ha, rfl⟩
    refine ⟨i, j, hij, a, ?_, rfl⟩
    simp only [semiorderShiftSet, Finset.mem_union, Finset.mem_image]
    rcases ha with haA | hnaA
    · exact Or.inl haA
    · exact Or.inr ⟨-a, hnaA, neg_neg a⟩

end Arrangements

@[simp, grind =]
theorem mem_mCatalanArrangement_iff {n m : ℕ}
    {H : AffineHyperplane ℝ (EuclideanSpace ℝ (Fin n))} :
    H ∈ mCatalanArrangement n m ↔
      ∃ (i j : Fin n) (hij : i ≠ j) (a : ℝ),
        (a = 0 ∨ (∃ r : Fin m, a = ((r.val + 1 : ℕ) : ℝ) ∨ a = -((r.val + 1 : ℕ) : ℝ))) ∧
        H = typeAHyperplane n i j hij a := by
  classical
  rw [mCatalanArrangement, mem_catalanTypeArrangement_iff]
  constructor
  · rintro ⟨i, j, hij, a, ha, rfl⟩
    refine ⟨i, j, hij, a, ?_, rfl⟩
    rcases ha with rfl | ha | hna
    · exact Or.inl rfl
    · rw [Finset.mem_image] at ha
      rcases ha with ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk
      refine Or.inr ⟨⟨k - 1, by omega⟩, Or.inl ?_⟩
      have hk_eq : k - 1 + 1 = k := by omega
      simp [hk_eq]
    · rw [Finset.mem_image] at hna
      rcases hna with ⟨k, hk, hka⟩
      rw [Finset.mem_Icc] at hk
      refine Or.inr ⟨⟨k - 1, by omega⟩, Or.inr ?_⟩
      have hk_eq : k - 1 + 1 = k := by omega
      have ha_eq : a = -(k : ℝ) := by rw [hka, neg_neg]
      simp [ha_eq, hk_eq]
  · rintro ⟨i, j, hij, a, ha, rfl⟩
    refine ⟨i, j, hij, a, ?_, rfl⟩
    rcases ha with rfl | ⟨r, rfl | rfl⟩
    · exact Or.inl rfl
    · refine Or.inr (Or.inl (Finset.mem_image.mpr ⟨r.val + 1, ?_, rfl⟩))
      exact Finset.mem_Icc.mpr ⟨by omega, r.isLt⟩
    · refine Or.inr (Or.inr (Finset.mem_image.mpr ⟨r.val + 1, ?_, by simp⟩))
      exact Finset.mem_Icc.mpr ⟨by omega, r.isLt⟩

/-! ### 2. Non-degeneracy and Theorem 3.3 -/

section Theorem33

variable {n : ℕ}

/-- Every shift-set arrangement `\bar{\mathcal{A}}_n` with nonempty shift set `A` is a
non-degenerate type `A_{n-1}` deformation. -/
theorem isNondegTypeADeformation_barArrangement {A : Finset ℝ} (hA : A.Nonempty) :
    IsNondegTypeADeformation (barArrangement n A) := by
  rw [isNondegTypeADeformation_iff, isTypeADeformation_iff]
  refine ⟨fun H hH ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨i, j, hij, a, _, rfl⟩ := (mem_barArrangement_iff n).mp hH
    exact ⟨i, j, hij, a, rfl⟩
  · obtain ⟨a, ha⟩ := hA
    exact ⟨a, (mem_barArrangement_iff n).mpr ⟨i, j, hij, a, ha, rfl⟩⟩

/-- Every Catalan-type arrangement `\mathcal{C}_{n,A}` is a non-degenerate type `A_{n-1}`
deformation. -/
theorem isNondegTypeADeformation_catalanTypeArrangement (A : Finset ℝ) :
    IsNondegTypeADeformation (catalanTypeArrangement n A) := by
  classical
  exact isNondegTypeADeformation_barArrangement ⟨0, Finset.mem_insert_self 0 _⟩

/-- Every semiorder-type arrangement `\mathcal{C}^*_{n,A}` with nonempty `A` is a non-degenerate
type `A_{n-1}` deformation. -/
theorem isNondegTypeADeformation_semiorderTypeArrangement {A : Finset ℝ} (hA : A.Nonempty) :
    IsNondegTypeADeformation (semiorderTypeArrangement n A) := by
  classical
  obtain ⟨a, ha⟩ := hA
  exact isNondegTypeADeformation_barArrangement ⟨a, Finset.mem_union_left _ ha⟩

/-- Every `m`-Catalan arrangement `\mathcal{C}_{n,[m]}` is a non-degenerate type `A_{n-1}`
deformation. -/
theorem isNondegTypeADeformation_mCatalanArrangement (m : ℕ) :
    IsNondegTypeADeformation (mCatalanArrangement n m) :=
  isNondegTypeADeformation_catalanTypeArrangement _

/-- Characteristic polynomial expansion for `\bar{\mathcal{A}}_n` (Theorem 3.3). -/
theorem charPolyRat_barArrangement {A : Finset ℝ} (hA : A.Nonempty) :
    charPolyRat (barArrangement n A) =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ (n - k) * (regionLevelCount (barArrangement n A) k : ℚ)) • choosePoly k :=
  charPolyRat_eq_of_isNondegTypeADeformation (isNondegTypeADeformation_barArrangement hA)

/-- Characteristic polynomial expansion for the Catalan-type arrangement `\mathcal{C}_{n,A}`
(Theorem 3.3). -/
theorem charPolyRat_catalanTypeArrangement (A : Finset ℝ) :
    charPolyRat (catalanTypeArrangement n A) =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ (n - k) * (regionLevelCount (catalanTypeArrangement n A) k : ℚ)) •
          choosePoly k :=
  charPolyRat_eq_of_isNondegTypeADeformation (isNondegTypeADeformation_catalanTypeArrangement A)

/-- Characteristic polynomial expansion for the semiorder-type arrangement `\mathcal{C}^*_{n,A}`
(Theorem 3.3). -/
theorem charPolyRat_semiorderTypeArrangement {A : Finset ℝ} (hA : A.Nonempty) :
    charPolyRat (semiorderTypeArrangement n A) =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ (n - k) * (regionLevelCount (semiorderTypeArrangement n A) k : ℚ)) •
          choosePoly k :=
  charPolyRat_eq_of_isNondegTypeADeformation (isNondegTypeADeformation_semiorderTypeArrangement hA)

end Theorem33

end Papers.arxiv_2411_03756
