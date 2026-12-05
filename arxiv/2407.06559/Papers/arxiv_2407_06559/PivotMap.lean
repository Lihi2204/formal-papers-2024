module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan D. Farley, Murali K. Srinivasan,
   "Subspaces, subsets, and Motzkin paths", arXiv:2407.06559, https://arxiv.org/abs/2407.06559,
   DOI: https://doi.org/10.1016/j.ejc.2025.104173. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import Papers.arxiv_2407_06559.RowEchelonCompat
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic

/-!
# The Pivot Map from Subspaces to Motzkin Paths

Canonical left and right pivot maps on subspaces of `Fin n → F` over an arbitrary field `F`, the
resulting map `psiStep` / `psiPath` to Motzkin paths, the section matrices `sectionMatrix` and
essential/inessential column classification of reduced row-echelon matrices, and the proof that
`psiPath` always produces a valid non-negative Motzkin path starting and ending at height `0`.

## Main declarations

- `rrefOfSubspace`, `isReducedRowEchelon_rrefOfSubspace`, `row_ne_zero_rrefOfSubspace`,
  `span_range_rrefOfSubspace`, `rrefOfSubspace_span_eq`: RREF matrix for `X ≤ (Fin n → F)`.
- `matrixPivotCol`, `pivotCol`: strictly increasing leading pivot column maps.
- `leftPivots`, `rightPivots`, `mem_leftPivots_iff_mem_range_pivotCol`,
  `card_leftPivots_eq_finrank`, `card_rightPivots_eq_finrank`, `leftPivots_mono`,
  `rightPivots_mono`, `mem_leftPivots_iff_exists_single_add_sum`,
  `mem_rightPivots_iff_exists_single_add_sum`: left/right pivot sets and properties.
- `psiStep`, `psiPath`, `psiPath_step`, `psiPath_height_succ`: Motzkin step map and path.
- `sectionRows`, `sectionMatrix`, `sectionCol`, `sectionLastRow`, `IsPivotCol`, `IsEssential`,
  `IsPrimaryMatrix`, `IsPrimary`, `setCols`, `subsetCols`, `setCols_eq_compl_symmDiff`,
  `subsetCols_eq_inter`, `isPrimary_iff_subsetCols_empty`, `psiStep_eq_level_iff_not_isEssential`,
  `psiStep_eq_up_iff_isEssential_pivotal`, `psiStep_eq_down_iff_isEssential_nonpivotal`: sections,
  essential/inessential columns, and primary subspaces.
- `exMapMatrix`, `isReducedRowEchelon_exMapMatrix`, `leftPivots_exMap`, `rightPivots_exMap`,
  `isEssential_exMapMatrix_iff`, `psiStep_exMap`, `primaryExMatrix`,
  `isReducedRowEchelon_primaryExMatrix`, `isPrimaryMatrix_primaryExMatrix`,
  `leftPivots_primaryEx`, `psiStep_primaryEx`: concrete parametric examples over arbitrary `F`.

## Source correspondence (`bp.tex`, Section 3 & Remark)

- Lines 875–935: `rrefOfSubspace`, `pivotCol`, `leftPivots`, `rightPivots`,
  `psiStep`, `psiPath`, `psiPath_step`, `psiPath_height_succ`.
- Lines 941–1095: `exMapMatrix`, `sectionRows`,
  `sectionMatrix`, `sectionCol`, `sectionLastRow`, `IsPivotCol`, `IsEssential`, and `psiStep`
  characterization theorems.
- Lines 1128–1218 & 1443–1454: `IsPrimaryMatrix`, `IsPrimary`, `setCols`,
  `subsetCols`, `isPrimary_iff_subsetCols_empty`, and `primaryExMatrix`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_06559

/-! ### Canonical Reduced Row-Echelon Form and Leading Pivots -/

section RrefOfSubspace

variable {F : Type*} [Field F] {k n : ℕ}

/-- Canonical reduced row-echelon matrix with no zero rows representing a subspace
`X ≤ (Fin n → F)`. -/
noncomputable def rrefOfSubspace (X : Submodule F (Fin n → F)) :
    Matrix (Fin (Module.finrank F X)) (Fin n) F :=
  (exists_rref_of_subspace X).choose

/-- `rrefOfSubspace X` is in reduced row-echelon form. -/
theorem isReducedRowEchelon_rrefOfSubspace (X : Submodule F (Fin n → F)) :
    (rrefOfSubspace X).IsReducedRowEchelon :=
  (exists_rref_of_subspace X).choose_spec.1

/-- Every row of `rrefOfSubspace X` is nonzero. -/
theorem row_ne_zero_rrefOfSubspace (X : Submodule F (Fin n → F)) (i : Fin (Module.finrank F X)) :
    rrefOfSubspace X i ≠ 0 :=
  (exists_rref_of_subspace X).choose_spec.2.1 i

/-- The row space of `rrefOfSubspace X` equals `X`. -/
@[simp] theorem span_range_rrefOfSubspace (X : Submodule F (Fin n → F)) :
    Submodule.span F (Set.range (rrefOfSubspace X)) = X :=
  (exists_rref_of_subspace X).choose_spec.2.2

/-- For any reduced row-echelon matrix `M` with no zero rows, `rrefOfSubspace` of its row space
agrees with `M` up to `Fin.cast` on row indices. -/
theorem rrefOfSubspace_span_eq {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) :
    rrefOfSubspace (Submodule.span F (Set.range M)) =
      M.submatrix (Fin.cast (hM.finrank_span_range hM0)) id := by
  let X := Submodule.span F (Set.range M)
  have hk : Module.finrank F X = k := hM.finrank_span_range hM0
  let M' : Matrix (Fin (Module.finrank F X)) (Fin n) F := M.submatrix (Fin.cast hk) id
  have hM' : M'.IsReducedRowEchelon := ⟨fun _ _ hlt _ hz ↦ hM.isRowEchelon (Fin.mk_lt_mk.mpr hlt)
    hz, fun i _ hc ↦ hM.eq_one (i := i.cast hk) hc,
    fun _ _ _ hlt hc ↦ hM.eq_zero (Fin.mk_lt_mk.mpr hlt) hc⟩
  have hM'0 : ∀ i, M' i ≠ 0 := fun i ↦ hM0 (i.cast hk)
  have hspan : Submodule.span F (Set.range M') = X := by
    congr 1; ext v; exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.cast hk, hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨i.cast hk.symm, by rw [← hi]; ext c; simp [M']⟩⟩
  exact (isReducedRowEchelon_rrefOfSubspace X).eq_of_span_range_eq hM'
    (row_ne_zero_rrefOfSubspace X) hM'0 ((span_range_rrefOfSubspace X).trans hspan.symm)

/-- Entrywise form of `rrefOfSubspace_span_eq`. -/
theorem rrefOfSubspace_span_apply {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (i : Fin (Module.finrank F (Submodule.span F (Set.range M)))) (j : Fin n) :
    rrefOfSubspace (Submodule.span F (Set.range M)) i j =
      M (i.cast (hM.finrank_span_range hM0)) j := by rw [rrefOfSubspace_span_eq hM hM0]; rfl

end RrefOfSubspace

section PivotCols

/-- Unique strictly increasing leading pivot column map of a row-echelon matrix with no zero
rows. -/
noncomputable def matrixPivotCol {R : Type*} [Zero R] {k n : ℕ} {M : Matrix (Fin k) (Fin n) R}
    (hM : M.IsRowEchelon) (hM0 : ∀ i, M i ≠ 0) : Fin k → Fin n :=
  (hM.existsUnique_strictMono_isLeadingEntry hM0).exists.choose

/-- `matrixPivotCol hM hM0` is strictly monotone. -/
theorem strictMono_matrixPivotCol {R : Type*} [Zero R] {k n : ℕ} {M : Matrix (Fin k) (Fin n) R}
    (hM : M.IsRowEchelon) (hM0 : ∀ i, M i ≠ 0) : StrictMono (matrixPivotCol hM hM0) :=
  (hM.existsUnique_strictMono_isLeadingEntry hM0).exists.choose_spec.1

/-- `matrixPivotCol hM hM0 i` is the leading entry of row `i` of `M`. -/
theorem isLeadingEntry_matrixPivotCol {R : Type*} [Zero R] {k n : ℕ} {M : Matrix (Fin k) (Fin n) R}
    (hM : M.IsRowEchelon) (hM0 : ∀ i, M i ≠ 0) (i : Fin k) :
    M.IsLeadingEntry i (matrixPivotCol hM hM0 i) :=
  (hM.existsUnique_strictMono_isLeadingEntry hM0).exists.choose_spec.2 i

/-- Any map picking a leading entry of each row equals `matrixPivotCol hM hM0`. -/
theorem eq_matrixPivotCol_of_isLeadingEntry {R : Type*} [Zero R] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) R} (hM : M.IsRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    {q : Fin k → Fin n} (hq : ∀ i, M.IsLeadingEntry i (q i)) : q = matrixPivotCol hM hM0 :=
  funext fun i ↦ (hq i).unique (isLeadingEntry_matrixPivotCol hM hM0 i)

/-- Strictly increasing leading pivot column map of `rrefOfSubspace X`. -/
noncomputable def pivotCol {F : Type*} [Field F] {n : ℕ} (X : Submodule F (Fin n → F)) :
    Fin (Module.finrank F X) → Fin n :=
  matrixPivotCol (isReducedRowEchelon_rrefOfSubspace X).isRowEchelon (row_ne_zero_rrefOfSubspace X)

/-- `pivotCol X` is strictly increasing. -/
theorem strictMono_pivotCol {F : Type*} [Field F] {n : ℕ} (X : Submodule F (Fin n → F)) :
    StrictMono (pivotCol X) := strictMono_matrixPivotCol _ _

/-- `pivotCol X i` is the leading entry of row `i` of `rrefOfSubspace X`. -/
theorem isLeadingEntry_pivotCol {F : Type*} [Field F] {n : ℕ} (X : Submodule F (Fin n → F))
    (i : Fin (Module.finrank F X)) : (rrefOfSubspace X).IsLeadingEntry i (pivotCol X i) :=
  isLeadingEntry_matrixPivotCol _ _ i

/-- For a reduced row-echelon matrix `M` with no zero rows, `pivotCol` of its row space agrees
with `matrixPivotCol` up to `Fin.cast`. -/
theorem pivotCol_span_eq {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    (i : Fin (Module.finrank F (Submodule.span F (Set.range M)))) :
    pivotCol (Submodule.span F (Set.range M)) i =
      matrixPivotCol hM.isRowEchelon hM0 (i.cast (hM.finrank_span_range hM0)) := by
  have hlead := isLeadingEntry_pivotCol (Submodule.span F (Set.range M)) i
  rw [rrefOfSubspace_span_eq hM hM0] at hlead
  exact hlead.unique (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0 _)

end PivotCols

/-! ### Left and Right Pivotal Columns -/

section LeftRightPivots

variable {F : Type*} [Field F] {n : ℕ}

/-- Left pivotal columns of `X ≤ (Fin n → F)`: indices `j` where some vector in `X` has first
nonzero entry `1` at `j`. -/
noncomputable def leftPivots (X : Submodule F (Fin n → F)) : Finset (Fin n) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun j ↦ ∃ v ∈ X, (∀ i < j, v i = 0) ∧ v j = 1

/-- Right pivotal columns of `X ≤ (Fin n → F)`: indices `j` where some vector in `X` has last
nonzero entry `1` at `j`. -/
noncomputable def rightPivots (X : Submodule F (Fin n → F)) : Finset (Fin n) :=
  let _ := Classical.propDecidable; Finset.univ.filter fun j ↦ ∃ v ∈ X, (∀ i > j, v i = 0) ∧ v j = 1

@[simp, grind =] theorem mem_leftPivots {X : Submodule F (Fin n → F)} {j : Fin n} :
    j ∈ leftPivots X ↔ ∃ v ∈ X, (∀ i < j, v i = 0) ∧ v j = 1 := by
  classical
  simp [leftPivots]

@[simp, grind =] theorem mem_rightPivots {X : Submodule F (Fin n → F)} {j : Fin n} :
    j ∈ rightPivots X ↔ ∃ v ∈ X, (∀ i > j, v i = 0) ∧ v j = 1 := by
  classical
  simp [rightPivots]

/-- Membership in `leftPivots X` in terms of a nonzero leading entry `v j ≠ 0`. -/
theorem mem_leftPivots_iff_ne_zero {X : Submodule F (Fin n → F)} {j : Fin n} :
    j ∈ leftPivots X ↔ ∃ v ∈ X, (∀ i < j, v i = 0) ∧ v j ≠ 0 := by
  rw [mem_leftPivots]; refine ⟨fun ⟨v, hv, hlt, h1⟩ ↦ ⟨v, hv, hlt, h1 ▸ one_ne_zero⟩,
    fun ⟨v, hv, hlt, hne⟩ ↦ ⟨(v j)⁻¹ • v, X.smul_mem _ hv, fun i hi ↦ by simp [hlt i hi],
      by simp [inv_mul_cancel₀ hne]⟩⟩

/-- Membership in `rightPivots X` in terms of a nonzero trailing entry `v j ≠ 0`. -/
theorem mem_rightPivots_iff_ne_zero {X : Submodule F (Fin n → F)} {j : Fin n} :
    j ∈ rightPivots X ↔ ∃ v ∈ X, (∀ i > j, v i = 0) ∧ v j ≠ 0 := by
  rw [mem_rightPivots]; refine ⟨fun ⟨v, hv, hgt, h1⟩ ↦ ⟨v, hv, hgt, h1 ▸ one_ne_zero⟩,
    fun ⟨v, hv, hgt, hne⟩ ↦ ⟨(v j)⁻¹ • v, X.smul_mem _ hv, fun i hi ↦ by simp [hgt i hi],
      by simp [inv_mul_cancel₀ hne]⟩⟩

/-- `leftPivots X` is precisely the range of `pivotCol X`. -/
theorem mem_leftPivots_iff_mem_range_pivotCol {X : Submodule F (Fin n → F)} {j : Fin n} :
    j ∈ leftPivots X ↔ j ∈ Set.range (pivotCol X) := by
  rw [mem_leftPivots_iff_ne_zero]; conv_lhs => rw [← span_range_rrefOfSubspace X]
  exact (isReducedRowEchelon_rrefOfSubspace X).exists_mem_span_range_leading_iff
    (isLeadingEntry_pivotCol X) j

/-- `leftPivots X` equals the image of `Finset.univ` under `pivotCol X`. -/
theorem leftPivots_eq_image_pivotCol (X : Submodule F (Fin n → F)) :
    leftPivots X = Finset.univ.image (pivotCol X) := by
  ext j; rw [mem_leftPivots_iff_mem_range_pivotCol]; simp [Set.mem_range, eq_comm]

/-- The cardinality of `leftPivots X` equals `Module.finrank F X`. -/
theorem card_leftPivots_eq_finrank (X : Submodule F (Fin n → F)) :
    (leftPivots X).card = Module.finrank F X := by
  rw [leftPivots_eq_image_pivotCol, Finset.card_image_of_injective _ (strictMono_pivotCol
    X).injective, Finset.card_fin]

/-- The cardinality of `rightPivots X` equals `Module.finrank F X`. -/
theorem card_rightPivots_eq_finrank (X : Submodule F (Fin n → F)) :
    (rightPivots X).card = Module.finrank F X := by
  let revEquiv : (Fin n → F) ≃ₗ[F] (Fin n → F) := LinearEquiv.funCongrLeft F F Fin.revPerm
  let Xrev : Submodule F (Fin n → F) := X.map revEquiv.toLinearMap
  have himg : rightPivots X = (leftPivots Xrev).image Fin.rev := by
    ext j; simp only [mem_rightPivots, Finset.mem_image, mem_leftPivots]; constructor
    · rintro ⟨v, hv, hgt, hv1⟩; exact ⟨j.rev, ⟨revEquiv v, Submodule.mem_map_of_mem hv,
        fun i hi ↦ hgt i.rev (Fin.lt_rev_iff.mpr (by simpa using hi)),
        by simpa [revEquiv] using hv1⟩, Fin.rev_rev j⟩
    · rintro ⟨j', ⟨w, hw, hlt, hw1⟩, rfl⟩; rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
      exact ⟨v, hv, fun i hi ↦ by simpa [revEquiv] using hlt i.rev (Fin.rev_lt_iff.mpr
        (by simpa using hi)), by simpa [revEquiv] using hw1⟩
  rw [himg, Finset.card_image_of_injective _ Fin.rev_injective, card_leftPivots_eq_finrank,
    revEquiv.finrank_map_eq]

/-- `leftPivots` is monotone with respect to subspace inclusion. -/
theorem leftPivots_mono {X Y : Submodule F (Fin n → F)} (hXY : X ≤ Y) :
    leftPivots X ⊆ leftPivots Y := fun _ hj ↦
  let ⟨v, hv, hlt, hv1⟩ := mem_leftPivots.mp hj; mem_leftPivots.mpr ⟨v, hXY hv, hlt, hv1⟩

/-- `rightPivots` is monotone with respect to subspace inclusion. -/
theorem rightPivots_mono {X Y : Submodule F (Fin n → F)} (hXY : X ≤ Y) :
    rightPivots X ⊆ rightPivots Y := fun _ hj ↦
  let ⟨v, hv, hgt, hv1⟩ := mem_rightPivots.mp hj; mem_rightPivots.mpr ⟨v, hXY hv, hgt, hv1⟩

private lemma single_add_sum_filter_apply (j k : Fin n) (S : Finset (Fin n)) (hj : j ∉ S)
    (α : Fin n → F) : ((Pi.single j (1 : F) + ∑ i ∈ S, α i • Pi.single i (1 : F) : Fin n → F) k) =
      if k ∈ S then α k else if k = j then 1 else 0 := by
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hkS : k ∈ S
  · have hkj : k ≠ j := fun h ↦ hj (h ▸ hkS)
    rw [ite_eq_left hkS, Pi.single_eq_of_ne hkj, zero_add, Finset.sum_eq_single k
      (fun i _ hik ↦ by simp [hik.symm]) (fun h ↦ absurd hkS h), Pi.single_eq_same, mul_one]
  · rw [ite_eq_right hkS, Finset.sum_eq_zero fun i hi ↦ by
      simp [show i ≠ k from fun h ↦ hkS (h ▸ hi)], add_zero]
    split_ifs with hkj <;> simp [hkj]

/-- Characterization of `leftPivots X` via standard basis expansions
`e_j + ∑_{i > j} α_i e_i ∈ X`. -/
theorem mem_leftPivots_iff_exists_single_add_sum {X : Submodule F (Fin n → F)} {j : Fin n} :
    j ∈ leftPivots X ↔
      ∃ α : Fin n → F, Pi.single j (1 : F) + ∑ i ∈ Finset.Ioi j, α i • Pi.single i (1 : F) ∈ X := by
  rw [mem_leftPivots]; have hj : j ∉ Finset.Ioi j := by simp
  refine ⟨fun ⟨v, hv, hlt, hv1⟩ ↦ ⟨v, ?_⟩, fun ⟨α, hmem⟩ ↦ ⟨_, hmem, fun i hi ↦ by
    rw [single_add_sum_filter_apply _ _ _ hj, ite_eq_right (by simpa using le_of_lt hi),
      ite_eq_right hi.ne], by rw [single_add_sum_filter_apply _ _ _ hj, ite_eq_right hj,
      ite_eq_left rfl]⟩⟩
  have hv_eq : v = Pi.single j (1 : F) + ∑ i ∈ Finset.Ioi j, v i • Pi.single i (1 : F) := by
    ext k; rw [single_add_sum_filter_apply _ _ _ hj]
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · rw [ite_eq_left (Finset.mem_Ioi.mpr hjk)]
    · rw [ite_eq_right hj, ite_eq_left rfl, hv1]
    · rw [ite_eq_right (by simpa using le_of_lt hkj), ite_eq_right hkj.ne, hlt k hkj]
  rwa [← hv_eq]

/-- Characterization of `rightPivots X` via standard basis expansions
`e_j + ∑_{i < j} α_i e_i ∈ X`. -/
theorem mem_rightPivots_iff_exists_single_add_sum {X : Submodule F (Fin n → F)} {j : Fin n} :
    j ∈ rightPivots X ↔
      ∃ α : Fin n → F, Pi.single j (1 : F) + ∑ i ∈ Finset.Iio j, α i • Pi.single i (1 : F) ∈ X := by
  rw [mem_rightPivots]; have hj : j ∉ Finset.Iio j := by simp
  refine ⟨fun ⟨v, hv, hgt, hv1⟩ ↦ ⟨v, ?_⟩, fun ⟨α, hmem⟩ ↦ ⟨_, hmem, fun i hi ↦ by
    rw [single_add_sum_filter_apply _ _ _ hj, ite_eq_right (by simpa using le_of_lt hi),
      ite_eq_right hi.ne'], by rw [single_add_sum_filter_apply _ _ _ hj, ite_eq_right hj,
      ite_eq_left rfl]⟩⟩
  have hv_eq : v = Pi.single j (1 : F) + ∑ i ∈ Finset.Iio j, v i • Pi.single i (1 : F) := by
    ext k; rw [single_add_sum_filter_apply _ _ _ hj]
    rcases lt_trichotomy k j with hkj | rfl | hjk
    · rw [ite_eq_left (Finset.mem_Iio.mpr hkj)]
    · rw [ite_eq_right hj, ite_eq_left rfl, hv1]
    · rw [ite_eq_right (by simpa using le_of_lt hjk), ite_eq_right hjk.ne', hgt k hjk]
  rwa [← hv_eq]

end LeftRightPivots

/-! ### The Motzkin Step Map `psiStep` -/

section PsiStep

variable {F : Type*} [Field F] {n : ℕ}

/-- Motzkin step assigned to coordinate `j : Fin n` for subspace `X ≤ (Fin n → F)`:
`.up` on `leftPivots X \ rightPivots X`, `.down` on `rightPivots X \ leftPivots X`, and `.level`
otherwise. -/
noncomputable def psiStep (X : Submodule F (Fin n → F)) (j : Fin n) : Combinatorics.MotzkinStep :=
  if j ∈ leftPivots X \ rightPivots X then .up
  else if j ∈ rightPivots X \ leftPivots X then .down else .level

theorem psiStep_def (X : Submodule F (Fin n → F)) (j : Fin n) :
    psiStep X j = if j ∈ leftPivots X \ rightPivots X then .up
      else if j ∈ rightPivots X \ leftPivots X then .down else .level := rfl

@[simp, grind =] theorem psiStep_eq_up_iff {X : Submodule F (Fin n → F)} {j : Fin n} :
    psiStep X j = .up ↔ j ∈ leftPivots X ∧ j ∉ rightPivots X := by
  classical
  by_cases hL : j ∈ leftPivots X <;> by_cases hR : j ∈ rightPivots X <;> simp [psiStep, hL, hR]

@[simp, grind =] theorem psiStep_eq_down_iff {X : Submodule F (Fin n → F)} {j : Fin n} :
    psiStep X j = .down ↔ j ∈ rightPivots X ∧ j ∉ leftPivots X := by
  classical
  by_cases hL : j ∈ leftPivots X <;> by_cases hR : j ∈ rightPivots X <;> simp [psiStep, hL, hR]

@[simp, grind =] theorem psiStep_eq_level_iff {X : Submodule F (Fin n → F)} {j : Fin n} :
    psiStep X j = .level ↔ (j ∈ leftPivots X ↔ j ∈ rightPivots X) := by
  classical
  by_cases hL : j ∈ leftPivots X <;> by_cases hR : j ∈ rightPivots X <;> simp [psiStep, hL, hR]

end PsiStep

/-! ### Sections, Essential Columns, and Primary Subspaces -/

section SectionsAndEssential

/-- Strict column index shift `c ↦ j + 1 + c` from `Fin (n - 1 - j.val)` to columns `> j`. -/
def tailCol {n : ℕ} (j : Fin n) (c : Fin (n - 1 - j.val)) : Fin n := ⟨j.val + 1 + c.val, by omega⟩

theorem tailCol_def {n : ℕ} (j : Fin n) (c : Fin (n - 1 - j.val)) :
    tailCol j c = ⟨j.val + 1 + c.val, by omega⟩ := rfl

@[simp] theorem tailCol_val {n : ℕ} (j : Fin n) (c : Fin (n - 1 - j.val)) :
    (tailCol j c).val = j.val + 1 + c.val := rfl

theorem lt_tailCol {n : ℕ} (j : Fin n) (c : Fin (n - 1 - j.val)) : j < tailCol j c :=
  Fin.lt_def.mpr (by dsimp [tailCol]; omega)

theorem strictMono_tailCol {n : ℕ} (j : Fin n) : StrictMono (tailCol j) :=
  fun _ _ h ↦ Fin.lt_def.mpr (by dsimp [tailCol]; exact Nat.add_lt_add_left h _)

theorem lt_iff_exists_tailCol {n : ℕ} (j x : Fin n) :
    j < x ↔ ∃ c : Fin (n - 1 - j.val), tailCol j c = x :=
  ⟨fun hjx ↦ ⟨⟨x.val - (j.val + 1), by omega⟩, Fin.ext (by
    dsimp [tailCol]; have hlt : j.val < x.val := hjx; omega)⟩, fun ⟨_, hc⟩ ↦ hc ▸ lt_tailCol j _⟩

/-- Number of rows of `M` having a nonzero entry at or to the left of column `j`. -/
noncomputable def sectionRows {F : Type*} [Zero F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) : ℕ :=
  let _ := Classical.propDecidable; (Finset.univ.filter fun r : Fin k ↦ ∃ c ≤ j, M r c ≠ 0).card

theorem sectionRows_le {F : Type*} [Zero F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) : sectionRows M j ≤ k := by
  classical
  simpa [sectionRows] using Finset.card_filter_le (Finset.univ : Finset (Fin k)) _

/-- The section matrix `S_j` of `M` at column `j`: the first `sectionRows M j` rows and the last
`n - 1 - j.val` columns (`c > j`). -/
noncomputable def sectionMatrix {F : Type*} [Zero F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) :
    Matrix (Fin (sectionRows M j)) (Fin (n - 1 - j.val)) F :=
  Matrix.of fun r c ↦ M (r.castLE (sectionRows_le M j)) (tailCol j c)

@[simp, grind =] theorem sectionMatrix_apply {F : Type*} [Zero F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) (r : Fin (sectionRows M j))
    (c : Fin (n - 1 - j.val)) :
    sectionMatrix M j r c = M (r.castLE (sectionRows_le M j)) (tailCol j c) := rfl

/-- The truncated column `C_m[j]` consisting of the first `m = sectionRows M j` entries of column
`j` of `M`. -/
noncomputable def sectionCol {F : Type*} [Zero F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) : Fin (sectionRows M j) → F :=
  fun r ↦ M (r.castLE (sectionRows_le M j)) j

@[simp, grind =] theorem sectionCol_apply {F : Type*} [Zero F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) (r : Fin (sectionRows M j)) :
    sectionCol M j r = M (r.castLE (sectionRows_le M j)) j := rfl

/-- The bottom row `R_{n-j}[m]` of `sectionMatrix M j` (or `0` if `sectionRows M j = 0`). -/
noncomputable def sectionLastRow {F : Type*} [Zero F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) : Fin (n - 1 - j.val) → F :=
  if h : 0 < sectionRows M j then
    fun c ↦ sectionMatrix M j ⟨sectionRows M j - 1, Nat.sub_lt h Nat.zero_lt_one⟩ c else 0

theorem sectionLastRow_def {F : Type*} [Zero F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) (j : Fin n) :
    sectionLastRow M j = if h : 0 < sectionRows M j then
      fun c ↦ sectionMatrix M j ⟨sectionRows M j - 1, Nat.sub_lt h Nat.zero_lt_one⟩ c
    else 0 := rfl

/-- Predicate asserting that column `j` is a leading pivotal column of `M`. -/
def IsPivotCol {F : Type*} [Zero F] {k n : ℕ} (M : Matrix (Fin k) (Fin n) F) (j : Fin n) : Prop :=
  ∃ r : Fin k, M.IsLeadingEntry r j

theorem isPivotCol_def {F : Type*} [Zero F] {k n : ℕ} (M : Matrix (Fin k) (Fin n) F) (j : Fin n) :
    IsPivotCol M j = (∃ r : Fin k, M.IsLeadingEntry r j) := rfl

/-- Column `j` of `M` is **essential** if:
- when `j` is pivotal (`IsPivotCol M j`), the last row `sectionLastRow M j` of `sectionMatrix M j`
  does not lie in the span of the earlier rows of `sectionMatrix M j`;
- when `j` is nonpivotal (`¬ IsPivotCol M j`), the column prefix `sectionCol M j` does not lie in
  the column space `LinearMap.range (sectionMatrix M j).mulVecLin`. -/
def IsEssential {F : Type*} [Field F] {k n : ℕ} (M : Matrix (Fin k) (Fin n) F) (j : Fin n) : Prop :=
  (IsPivotCol M j ∧ sectionLastRow M j ∉ Submodule.span F (Set.range fun
    i : Fin (sectionRows M j - 1) ↦ sectionMatrix M j ⟨i.val, by have := i.isLt; omega⟩)) ∨
  (¬ IsPivotCol M j ∧ sectionCol M j ∉ LinearMap.range (sectionMatrix M j).mulVecLin)

theorem isEssential_iff_of_isPivotCol {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} {j : Fin n} (hp : IsPivotCol M j) :
    IsEssential M j ↔ sectionLastRow M j ∉ Submodule.span F (Set.range fun
      i : Fin (sectionRows M j - 1) ↦ sectionMatrix M j ⟨i.val, by have := i.isLt; omega⟩) := by
  simp [IsEssential, hp]

theorem isEssential_iff_of_not_isPivotCol {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} {j : Fin n} (hnp : ¬ IsPivotCol M j) :
    IsEssential M j ↔ sectionCol M j ∉ LinearMap.range (sectionMatrix M j).mulVecLin := by
  simp [IsEssential, hnp]

/-- A matrix `M` is **primary** if every inessential column is nonpivotal. -/
def IsPrimaryMatrix {F : Type*} [Field F] {k n : ℕ} (M : Matrix (Fin k) (Fin n) F) : Prop :=
  ∀ j : Fin n, ¬ IsEssential M j → ¬ IsPivotCol M j

theorem isPrimaryMatrix_def {F : Type*} [Field F] {k n : ℕ} (M : Matrix (Fin k) (Fin n) F) :
    IsPrimaryMatrix M = (∀ j : Fin n, ¬ IsEssential M j → ¬ IsPivotCol M j) := rfl

theorem isPrimaryMatrix_iff_forall_pivot {F : Type*} [Field F] {k n : ℕ}
    (M : Matrix (Fin k) (Fin n) F) :
    IsPrimaryMatrix M ↔ ∀ j : Fin n, IsPivotCol M j → IsEssential M j :=
  ⟨fun h j hp ↦ not_not.mp fun hn ↦ h j hn hp, fun h j hn hp ↦ hn (h j hp)⟩

/-- A subspace `X ≤ (Fin n → F)` is **primary** if `rrefOfSubspace X` is primary. -/
def IsPrimary {F : Type*} [Field F] {n : ℕ} (X : Submodule F (Fin n → F)) : Prop :=
  IsPrimaryMatrix (rrefOfSubspace X)

theorem isPrimary_def {F : Type*} [Field F] {n : ℕ} (X : Submodule F (Fin n → F)) :
    IsPrimary X = IsPrimaryMatrix (rrefOfSubspace X) := rfl

/-- The set of columns where `psiStep X` takes a level step `.level`. -/
noncomputable def setCols {F : Type*} [Field F] {n : ℕ} (X : Submodule F (Fin n → F)) :
    Finset (Fin n) := Finset.univ.filter fun j ↦ psiStep X j = .level

/-- The set of pivotal level columns `setCols X ∩ leftPivots X`. -/
noncomputable def subsetCols {F : Type*} [Field F] {n : ℕ} (X : Submodule F (Fin n → F)) :
    Finset (Fin n) := setCols X ∩ leftPivots X

@[simp, grind =] theorem mem_setCols {F : Type*} [Field F] {n : ℕ}
    {X : Submodule F (Fin n → F)} {j : Fin n} : j ∈ setCols X ↔ psiStep X j = .level := by
  simp [setCols]

@[simp, grind =] theorem mem_subsetCols {F : Type*} [Field F] {n : ℕ}
    {X : Submodule F (Fin n → F)} {j : Fin n} :
    j ∈ subsetCols X ↔ psiStep X j = .level ∧ j ∈ leftPivots X := by simp [subsetCols]

/-- `setCols X` is the complement of `symmDiff (leftPivots X) (rightPivots X)`. -/
theorem setCols_eq_compl_symmDiff {F : Type*} [Field F] {n : ℕ} (X : Submodule F (Fin n → F)) :
    setCols X = (symmDiff (leftPivots X) (rightPivots X))ᶜ := by
  ext j; simp only [mem_setCols, psiStep_eq_level_iff, Finset.mem_compl, Finset.mem_symmDiff]; tauto

/-- `subsetCols X` equals `leftPivots X ∩ rightPivots X`. -/
theorem subsetCols_eq_inter {F : Type*} [Field F] {n : ℕ} (X : Submodule F (Fin n → F)) :
    subsetCols X = leftPivots X ∩ rightPivots X := by
  ext j; simp only [mem_subsetCols, psiStep_eq_level_iff, Finset.mem_inter]; tauto

end SectionsAndEssential

/-! ### Row-Echelon Section Structure and Characterization of `psiStep` -/

section Characterization

section SectionLemmas

variable {F : Type*} [Field F] {k n : ℕ}

lemma isPivotCol_iff_mem_range {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsRowEchelon) (hM0 : ∀ i, M i ≠ 0) (j : Fin n) :
    IsPivotCol M j ↔ j ∈ Set.range (matrixPivotCol hM hM0) :=
  ⟨fun ⟨r, hr⟩ ↦ ⟨r, (isLeadingEntry_matrixPivotCol hM hM0 r).unique hr⟩,
   fun ⟨r, hr⟩ ↦ ⟨r, hr ▸ isLeadingEntry_matrixPivotCol hM hM0 r⟩⟩

lemma sectionRows_eq_card_le {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsRowEchelon) (hM0 : ∀ i, M i ≠ 0) (j : Fin n)
    [DecidablePred fun r : Fin k ↦ matrixPivotCol hM hM0 r ≤ j] :
    sectionRows M j = (Finset.univ.filter fun r : Fin k ↦ matrixPivotCol hM hM0 r ≤ j).card := by
  classical
  dsimp only [sectionRows]
  have heq : (Finset.univ.filter fun r : Fin k ↦ ∃ c ≤ j, M r c ≠ 0) =
      Finset.univ.filter fun r : Fin k ↦ matrixPivotCol hM hM0 r ≤ j := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨c, hcj, hne⟩ ↦
      (not_lt.mp fun hlt ↦ hne ((isLeadingEntry_matrixPivotCol hM hM0 r).1 c hlt)).trans hcj,
      fun hpj ↦ ⟨matrixPivotCol hM hM0 r, hpj, (isLeadingEntry_matrixPivotCol hM hM0 r).2⟩⟩
  convert congrArg Finset.card heq

lemma val_lt_sectionRows_iff {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsRowEchelon) (hM0 : ∀ i, M i ≠ 0) (j : Fin n) (r : Fin k) :
    r.val < sectionRows M j ↔ matrixPivotCol hM hM0 r ≤ j := by
  classical
  let p := matrixPivotCol hM hM0; have hp_mono := strictMono_matrixPivotCol hM hM0
  let s : Finset (Fin k) := Finset.univ.filter fun r' : Fin k ↦ p r' ≤ j
  have hs_card : s.card = sectionRows M j := (sectionRows_eq_card_le hM hM0 j).symm
  have hs_eq : s = Finset.univ.filter fun r' : Fin k ↦ r'.val < s.card := by
    by_cases hne : s.Nonempty
    · have hdown : ∀ ⦃a b : Fin k⦄, a < b → b ∈ s → a ∈ s := fun a b hab hb ↦ by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact (hp_mono hab).le.trans hb
      let t : Finset (Fin k) := Finset.univ.filter fun r' : Fin k ↦ r' ≤ s.max' hne
      have hsub : s = t := by
        ext r'; simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.le_max' s r', fun hr' ↦ hr'.eq_or_lt.elim (fun h ↦ h ▸ Finset.max'_mem s hne)
          (fun h ↦ hdown h (Finset.max'_mem s hne))⟩
      have himg : t = (Finset.range ((s.max' hne).val + 1)).attach.map
          ⟨fun x ↦ ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩,
            fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
        ext r'; simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Fin.ext_iff]
        exact ⟨fun hle ↦ ⟨⟨r'.val, Finset.mem_range.mpr (Nat.lt_succ_of_le hle)⟩, rfl⟩,
          fun ⟨⟨x, hx⟩, hrx⟩ ↦ Fin.le_def.mpr (hrx ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))⟩
      have hcard : s.card = (s.max' hne).val + 1 :=
        (congrArg Finset.card hsub).trans (by rw [himg, Finset.card_map, Finset.card_attach,
          Finset.card_range])
      have hr'_t : ∀ r' : Fin k, r' ∈ s ↔ r'.val < (s.max' hne).val + 1 := fun r' ↦ by
        conv_lhs => rw [hsub]
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.le_iff_lt_add_one
      ext r'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcard]; exact hr'_t r'
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty]; ext r'; simp
  have hmem : r ∈ s ↔ r.val < sectionRows M j := by rw [← hs_card]; conv_lhs => rw [hs_eq]; simp
  simpa [s, p] using hmem.symm

lemma sectionRows_eq_of_isLeadingEntry {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsRowEchelon) (hM0 : ∀ i, M i ≠ 0) {r₀ : Fin k} {j : Fin n}
    (hlead : matrixPivotCol hM hM0 r₀ = j) : sectionRows M j = r₀.val + 1 := by
  have hle := sectionRows_le M j
  have hlt : r₀.val < sectionRows M j := (val_lt_sectionRows_iff hM hM0 j r₀).mpr hlead.le
  have hnot : ¬ (r₀.val + 1 < sectionRows M j) := fun hgt ↦ by
    let r₁ : Fin k := ⟨r₀.val + 1, by omega⟩
    have hlt' : r₀ < r₁ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self r₀.val)
    have hstrict := strictMono_matrixPivotCol hM hM0 hlt'; rw [hlead] at hstrict
    exact absurd (hstrict.trans_le ((val_lt_sectionRows_iff hM hM0 j r₁).mp hgt)) (lt_irrefl j)
  omega

lemma sectionRows_pred_eq_of_isLeadingEntry {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsRowEchelon) (hM0 : ∀ i, M i ≠ 0) {r₀ : Fin k} {j j' : Fin n}
    (hjj' : j'.val = j.val + 1) (hlead : matrixPivotCol hM hM0 r₀ = j') :
    sectionRows M j = r₀.val := by
  have hle := sectionRows_le M j
  have hlt : ∀ r : Fin k, r.val < sectionRows M j ↔ r.val < r₀.val := fun r ↦ by
    rw [val_lt_sectionRows_iff hM hM0 j r]
    have hlt' : matrixPivotCol hM hM0 r ≤ j ↔ matrixPivotCol hM hM0 r < j' := by
      change (matrixPivotCol hM hM0 r).val ≤ j.val ↔ (matrixPivotCol hM hM0 r).val < j'.val; omega
    rw [hlt', ← hlead, (strictMono_matrixPivotCol hM hM0).lt_iff_lt]; rfl
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt0 | hgt0
  · exact absurd ((hlt ⟨sectionRows M j, by omega⟩).mpr hlt0) (lt_irrefl _)
  · exact absurd ((hlt r₀).mp hgt0) (lt_irrefl _)

lemma sectionLastRow_of_isLeadingEntry {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsRowEchelon) (hM0 : ∀ i, M i ≠ 0) {r₀ : Fin k} {j : Fin n}
    (hlead : matrixPivotCol hM hM0 r₀ = j) (c : Fin (n - 1 - j.val)) :
    sectionLastRow M j c = M r₀ (tailCol j c) := by
  have hm : sectionRows M j = r₀.val + 1 := sectionRows_eq_of_isLeadingEntry hM hM0 hlead
  have hpos : 0 < sectionRows M j := by omega
  simp only [sectionLastRow, dite_eq_left hpos, sectionMatrix_apply]; congr 1; exact
    Fin.ext (by simp [hm])

private lemma sum_fin_eq_sum_castLE {M : Type*} [AddCommMonoid M] {k m : ℕ}
    (hm : m ≤ k) (f : Fin k → M) (hzero : ∀ r : Fin k, ¬ (r.val < m) → f r = 0) :
    ∑ r : Fin k, f r = ∑ i : Fin m, f (i.castLE hm) := by
  classical
  have himg : (Finset.univ.filter fun r : Fin k ↦ r.val < m) =
      (Finset.univ : Finset (Fin m)).map ⟨Fin.castLE hm, Fin.castLE_injective hm⟩ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff]
    exact ⟨fun hr ↦ ⟨⟨r.val, hr⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin k ↦ r.val < m),
    Finset.sum_eq_zero (fun r hr ↦ hzero r (Finset.mem_filter.mp hr).2),
    add_zero, himg, Finset.sum_map]; rfl

private lemma sum_fin_eq_add_sum_lt {M : Type*} [AddCommMonoid M] {k : ℕ}
    (r₀ : Fin k) (f : Fin k → M) (hzero : ∀ r : Fin k, r₀ < r → f r = 0) :
    ∑ r : Fin k, f r = f r₀ + ∑ i : Fin r₀.val, f ⟨i.val, by omega⟩ := by
  rw [sum_fin_eq_sum_castLE r₀.isLt f fun r hr ↦ hzero r (Fin.mk_lt_mk.mpr (by omega)),
    Fin.sum_univ_castSucc, add_comm]; rfl

private lemma exists_dotProduct_ne_zero_of_notMem {m : ℕ}
    (S : Submodule F (Fin m → F)) {v : Fin m → F} (hv : v ∉ S) :
    ∃ α : Fin m → F, (∀ w ∈ S, dotProduct α w = 0) ∧ dotProduct α v ≠ 0 := by
  let q : (Fin m → F) →ₗ[F] ((Fin m → F) ⧸ S) := S.mkQ
  have hqv : q v ≠ 0 := fun h ↦ hv ((Submodule.Quotient.mk_eq_zero S).mp h)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero F hqv
  let ψ : (Fin m → F) →ₗ[F] F := φ.comp q; let α : Fin m → F := fun r ↦ ψ (Pi.single r (1 : F))
  have hdot : ∀ x : Fin m → F, ψ x = dotProduct α x := fun x ↦ by
    have hx : x = ∑ r : Fin m, x r • Pi.single r (1 : F) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]; simp only [map_sum, LinearMap.map_smul, smul_eq_mul, dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  refine ⟨α, fun w hw ↦ ?_, by rw [← hdot v]; exact hφ⟩
  rw [← hdot w]; dsimp only [ψ, LinearMap.comp_apply, q]
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hw, map_zero]

end SectionLemmas

/-- Characterization of `rightPivots` of the row space of a reduced row-echelon matrix `M` with
no zero rows in terms of `IsPivotCol` and `IsEssential`:
- if `j` is pivotal, `j ∈ rightPivots` iff `j` is inessential;
- if `j` is nonpivotal, `j ∈ rightPivots` iff `j` is essential. -/
theorem mem_rightPivots_span_iff {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) (j : Fin n) :
    j ∈ rightPivots (Submodule.span F (Set.range M)) ↔
      (IsPivotCol M j ∧ ¬ IsEssential M j) ∨ (¬ IsPivotCol M j ∧ IsEssential M j) := by
  let p := matrixPivotCol hM.isRowEchelon hM0
  have hp_mono : StrictMono p := strictMono_matrixPivotCol hM.isRowEchelon hM0
  have hp : ∀ r, M.IsLeadingEntry r (p r) := isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0
  let m := sectionRows M j
  by_cases hpiv : IsPivotCol M j
  · simp only [hpiv, not_true_eq_false, false_and, true_and, or_false]
    rw [isEssential_iff_of_isPivotCol hpiv, not_not]; obtain ⟨r₀, hr₀⟩ := hpiv
    have hpr₀ : p r₀ = j := (hp r₀).unique hr₀
    have hm_eq : m = r₀.val + 1 := sectionRows_eq_of_isLeadingEntry hM.isRowEchelon hM0 hpr₀
    rw [mem_rightPivots]; constructor
    · rintro ⟨w, hw, hgt, hw1⟩; obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hw
      have hα_zero : ∀ r : Fin k, r₀ < r → α r = 0 := fun r hr ↦ by
        simpa [hM.sum_smul_apply_of_isLeadingEntry hp α r] using hgt (p r) (hpr₀ ▸ hp_mono hr)
      have hα_r₀ : α r₀ = 1 := by
        rw [← hpr₀, hM.sum_smul_apply_of_isLeadingEntry hp α r₀] at hw1; exact hw1
      let β : Fin (m - 1) → F := fun i ↦ -α ⟨i.val, by have := i.isLt; omega⟩
      have hrow : sectionLastRow M j =
          ∑ i : Fin (m - 1), β i • (sectionMatrix M j ⟨i.val, by have := i.isLt; omega⟩) := by
        ext c; have hwc := hgt (tailCol j c) (lt_tailCol j c)
        rw [Finset.sum_apply, sum_fin_eq_add_sum_lt r₀ _ (fun r hr ↦ by simp [hα_zero r hr])]
          at hwc
        simp only [Pi.smul_apply, smul_eq_mul, hα_r₀, one_mul] at hwc
        rw [sectionLastRow_of_isLeadingEntry hM.isRowEchelon hM0 hpr₀ c]
        have heq_sum : (∑ i : Fin r₀.val, α ⟨i.val, by omega⟩ * M ⟨i.val, by omega⟩ (tailCol j c))
            = ∑ i : Fin (m - 1), α ⟨i.val, by have := i.isLt; omega⟩ *
              M ⟨i.val, by have := i.isLt; omega⟩ (tailCol j c) :=
          Fintype.sum_equiv (Fin.castOrderIso (by omega)).toEquiv _ _ fun _ ↦ rfl
        rw [heq_sum] at hwc
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sectionMatrix_apply, β, neg_mul]
        exact (eq_neg_of_add_eq_zero_left hwc).trans (by simp [Finset.sum_neg_distrib])
      rw [hrow]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, rfl⟩)
    · intro hmem; obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
      let w : Fin n → F := M r₀ - ∑ i : Fin (m - 1), β i • M ⟨i.val, by have := i.isLt; omega⟩
      refine ⟨w, Submodule.sub_mem _ (Submodule.subset_span ⟨r₀, rfl⟩) (Submodule.sum_mem _
        fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)), fun c hc ↦ ?_, ?_⟩
      · obtain ⟨c', rfl⟩ := (lt_iff_exists_tailCol j c).mp hc; have hval := congrFun hβ c'
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sectionMatrix_apply] at hval
        rw [sectionLastRow_of_isLeadingEntry hM.isRowEchelon hM0 hpr₀ c'] at hval
        simp only [w, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact sub_eq_zero.mpr hval.symm
      · simp only [w, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hpr₀,
          hM.eq_one (hp r₀)]
        rw [Finset.sum_eq_zero fun i _ ↦ ?_, sub_zero]
        have hne : (⟨i.val, by have := i.isLt; omega⟩ : Fin k) ≠ r₀ :=
          Fin.ne_of_lt (by change i.val < r₀.val; have := i.isLt; omega)
        rw [hM.eq_zero_of_ne_of_isLeadingEntry hne (hp r₀), mul_zero]
  · simp only [hpiv, not_false_eq_true, false_and, true_and, false_or]
    rw [isEssential_iff_of_not_isPivotCol hpiv, mem_rightPivots_iff_ne_zero]; constructor
    · rintro ⟨w, hw, hgt, hwj⟩ ⟨y, hy⟩
      obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hw
      have hα_zero : ∀ r : Fin k, ¬ (r.val < m) → α r = 0 := fun r hr ↦ by
        have hlt : j < p r := not_le.mp fun hle ↦
          hr ((val_lt_sectionRows_iff hM.isRowEchelon hM0 j r).mpr hle)
        simpa [hM.sum_smul_apply_of_isLeadingEntry hp α r] using hgt (p r) hlt
      let α' : Fin m → F := fun r ↦ α (r.castLE (sectionRows_le M j))
      have hα'_mul : Matrix.vecMul α' (sectionMatrix M j) = 0 := by
        ext c; have hwc := hgt (tailCol j c) (lt_tailCol j c)
        rw [Finset.sum_apply, sum_fin_eq_sum_castLE (sectionRows_le M j) _ fun r hr ↦ by
          simp [hα_zero r hr]] at hwc
        simpa [Matrix.vecMul, dotProduct, α', Pi.smul_apply, smul_eq_mul] using hwc
      have hwj' : (∑ r : Fin k, α r • M r) j = dotProduct α' (sectionCol M j) := by
        rw [Finset.sum_apply, sum_fin_eq_sum_castLE (sectionRows_le M j) _ fun r hr ↦ by
          simp [hα_zero r hr]]
        dsimp only [m]; simp [α', dotProduct, sectionCol_apply, Pi.smul_apply, smul_eq_mul]
      apply hwj; rw [hwj', ← hy, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, hα'_mul,
        zero_dotProduct]
    · intro hnot; obtain ⟨α', hα'_S, hα'_v⟩ :=
        exists_dotProduct_ne_zero_of_notMem (LinearMap.range (sectionMatrix M j).mulVecLin) hnot
      let w : Fin n → F := ∑ r : Fin m, α' r • M (r.castLE (sectionRows_le M j))
      refine ⟨w, Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, rfl⟩), ?_, ?_⟩
      · intro c hc; obtain ⟨c', rfl⟩ := (lt_iff_exists_tailCol j c).mp hc
        have hcol : (sectionMatrix M j).col c' ∈ LinearMap.range (sectionMatrix M j).mulVecLin :=
          ⟨Pi.single c' 1, by ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
        simpa [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, sectionMatrix_apply]
          using hα'_S _ hcol
      · simpa [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, sectionCol_apply]
          using hα'_v

private lemma mem_leftPivots_iff_isPivotCol_rref {F : Type*} [Field F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (j : Fin n) :
    j ∈ leftPivots X ↔ IsPivotCol (rrefOfSubspace X) j := by
  rw [mem_leftPivots_iff_mem_range_pivotCol, isPivotCol_iff_mem_range
    (isReducedRowEchelon_rrefOfSubspace X).isRowEchelon (row_ne_zero_rrefOfSubspace X) j]; rfl

private lemma mem_rightPivots_rref_iff {F : Type*} [Field F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (j : Fin n) : j ∈ rightPivots X ↔
      (IsPivotCol (rrefOfSubspace X) j ∧ ¬ IsEssential (rrefOfSubspace X) j) ∨
      (¬ IsPivotCol (rrefOfSubspace X) j ∧ IsEssential (rrefOfSubspace X) j) := by
  have hr := mem_rightPivots_span_iff (isReducedRowEchelon_rrefOfSubspace X)
    (row_ne_zero_rrefOfSubspace X) j; rwa [span_range_rrefOfSubspace] at hr

/-- Characterization of `psiStep X j = .level`: column `j` is inessential in `rrefOfSubspace X`. -/
theorem psiStep_eq_level_iff_not_isEssential {F : Type*} [Field F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (j : Fin n) :
    psiStep X j = .level ↔ ¬ IsEssential (rrefOfSubspace X) j := by
  rw [psiStep_eq_level_iff, mem_rightPivots_rref_iff, mem_leftPivots_iff_isPivotCol_rref]
  by_cases hp : IsPivotCol (rrefOfSubspace X) j <;>
    by_cases he : IsEssential (rrefOfSubspace X) j <;> simp [hp, he]

/-- Characterization of `psiStep X j = .up`: column `j` is essential and pivotal in
`rrefOfSubspace X`. -/
theorem psiStep_eq_up_iff_isEssential_pivotal {F : Type*} [Field F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (j : Fin n) :
    psiStep X j = .up ↔ IsEssential (rrefOfSubspace X) j ∧ IsPivotCol (rrefOfSubspace X) j := by
  rw [psiStep_eq_up_iff, mem_rightPivots_rref_iff, mem_leftPivots_iff_isPivotCol_rref]
  by_cases hp : IsPivotCol (rrefOfSubspace X) j <;>
    by_cases he : IsEssential (rrefOfSubspace X) j <;> simp [hp, he]

/-- Characterization of `psiStep X j = .down`: column `j` is essential and nonpivotal in
`rrefOfSubspace X`. -/
theorem psiStep_eq_down_iff_isEssential_nonpivotal {F : Type*} [Field F] {n : ℕ}
    (X : Submodule F (Fin n → F)) (j : Fin n) :
    psiStep X j = .down ↔ IsEssential (rrefOfSubspace X) j ∧ ¬ IsPivotCol (rrefOfSubspace X) j := by
  rw [psiStep_eq_down_iff, mem_rightPivots_rref_iff, mem_leftPivots_iff_isPivotCol_rref]
  by_cases hp : IsPivotCol (rrefOfSubspace X) j <;>
    by_cases he : IsEssential (rrefOfSubspace X) j <;> simp [hp, he]

/-- A subspace `X` is primary if and only if `subsetCols X = ∅`. -/
theorem isPrimary_iff_subsetCols_empty {F : Type*} [Field F] {n : ℕ}
    (X : Submodule F (Fin n → F)) : IsPrimary X ↔ subsetCols X = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [mem_subsetCols, psiStep_eq_level_iff_not_isEssential, not_and]
  exact ⟨fun h j hne hj ↦ h j hne ((mem_leftPivots_iff_isPivotCol_rref X j).mp hj),
    fun h j hne hp ↦ h j hne ((mem_leftPivots_iff_isPivotCol_rref X j).mpr hp)⟩

end Characterization

/-! ### Construction of `psiPath` and Height Profile via Section Ranks -/

section MotzkinPathTheorem

section RankHelpers

private lemma finrank_span_insert_of_mem {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (s : Set V) {v : V} (hv : v ∈ Submodule.span F s) :
    Module.finrank F (Submodule.span F (insert v s)) = Module.finrank F (Submodule.span F s) := by
  rw [Submodule.span_insert, sup_of_le_right (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    hv))]

private lemma finrank_span_insert_of_notMem {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (s : Set V) [Module.Finite F (Submodule.span F s)] {v : V} (hv : v ∉ Submodule.span F s) :
    Module.finrank F (Submodule.span F (insert v s)) =
      Module.finrank F (Submodule.span F s) + 1 := by
  rw [Submodule.span_insert]; have hne : v ≠ 0 := fun h ↦ hv (h ▸ (Submodule.span F s).zero_mem)
  have hdisj : Submodule.span F {v} ⊓ Submodule.span F s = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hx₁, hx₂⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    by_cases hc : c = 0
    · simp [hc]
    · exact False.elim (hv (by simpa [hc] using (Submodule.span F s).smul_mem c⁻¹ hx₂))
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F {v}) (Submodule.span F s)
  rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hne] at hfin; omega

private lemma range_consCol_cols {F : Type*} {m c : ℕ}
    (v : Fin m → F) (N : Matrix (Fin m) (Fin c) F) :
    Set.range (Matrix.consCol v N).col = insert v (Set.range N.col) := by
  ext w; simp only [Set.mem_range, Set.mem_insert_iff]; constructor
  · rintro ⟨j, rfl⟩
    exact Fin.cases (Or.inl (by ext i; simp)) (fun j' ↦ Or.inr ⟨j', by ext i; simp⟩) j
  · rintro (rfl | ⟨j', rfl⟩) <;> [exact ⟨0, by ext i; simp⟩; exact ⟨j'.succ, by ext i; simp⟩]
private lemma rank_consCol_of_mem {F : Type*} [Field F] {m c : ℕ}
    {v : Fin m → F} {N : Matrix (Fin m) (Fin c) F} (hv : v ∈ LinearMap.range N.mulVecLin) :
    (Matrix.consCol v N).rank = N.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, range_consCol_cols,
    Matrix.range_mulVecLin] at *; exact finrank_span_insert_of_mem (Set.range N.col) hv
private lemma rank_consCol_of_notMem {F : Type*} [Field F] {m c : ℕ}
    {v : Fin m → F} {N : Matrix (Fin m) (Fin c) F} (hv : v ∉ LinearMap.range N.mulVecLin) :
    (Matrix.consCol v N).rank = N.rank + 1 := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols, range_consCol_cols,
    Matrix.range_mulVecLin] at *
  have _ := Module.Finite.span_of_finite F (Set.finite_range N.col)
  exact finrank_span_insert_of_notMem (Set.range N.col) hv
private lemma range_snocRow_rows {F : Type*} {m c : ℕ}
    (N : Matrix (Fin m) (Fin c) F) (u : Fin c → F) :
    Set.range (Matrix.of (Fin.snoc N u)).row = insert u (Set.range N.row) := by
  ext w; simp only [Set.mem_range, Set.mem_insert_iff, Matrix.row_def]; constructor
  · rintro ⟨i, rfl⟩; exact Fin.lastCases
      (Or.inl (by ext j; rw [Matrix.of_apply]; exact congrFun (Fin.snoc_last (α := fun _ ↦
        Fin c → F) u N) j))
      (fun i' ↦ Or.inr ⟨i', by ext j; rw [Matrix.of_apply]; exact (congrFun
        (Fin.snoc_castSucc (α := fun _ ↦ Fin c → F) u N i') j).symm⟩) i
  · rintro (rfl | ⟨i', rfl⟩)
    · exact ⟨Fin.last m, by ext j; rw [Matrix.of_apply]; exact congrFun (Fin.snoc_last
        (α := fun _ ↦ Fin c → F) w N) j⟩
    · exact ⟨i'.castSucc, by ext j; rw [Matrix.of_apply]; exact congrFun (Fin.snoc_castSucc
        (α := fun _ ↦ Fin c → F) u N i') j⟩

private lemma rank_snocRow_of_mem {F : Type*} [Field F] {m c : ℕ}
    {N : Matrix (Fin m) (Fin c) F} {u : Fin c → F} (hu : u ∈ Submodule.span F (Set.range N.row)) :
    (Matrix.of (Fin.snoc N u)).rank = N.rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, range_snocRow_rows]
  exact finrank_span_insert_of_mem (Set.range N.row) hu

private lemma rank_snocRow_of_notMem {F : Type*} [Field F] {m c : ℕ}
    {N : Matrix (Fin m) (Fin c) F} {u : Fin c → F} (hu : u ∉ Submodule.span F (Set.range N.row)) :
    (Matrix.of (Fin.snoc N u)).rank = N.rank + 1 := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, range_snocRow_rows]
  have _ := Module.Finite.span_of_finite F (Set.finite_range N.row)
  exact finrank_span_insert_of_notMem (Set.range N.row) hu

end RankHelpers

section HeightInduction

variable {F : Type*} [Field F] {k n : ℕ}

lemma rank_sectionMatrix_last {M : Matrix (Fin k) (Fin (n + 1)) F} :
    (sectionMatrix M (Fin.last n)).rank = 0 := by
  have hle := (sectionMatrix M (Fin.last n)).rank_le_width
  simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self] at hle; omega

private lemma leftPivots_span_mem_iff_isPivotCol {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) (j : Fin n) :
    j ∈ leftPivots (Submodule.span F (Set.range M)) ↔ IsPivotCol M j := by
  rw [mem_leftPivots_iff_ne_zero]; exact (hM.exists_mem_span_range_leading_iff
    (isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0) j).trans
    (isPivotCol_iff_mem_range hM.isRowEchelon hM0 j).symm

private lemma psiStep_span_eq_level_of_isPivotCol {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n} (hpiv : IsPivotCol M j)
    (hmem : sectionLastRow M j ∈ Submodule.span F (Set.range fun i : Fin (sectionRows M j - 1) ↦
      sectionMatrix M j ⟨i.val, by have := i.isLt; omega⟩)) :
    psiStep (Submodule.span F (Set.range M)) j = .level := by
  have hleft := (leftPivots_span_mem_iff_isPivotCol hM hM0 j).mpr hpiv
  have hr := mem_rightPivots_span_iff hM hM0 j; rw [isEssential_iff_of_isPivotCol hpiv] at hr
  exact psiStep_eq_level_iff.mpr (iff_of_true hleft (hr.mpr (Or.inl ⟨hpiv, not_not.mpr hmem⟩)))

private lemma psiStep_span_eq_up_of_isPivotCol {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n} (hpiv : IsPivotCol M j)
    (hmem : sectionLastRow M j ∉ Submodule.span F (Set.range fun i : Fin (sectionRows M j - 1) ↦
      sectionMatrix M j ⟨i.val, by have := i.isLt; omega⟩)) :
    psiStep (Submodule.span F (Set.range M)) j = .up := by
  have hleft := (leftPivots_span_mem_iff_isPivotCol hM hM0 j).mpr hpiv
  have hr := mem_rightPivots_span_iff hM hM0 j; rw [isEssential_iff_of_isPivotCol hpiv] at hr
  exact psiStep_eq_up_iff.mpr ⟨hleft, fun h ↦
    (hr.mp h).elim (fun ⟨_, hnot⟩ ↦ hnot hmem) (fun ⟨hnp, _⟩ ↦ hnp hpiv)⟩

private lemma psiStep_span_eq_level_of_not_isPivotCol {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n} (hnp : ¬ IsPivotCol M j)
    (hmem : sectionCol M j ∈ LinearMap.range (sectionMatrix M j).mulVecLin) :
    psiStep (Submodule.span F (Set.range M)) j = .level := by
  have hnl := (leftPivots_span_mem_iff_isPivotCol hM hM0 j).not.mpr hnp
  have hr := mem_rightPivots_span_iff hM hM0 j; rw [isEssential_iff_of_not_isPivotCol hnp] at hr
  exact psiStep_eq_level_iff.mpr (iff_of_false hnl fun h ↦
    (hr.mp h).elim (fun ⟨hp, _⟩ ↦ hnp hp) (fun ⟨_, hnot⟩ ↦ hnot hmem))

private lemma psiStep_span_eq_down_of_not_isPivotCol {M : Matrix (Fin k) (Fin n) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) {j : Fin n} (hnp : ¬ IsPivotCol M j)
    (hmem : sectionCol M j ∉ LinearMap.range (sectionMatrix M j).mulVecLin) :
    psiStep (Submodule.span F (Set.range M)) j = .down := by
  have hnl := (leftPivots_span_mem_iff_isPivotCol hM hM0 j).not.mpr hnp
  have hr := mem_rightPivots_span_iff hM hM0 j; rw [isEssential_iff_of_not_isPivotCol hnp] at hr
  exact psiStep_eq_down_iff.mpr ⟨hr.mpr (Or.inr ⟨hnp, hmem⟩), hnl⟩

lemma nextHeight?_sectionMatrix_zero {M : Matrix (Fin k) (Fin (n + 1)) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) :
    (psiStep (Submodule.span F (Set.range M)) 0).nextHeight? 0 =
      some (sectionMatrix M 0).rank := by
  classical
  let p := matrixPivotCol hM.isRowEchelon hM0
  have hp_mono : StrictMono p := strictMono_matrixPivotCol hM.isRowEchelon hM0
  have hp : ∀ r, M.IsLeadingEntry r (p r) := isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0
  by_cases hpiv : IsPivotCol M 0
  · obtain ⟨r₀, hr₀⟩ := hpiv; have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) r₀.isLt
    have hpr₀ : p r₀ = 0 := (hp r₀).unique hr₀
    have hr₀_eq : r₀ = ⟨0, hk_pos⟩ := Fin.ext (by
      by_contra hne; have hlt : p ⟨0, hk_pos⟩ < p r₀ := hp_mono (Fin.mk_lt_mk.mpr
        (Nat.pos_of_ne_zero hne)); rw [hpr₀] at hlt; exact Fin.not_lt_zero _ hlt)
    subst hr₀_eq
    have hm : sectionRows M 0 = 1 := sectionRows_eq_of_isLeadingEntry hM.isRowEchelon hM0 hpr₀
    have hrange_row : Set.range (sectionMatrix M 0).row = {sectionLastRow M 0} := by
      ext w; simp only [Set.mem_range, Set.mem_singleton_iff, Matrix.row_def]; constructor
      · rintro ⟨r, rfl⟩; have hr0 : r = ⟨0, by omega⟩ := Fin.ext (by have := r.isLt; omega)
        subst hr0; ext c; have h0 : (⟨0, by omega⟩ : Fin (sectionRows M 0)) =
          ⟨sectionRows M 0 - 1, by omega⟩ := Fin.ext (by simp [hm]); simp [sectionLastRow, hm, h0]
      · rintro rfl; refine ⟨⟨0, by omega⟩, ?_⟩; ext c; have h0 : (⟨0, by omega⟩ :
          Fin (sectionRows M 0)) = ⟨sectionRows M 0 - 1, by omega⟩ := Fin.ext (by simp [hm])
        simp [sectionLastRow, hm, h0]
    have hbot : Submodule.span F (Set.range fun i : Fin (sectionRows M 0 - 1) ↦
        sectionMatrix M 0 ⟨i.val, by have := i.isLt; omega⟩) = ⊥ := by
      rw [Submodule.span_eq_bot]; rintro _ ⟨i, rfl⟩; exact absurd i.isLt (by omega)
    by_cases h0 : sectionLastRow M 0 = 0
    · have hmem : sectionLastRow M 0 ∈ Submodule.span F (Set.range fun i : Fin (sectionRows M 0 - 1)
          ↦ sectionMatrix M 0 ⟨i.val, by have := i.isLt; omega⟩) := by rw [hbot]; exact h0
      have hr0 : (sectionMatrix M 0).rank = 0 := by rw [Matrix.rank_eq_finrank_span_row, hrange_row,
        h0, Submodule.span_zero_singleton, finrank_bot]
      rw [psiStep_span_eq_level_of_isPivotCol hM hM0 ⟨⟨0, hk_pos⟩, hr₀⟩ hmem, hr0]; rfl
    · have hmem : sectionLastRow M 0 ∉ Submodule.span F (Set.range fun i : Fin (sectionRows M 0 - 1)
          ↦ sectionMatrix M 0 ⟨i.val, by have := i.isLt; omega⟩) := by rw [hbot]; exact h0
      have hr1 : (sectionMatrix M 0).rank = 1 := by rw [Matrix.rank_eq_finrank_span_row, hrange_row,
        finrank_span_singleton h0]
      rw [psiStep_span_eq_up_of_isPivotCol hM hM0 ⟨⟨0, hk_pos⟩, hr₀⟩ hmem, hr1]; rfl
  · have hm0 : sectionRows M 0 = 0 := by
      by_contra hne; have hpos := Nat.pos_of_ne_zero hne; have hle := sectionRows_le M 0
      let r₀ : Fin k := ⟨0, by omega⟩
      exact hpiv ⟨r₀, Fin.le_zero_iff.mp ((val_lt_sectionRows_iff hM.isRowEchelon hM0 0 r₀).mp hpos)
        ▸ hp r₀⟩
    have hr0 : (sectionMatrix M 0).rank = 0 := by have := (sectionMatrix M 0).rank_le_height; omega
    have hcol0 : sectionCol M 0 = 0 := by ext r; exact absurd r.isLt (by omega)
    have hmem : sectionCol M 0 ∈ LinearMap.range (sectionMatrix M 0).mulVecLin :=
      hcol0.symm ▸ (LinearMap.range _).zero_mem
    rw [psiStep_span_eq_level_of_not_isPivotCol hM hM0 hpiv hmem, hr0]; rfl

lemma nextHeight?_sectionMatrix_succ {M : Matrix (Fin k) (Fin (n + 1)) F}
    (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0) (t : ℕ) (ht : t + 1 < n + 1) :
    let j : Fin (n + 1) := ⟨t, by omega⟩; let j' : Fin (n + 1) := ⟨t + 1, ht⟩
    (psiStep (Submodule.span F (Set.range M)) j').nextHeight? (sectionMatrix M j).rank =
      some (sectionMatrix M j').rank := by
  classical
  intro j j'; let p := matrixPivotCol hM.isRowEchelon hM0
  have hp : ∀ r, M.IsLeadingEntry r (p r) := isLeadingEntry_matrixPivotCol hM.isRowEchelon hM0
  let m := sectionRows M j; let m' := sectionRows M j'; let c' := (n + 1) - 1 - (t + 1)
  have hcc : (n + 1) - 1 - t = c' + 1 := by omega
  let N' : Matrix (Fin m) (Fin c') F :=
    Matrix.of fun r c ↦ M (r.castLE (sectionRows_le M j)) (tailCol j' c)
  let ec : Fin (c' + 1) ≃ Fin ((n + 1) - 1 - t) := (Fin.castOrderIso hcc.symm).toEquiv
  have hSj_eq : (sectionMatrix M j).submatrix (Equiv.refl (Fin m)) ec =
      Matrix.consCol (fun r ↦ M (r.castLE (sectionRows_le M j)) j') N' := by
    ext r c; refine Fin.cases ?_ (fun d ↦ ?_) c
    · simp only [Matrix.submatrix_apply, Equiv.refl_apply, sectionMatrix_apply,
        Matrix.consCol_zero]; congr 1
    · simp only [Matrix.submatrix_apply, Equiv.refl_apply, sectionMatrix_apply, Matrix.consCol_succ,
        N', Matrix.of_apply]; congr 1; exact Fin.ext (by
        change j.val + 1 + (ec d.succ).val = j'.val + 1 + d.val
        have hec : (ec d.succ).val = d.val + 1 := rfl
        rw [hec]; change t + 1 + (d.val + 1) = t + 1 + 1 + d.val; omega)
  have hrank_Sj : (sectionMatrix M j).rank = (Matrix.consCol (fun r ↦ M (r.castLE
      (sectionRows_le M j)) j') N').rank := by rw [← hSj_eq, Matrix.rank_submatrix]
  by_cases hpiv : IsPivotCol M j'
  · obtain ⟨r₀, hr₀⟩ := hpiv; have hpr₀ : p r₀ = j' := (hp r₀).unique hr₀
    have hm_eq : m = r₀.val :=
      sectionRows_pred_eq_of_isLeadingEntry hM.isRowEchelon hM0 (j := j) (j' := j') rfl hpr₀
    have hm'_eq : m' = r₀.val + 1 := sectionRows_eq_of_isLeadingEntry hM.isRowEchelon hM0 hpr₀
    have hmm' : m + 1 = m' := by omega
    have hcol0 : (fun r : Fin m ↦ M (r.castLE (sectionRows_le M j)) j') = 0 := by
      ext r; have hrm : r.val < m := r.isLt
      exact hM.eq_zero_of_ne_of_isLeadingEntry (Fin.ne_of_lt (by change r.val < r₀.val; omega))
        (hpr₀ ▸ hp r₀)
    rw [hcol0, rank_consCol_of_mem ((LinearMap.range _).zero_mem)] at hrank_Sj
    let er : Fin (m + 1) ≃ Fin m' := (Fin.castOrderIso hmm').toEquiv
    have hSj'_eq : (sectionMatrix M j').submatrix er (Equiv.refl (Fin c')) =
        Matrix.of (Fin.snoc N' (sectionLastRow M j')) := by
      ext r c; refine Fin.lastCases ?_ (fun i ↦ ?_) r
      · simp only [Matrix.submatrix_apply, Equiv.refl_apply, Matrix.of_apply, sectionMatrix_apply]
        rw [congrFun (Fin.snoc_last (α := fun _ ↦ Fin c' → F) (sectionLastRow M j') N') c,
          sectionLastRow_of_isLeadingEntry hM.isRowEchelon hM0 hpr₀]
        congr 1; exact Fin.ext (by simp [er, Fin.castOrderIso_apply, hm_eq])
      · simp only [Matrix.submatrix_apply, Equiv.refl_apply, sectionMatrix_apply, Matrix.of_apply]
        rw [congrFun (Fin.snoc_castSucc (α := fun _ ↦ Fin c' → F) (sectionLastRow M j') N' i) c]
        dsimp only [N', Matrix.of_apply]; congr 1
    have hrange_row : Set.range N'.row = Set.range fun i : Fin (m' - 1) ↦
        sectionMatrix M j' ⟨i.val, by have := i.isLt; omega⟩ := by
      ext w; simp only [Set.mem_range, Matrix.row_def]; constructor
      · rintro ⟨i, rfl⟩; refine ⟨⟨i.val, by have := i.isLt; omega⟩, ?_⟩; ext c; rfl
      · rintro ⟨i, rfl⟩; refine ⟨⟨i.val, by have := i.isLt; omega⟩, ?_⟩; ext c; rfl
    by_cases hmem : sectionLastRow M j' ∈ Submodule.span F (Set.range N'.row)
    · have hr' : (sectionMatrix M j').rank = N'.rank := by rw [← (sectionMatrix M j').rank_submatrix
        er (Equiv.refl (Fin c')), hSj'_eq, rank_snocRow_of_mem hmem]
      rw [psiStep_span_eq_level_of_isPivotCol hM hM0 ⟨r₀, hr₀⟩ (hrange_row ▸ hmem), hrank_Sj,
        hr']; rfl
    · have hr' : (sectionMatrix M j').rank = N'.rank + 1 := by rw [← (sectionMatrix M
        j').rank_submatrix er (Equiv.refl (Fin c')), hSj'_eq, rank_snocRow_of_notMem hmem]
      rw [psiStep_span_eq_up_of_isPivotCol hM hM0 ⟨r₀, hr₀⟩ (hrange_row ▸ hmem), hrank_Sj, hr']; rfl
  · have hm_eq : m' = m := by
      have hfilter : (Finset.univ.filter fun r : Fin k ↦ p r ≤ j') =
          Finset.univ.filter fun r : Fin k ↦ p r ≤ j := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hval_ne : (p r).val ≠ t + 1 :=
          Fin.val_ne_of_ne fun (h : p r = j') ↦ hpiv ⟨r, by rw [← h]; exact hp r⟩
        change (p r).val ≤ t + 1 ↔ (p r).val ≤ t; omega
      rw [show m' = sectionRows M j' from rfl, show m = sectionRows M j from rfl,
        sectionRows_eq_card_le hM.isRowEchelon hM0 j',
        sectionRows_eq_card_le hM.isRowEchelon hM0 j, hfilter]
    let er : Fin m ≃ Fin m' := (Fin.castOrderIso hm_eq.symm).toEquiv
    have hcons_eq : Matrix.consCol (fun r ↦ M (r.castLE (sectionRows_le M j)) j') N' =
        (Matrix.consCol (sectionCol M j') (sectionMatrix M j')).submatrix er
          (Equiv.refl (Fin (c' + 1))) := by
      ext r c; refine Fin.cases ?_ (fun d ↦ ?_) c
      · simp only [Matrix.consCol_zero, Matrix.submatrix_apply, Equiv.refl_apply, sectionCol_apply]
        congr 1
      · simp only [Matrix.consCol_succ, Matrix.submatrix_apply, Equiv.refl_apply, N',
          Matrix.of_apply, sectionMatrix_apply]; congr 1
    rw [hcons_eq, Matrix.rank_submatrix] at hrank_Sj
    by_cases hmem : sectionCol M j' ∈ LinearMap.range (sectionMatrix M j').mulVecLin
    · rw [rank_consCol_of_mem hmem] at hrank_Sj
      rw [psiStep_span_eq_level_of_not_isPivotCol hM hM0 hpiv hmem, hrank_Sj]; rfl
    · rw [rank_consCol_of_notMem hmem] at hrank_Sj
      rw [psiStep_span_eq_down_of_not_isPivotCol hM hM0 hpiv hmem, hrank_Sj]; rfl

end HeightInduction

section PathConstruction

/-- Transport a `MotzkinPath` along equalities of its starting and ending heights. -/
def castPath {p j₁ j₂ l₁ l₂ : ℕ} (hj : j₁ = j₂) (hl : l₁ = l₂)
    (ω : Combinatorics.MotzkinPath p j₁ l₁) : Combinatorics.MotzkinPath p j₂ l₂ := hj ▸ hl ▸ ω
private lemma step_castPath {p j₁ j₂ l₁ l₂ : ℕ} (hj : j₁ = j₂) (hl : l₁ = l₂)
    (ω : Combinatorics.MotzkinPath p j₁ l₁) : (castPath hj hl ω).step = ω.step := by
  subst hj hl; rfl
private lemma height_castPath {p j₁ j₂ l₁ l₂ : ℕ} (hj : j₁ = j₂) (hl : l₁ = l₂)
    (ω : Combinatorics.MotzkinPath p j₁ l₁) : (castPath hj hl ω).height = ω.height := by
  subst hj hl; rfl
/-- Build a `MotzkinPath` suffix from step and height sequences satisfying `nextHeight?`. -/
def pathFrom {n : ℕ} (s : Fin n → Combinatorics.MotzkinStep) (h : Fin (n + 1) → ℕ)
    (hstep : ∀ j : Fin n, (s j).nextHeight? (h j.castSucc) = some (h j.succ)) :
    ∀ (m k : ℕ) (hkm : k + m = n),
      Combinatorics.MotzkinPath m (h ⟨k, by omega⟩) (h (Fin.last n))
  | 0, k, hkm =>
    have heq : (⟨k, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
    castPath (congrArg h heq.symm) rfl (Combinatorics.MotzkinPath.nil (h (Fin.last n)))
  | m + 1, k, hkm =>
    let j : Fin n := ⟨k, by omega⟩
    .cons (s j) (by exact hstep j) (pathFrom s h hstep m (k + 1) (by omega))

private lemma step_pathFrom {n : ℕ} (s : Fin n → Combinatorics.MotzkinStep) (h : Fin (n + 1) → ℕ)
    (hstep : ∀ j : Fin n, (s j).nextHeight? (h j.castSucc) = some (h j.succ))
    (m k : ℕ) (hkm : k + m = n) (t : Fin m) :
    (pathFrom s h hstep m k hkm).step t = s ⟨k + t.val, by omega⟩ := by
  induction m generalizing k with
  | zero => exact t.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun i ↦ ?_) t
    · dsimp only [pathFrom]; rw [Combinatorics.MotzkinPath.step_cons_zero]; simp
    · dsimp only [pathFrom]; rw [Combinatorics.MotzkinPath.step_cons_succ,
        ih (k + 1) (by omega) i]; congr 1; exact Fin.ext (by simp; omega)

private lemma height_pathFrom {n : ℕ} (s : Fin n → Combinatorics.MotzkinStep) (h : Fin (n + 1) → ℕ)
    (hstep : ∀ j : Fin n, (s j).nextHeight? (h j.castSucc) = some (h j.succ))
    (m k : ℕ) (hkm : k + m = n) (t : Fin (m + 1)) :
    (pathFrom s h hstep m k hkm).height t = h ⟨k + t.val, by omega⟩ := by
  induction m generalizing k with
  | zero =>
    have ht0 : t = 0 := Fin.ext (by have := t.isLt; omega)
    subst ht0; dsimp only [pathFrom]; rw [height_castPath, Combinatorics.MotzkinPath.height_nil]
    congr 1; exact Fin.ext (by simp; omega)
  | succ m ih =>
    refine Fin.cases ?_ (fun i ↦ ?_) t
    · dsimp only [pathFrom]; rw [Combinatorics.MotzkinPath.height_cons_zero]; simp
    · dsimp only [pathFrom]; rw [Combinatorics.MotzkinPath.height_cons_succ,
        ih (k + 1) (by omega) i]; congr 1; exact Fin.ext (by simp; omega)

/-- Height profile `0, rank(S_0), rank(S_1), …, rank(S_{n-1})` of the sections of a subspace
`X ≤ (Fin n → F)`. -/
noncomputable def psiHeight {F : Type*} [Field F] {n : ℕ} (X : Submodule F (Fin n → F)) :
    Fin (n + 1) → ℕ := Fin.cases 0 fun j ↦ (sectionMatrix (rrefOfSubspace X) j).rank

@[simp] theorem psiHeight_zero {F : Type*} [Field F] {n : ℕ} (X : Submodule F (Fin n → F)) :
    psiHeight X 0 = 0 := rfl

@[simp] theorem psiHeight_succ {F : Type*} [Field F] {n : ℕ} (X : Submodule F (Fin n → F))
    (j : Fin n) : psiHeight X j.succ = (sectionMatrix (rrefOfSubspace X) j).rank := rfl

theorem psiHeight_last {F : Type*} [Field F] {n : ℕ} (X : Submodule F (Fin n → F)) :
    psiHeight X (Fin.last n) = 0 := by
  cases n with
  | zero => rfl
  | succ n' =>
    change psiHeight X (Fin.last n').succ = 0; rw [psiHeight_succ]; exact rank_sectionMatrix_last

theorem psiHeight_step {F : Type*} [Field F] {n : ℕ} (X : Submodule F (Fin n → F)) (j : Fin n) :
    (psiStep X j).nextHeight? (psiHeight X j.castSucc) = some (psiHeight X j.succ) := by
  cases n with
  | zero => exact j.elim0
  | succ n' =>
    have hM := isReducedRowEchelon_rrefOfSubspace X; have hM0 := row_ne_zero_rrefOfSubspace X
    have hspan : Submodule.span F (Set.range (rrefOfSubspace X)) = X := span_range_rrefOfSubspace X
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have hj_eq : j = 0 := Fin.ext hj0; subst hj_eq
      rw [Fin.castSucc_zero, psiHeight_zero, psiHeight_succ]
      have h0 := nextHeight?_sectionMatrix_zero hM hM0; rwa [hspan] at h0
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, j.val = t + 1 := ⟨j.val - 1, by omega⟩
      have hj_eq : j = ⟨t + 1, by omega⟩ := Fin.ext ht
      have hj_cast : j.castSucc = Fin.succ ⟨t, by omega⟩ := Fin.ext (by simp [ht])
      rw [hj_cast, psiHeight_succ, psiHeight_succ, congrArg (fun x : Fin (n' + 1) ↦
        (psiStep X x).nextHeight? (sectionMatrix (rrefOfSubspace X) ⟨t, by omega⟩).rank) hj_eq,
        congrArg (fun x : Fin (n' + 1) ↦ some (sectionMatrix (rrefOfSubspace X) x).rank) hj_eq]
      have hsucc := nextHeight?_sectionMatrix_succ hM hM0 t (by omega); dsimp only at hsucc
      rwa [hspan] at hsucc

/-- The Motzkin path `psiPath X : Combinatorics.MotzkinPath n 0 0` associated to any subspace
`X ≤ (Fin n → F)`. -/
noncomputable def psiPath {F : Type*} [Field F] {n : ℕ} (X : Submodule F (Fin n → F)) :
    Combinatorics.MotzkinPath n 0 0 :=
  castPath (show psiHeight X ⟨0, Nat.zero_lt_succ n⟩ = 0 from psiHeight_zero X) (psiHeight_last X)
    (pathFrom (psiStep X) (psiHeight X) (psiHeight_step X) n 0 (zero_add n))

/-- The step sequence of `psiPath X` equals `psiStep X`. -/
@[simp] theorem psiPath_step {F : Type*} [Field F] {n : ℕ} (X : Submodule F (Fin n → F)) :
    (psiPath X).step = psiStep X := by
  dsimp only [psiPath]; rw [step_castPath]; ext t; rw [step_pathFrom]
  congr 1; exact Fin.ext (by simp)

/-- Every intermediate height `(psiPath X).height j.succ` equals the rank of `sectionMatrix
(rrefOfSubspace X) j`. -/
@[simp] theorem psiPath_height_succ {F : Type*} [Field F] {n : ℕ} (X : Submodule F (Fin n → F))
    (j : Fin n) : (psiPath X).height j.succ = (sectionMatrix (rrefOfSubspace X) j).rank := by
  dsimp only [psiPath]; rw [height_castPath, height_pathFrom, ← psiHeight_succ X j]
  congr 1; exact Fin.ext (by simp)

end PathConstruction

end MotzkinPathTheorem

/-! ### Concrete Parametric Examples over Arbitrary Fields -/

section Examples

theorem isReducedRowEchelon_of_isLeadingEntry {F : Type*} [Zero F] [One F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (p : Fin k → Fin n) (hp_mono : StrictMono p)
    (hp : ∀ r, M.IsLeadingEntry r (p r)) (h1 : ∀ r, M r (p r) = 1)
    (h0 : ∀ r₁ r₂, r₁ < r₂ → M r₁ (p r₂) = 0) : M.IsReducedRowEchelon := by
  refine ⟨fun i₁ i₂ hlt j₂ hz ↦ ?_, fun i c hc ↦ hc.unique (hp i) ▸ h1 i,
    fun i₁ i₂ c hlt hc ↦ hc.unique (hp i₂) ▸ h0 i₁ i₂ hlt⟩
  exact (hp i₂).1 j₂ ((not_lt.mp fun hlt' ↦ (hp i₁).2 (hz (p i₁) hlt')).trans_lt (hp_mono hlt))

private lemma leftPivots_span_eq_univ_image {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (hM : M.IsReducedRowEchelon) (hM0 : ∀ i, M i ≠ 0)
    {q : Fin k → Fin n} (hq : matrixPivotCol hM.isRowEchelon hM0 = q) :
    leftPivots (Submodule.span F (Set.range M)) = Finset.univ.image q := by
  ext j; rw [mem_leftPivots_iff_mem_range_pivotCol]
  have hfin : Module.finrank F (Submodule.span F (Set.range M)) = k := hM.finrank_span_range hM0
  simp only [Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.cast hfin, by rw [← hi, pivotCol_span_eq hM hM0, hq]⟩, fun ⟨i, hi⟩ ↦
    ⟨i.cast hfin.symm, by rw [pivotCol_span_eq hM hM0, hq, ← hi]; simp [Fin.cast_cast]⟩⟩

private lemma notMem_range_mulVec_section_of_orth {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (j : Fin n) (w : Fin (sectionRows M j) → F)
    (hA : ∀ x : Fin (n - 1 - j.val), dotProduct w ((sectionMatrix M j).col x) = 0)
    (hv : dotProduct w (sectionCol M j) ≠ 0) :
    sectionCol M j ∉ LinearMap.range (sectionMatrix M j).mulVecLin := by
  rintro ⟨y, hy⟩; apply hv; rw [← hy, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec]
  rw [show Matrix.vecMul w (sectionMatrix M j) = 0 from funext hA, zero_dotProduct]

private lemma sum_fin_eq_three {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : m = 3) (f : Fin m → M) :
    ∑ i : Fin m, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  subst hm; exact Fin.sum_univ_three f

private lemma notMem_range_mulVec_section_of_orth3 {F : Type*} [Field F] {n : ℕ}
    {M : Matrix (Fin 3) (Fin n) F} (j : Fin n) (hm : sectionRows M j = 3) (w : Fin 3 → F)
    (hA : ∀ x : Fin (n - 1 - j.val),
      w 0 * M 0 (tailCol j x) + w 1 * M 1 (tailCol j x) + w 2 * M 2 (tailCol j x) = 0)
    (hv : w 0 * M 0 j + w 1 * M 1 j + w 2 * M 2 j ≠ 0) :
    sectionCol M j ∉ LinearMap.range (sectionMatrix M j).mulVecLin := by
  let w' : Fin (sectionRows M j) → F := fun r ↦ w (r.castLE (sectionRows_le M j))
  have h0' : (⟨0, by omega⟩ : Fin (sectionRows M j)).castLE (sectionRows_le M j) = 0 := rfl
  have h1' : (⟨1, by omega⟩ : Fin (sectionRows M j)).castLE (sectionRows_le M j) = 1 := rfl
  have h2' : (⟨2, by omega⟩ : Fin (sectionRows M j)).castLE (sectionRows_le M j) = 2 := rfl
  refine notMem_range_mulVec_section_of_orth j w' (fun x ↦ ?_) ?_
  · rw [dotProduct, sum_fin_eq_three hm]; simp [w', h0', h1', h2', hA x]
  · rw [dotProduct, sum_fin_eq_three hm]; simp [w', h0', h1', h2', hv]

private lemma notMem_range_mulVec_section_of_row_zero {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (j : Fin n) (r : Fin k) (hr : r.val < sectionRows M j)
    (hA : ∀ x : Fin (n - 1 - j.val), M r (tailCol j x) = 0) (hv : M r j ≠ 0) :
    sectionCol M j ∉ LinearMap.range (sectionMatrix M j).mulVecLin := by
  let r' : Fin (sectionRows M j) := ⟨r.val, hr⟩
  have hr_eq : r'.castLE (sectionRows_le M j) = r := Fin.ext rfl
  refine notMem_range_mulVec_section_of_orth j (Pi.single r' 1) (fun x ↦ by
    simp [Matrix.col_apply, sectionMatrix_apply, hr_eq, hA x])
    (by simpa [dotProduct_single, sectionCol_apply, hr_eq] using hv)

private lemma notMem_span_earlier_of_col_zero {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (j : Fin n) (c : Fin (n - 1 - j.val))
    (h0 : ∀ i : Fin (sectionRows M j - 1),
      sectionMatrix M j ⟨i.val, by have := i.isLt; omega⟩ c = 0)
    (hL : sectionLastRow M j c ≠ 0) : sectionLastRow M j ∉ Submodule.span F (Set.range fun
      i : Fin (sectionRows M j - 1) ↦ sectionMatrix M j ⟨i.val, by have := i.isLt; omega⟩) := by
  intro hm; obtain ⟨β, hb⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hm
  have hval := congrFun hb c; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero,
    Finset.sum_const_zero] at hval; exact hL hval.symm

private lemma notMem_span_earlier_of_one_row {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (j : Fin n) (c : Fin (n - 1 - j.val))
    (hm : sectionRows M j = 1) (hL : sectionLastRow M j c ≠ 0) :
    sectionLastRow M j ∉ Submodule.span F (Set.range fun i : Fin (sectionRows M j - 1) ↦
      sectionMatrix M j ⟨i.val, by have := i.isLt; omega⟩) :=
  notMem_span_earlier_of_col_zero j c (fun i ↦ absurd (Nat.lt_of_lt_of_eq i.isLt (by rw [hm]))
    (by omega)) hL

private lemma notMem_span_earlier_of_two_rows {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} (j : Fin n) (c : Fin (n - 1 - j.val))
    (hm : sectionRows M j = 2) (hk : 0 < k) (h0 : M ⟨0, hk⟩ (tailCol j c) = 0)
    (hL : sectionLastRow M j c ≠ 0) :
    sectionLastRow M j ∉ Submodule.span F (Set.range fun i : Fin (sectionRows M j - 1) ↦
      sectionMatrix M j ⟨i.val, by have := i.isLt; omega⟩) := by
  refine notMem_span_earlier_of_col_zero j c (fun i ↦ ?_) hL
  have hi : i.val = 0 := by have := Nat.lt_of_lt_of_eq i.isLt (by rw [hm]); omega
  have h0' : (⟨i.val, by have := i.isLt; omega⟩ :
      Fin (sectionRows M j)).castLE (sectionRows_le M j) = ⟨0, hk⟩ := Fin.ext hi
  rw [sectionMatrix_apply, h0', h0]

private lemma sum_fin_eq_add_of_eq_two {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : m = 2)
    (f : Fin m → M) : ∑ i : Fin m, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hm; exact Fin.sum_univ_two f

private lemma isEssential_pivot_mem {F : Type*} [Field F] {k n : ℕ} {M : Matrix (Fin k) (Fin n) F}
    {P S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S) (hp : ∀ c, IsPivotCol M c ↔ c ∈ P)
    (hjP : j ∈ P) (h : sectionLastRow M j ∉ Submodule.span F (Set.range fun
      i : Fin (sectionRows M j - 1) ↦ sectionMatrix M j ⟨i.val, by have := i.isLt; omega⟩)) :
    IsEssential M j ↔ j ∈ S :=
  iff_of_true ((isEssential_iff_of_isPivotCol ((hp j).mpr hjP)).mpr h) hj

private lemma isEssential_pivot_notMem {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} {P S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S)
    (hp : ∀ c, IsPivotCol M c ↔ c ∈ P) (hjP : j ∈ P) (h : sectionLastRow M j ∈ Submodule.span F
      (Set.range fun i : Fin (sectionRows M j - 1) ↦
        sectionMatrix M j ⟨i.val, by have := i.isLt; omega⟩)) : IsEssential M j ↔ j ∈ S :=
  iff_of_false (not_not.mpr h ∘ (isEssential_iff_of_isPivotCol ((hp j).mpr hjP)).mp) hj

private lemma isEssential_nonpivot_mem {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} {P S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S)
    (hp : ∀ c, IsPivotCol M c ↔ c ∈ P) (hjP : j ∉ P)
    (h : sectionCol M j ∉ LinearMap.range (sectionMatrix M j).mulVecLin) :
    IsEssential M j ↔ j ∈ S :=
  iff_of_true ((isEssential_iff_of_not_isPivotCol ((hp j).not.mpr hjP)).mpr h) hj

private lemma isEssential_nonpivot_notMem {F : Type*} [Field F] {k n : ℕ}
    {M : Matrix (Fin k) (Fin n) F} {P S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S)
    (hp : ∀ c, IsPivotCol M c ↔ c ∈ P) (hjP : j ∉ P)
    (h : sectionCol M j ∈ LinearMap.range (sectionMatrix M j).mulVecLin) :
    IsEssential M j ↔ j ∈ S :=
  iff_of_false (not_not.mpr h ∘ (isEssential_iff_of_not_isPivotCol ((hp j).not.mpr hjP)).mp) hj

/-- Parametric `3 × 6` reduced row-echelon matrix over an arbitrary field `F` with `a c e : F` and
units `b d : Fˣ`, realizing the Motzkin path `UHUDHD`. -/
def exMapMatrix {F : Type*} [Field F] (a c e : F) (b d : Fˣ) : Matrix (Fin 3) (Fin 6) F :=
  !![1, a, 0, (b : F), 0, 0; 0, 0, 1, c, 0, (d : F); 0, 0, 0, 0, 1, e]

lemma isLeadingEntry_exMapMatrix {F : Type*} [Field F] (a c e : F) (b d : Fˣ) (r : Fin 3) :
    (exMapMatrix a c e b d).IsLeadingEntry r (![0, 2, 4] r) := by
  fin_cases r <;> refine ⟨fun j hj ↦ ?_, by simp [exMapMatrix]⟩
  · exact absurd hj (Fin.not_lt_zero _)
  all_goals fin_cases j <;> simp_all [exMapMatrix]

/-- `exMapMatrix a c e b d` is in reduced row-echelon form. -/
theorem isReducedRowEchelon_exMapMatrix {F : Type*} [Field F] (a c e : F) (b d : Fˣ) :
    (exMapMatrix a c e b d).IsReducedRowEchelon :=
  isReducedRowEchelon_of_isLeadingEntry ![0, 2, 4] (by decide)
    (isLeadingEntry_exMapMatrix a c e b d) (fun i ↦ by fin_cases i <;> simp [exMapMatrix])
    (fun i₁ i₂ hlt ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd hlt (by decide) | simp [exMapMatrix])

/-- Every row of `exMapMatrix a c e b d` is nonzero. -/
theorem row_ne_zero_exMapMatrix {F : Type*} [Field F] (a c e : F) (b d : Fˣ) (r : Fin 3) :
    exMapMatrix a c e b d r ≠ 0 := (isLeadingEntry_exMapMatrix a c e b d r).row_ne_zero

lemma matrixPivotCol_exMapMatrix {F : Type*} [Field F] (a c e : F) (b d : Fˣ) :
    matrixPivotCol (isReducedRowEchelon_exMapMatrix a c e b d).isRowEchelon
      (row_ne_zero_exMapMatrix a c e b d) = ![0, 2, 4] :=
  (eq_matrixPivotCol_of_isLeadingEntry _ _ (isLeadingEntry_exMapMatrix a c e b d)).symm

private lemma isPivotCol_exMapMatrix_iff {F : Type*} [Field F] (a c e : F) (b d : Fˣ)
    (col : Fin 6) :
    IsPivotCol (exMapMatrix a c e b d) col ↔ col ∈ ({0, 2, 4} : Finset (Fin 6)) := by
  rw [isPivotCol_iff_mem_range (isReducedRowEchelon_exMapMatrix a c e b d).isRowEchelon
    (row_ne_zero_exMapMatrix a c e b d), matrixPivotCol_exMapMatrix]; fin_cases col <;> simp

/-- Left pivotal columns of the row space of `exMapMatrix a c e b d` are `{0, 2, 4}`. -/
theorem leftPivots_exMap {F : Type*} [Field F] (a c e : F) (b d : Fˣ) :
    leftPivots (Submodule.span F (Set.range (exMapMatrix a c e b d))) = {0, 2, 4} := by
  rw [leftPivots_span_eq_univ_image (isReducedRowEchelon_exMapMatrix a c e b d)
    (row_ne_zero_exMapMatrix a c e b d) (matrixPivotCol_exMapMatrix a c e b d)]; ext j
  fin_cases j <;> decide

private lemma sectionRows_exMapMatrix {F : Type*} [Field F] (a c e : F) (b d : Fˣ) (j : Fin 6) :
    sectionRows (exMapMatrix a c e b d) j = ![1, 1, 2, 2, 3, 3] j := by
  rw [sectionRows_eq_card_le (isReducedRowEchelon_exMapMatrix a c e b d).isRowEchelon
    (row_ne_zero_exMapMatrix a c e b d), matrixPivotCol_exMapMatrix]; fin_cases j <;> decide

/-- Essential columns of `exMapMatrix a c e b d` are `{0, 2, 3, 5}` (inessential `{1, 4}`). -/
theorem isEssential_exMapMatrix_iff {F : Type*} [Field F] (a c e : F) (b d : Fˣ) (j : Fin 6) :
    IsEssential (exMapMatrix a c e b d) j ↔ j ∈ ({0, 2, 3, 5} : Finset (Fin 6)) := by
  let M := exMapMatrix a c e b d; let hM := isReducedRowEchelon_exMapMatrix a c e b d
  let hM0 := row_ne_zero_exMapMatrix a c e b d
  have hpiv := isPivotCol_exMapMatrix_iff a c e b d; have hrows := sectionRows_exMapMatrix a c e b d
  fin_cases j
  · change IsEssential M 0 ↔ _; refine isEssential_pivot_mem (by decide) hpiv (by decide) ?_
    refine notMem_span_earlier_of_one_row 0 ⟨2, by decide⟩ (by dsimp only [M]; rw [hrows 0]; rfl) ?_
    rw [sectionLastRow_of_isLeadingEntry hM.isRowEchelon hM0 (show matrixPivotCol hM.isRowEchelon
      hM0 0 = 0 by rw [matrixPivotCol_exMapMatrix]; rfl)]; simp [exMapMatrix, tailCol]
  · change IsEssential M 1 ↔ _; refine isEssential_nonpivot_notMem (by decide) hpiv (by decide) ?_
    refine ⟨fun c' ↦ if c'.val = 1 then (b⁻¹ : F) * a else 0, ?_⟩; ext r
    rw [show r = ⟨0, by dsimp only [M]; rw [hrows 1]; decide⟩ from Fin.ext (by
      have := Nat.lt_of_lt_of_eq r.isLt (hrows 1); simp at this; omega)]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, sectionMatrix_apply,
      sectionCol_apply]
    rw [Finset.sum_eq_single ⟨1, by decide⟩ (fun x _ hx ↦ by
      simp [show x.val ≠ 1 from fun h ↦ hx (Fin.ext h)]) (fun h ↦ absurd (Finset.mem_univ _) h),
      show (⟨0, by dsimp only [M]; rw [hrows 1]; decide⟩ : Fin (sectionRows M 1)).castLE
        (sectionRows_le M 1) = (0 : Fin 3) from Fin.ext rfl]; simp [M, exMapMatrix, tailCol]
  · change IsEssential M 2 ↔ _; refine isEssential_pivot_mem (by decide) hpiv (by decide) ?_
    refine notMem_span_earlier_of_two_rows 2 ⟨2, by decide⟩ (by dsimp only [M]; rw [hrows 2]; rfl)
      (by decide) (by simp [M, exMapMatrix, tailCol]) ?_
    rw [sectionLastRow_of_isLeadingEntry hM.isRowEchelon hM0 (show matrixPivotCol hM.isRowEchelon
      hM0 1 = 2 by rw [matrixPivotCol_exMapMatrix]; rfl)]; simp [exMapMatrix, tailCol]
  · change IsEssential M 3 ↔ _; refine isEssential_nonpivot_mem (by decide) hpiv (by decide) ?_
    exact notMem_range_mulVec_section_of_row_zero 3 0 (by dsimp only [M]; rw [hrows 3]; decide)
      (fun x ↦ by fin_cases x <;> simp [M, exMapMatrix, tailCol]) (by simp [M, exMapMatrix])
  · change IsEssential M 4 ↔ _; refine isEssential_pivot_notMem (by decide) hpiv (by decide) ?_
    let i₁ : Fin (sectionRows M 4 - 1) := ⟨1, by dsimp only [M]; rw [hrows 4]; decide⟩
    have hcomb : sectionLastRow M 4 =
        (e * (d⁻¹ : F)) • sectionMatrix M 4 ⟨i₁.val, by have := i₁.isLt; omega⟩ := by
      ext c'; rw [show c' = ⟨0, by dsimp; omega⟩ from Fin.ext (by have := c'.isLt; omega),
        Pi.smul_apply, smul_eq_mul, sectionMatrix_apply, sectionLastRow_of_isLeadingEntry
        hM.isRowEchelon hM0 (show matrixPivotCol hM.isRowEchelon hM0 2 = 4 by
          rw [matrixPivotCol_exMapMatrix]; rfl),
        show (⟨i₁.val, by have := i₁.isLt; omega⟩ : Fin (sectionRows M 4)).castLE
          (sectionRows_le M 4) = (1 : Fin 3) from Fin.ext rfl]; simp [M, exMapMatrix, tailCol]
    rw [hcomb]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i₁, rfl⟩)
  · change IsEssential M 5 ↔ _; refine isEssential_nonpivot_mem (by decide) hpiv (by decide) ?_
    exact notMem_range_mulVec_section_of_row_zero 5 1 (by dsimp only [M]; rw [hrows 5]; decide)
      (fun x ↦ absurd x.isLt (by omega)) (by simp [M, exMapMatrix])

/-- Right pivotal columns of the row space of `exMapMatrix a c e b d` are `{3, 4, 5}`. -/
theorem rightPivots_exMap {F : Type*} [Field F] (a c e : F) (b d : Fˣ) :
    rightPivots (Submodule.span F (Set.range (exMapMatrix a c e b d))) = {3, 4, 5} := by
  ext j; rw [mem_rightPivots_span_iff (isReducedRowEchelon_exMapMatrix a c e b d)
    (row_ne_zero_exMapMatrix a c e b d) j, isPivotCol_exMapMatrix_iff,
    isEssential_exMapMatrix_iff]; fin_cases j <;> decide

/-- `psiStep` of the row space of `exMapMatrix a c e b d` is `UHUDHD`. -/
theorem psiStep_exMap {F : Type*} [Field F] (a c e : F) (b d : Fˣ) :
    psiStep (Submodule.span F (Set.range (exMapMatrix a c e b d))) =
      ![.up, .level, .up, .down, .level, .down] := by
  ext j; fin_cases j <;> simp [psiStep, leftPivots_exMap, rightPivots_exMap]

/-- Parametric `3 × 8` primary reduced row-echelon matrix over an arbitrary field `F` with units
`a d e f : Fˣ` and `b c : F`, realizing the Motzkin path `UUDHUDHD`. -/
def primaryExMatrix {F : Type*} [Field F] (a d e f : Fˣ) (b c : F) : Matrix (Fin 3) (Fin 8) F :=
  !![1, 0, (a : F), 0, 0, 0, 0, 0; 0, 1, b, c, 0, (d : F), (e : F), (e : F);
     0, 0, 0, 0, 1, 0, (f : F), (f : F)]

lemma isLeadingEntry_primaryExMatrix {F : Type*} [Field F] (a d e f : Fˣ) (b c : F)
    (r : Fin 3) : (primaryExMatrix a d e f b c).IsLeadingEntry r (![0, 1, 4] r) := by
  fin_cases r <;> refine ⟨fun j hj ↦ ?_, by simp [primaryExMatrix]⟩
  · exact absurd hj (Fin.not_lt_zero _)
  all_goals fin_cases j <;> simp_all [primaryExMatrix]

/-- `primaryExMatrix a d e f b c` is in reduced row-echelon form. -/
theorem isReducedRowEchelon_primaryExMatrix {F : Type*} [Field F] (a d e f : Fˣ) (b c : F) :
    (primaryExMatrix a d e f b c).IsReducedRowEchelon :=
  isReducedRowEchelon_of_isLeadingEntry ![0, 1, 4] (by decide)
    (isLeadingEntry_primaryExMatrix a d e f b c) (fun i ↦ by fin_cases i <;> simp [primaryExMatrix])
    (fun i₁ i₂ hlt ↦ by fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd hlt (by decide) |
      simp [primaryExMatrix])

/-- Every row of `primaryExMatrix a d e f b c` is nonzero. -/
theorem row_ne_zero_primaryExMatrix {F : Type*} [Field F] (a d e f : Fˣ) (b c : F) (r : Fin 3) :
    primaryExMatrix a d e f b c r ≠ 0 := (isLeadingEntry_primaryExMatrix a d e f b c r).row_ne_zero

lemma matrixPivotCol_primaryExMatrix {F : Type*} [Field F] (a d e f : Fˣ) (b c : F) :
    matrixPivotCol (isReducedRowEchelon_primaryExMatrix a d e f b c).isRowEchelon
      (row_ne_zero_primaryExMatrix a d e f b c) = ![0, 1, 4] :=
  (eq_matrixPivotCol_of_isLeadingEntry _ _ (isLeadingEntry_primaryExMatrix a d e f b c)).symm

private lemma isPivotCol_primaryExMatrix_iff {F : Type*} [Field F] (a d e f : Fˣ) (b c : F)
    (col : Fin 8) :
    IsPivotCol (primaryExMatrix a d e f b c) col ↔ col ∈ ({0, 1, 4} : Finset (Fin 8)) := by
  rw [isPivotCol_iff_mem_range (isReducedRowEchelon_primaryExMatrix a d e f b c).isRowEchelon
    (row_ne_zero_primaryExMatrix a d e f b c), matrixPivotCol_primaryExMatrix]
  fin_cases col <;> simp

/-- Left pivotal columns of the row space of `primaryExMatrix a d e f b c` are `{0, 1, 4}`. -/
theorem leftPivots_primaryEx {F : Type*} [Field F] (a d e f : Fˣ) (b c : F) :
    leftPivots (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) = {0, 1, 4} := by
  rw [leftPivots_span_eq_univ_image (isReducedRowEchelon_primaryExMatrix a d e f b c)
    (row_ne_zero_primaryExMatrix a d e f b c) (matrixPivotCol_primaryExMatrix a d e f b c)]; ext j
  fin_cases j <;> decide

private lemma sectionRows_primaryExMatrix {F : Type*} [Field F] (a d e f : Fˣ) (b c : F)
    (j : Fin 8) : sectionRows (primaryExMatrix a d e f b c) j = ![1, 2, 2, 2, 3, 3, 3, 3] j := by
  rw [sectionRows_eq_card_le (isReducedRowEchelon_primaryExMatrix a d e f b c).isRowEchelon
    (row_ne_zero_primaryExMatrix a d e f b c), matrixPivotCol_primaryExMatrix]
  fin_cases j <;> decide

/-- Essential columns of `primaryExMatrix a d e f b c` are `{0, 1, 2, 4, 5, 7}`. -/
theorem isEssential_primaryExMatrix_iff {F : Type*} [Field F] (a d e f : Fˣ) (b c : F)
    (j : Fin 8) :
    IsEssential (primaryExMatrix a d e f b c) j ↔ j ∈ ({0, 1, 2, 4, 5, 7} : Finset (Fin 8)) := by
  let M := primaryExMatrix a d e f b c; let hM := isReducedRowEchelon_primaryExMatrix a d e f b c
  let hM0 := row_ne_zero_primaryExMatrix a d e f b c; have hpiv := isPivotCol_primaryExMatrix_iff a
    d e f b c; have hrows := sectionRows_primaryExMatrix a d e f b c
  fin_cases j
  · change IsEssential M 0 ↔ _; refine isEssential_pivot_mem (by decide) hpiv (by decide) ?_
    refine notMem_span_earlier_of_one_row 0 ⟨1, by decide⟩ (by dsimp only [M]; rw [hrows 0]; rfl) ?_
    rw [sectionLastRow_of_isLeadingEntry hM.isRowEchelon hM0 (show matrixPivotCol hM.isRowEchelon
      hM0 0 = 0 by rw [matrixPivotCol_primaryExMatrix]; rfl)]; simp [primaryExMatrix, tailCol]
  · change IsEssential M 1 ↔ _; refine isEssential_pivot_mem (by decide) hpiv (by decide) ?_
    refine notMem_span_earlier_of_two_rows 1 ⟨3, by decide⟩ (by dsimp only [M]; rw [hrows 1]; rfl)
      (by decide) (by simp [M, primaryExMatrix, tailCol]) ?_
    rw [sectionLastRow_of_isLeadingEntry hM.isRowEchelon hM0 (show matrixPivotCol hM.isRowEchelon
      hM0 1 = 1 by rw [matrixPivotCol_primaryExMatrix]; rfl)]; simp [primaryExMatrix, tailCol]
  · change IsEssential M 2 ↔ _; refine isEssential_nonpivot_mem (by decide) hpiv (by decide) ?_
    exact notMem_range_mulVec_section_of_row_zero 2 0 (by dsimp only [M]; rw [hrows 2]; decide)
      (fun x ↦ by fin_cases x <;> simp [M, primaryExMatrix, tailCol]) (by simp [M, primaryExMatrix])
  · change IsEssential M 3 ↔ _; refine isEssential_nonpivot_notMem (by decide) hpiv (by decide) ?_
    refine ⟨fun c' ↦ if c'.val = 1 then (d⁻¹ : F) * c else 0, ?_⟩; ext r
    have hi : r.val < 2 := by have := Nat.lt_of_lt_of_eq r.isLt (hrows 3); simp at this; omega
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, sectionMatrix_apply,
      sectionCol_apply]
    rw [Finset.sum_eq_single ⟨1, by decide⟩ (fun x _ hx ↦ by
      simp [show x.val ≠ 1 from fun h ↦ hx (Fin.ext h)]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rcases (by omega : r.val = 0 ∨ r.val = 1) with hr0 | hr1
    · rw [show r.castLE (sectionRows_le M 3) = (0 : Fin 3) from Fin.ext hr0]
      simp [M, primaryExMatrix, tailCol]
    · rw [show r.castLE (sectionRows_le M 3) = (1 : Fin 3) from Fin.ext hr1]
      simp [M, primaryExMatrix, tailCol]
  · change IsEssential M 4 ↔ _; refine isEssential_pivot_mem (by decide) hpiv (by decide) ?_
    intro hmem; obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
    have hm4 : sectionRows M 4 - 1 = 2 := by dsimp only [M]; rw [hrows 4]; decide
    have hval0 := congrFun hβ ⟨0, by decide⟩; have hval1 := congrFun hβ ⟨1, by decide⟩
    rw [Finset.sum_apply, sum_fin_eq_add_of_eq_two hm4] at hval0 hval1
    rw [sectionLastRow_of_isLeadingEntry hM.isRowEchelon hM0 (show matrixPivotCol hM.isRowEchelon
      hM0 2 = 4 by rw [matrixPivotCol_primaryExMatrix]; rfl)] at hval0 hval1
    simp only [Pi.smul_apply, smul_eq_mul, sectionMatrix_apply,
      show (⟨(⟨0, by omega⟩ : Fin (sectionRows M 4 - 1)).val, by omega⟩ :
        Fin (sectionRows M 4)).castLE (sectionRows_le M 4) = 0 from Fin.ext rfl,
      show (⟨(⟨1, by omega⟩ : Fin (sectionRows M 4 - 1)).val, by omega⟩ :
        Fin (sectionRows M 4)).castLE (sectionRows_le M 4) = 1 from Fin.ext rfl] at hval0 hval1
    have h0'' : β ⟨1, by omega⟩ = 0 := (mul_eq_zero.mp (by
      simpa [M, primaryExMatrix, tailCol] using hval0)).resolve_right d.ne_zero
    have h1'' : β ⟨1, by omega⟩ * (e : F) = (f : F) := by
      simpa [M, primaryExMatrix, tailCol] using hval1
    rw [h0'', zero_mul] at h1''; exact f.ne_zero h1''.symm
  · change IsEssential M 5 ↔ _; refine isEssential_nonpivot_mem (by decide) hpiv (by decide) ?_
    refine notMem_range_mulVec_section_of_orth3 5 (by dsimp only [M]; rw [hrows 5]; rfl)
      ![0, (f : F), -(e : F)] (fun x ↦ ?_) (by simp [M, primaryExMatrix])
    rcases (by have := x.isLt; omega : x.val = 0 ∨ x.val = 1) with hx0 | hx1
    · rw [show x = ⟨0, by decide⟩ from Fin.ext hx0]; simp [M, primaryExMatrix, tailCol, mul_comm]
    · rw [show x = ⟨1, by decide⟩ from Fin.ext hx1]; simp [M, primaryExMatrix, tailCol, mul_comm]
  · change IsEssential M 6 ↔ _; refine isEssential_nonpivot_notMem (by decide) hpiv (by decide) ?_
    refine ⟨![1], ?_⟩; ext r
    have hcol : ∀ i : Fin 3, M i (tailCol 6 ⟨0, by decide⟩) * 1 = M i 6 := fun i ↦ by
      fin_cases i <;> simp [M, primaryExMatrix, tailCol]
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      sectionMatrix_apply, sectionCol_apply] using hcol (r.castLE (sectionRows_le M 6))
  · change IsEssential M 7 ↔ _; refine isEssential_nonpivot_mem (by decide) hpiv (by decide) ?_
    exact notMem_range_mulVec_section_of_row_zero 7 1 (by dsimp only [M]; rw [hrows 7]; decide)
      (fun x ↦ absurd x.isLt (by omega)) (by simp [M, primaryExMatrix])

/-- `primaryExMatrix a d e f b c` is a primary reduced row-echelon matrix. -/
theorem isPrimaryMatrix_primaryExMatrix {F : Type*} [Field F] (a d e f : Fˣ) (b c : F) :
    IsPrimaryMatrix (primaryExMatrix a d e f b c) := by
  intro j hness hpiv; rw [isEssential_primaryExMatrix_iff] at hness
  rw [isPivotCol_primaryExMatrix_iff] at hpiv; fin_cases j <;> simp_all

/-- Right pivotal columns of the row space of `primaryExMatrix a d e f b c` are `{2, 5, 7}`. -/
theorem rightPivots_primaryEx {F : Type*} [Field F] (a d e f : Fˣ) (b c : F) :
    rightPivots (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) = {2, 5, 7} := by
  ext j; rw [mem_rightPivots_span_iff (isReducedRowEchelon_primaryExMatrix a d e f b c)
    (row_ne_zero_primaryExMatrix a d e f b c) j, isPivotCol_primaryExMatrix_iff,
    isEssential_primaryExMatrix_iff]; fin_cases j <;> decide

/-- `psiStep` of the row space of `primaryExMatrix a d e f b c` is `UUDHUDHD`. -/
theorem psiStep_primaryEx {F : Type*} [Field F] (a d e f : Fˣ) (b c : F) :
    psiStep (Submodule.span F (Set.range (primaryExMatrix a d e f b c))) =
      ![.up, .up, .down, .level, .up, .down, .level, .down] := by
  ext j; fin_cases j <;> simp [psiStep, leftPivots_primaryEx, rightPivots_primaryEx]

end Examples

end Papers.arxiv_2407_06559
