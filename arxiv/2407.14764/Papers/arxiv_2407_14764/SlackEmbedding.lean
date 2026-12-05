module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Gouveia, Amy Wiebe, "A Yannakakis-type
   theorem for lifts of affine semigroups", arXiv:2407.14764, https://arxiv.org/abs/2407.14764,
   DOI: https://doi.org/10.1137/24m1683470. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14764.SlackMatrix

/-!
# Canonical Slack Embeddings and Isomorphism Invariance of Positive Affine Semigroups

Canonical additive embeddings of positive affine semigroups and their duals into integer lattices
via slack matrices, complete isomorphism invariance, and planar slack-embedding benchmarks under
standard Lean axioms:
- linear inner-product evaluation maps (`evalLinearMap`) and injectivity on lattice spans;
- canonical row and column slack equivalences (`slackRowAddEquivOfGenerators`,
  `slackColAddEquivOfGenerators`, `IsSlackMatrixOf.rowSemigroupAddEquiv`,
  `IsSlackMatrixOf.colSemigroupAddEquiv`);
- preservation of minimal generating families along additive equivalences
  (`isMinimalGeneratingFamily_map_addEquiv`) and complete isomorphism characterization via slack
  matrices (`IsSlackMatrixOf.of_addEquiv`, `nonempty_addEquiv_iff_exists_common_slackMatrix`);
- planar coordinate embeddings for `ex22Semigroup` and its dual, together with the disproof and
  repair of the coordinate formula in Example 3.5 (`ex35_add_sub_notMem_rowSemigroup`,
  `ex22RowAddEquiv`, `ex22DiffLatticeAddEquiv`, `colSemigroup_ex33SlackMatrix_eq`,
  `ex22DualColAddEquiv`).

## Main declarations

- `Papers.«arxiv-2407.14764».evalLinearMap`,
  `Papers.«arxiv-2407.14764».span_range_eq_latticeSpan_of_closure_eq`,
  `Papers.«arxiv-2407.14764».eq_zero_of_evalLinearMap_eq_zero`
- `Papers.«arxiv-2407.14764».slackRowAddEquivOfGenerators`,
  `Papers.«arxiv-2407.14764».slackColAddEquivOfGenerators`,
  `Papers.«arxiv-2407.14764».IsSlackMatrixOf.rowSemigroupAddEquiv`,
  `Papers.«arxiv-2407.14764».IsSlackMatrixOf.colSemigroupAddEquiv`
- `Papers.«arxiv-2407.14764».isMinimalGeneratingFamily_map_addEquiv`,
  `Papers.«arxiv-2407.14764».IsSlackMatrixOf.of_addEquiv`,
  `Papers.«arxiv-2407.14764».nonempty_addEquiv_iff_exists_common_slackMatrix`
- `Papers.«arxiv-2407.14764».ex35_add_sub_notMem_rowSemigroup`,
  `Papers.«arxiv-2407.14764».ex22RowAddEquiv`,
  `Papers.«arxiv-2407.14764».ex22DiffLatticeAddEquiv`,
  `Papers.«arxiv-2407.14764».colSemigroup_ex33SlackMatrix_eq`,
  `Papers.«arxiv-2407.14764».ex22DualColAddEquiv`

## Source correspondence

Corresponds to `arXiv:2407.14764` (`Integer_slack.tex`):
- `\label{lem:isomorphismslack}` (lines 230–246), Example 3.5 (lines 248–252), and isomorphism
  characterization (line 255): `slackRowAddEquivOfGenerators`, `slackColAddEquivOfGenerators`,
  `IsSlackMatrixOf.rowSemigroupAddEquiv`, `IsSlackMatrixOf.colSemigroupAddEquiv`,
  `IsSlackMatrixOf.of_addEquiv`, `nonempty_addEquiv_iff_exists_common_slackMatrix`,
  `ex35_add_sub_notMem_rowSemigroup`, `ex22RowAddEquiv`, `ex22DiffLatticeAddEquiv`,
  `colSemigroup_ex33SlackMatrix_eq`, `ex22DualColAddEquiv`.

## Formalization notes

- Example 3.5 (line 248 of `arXiv:2407.14764`) states that the isomorphism from `ex22Semigroup` to
  the row semigroup `⟨(0, 1), (2, 0), (3, 0)⟩` of `ex33SlackMatrix` is given by the lattice
  isomorphism `(x, y) ↦ (x + y, x - y)`. At the generator `(1, 0) ∈ ex22Semigroup`, that formula
  evaluates to `(1, 1) ∉ rowSemigroup (ex33SlackMatrix.map Nat.cast)`
  (`ex35_add_sub_notMem_rowSemigroup`). The canonical slack map
  `(⟨(x, y), (0, 2)⟩, ⟨(x, y), (1, -1)⟩)` gives the lattice isomorphism `(x, y) ↦ (2y, x - y)`
  (`ex22DiffLatticeAddEquiv`) mapping `ex22Semigroup` onto
  `rowSemigroup (ex33SlackMatrix.map Nat.cast)` (`ex22RowAddEquiv`).
-/

public section

namespace Papers.arxiv_2407_14764

open Function Matrix
open scoped InnerProductSpace
local notation "E" => EuclideanSpace ℝ

/-! ### Canonical Row/Column Slack Isomorphisms and Complete Isomorphism Invariance -/

section SlackIsomorphism
variable {n k l : ℕ}

/-- Linear evaluation map sending `x ∈ ℝⁿ` to `(⟨x, v j⟩)_j ∈ ℝᵐ` for `v : Fin m → ℝⁿ`. -/
noncomputable def evalLinearMap {m : ℕ} (v : Fin m → E (Fin n)) :
    E (Fin n) →ₗ[ℝ] E (Fin m) where
  toFun x := realVecToEuclidean (fun j ↦ ⟪x, v j⟫_ℝ)
  map_add' x y := by ext j; simp [inner_add_left]
  map_smul' r x := by ext j; simp [inner_smul_left]
lemma evalLinearMap_def {m : ℕ} (v : Fin m → E (Fin n)) (x : E (Fin n)) :
    evalLinearMap v x = realVecToEuclidean (fun j ↦ ⟪x, v j⟫_ℝ) := by rfl

@[simp, grind =] theorem evalLinearMap_apply {m : ℕ} (v : Fin m → E (Fin n)) (x : E (Fin n))
    (j : Fin m) : evalLinearMap v x j = ⟪x, v j⟫_ℝ := by rfl

/-- If `v : Fin m → ℝⁿ` generates `Γ` as an additive submonoid, then `Set.range v` spans
`latticeSpan (diffLattice Γ)` over `ℝ`. -/
theorem span_range_eq_latticeSpan_of_closure_eq {m : ℕ} {Γ : AddSubmonoid (E (Fin n))}
    {v : Fin m → E (Fin n)} (hv : AddSubmonoid.closure (Set.range v) = Γ) :
    Submodule.span ℝ (Set.range v) = latticeSpan (diffLattice Γ) := by
  rw [latticeSpan_diffLattice, ← hv]
  exact le_antisymm
    (Submodule.span_mono AddSubmonoid.subset_closure)
    (Submodule.span_le.mpr (AddSubmonoid.closure_le.mpr Submodule.subset_span))

/-- Any vector in `latticeSpan Λ` orthogonal to a spanning family `v` of `latticeSpan Λ` is `0`. -/
theorem eq_zero_of_evalLinearMap_eq_zero {m : ℕ} {Λ : AddSubgroup (E (Fin n))}
    {v : Fin m → E (Fin n)} (hspan : Submodule.span ℝ (Set.range v) = latticeSpan Λ)
    {z : E (Fin n)} (hz : z ∈ latticeSpan Λ) (h0 : evalLinearMap v z = 0) : z = 0 := by
  have horth : ∀ w ∈ Set.range v, ⟪z, w⟫_ℝ = 0 := by
    rintro _ ⟨j, rfl⟩; simpa using congrArg (fun u : E (Fin m) ↦ u j) h0
  have hz' : z ∈ Submodule.span ℝ (Set.range v) := hspan.symm ▸ hz
  exact inner_self_eq_zero.mp <| Submodule.span_induction
    (p := fun w _ ↦ ⟪z, w⟫_ℝ = 0) horth (inner_zero_right z)
    (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
    (fun r _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hz'

/-- Explicit additive isomorphism `Γ ≃+ rowSemigroup (S.map Nat.cast)` sending each primal minimal
generator `a i` to the `i`-th row of `S`. -/
noncomputable def slackRowAddEquivOfGenerators {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ}
    {a : Fin k → E (Fin n)} {b : Fin l → E (Fin n)}
    (ha : IsMinimalGeneratingFamily Γ a) (hb : IsMinimalGeneratingFamily (dualSemigroup Γ) b)
    (hS : ∀ i j, ((S i j : ℕ) : ℝ) = ⟪a i, b j⟫_ℝ) :
    Γ ≃+ rowSemigroup (S.map (Nat.cast : ℕ → ℤ)) := by
  let M := S.map (Nat.cast : ℕ → ℤ)
  have hfa : ∀ i, evalLinearMap b (a i) = rowVec M i := fun i ↦ by
    ext j; simp [M, hS i j]
  have hmem : ∀ x ∈ Γ, evalLinearMap b x ∈ rowSemigroup M := fun x hx ↦ by
    rw [← ha.1] at hx
    refine AddSubmonoid.closure_induction (motive := fun y _ ↦ evalLinearMap b y ∈ rowSemigroup M)
      (by
        rintro _ ⟨i, rfl⟩; rw [hfa i, rowSemigroup_def]
        exact AddSubmonoid.subset_closure (Set.mem_range_self i))
      (by rw [map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv) hx
  let hom : Γ →+ rowSemigroup M :=
    { toFun := fun x ↦ ⟨evalLinearMap b x.1, hmem x.1 x.2⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by simp) }
  refine AddEquiv.ofBijective hom ⟨fun x y hxy ↦ Subtype.ext ?_, fun y ↦ ?_⟩
  · have hdiff : evalLinearMap b (x.1 - y.1) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
    have hsp : Submodule.span ℝ (Set.range b) = latticeSpan (diffLattice Γ) := by
      rw [span_range_eq_latticeSpan_of_closure_eq hb.1, diffLattice_dualSemigroup hΓ,
        hΓ.1.2.latticeSpan_dualLattice]
    exact sub_eq_zero.mp <| eq_zero_of_evalLinearMap_eq_zero hsp
      (Submodule.subset_span (mem_diffLattice_iff.mpr ⟨x.1, x.2, y.1, y.2, rfl⟩)) hdiff
  · obtain ⟨c, hc⟩ := (mem_rowSemigroup_iff M).mp y.2
    let x : E (Fin n) := ∑ i, c i • a i
    have hxΓ : x ∈ Γ := ha.1 ▸ sum_mem fun i _ ↦
      nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) (c i)
    refine ⟨⟨x, hxΓ⟩, Subtype.ext ?_⟩
    change evalLinearMap b (∑ i, c i • a i) = y.1
    rw [map_sum, hc]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_nsmul, hfa i]

@[simp] theorem coe_slackRowAddEquivOfGenerators_apply {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ}
    {a : Fin k → E (Fin n)} {b : Fin l → E (Fin n)}
    (ha : IsMinimalGeneratingFamily Γ a) (hb : IsMinimalGeneratingFamily (dualSemigroup Γ) b)
    (hS : ∀ i j, ((S i j : ℕ) : ℝ) = ⟪a i, b j⟫_ℝ) (x : Γ) (j : Fin l) :
    ((slackRowAddEquivOfGenerators hΓ ha hb hS x : E (Fin l)) j) = ⟪(x : E (Fin n)), b j⟫_ℝ := by
  simp only [slackRowAddEquivOfGenerators]; rfl

/-- `slackRowAddEquivOfGenerators` maps each primal generator `a i` to the `i`-th row of `S`. -/
theorem slackRowAddEquivOfGenerators_generator {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ}
    {a : Fin k → E (Fin n)} {b : Fin l → E (Fin n)}
    (ha : IsMinimalGeneratingFamily Γ a) (hb : IsMinimalGeneratingFamily (dualSemigroup Γ) b)
    (hS : ∀ i j, ((S i j : ℕ) : ℝ) = ⟪a i, b j⟫_ℝ) (i : Fin k) :
    (slackRowAddEquivOfGenerators hΓ ha hb hS
      ⟨a i, ha.1 ▸ AddSubmonoid.subset_closure (Set.mem_range_self i)⟩ : E (Fin l)) =
      rowVec (S.map (Nat.cast : ℕ → ℤ)) i := by
  ext j; simp [hS i j]

/-- Explicit additive isomorphism `dualSemigroup Γ ≃+ colSemigroup (S.map Nat.cast)` sending each
dual minimal generator `b j` to the `j`-th column of `S`. -/
noncomputable def slackColAddEquivOfGenerators {Γ : AddSubmonoid (E (Fin n))}
    {S : Matrix (Fin k) (Fin l) ℕ} {a : Fin k → E (Fin n)} {b : Fin l → E (Fin n)}
    (ha : IsMinimalGeneratingFamily Γ a) (hb : IsMinimalGeneratingFamily (dualSemigroup Γ) b)
    (hS : ∀ i j, ((S i j : ℕ) : ℝ) = ⟪a i, b j⟫_ℝ) :
    dualSemigroup Γ ≃+ colSemigroup (S.map (Nat.cast : ℕ → ℤ)) := by
  let M := S.map (Nat.cast : ℕ → ℤ)
  have hgb : ∀ j, evalLinearMap a (b j) = colVec M j := fun j ↦ by
    ext i; simp [M, real_inner_comm, hS i j]
  have hmem : ∀ y ∈ dualSemigroup Γ, evalLinearMap a y ∈ colSemigroup M := fun y hy ↦ by
    rw [← hb.1] at hy
    refine AddSubmonoid.closure_induction (motive := fun z _ ↦ evalLinearMap a z ∈ colSemigroup M)
      (by
        rintro _ ⟨j, rfl⟩; rw [hgb j, colSemigroup_def]
        exact AddSubmonoid.subset_closure (Set.mem_range_self j))
      (by rw [map_zero]; exact zero_mem _)
      (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv) hy
  let hom : dualSemigroup Γ →+ colSemigroup M :=
    { toFun := fun y ↦ ⟨evalLinearMap a y.1, hmem y.1 y.2⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by simp) }
  refine AddEquiv.ofBijective hom ⟨fun x y hxy ↦ Subtype.ext ?_, fun z ↦ ?_⟩
  · have hdiff : evalLinearMap a (x.1 - y.1) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
    have hsp := span_range_eq_latticeSpan_of_closure_eq ha.1
    have hxW : x.1 ∈ latticeSpan (diffLattice Γ) := (mem_dualSemigroup_iff.mp x.2).1.1
    have hyW : y.1 ∈ latticeSpan (diffLattice Γ) := (mem_dualSemigroup_iff.mp y.2).1.1
    exact sub_eq_zero.mp <| eq_zero_of_evalLinearMap_eq_zero hsp (sub_mem hxW hyW) hdiff
  · obtain ⟨c, hc⟩ := (mem_colSemigroup_iff M).mp z.2
    let y : E (Fin n) := ∑ j, c j • b j
    have hyΓ : y ∈ dualSemigroup Γ := hb.1 ▸ sum_mem fun j _ ↦
      nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self j)) (c j)
    refine ⟨⟨y, hyΓ⟩, Subtype.ext ?_⟩
    change evalLinearMap a (∑ j, c j • b j) = z.1
    rw [map_sum, hc]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_nsmul, hgb j]

@[simp] theorem coe_slackColAddEquivOfGenerators_apply {Γ : AddSubmonoid (E (Fin n))}
    {S : Matrix (Fin k) (Fin l) ℕ} {a : Fin k → E (Fin n)} {b : Fin l → E (Fin n)}
    (ha : IsMinimalGeneratingFamily Γ a) (hb : IsMinimalGeneratingFamily (dualSemigroup Γ) b)
    (hS : ∀ i j, ((S i j : ℕ) : ℝ) = ⟪a i, b j⟫_ℝ) (y : dualSemigroup Γ) (i : Fin k) :
    ((slackColAddEquivOfGenerators ha hb hS y : E (Fin k)) i) = ⟪a i, (y : E (Fin n))⟫_ℝ := by
  have h : ((slackColAddEquivOfGenerators ha hb hS y : E (Fin k)) i) =
      ⟪(y : E (Fin n)), a i⟫_ℝ := by simp only [slackColAddEquivOfGenerators]; rfl
  rw [h, real_inner_comm]

/-- `slackColAddEquivOfGenerators` maps each dual generator `b j` to the `j`-th column of `S`. -/
theorem slackColAddEquivOfGenerators_generator {Γ : AddSubmonoid (E (Fin n))}
    {S : Matrix (Fin k) (Fin l) ℕ} {a : Fin k → E (Fin n)} {b : Fin l → E (Fin n)}
    (ha : IsMinimalGeneratingFamily Γ a) (hb : IsMinimalGeneratingFamily (dualSemigroup Γ) b)
    (hS : ∀ i j, ((S i j : ℕ) : ℝ) = ⟪a i, b j⟫_ℝ) (j : Fin l) :
    (slackColAddEquivOfGenerators ha hb hS
      ⟨b j, hb.1 ▸ AddSubmonoid.subset_closure (Set.mem_range_self j)⟩ : E (Fin k)) =
      colVec (S.map (Nat.cast : ℕ → ℤ)) j := by
  ext i; simp [hS i j]

/-- If `S` is a slack matrix of a positive affine semigroup `Γ`, then `Γ` is additively isomorphic
to `rowSemigroup (S.map Nat.cast)`. -/
noncomputable def IsSlackMatrixOf.rowSemigroupAddEquiv {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ}
    (hS : IsSlackMatrixOf Γ S) : Γ ≃+ rowSemigroup (S.map (Nat.cast : ℕ → ℤ)) :=
  slackRowAddEquivOfGenerators hΓ (isSlackMatrixOf_iff.mp hS).choose_spec.choose_spec.1
    (isSlackMatrixOf_iff.mp hS).choose_spec.choose_spec.2.1
    (isSlackMatrixOf_iff.mp hS).choose_spec.choose_spec.2.2

/-- If `S` is a slack matrix of `Γ`, then `dualSemigroup Γ` is additively isomorphic to
`colSemigroup (S.map Nat.cast)`. -/
noncomputable def IsSlackMatrixOf.colSemigroupAddEquiv {Γ : AddSubmonoid (E (Fin n))}
    {S : Matrix (Fin k) (Fin l) ℕ} (hS : IsSlackMatrixOf Γ S) :
    dualSemigroup Γ ≃+ colSemigroup (S.map (Nat.cast : ℕ → ℤ)) :=
  slackColAddEquivOfGenerators (isSlackMatrixOf_iff.mp hS).choose_spec.choose_spec.1
    (isSlackMatrixOf_iff.mp hS).choose_spec.choose_spec.2.1
    (isSlackMatrixOf_iff.mp hS).choose_spec.choose_spec.2.2

/-- Additive equivalences between positive affine semigroups preserve minimal generating
families. -/
theorem isMinimalGeneratingFamily_map_addEquiv {n₁ n₂ m : ℕ}
    {Γ₁ : AddSubmonoid (E (Fin n₁))} {Γ₂ : AddSubmonoid (E (Fin n₂))}
    (hΓ₁ : IsPositiveAffineSemigroup Γ₁) (hΓ₂ : IsPositiveAffineSemigroup Γ₂)
    (e : Γ₁ ≃+ Γ₂) {v : Fin m → E (Fin n₁)} (hv : IsMinimalGeneratingFamily Γ₁ v) :
    IsMinimalGeneratingFamily Γ₂
      (fun i ↦ (e ⟨v i, hv.1 ▸ AddSubmonoid.subset_closure (Set.mem_range_self i)⟩ : E (Fin n₂))) :=
  by
  obtain ⟨hvinj, hvrng⟩ := (isMinimalGeneratingFamily_iff hΓ₁).mp hv
  refine (isMinimalGeneratingFamily_iff hΓ₂).mpr ⟨fun i₁ i₂ h ↦ ?_, Set.ext fun y ↦ ⟨?_, ?_⟩⟩
  · exact hvinj (congrArg Subtype.val (e.injective (Subtype.ext h)))
  · rintro ⟨i, rfl⟩
    have hvi : v i ∈ minGenSet Γ₁ := Finset.mem_coe.mp (hvrng ▸ Set.mem_range_self i)
    rw [mem_minGenSet_iff hΓ₁] at hvi
    rw [Finset.mem_coe, mem_minGenSet_iff hΓ₂]
    refine ⟨(e ⟨v i, hvi.1⟩).2, fun h0 ↦ hvi.2.1 ?_, fun u₁ hu₁ u₂ hu₂ hu ↦ ?_⟩
    · have h0' : e ⟨v i, hvi.1⟩ = 0 := Subtype.ext h0
      exact congrArg Subtype.val (e.injective (h0'.trans (map_zero _).symm))
    · have hsum : e.symm ⟨u₁, hu₁⟩ + e.symm ⟨u₂, hu₂⟩ = ⟨v i, hvi.1⟩ := by
        apply e.injective
        rw [map_add, e.apply_symm_apply, e.apply_symm_apply]
        exact Subtype.ext hu
      rcases hvi.2.2 (e.symm ⟨u₁, hu₁⟩).1 (e.symm ⟨u₁, hu₁⟩).2
        (e.symm ⟨u₂, hu₂⟩).1 (e.symm ⟨u₂, hu₂⟩).2 (congrArg Subtype.val hsum) with h1 | h2
      · left
        have h1' : e.symm ⟨u₁, hu₁⟩ = 0 := Subtype.ext h1
        exact congrArg Subtype.val (e.symm.injective (h1'.trans (map_zero _).symm))
      · right
        have h2' : e.symm ⟨u₂, hu₂⟩ = 0 := Subtype.ext h2
        exact congrArg Subtype.val (e.symm.injective (h2'.trans (map_zero _).symm))
  · intro hy
    have hy' := (mem_minGenSet_iff hΓ₂).mp (Finset.mem_coe.mp hy)
    let x := e.symm ⟨y, hy'.1⟩
    have hx_min : x.1 ∈ minGenSet Γ₁ := by
      rw [mem_minGenSet_iff hΓ₁]
      refine ⟨x.2, fun h0 ↦ hy'.2.1 ?_, fun u₁ hu₁ u₂ hu₂ hu ↦ ?_⟩
      · have hx0 : x = 0 := Subtype.ext h0
        have hy0 : (⟨y, hy'.1⟩ : Γ₂) = 0 := by
          rw [← e.apply_symm_apply ⟨y, hy'.1⟩]; change e x = 0; rw [hx0, map_zero]
        exact congrArg Subtype.val hy0
      · have hsum : (e ⟨u₁, hu₁⟩).1 + (e ⟨u₂, hu₂⟩).1 = y := by
          change (e ⟨u₁, hu₁⟩ + e ⟨u₂, hu₂⟩).1 = y
          rw [← map_add, show (⟨u₁, hu₁⟩ : Γ₁) + ⟨u₂, hu₂⟩ = x from Subtype.ext hu]
          exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy'.1⟩)
        rcases hy'.2.2 _ (e ⟨u₁, hu₁⟩).2 _ (e ⟨u₂, hu₂⟩).2 hsum with h1 | h2
        · left
          have h1' : e ⟨u₁, hu₁⟩ = 0 := Subtype.ext h1
          exact congrArg Subtype.val (e.injective (h1'.trans (map_zero _).symm))
        · right
          have h2' : e ⟨u₂, hu₂⟩ = 0 := Subtype.ext h2
          exact congrArg Subtype.val (e.injective (h2'.trans (map_zero _).symm))
    obtain ⟨i, hi⟩ := (hvrng.symm ▸ Finset.mem_coe.mpr hx_min : x.1 ∈ Set.range v)
    refine ⟨i, ?_⟩
    change (e ⟨v i, _⟩).1 = y
    have hsub : (⟨v i, hv.1 ▸ AddSubmonoid.subset_closure (Set.mem_range_self i)⟩ : Γ₁) = x :=
      Subtype.ext hi
    rw [hsub, e.apply_symm_apply]

/-- Isomorphic positive affine semigroups share the exact same slack matrices. -/
theorem IsSlackMatrixOf.of_addEquiv {n₁ n₂ : ℕ} {Γ₁ : AddSubmonoid (E (Fin n₁))}
    {Γ₂ : AddSubmonoid (E (Fin n₂))} (hΓ₁ : IsPositiveAffineSemigroup Γ₁)
    (hΓ₂ : IsPositiveAffineSemigroup Γ₂) (e : Γ₁ ≃+ Γ₂)
    {S : Matrix (Fin k) (Fin l) ℕ} (hS : IsSlackMatrixOf Γ₁ S) :
    IsSlackMatrixOf Γ₂ S := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hentry⟩ := isSlackMatrixOf_iff.mp hS
  let eHom : (Γ₁ →+ ℕ) ≃+ (Γ₂ →+ ℕ) :=
    { toFun := fun φ ↦ φ.comp e.symm.toAddMonoidHom
      invFun := fun ψ ↦ ψ.comp e.toAddMonoidHom
      left_inv := fun φ ↦ AddMonoidHom.ext fun x ↦ by simp
      right_inv := fun ψ ↦ AddMonoidHom.ext fun y ↦ by simp
      map_add' := fun φ₁ φ₂ ↦ AddMonoidHom.ext fun y ↦ by simp }
  let eDual : dualSemigroup Γ₁ ≃+ dualSemigroup Γ₂ :=
    ((dualSemigroupEquivHom hΓ₁.1).trans eHom).trans (dualSemigroupEquivHom hΓ₂.1).symm
  have ha₁_mem : ∀ i, a₁ i ∈ Γ₁ := fun i ↦
    ha₁.1 ▸ AddSubmonoid.subset_closure (Set.mem_range_self i)
  have hb₁_mem : ∀ j, b₁ j ∈ dualSemigroup Γ₁ := fun j ↦
    hb₁.1 ▸ AddSubmonoid.subset_closure (Set.mem_range_self j)
  refine isSlackMatrixOf_iff.mpr ⟨fun i ↦ (e ⟨a₁ i, ha₁_mem i⟩).1,
    fun j ↦ (eDual ⟨b₁ j, hb₁_mem j⟩).1,
    isMinimalGeneratingFamily_map_addEquiv hΓ₁ hΓ₂ e ha₁,
    isMinimalGeneratingFamily_map_addEquiv hΓ₁.dualSemigroup hΓ₂.dualSemigroup eDual hb₁,
    fun i j ↦ ?_⟩
  change ((S i j : ℕ) : ℝ) =
    ⟪(e ⟨a₁ i, ha₁_mem i⟩ : E (Fin n₂)),
      ((dualSemigroupEquivHom hΓ₂.1).symm
        (eHom (dualSemigroupEquivHom hΓ₁.1 ⟨b₁ j, hb₁_mem j⟩)) : E (Fin n₂))⟫_ℝ
  rw [inner_dualSemigroupEquivHom_symm]
  simp only [eHom, AddEquiv.coe_mk, Equiv.coe_fn_mk, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply, coe_dualSemigroupEquivHom_apply,
    hentry i j]

/-- **Isomorphism characterization via slack matrices**: two positive affine semigroups are
additively isomorphic if and only if they admit a common slack matrix. -/
theorem nonempty_addEquiv_iff_exists_common_slackMatrix {n₁ n₂ : ℕ}
    {Γ₁ : AddSubmonoid (E (Fin n₁))} {Γ₂ : AddSubmonoid (E (Fin n₂))}
    (hΓ₁ : IsPositiveAffineSemigroup Γ₁) (hΓ₂ : IsPositiveAffineSemigroup Γ₂) :
    Nonempty (Γ₁ ≃+ Γ₂) ↔
      ∃ (k l : ℕ) (S : Matrix (Fin k) (Fin l) ℕ),
        IsSlackMatrixOf Γ₁ S ∧ IsSlackMatrixOf Γ₂ S := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨_, _, S, hS₁, hS₂⟩ ↦
    ⟨(hS₁.rowSemigroupAddEquiv hΓ₁).trans (hS₂.rowSemigroupAddEquiv hΓ₂).symm⟩⟩
  obtain ⟨S, hS⟩ := exists_isSlackMatrixOf hΓ₁
  exact ⟨_, _, S, hS, hS.of_addEquiv hΓ₁ hΓ₂ e⟩

/-- Genuine-carrier counterexample to the literal formula `(x, y) ↦ (x + y, x - y)` on
`ex22Semigroup`: at `(1, 0) ∈ ex22Semigroup`, `(1 + 0, 1 - 0) = (1, 1)` does not belong to
`rowSemigroup (ex33SlackMatrix.map Nat.cast)`. -/
theorem ex35_add_sub_notMem_rowSemigroup :
    realVecToEuclidean ![1, 0] ∈ ex22Semigroup ∧
      realVecToEuclidean
        ![realVecToEuclidean ![1, 0] 0 + realVecToEuclidean ![1, 0] 1,
          realVecToEuclidean ![1, 0] 0 - realVecToEuclidean ![1, 0] 1] ∉
        rowSemigroup (ex33SlackMatrix.map (Nat.cast : ℕ → ℤ)) := by
  refine ⟨ex22Semigroup_def ▸ AddSubmonoid.subset_closure (Or.inl rfl), fun hmem ↦ ?_⟩
  have hprop : ∀ u ∈ rowSemigroup (ex33SlackMatrix.map (Nat.cast : ℕ → ℤ)),
      u 0 = 0 ∨ 2 ≤ u 0 := fun u hu ↦ by
    rw [rowSemigroup_def] at hu
    refine AddSubmonoid.closure_induction (motive := fun w _ ↦ w 0 = 0 ∨ 2 ≤ w 0)
      (by rintro _ ⟨i, rfl⟩; fin_cases i
          · exact Or.inl (by simp [ex33SlackMatrix_apply])
          · exact Or.inr (by simp [ex33SlackMatrix_apply])
          · exact Or.inr (by simp [ex33SlackMatrix_apply]; norm_num))
      (Or.inl (by simp))
      (fun a b haM hbM ha hb ↦ by
        have ha0 := (mem_stdOrthantSemigroup_iff.mp
          (rowSemigroup_natCast_le_stdOrthantSemigroup ex33SlackMatrix
            (rowSemigroup_def _ ▸ haM))).2 0
        have hb0 := (mem_stdOrthantSemigroup_iff.mp
          (rowSemigroup_natCast_le_stdOrthantSemigroup ex33SlackMatrix
            (rowSemigroup_def _ ▸ hbM))).2 0
        rcases ha with ha1 | ha2
        · rcases hb with hb1 | hb2
          · exact Or.inl (by simp [ha1, hb1])
          · exact Or.inr (by simp; linarith)
        · exact Or.inr (by simp; linarith)) hu
  rcases hprop _ hmem with h0 | h2
  · simp at h0
  · simp at h2

/-- Repaired explicit coordinate isomorphism `(x, y) ↦ (2y, x - y)` from `ex22Semigroup` onto
`rowSemigroup (ex33SlackMatrix.map Nat.cast)`. -/
noncomputable def ex22RowAddEquiv :
    ex22Semigroup ≃+ rowSemigroup (ex33SlackMatrix.map (Nat.cast : ℕ → ℤ)) :=
  slackRowAddEquivOfGenerators isPositiveAffineSemigroup_ex22Semigroup
    isMinimalGeneratingFamily_ex22PrimalGen isMinimalGeneratingFamily_ex22DualGen
    ex33SlackMatrix_eq_inner

/-- `ex22RowAddEquiv` acts in coordinates by `(x, y) ↦ (2y, x - y)`. -/
theorem coe_ex22RowAddEquiv_apply (v : ex22Semigroup) :
    (ex22RowAddEquiv v : E (Fin 2)) = realVecToEuclidean ![2 * v.1 1, v.1 0 - v.1 1] := by
  ext j; fin_cases j
  · simp [ex22RowAddEquiv, ex22DualGen_def, PiLp.inner_apply, Fin.sum_univ_two]
  · simp [ex22RowAddEquiv, ex22DualGen_def, PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- Repaired lattice isomorphism `(x, y) ↦ (2y, x - y)` from `diffLattice ex22Semigroup` onto
`stdLattice 2` extending `ex22RowAddEquiv`. -/
noncomputable def ex22DiffLatticeAddEquiv :
    diffLattice ex22Semigroup ≃+ stdLattice 2 := by
  have hmem : ∀ v ∈ diffLattice ex22Semigroup, evalLinearMap ex22DualGen v ∈ stdLattice 2 :=
    fun v hv ↦ by
      rw [diffLattice_def] at hv
      refine AddSubgroup.closure_induction
        (p := fun w _ ↦ evalLinearMap ex22DualGen w ∈ stdLattice 2)
        (fun w hw ↦ rowLattice_le_stdLattice (ex33SlackMatrix.map (Nat.cast : ℕ → ℤ))
          (diffLattice_rowSemigroup _ ▸ AddSubgroup.subset_closure (ex22RowAddEquiv ⟨w, hw⟩).2))
        (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
        (fun _ _ ha ↦ by rw [map_neg]; exact neg_mem ha) hv
  let hom : diffLattice ex22Semigroup →+ stdLattice 2 :=
    { toFun := fun v ↦ ⟨evalLinearMap ex22DualGen v.1, hmem v.1 v.2⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp) }
  refine AddEquiv.ofBijective hom ⟨fun x y hxy ↦ Subtype.ext ?_, fun z ↦ ?_⟩
  · have hdiff : evalLinearMap ex22DualGen (x.1 - y.1) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
    have hsp : Submodule.span ℝ (Set.range ex22DualGen) = latticeSpan (diffLattice ex22Semigroup) :=
      by rw [span_range_eq_latticeSpan_of_closure_eq isMinimalGeneratingFamily_ex22DualGen.1,
           diffLattice_dualSemigroup isPositiveAffineSemigroup_ex22Semigroup,
           isPositiveAffineSemigroup_ex22Semigroup.1.2.latticeSpan_dualLattice]
    exact sub_eq_zero.mp <| eq_zero_of_evalLinearMap_eq_zero hsp
      (Submodule.subset_span (sub_mem x.2 y.2)) hdiff
  · obtain ⟨m, hm⟩ := z.2
    let w : E (Fin 2) := m 0 • (realVecToEuclidean ![3 / 2, 3 / 2] - realVecToEuclidean ![1, 1]) +
      m 1 • realVecToEuclidean ![1, 0]
    have hw : w ∈ diffLattice ex22Semigroup := by
      rw [ex22Semigroup_def, diffLattice_closure]
      exact add_mem (zsmul_mem (sub_mem (AddSubgroup.subset_closure (Or.inr (Or.inr rfl)))
        (AddSubgroup.subset_closure (Or.inr (Or.inl rfl)))) _)
        (zsmul_mem (AddSubgroup.subset_closure (Or.inl rfl)) _)
    refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
    change evalLinearMap ex22DualGen w = z.1
    rw [← hm]; ext j; fin_cases j <;>
      simp [w, ex22DualGen_def, PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- `ex22DiffLatticeAddEquiv` acts in coordinates by `(x, y) ↦ (2y, x - y)`. -/
theorem coe_ex22DiffLatticeAddEquiv_apply (v : diffLattice ex22Semigroup) :
    (ex22DiffLatticeAddEquiv v : E (Fin 2)) = realVecToEuclidean ![2 * v.1 1, v.1 0 - v.1 1] := by
  have h : (ex22DiffLatticeAddEquiv v : E (Fin 2)) = evalLinearMap ex22DualGen v.1 := rfl
  rw [h]; ext j; fin_cases j
  · simp [ex22DualGen_def, PiLp.inner_apply, Fin.sum_univ_two]
  · simp [ex22DualGen_def, PiLp.inner_apply, Fin.sum_univ_two]; ring

/-- The linear plane `3 * z 1 = 2 * z 2` in `ℝ³` as an additive submonoid. -/
def ex35PlaneSubmonoid : AddSubmonoid (E (Fin 3)) where
  carrier := {z | 3 * z 1 = 2 * z 2}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change 3 * (a + b) 1 = 2 * (a + b) 2
    change 3 * a 1 = 2 * a 2 at ha
    change 3 * b 1 = 2 * b 2 at hb
    rw [PiLp.add_apply, PiLp.add_apply]; linarith

/-- The column semigroup of `ex33SlackMatrix` equals `{z ∈ ℤ_+³ | 3 * z 1 = 2 * z 2}`. -/
theorem colSemigroup_ex33SlackMatrix_eq :
    colSemigroup (ex33SlackMatrix.map (Nat.cast : ℕ → ℤ)) =
      stdOrthantSemigroup 3 ⊓ ex35PlaneSubmonoid := by
  ext z; simp only [AddSubmonoid.mem_inf]
  refine ⟨fun hz ↦ ⟨colSemigroup_natCast_le_stdOrthantSemigroup _ hz, ?_⟩,
    fun ⟨hz_orth, hz_eq⟩ ↦ ?_⟩
  · rw [colSemigroup_def] at hz
    exact AddSubmonoid.closure_induction (motive := fun w _ ↦ 3 * w 1 = 2 * w 2)
      (by rintro _ ⟨j, rfl⟩; fin_cases j <;> norm_num [ex33SlackMatrix_apply, colVec_apply])
      (by simp) (fun a b _ _ ha hb ↦ by rw [PiLp.add_apply, PiLp.add_apply]; linarith) hz
  · change 3 * z 1 = 2 * z 2 at hz_eq
    rw [← mrange_natVecToEuclidean, AddMonoidHom.mem_mrange] at hz_orth
    obtain ⟨u, rfl⟩ := hz_orth
    simp only [natVecToEuclidean_apply] at hz_eq
    have hu_eq : 3 * u 1 = 2 * u 2 := by exact_mod_cast hz_eq
    have h2 : 2 ∣ u 1 := by omega
    obtain ⟨q, hq⟩ := h2
    have hq2 : u 2 = 3 * q := by omega
    rw [mem_colSemigroup_iff]
    refine ⟨![q, u 0], ?_⟩
    ext i; fin_cases i
    · simp [Fin.sum_univ_two, ex33SlackMatrix_apply]
    · simp [Fin.sum_univ_two, ex33SlackMatrix_apply, hq, mul_comm]
    · simp [Fin.sum_univ_two, ex33SlackMatrix_apply, hq2, mul_comm]

/-- Explicit coordinate isomorphism `(x, y) ↦ (x, x + y, 3(x + y)/2)` from
`dualSemigroup ex22Semigroup` onto `colSemigroup (ex33SlackMatrix.map Nat.cast)`. -/
noncomputable def ex22DualColAddEquiv :
    dualSemigroup ex22Semigroup ≃+ colSemigroup (ex33SlackMatrix.map (Nat.cast : ℕ → ℤ)) :=
  slackColAddEquivOfGenerators isMinimalGeneratingFamily_ex22PrimalGen
    isMinimalGeneratingFamily_ex22DualGen ex33SlackMatrix_eq_inner

/-- `ex22DualColAddEquiv` acts in coordinates by `(x, y) ↦ (x, x + y, 3(x + y)/2)`. -/
theorem coe_ex22DualColAddEquiv_apply (w : dualSemigroup ex22Semigroup) :
    (ex22DualColAddEquiv w : E (Fin 3)) =
      realVecToEuclidean ![w.1 0, w.1 0 + w.1 1, 3 * (w.1 0 + w.1 1) / 2] := by
  ext i; fin_cases i
  · simp [ex22DualColAddEquiv, ex22PrimalGen_def, PiLp.inner_apply, Fin.sum_univ_two]
  · simp [ex22DualColAddEquiv, ex22PrimalGen_def, PiLp.inner_apply, Fin.sum_univ_two]
  · simp [ex22DualColAddEquiv, ex22PrimalGen_def, PiLp.inner_apply, Fin.sum_univ_two]; ring

end SlackIsomorphism

end Papers.arxiv_2407_14764
