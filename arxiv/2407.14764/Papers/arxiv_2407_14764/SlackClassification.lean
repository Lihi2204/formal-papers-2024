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

public import Papers.arxiv_2407_14764.SlackEmbedding

import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Cone and Lattice Generating Conditions and Intrinsic Classification of Integer Slack Matrices

Row and column cone and lattice generating conditions, the intrinsic classification theorem for
integer slack matrices of positive affine semigroups, and the redundancy-erasure corollary under
standard Lean axioms:
- row/column cone and lattice generating conditions (`HasRowConeGenerating`,
  `HasColConeGenerating`, `HasRowLatticeGenerating`, `HasColLatticeGenerating`), equivalence of
  RCGC and CCGC (`hasRowConeGenerating_iff_hasColConeGenerating`), and necessity for slack matrices
  (`IsSlackMatrixOf.hasRowConeGenerating`, `IsSlackMatrixOf.hasColConeGenerating`,
  `IsSlackMatrixOf.hasRowLatticeGenerating`, `IsSlackMatrixOf.hasColLatticeGenerating`);
- intrinsic classification of nonnegative integer matrices that arise as slack matrices of positive
  affine semigroups (`exists_isSlackMatrixOf_iff`);
- extraction of minimal generating row and column submatrices
  (`exists_minimalGenerating_submatrix_indices`) and the succinct normalization / column-semigroup
  characterization after erasing redundant rows and columns
  (`isSlackMatrixOf_submatrix_iff_normalization_and_colSemigroup`).

## Main declarations

- `Papers.«arxiv-2407.14764».HasRowConeGenerating`,
  `Papers.«arxiv-2407.14764».HasColConeGenerating`,
  `Papers.«arxiv-2407.14764».HasRowLatticeGenerating`,
  `Papers.«arxiv-2407.14764».HasColLatticeGenerating`,
  `Papers.«arxiv-2407.14764».hasRowConeGenerating_iff_hasColConeGenerating`
- `Papers.«arxiv-2407.14764».IsSlackMatrixOf.hasRowConeGenerating`,
  `Papers.«arxiv-2407.14764».IsSlackMatrixOf.hasColConeGenerating`,
  `Papers.«arxiv-2407.14764».IsSlackMatrixOf.hasRowLatticeGenerating`,
  `Papers.«arxiv-2407.14764».IsSlackMatrixOf.hasColLatticeGenerating`
- `Papers.«arxiv-2407.14764».semigroupNormalization_rowSemigroup_eq_of_cone_and_lattice`,
  `Papers.«arxiv-2407.14764».exists_isSlackMatrixOf_iff`,
  `Papers.«arxiv-2407.14764».exists_minimalGenerating_submatrix_indices`,
  `Papers.«arxiv-2407.14764».isSlackMatrixOf_submatrix_iff_normalization_and_colSemigroup`

## Source correspondence

Corresponds to `arXiv:2407.14764` (`Integer_slack.tex`):
- Cone generating conditions (lines 257–261), `\label{lem:LGC}` (lines 263–279),
  `\label{thm:classification}` (lines 285–310), Observation 3.8 (lines 312–316), and Corollary 3.9
  (lines 320–322): `HasRowConeGenerating`, `HasColConeGenerating`, `HasRowLatticeGenerating`,
  `HasColLatticeGenerating`, `hasRowConeGenerating_iff_hasColConeGenerating`,
  `IsSlackMatrixOf.hasRowConeGenerating`, `IsSlackMatrixOf.hasColConeGenerating`,
  `IsSlackMatrixOf.hasRowLatticeGenerating`, `IsSlackMatrixOf.hasColLatticeGenerating`,
  `semigroupNormalization_rowSemigroup_eq_of_cone_and_lattice`, `exists_isSlackMatrixOf_iff`,
  `exists_minimalGenerating_submatrix_indices`,
  `isSlackMatrixOf_submatrix_iff_normalization_and_colSemigroup`.
-/

public section

namespace Papers.arxiv_2407_14764

open Function Matrix
open scoped InnerProductSpace
local notation "E" => EuclideanSpace ℝ

/-! ### 1. Row/Column Cone and Lattice Generating Conditions -/

section ConeAndLatticeGenerating
variable {n k l : ℕ}

/-- A nonnegative integer matrix `S` satisfies the *row cone generating condition* (RCGC) if
`K_S^{\mathrm{row}} = ℝ_+ˡ ∩ \mathrm{Row}(S)`. -/
def HasRowConeGenerating (S : Matrix (Fin k) (Fin l) ℕ) : Prop :=
  rowCone (S.map (Nat.cast : ℕ → ℤ)) =
    stdOrthantCone l ⊓ PointedCone.ofSubmodule (rowSpace (S.map (Nat.cast : ℕ → ℤ)))

lemma hasRowConeGenerating_def (S : Matrix (Fin k) (Fin l) ℕ) :
    HasRowConeGenerating S = (rowCone (S.map (Nat.cast : ℕ → ℤ)) =
      stdOrthantCone l ⊓ PointedCone.ofSubmodule (rowSpace (S.map (Nat.cast : ℕ → ℤ)))) := by rfl

@[grind =] theorem hasRowConeGenerating_iff {S : Matrix (Fin k) (Fin l) ℕ} :
    HasRowConeGenerating S ↔ rowCone (S.map (Nat.cast : ℕ → ℤ)) =
      stdOrthantCone l ⊓ PointedCone.ofSubmodule (rowSpace (S.map (Nat.cast : ℕ → ℤ))) := by rfl

/-- A nonnegative integer matrix `S` satisfies the *column cone generating condition* (CCGC) if
`K_S^{\mathrm{col}} = ℝ_+ᵏ ∩ \mathrm{Col}(S)`. -/
def HasColConeGenerating (S : Matrix (Fin k) (Fin l) ℕ) : Prop :=
  colCone (S.map (Nat.cast : ℕ → ℤ)) =
    stdOrthantCone k ⊓ PointedCone.ofSubmodule (colSpace (S.map (Nat.cast : ℕ → ℤ)))

lemma hasColConeGenerating_def (S : Matrix (Fin k) (Fin l) ℕ) :
    HasColConeGenerating S = (colCone (S.map (Nat.cast : ℕ → ℤ)) =
      stdOrthantCone k ⊓ PointedCone.ofSubmodule (colSpace (S.map (Nat.cast : ℕ → ℤ)))) := by rfl

@[grind =] theorem hasColConeGenerating_iff {S : Matrix (Fin k) (Fin l) ℕ} :
    HasColConeGenerating S ↔ colCone (S.map (Nat.cast : ℕ → ℤ)) =
      stdOrthantCone k ⊓ PointedCone.ofSubmodule (colSpace (S.map (Nat.cast : ℕ → ℤ))) := by rfl

@[simp] theorem hasRowConeGenerating_transpose (S : Matrix (Fin k) (Fin l) ℕ) :
    HasRowConeGenerating Sᵀ ↔ HasColConeGenerating S := by
  have htr : Sᵀ.map (Nat.cast : ℕ → ℤ) = (S.map (Nat.cast : ℕ → ℤ))ᵀ := rfl
  rw [hasRowConeGenerating_iff, hasColConeGenerating_iff, htr, rowCone_transpose,
    rowSpace_transpose]

/-- A nonnegative integer matrix `S` satisfies the *row lattice generating condition* (RLGC) if
`Λ_S^{\mathrm{row}} = ℤˡ ∩ \mathrm{Row}(S)`. -/
def HasRowLatticeGenerating (S : Matrix (Fin k) (Fin l) ℕ) : Prop :=
  rowLattice (S.map (Nat.cast : ℕ → ℤ)) =
    stdLattice l ⊓ (rowSpace (S.map (Nat.cast : ℕ → ℤ))).toAddSubgroup

lemma hasRowLatticeGenerating_def (S : Matrix (Fin k) (Fin l) ℕ) :
    HasRowLatticeGenerating S = (rowLattice (S.map (Nat.cast : ℕ → ℤ)) =
      stdLattice l ⊓ (rowSpace (S.map (Nat.cast : ℕ → ℤ))).toAddSubgroup) := by rfl

@[grind =] theorem hasRowLatticeGenerating_iff {S : Matrix (Fin k) (Fin l) ℕ} :
    HasRowLatticeGenerating S ↔ rowLattice (S.map (Nat.cast : ℕ → ℤ)) =
      stdLattice l ⊓ (rowSpace (S.map (Nat.cast : ℕ → ℤ))).toAddSubgroup := by rfl

/-- A nonnegative integer matrix `S` satisfies the *column lattice generating condition* (CLGC) if
`Λ_S^{\mathrm{col}} = ℤᵏ ∩ \mathrm{Col}(S)`. -/
def HasColLatticeGenerating (S : Matrix (Fin k) (Fin l) ℕ) : Prop :=
  colLattice (S.map (Nat.cast : ℕ → ℤ)) =
    stdLattice k ⊓ (colSpace (S.map (Nat.cast : ℕ → ℤ))).toAddSubgroup

lemma hasColLatticeGenerating_def (S : Matrix (Fin k) (Fin l) ℕ) :
    HasColLatticeGenerating S = (colLattice (S.map (Nat.cast : ℕ → ℤ)) =
      stdLattice k ⊓ (colSpace (S.map (Nat.cast : ℕ → ℤ))).toAddSubgroup) := by rfl

@[grind =] theorem hasColLatticeGenerating_iff {S : Matrix (Fin k) (Fin l) ℕ} :
    HasColLatticeGenerating S ↔ colLattice (S.map (Nat.cast : ℕ → ℤ)) =
      stdLattice k ⊓ (colSpace (S.map (Nat.cast : ℕ → ℤ))).toAddSubgroup := by rfl

@[simp] theorem hasRowLatticeGenerating_transpose (S : Matrix (Fin k) (Fin l) ℕ) :
    HasRowLatticeGenerating Sᵀ ↔ HasColLatticeGenerating S := by
  have htr : Sᵀ.map (Nat.cast : ℕ → ℤ) = (S.map (Nat.cast : ℕ → ℤ))ᵀ := rfl
  rw [hasRowLatticeGenerating_iff, hasColLatticeGenerating_iff, htr, rowLattice_transpose,
    rowSpace_transpose]

private lemma rowCone_natCast_le (S : Matrix (Fin k) (Fin l) ℕ) :
    rowCone (S.map (Nat.cast : ℕ → ℤ)) ≤
      stdOrthantCone l ⊓ PointedCone.ofSubmodule (rowSpace (S.map (Nat.cast : ℕ → ℤ))) := by
  rw [rowCone_def]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨mem_stdOrthantCone_iff.mpr fun j ↦ by simp,
    rowSpace_def _ ▸ Submodule.subset_span (Set.mem_range_self i)⟩

private lemma rowLattice_le_inf (M : Matrix (Fin k) (Fin l) ℤ) :
    rowLattice M ≤ stdLattice l ⊓ (rowSpace M).toAddSubgroup :=
  le_inf (rowLattice_le_stdLattice M)
    (rowLattice_def M ▸ rowSpace_def M ▸
      (AddSubgroup.closure_le (Submodule.span ℝ (Set.range (rowVec M))).toAddSubgroup).mpr
        Submodule.subset_span)

private lemma hasColConeGenerating_of_hasRowConeGenerating {S : Matrix (Fin k) (Fin l) ℕ}
    (hRC : HasRowConeGenerating S) : HasColConeGenerating S := by
  classical
  let M := S.map (Nat.cast : ℕ → ℤ)
  have htr : Sᵀ.map (Nat.cast : ℕ → ℤ) = Mᵀ := rfl
  rw [hasColConeGenerating_iff]
  refine le_antisymm (by simpa [htr, M] using rowCone_natCast_le Sᵀ) fun y hy ↦ ?_
  obtain ⟨hy_orth, hy_sp⟩ : y ∈ stdOrthantCone k ∧ y ∈ colSpace M := hy
  let W := colSpace M
  let colW : Fin l → W := fun j ↦
    ⟨colVec M j, show colVec M j ∈ colSpace M by
      rw [colSpace_def M]; exact Submodule.subset_span (Set.mem_range_self j)⟩
  let C : PointedCone ℝ W := PointedCone.hull ℝ (Set.range colW)
  have hCFG : C.FG := ⟨Finset.univ.image colW, by simp [C]⟩
  have hyW : (⟨y, hy_sp⟩ : W) ∈ C := by
    rw [← hCFG.cone_dual_dual_flip_id]
    intro φ hφ
    let uW : W := (rieszEquiv W).symm φ
    let u : E (Fin k) := uW.1
    have hφ_eq : ∀ w : W, φ w = ⟪u, w.1⟫_ℝ := fun w ↦ by
      have h : ⟪uW, w⟫_ℝ = φ w := by
        change rieszEquiv W ((rieszEquiv W).symm φ) w = φ w; simp
      exact h.symm
    let x : E (Fin l) := ∑ i : Fin k, u i • rowVec M i
    have hx_orth : x ∈ stdOrthantCone l := mem_stdOrthantCone_iff.mpr fun j ↦ by
      have hcol : x j = φ (colW j) := by
        rw [hφ_eq (colW j), PiLp.inner_apply]
        simp [x, colW, mul_comm]
      rw [hcol]
      exact hφ (PointedCone.subset_hull (Set.mem_range_self j))
    have hx_sp : x ∈ rowSpace M := (mem_rowSpace_iff M).mpr ⟨u, rfl⟩
    have hx_cone : x ∈ rowCone M := by
      have hmem : x ∈ stdOrthantCone l ⊓ PointedCone.ofSubmodule (rowSpace M) := ⟨hx_orth, hx_sp⟩
      rwa [← hasRowConeGenerating_iff.mp hRC] at hmem
    obtain ⟨c, hc, hxc⟩ := (mem_rowCone_iff M).mp hx_cone
    obtain ⟨d, hyd⟩ := (mem_colSpace_iff M).mp hy_sp
    have hbil : φ ⟨y, hy_sp⟩ = ∑ i : Fin k, c i * y i := by
      calc
        φ ⟨y, hy_sp⟩ = ⟪u, y⟫_ℝ := hφ_eq ⟨y, hy_sp⟩
        _ = ∑ i : Fin k, u i * y i := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ = ∑ j : Fin l, d j * x j := by
          simp only [hyd, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
            colVec_apply, smul_eq_mul, Finset.mul_sum, rowVec_apply, x]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin k, c i * y i := by
          simp only [hxc, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
            rowVec_apply, smul_eq_mul, Finset.mul_sum, hyd, colVec_apply]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    change 0 ≤ φ ⟨y, hy_sp⟩
    rw [hbil]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc i) (mem_stdOrthantCone_iff.mp hy_orth i)
  have hmap : PointedCone.map W.subtype C ≤ colCone M := by
    dsimp only [C]
    rw [PointedCone.map, PointedCone.hull, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact colCone_def M ▸ PointedCone.subset_hull (Set.mem_range_self j)
  exact hmap ⟨⟨y, hy_sp⟩, hyW, rfl⟩

/-- **Equivalence of row and column cone generating conditions**: for every nonnegative integer
matrix `S`, `HasRowConeGenerating S ↔ HasColConeGenerating S`. -/
theorem hasRowConeGenerating_iff_hasColConeGenerating (S : Matrix (Fin k) (Fin l) ℕ) :
    HasRowConeGenerating S ↔ HasColConeGenerating S :=
  ⟨hasColConeGenerating_of_hasRowConeGenerating, fun hCC ↦ by
    have htr := hasColConeGenerating_of_hasRowConeGenerating
      ((hasRowConeGenerating_transpose S).mpr hCC)
    rwa [← hasRowConeGenerating_transpose, transpose_transpose] at htr⟩

private def HasGeneratingSlackFactorization (Γ : AddSubmonoid (E (Fin n)))
    (S : Matrix (Fin k) (Fin l) ℕ) : Prop :=
  ∃ (a : Fin k → E (Fin n)) (b : Fin l → E (Fin n)),
    AddSubmonoid.closure (Set.range a) = Γ ∧
    AddSubmonoid.closure (Set.range b) = dualSemigroup Γ ∧
    ∀ i j, ((S i j : ℕ) : ℝ) = ⟪a i, b j⟫_ℝ

private lemma IsSlackMatrixOf.hasGeneratingSlackFactorization {Γ : AddSubmonoid (E (Fin n))}
    {S : Matrix (Fin k) (Fin l) ℕ} (hS : IsSlackMatrixOf Γ S) :
    HasGeneratingSlackFactorization Γ S :=
  let ⟨a, b, ha, hb, hentry⟩ := isSlackMatrixOf_iff.mp hS
  ⟨a, b, ha.1, hb.1, hentry⟩

private lemma hasRowConeGenerating_of_generating {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ}
    (hS : HasGeneratingSlackFactorization Γ S) : HasRowConeGenerating S := by
  obtain ⟨a, b, ha, hb, hentry⟩ := hS
  let M := S.map (Nat.cast : ℕ → ℤ)
  rw [hasRowConeGenerating_iff]
  refine le_antisymm (rowCone_natCast_le S) fun x ⟨hx_orth, hx_sp⟩ ↦ ?_
  obtain ⟨c, rfl⟩ := (mem_rowSpace_iff M).mp hx_sp
  let u : E (Fin n) := ∑ i, c i • a i
  have hu_sp : u ∈ latticeSpan (diffLattice (dualSemigroup Γ)) := by
    rw [diffLattice_dualSemigroup hΓ, hΓ.1.2.latticeSpan_dualLattice,
      ← span_range_eq_latticeSpan_of_closure_eq ha]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hub : ∀ j, ⟪u, b j⟫_ℝ = (∑ i, c i • rowVec M i) j := fun j ↦ by
    simp [u, M, sum_inner, inner_smul_left, ← hentry _ j]
  have hu_dual : u ∈ dualCone (dualSemigroup Γ) := by
    rw [mem_dualCone_iff]
    refine ⟨hu_sp, fun y hy ↦ ?_⟩
    rw [← hb, realCone_closure] at hy
    exact mem_ambientDualCone_hull_iff.mpr
      (by
        rintro _ ⟨j, rfl⟩; rw [real_inner_comm, hub j]
        exact mem_stdOrthantCone_iff.mp hx_orth j) y hy
  rw [← realCone_dualSemigroup hΓ.dualSemigroup, dualSemigroup_dualSemigroup hΓ,
    realCone_semigroupNormalization, ← ha, mem_realCone_closure_range_iff] at hu_dual
  obtain ⟨c', hc', hu_eq⟩ := hu_dual
  refine (mem_rowCone_iff M).mpr ⟨c', hc', ?_⟩
  ext j; rw [← hub j, hu_eq]; simp [M, sum_inner, inner_smul_left, ← hentry _ j]

/-- Every slack matrix of a positive affine semigroup satisfies `HasRowConeGenerating`. -/
theorem IsSlackMatrixOf.hasRowConeGenerating {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ}
    (hS : IsSlackMatrixOf Γ S) : HasRowConeGenerating S :=
  hasRowConeGenerating_of_generating hΓ hS.hasGeneratingSlackFactorization

/-- Every slack matrix of a positive affine semigroup satisfies `HasColConeGenerating`. -/
theorem IsSlackMatrixOf.hasColConeGenerating {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ}
    (hS : IsSlackMatrixOf Γ S) : HasColConeGenerating S :=
  (hasRowConeGenerating_iff_hasColConeGenerating S).mp (hS.hasRowConeGenerating hΓ)

private lemma exists_zsmul_of_mem_closure_range {m : ℕ} (v : Fin m → E (Fin n)) {u : E (Fin n)}
    (hu : u ∈ AddSubgroup.closure (Set.range v)) : ∃ c : Fin m → ℤ, u = ∑ i, c i • v i :=
  AddSubgroup.closure_induction (p := fun w _ ↦ ∃ c : Fin m → ℤ, w = ∑ i, c i • v i)
    (by rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i 1, by simp [Pi.single_apply]⟩) ⟨0, by simp⟩
    (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by
      rw [h₁, h₂, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (add_zsmul _ _ _).symm⟩)
    (fun _ _ ⟨c, hc⟩ ↦ ⟨-c, by
      rw [hc, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (neg_zsmul _ _).symm⟩) hu

private lemma hasRowLatticeGenerating_of_generating {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ}
    (hS : HasGeneratingSlackFactorization Γ S) : HasRowLatticeGenerating S := by
  obtain ⟨a, b, ha, hb, hentry⟩ := hS
  let M := S.map (Nat.cast : ℕ → ℤ)
  rw [hasRowLatticeGenerating_iff]
  refine le_antisymm (rowLattice_le_inf M) fun x ⟨⟨z, hz⟩, hx_sp⟩ ↦ ?_
  obtain ⟨c, hxc⟩ := (mem_rowSpace_iff M).mp hx_sp
  let u : E (Fin n) := ∑ i, c i • a i
  have hub : ∀ j, ⟪u, b j⟫_ℝ = (z j : ℝ) := fun j ↦ by
    have hxj : x j = (z j : ℝ) := by rw [← hz]; simp
    rw [← hxj, hxc]; simp [u, M, sum_inner, inner_smul_left, ← hentry _ j]
  have hu_sp : u ∈ latticeSpan (diffLattice (dualSemigroup Γ)) := by
    rw [diffLattice_dualSemigroup hΓ, hΓ.1.2.latticeSpan_dualLattice,
      ← span_range_eq_latticeSpan_of_closure_eq ha]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hu_dlat : u ∈ dualLattice (diffLattice (dualSemigroup Γ)) := by
    refine mem_dualLattice_iff.mpr ⟨hu_sp, fun v hv ↦ ?_⟩
    rw [← hb, diffLattice_closure] at hv
    exact AddSubgroup.closure_induction (p := fun w _ ↦ ∃ m : ℤ, ⟪u, w⟫_ℝ = (m : ℝ))
      (by rintro _ ⟨j, rfl⟩; exact ⟨z j, hub j⟩) ⟨0, by simp⟩
      (fun _ _ _ _ ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ ↦ ⟨m₁ + m₂, by rw [inner_add_right, h₁, h₂, Int.cast_add]⟩)
      (fun _ _ ⟨m, hm⟩ ↦ ⟨-m, by rw [inner_neg_right, hm, Int.cast_neg]⟩) hv
  rw [diffLattice_dualSemigroup hΓ, hΓ.1.2.dualLattice_dualLattice, ← ha,
    diffLattice_closure] at hu_dlat
  obtain ⟨m, hu_eq⟩ := exists_zsmul_of_mem_closure_range a hu_dlat
  refine (mem_rowLattice_iff M).mpr ⟨m, ?_⟩
  ext j; have hxj : x j = (z j : ℝ) := by rw [← hz]; simp
  rw [hxj, ← hub j, hu_eq]
  simp [M, sum_inner, inner_smul_left, ← Int.cast_smul_eq_zsmul ℝ, ← hentry _ j]

private lemma hasColLatticeGenerating_of_generating {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ}
    (hS : HasGeneratingSlackFactorization Γ S) : HasColLatticeGenerating S := by
  obtain ⟨a, b, ha, hb, hentry⟩ := hS
  let M := S.map (Nat.cast : ℕ → ℤ)
  have htr : Mᵀ = Sᵀ.map (Nat.cast : ℕ → ℤ) := rfl
  rw [hasColLatticeGenerating_iff]
  refine le_antisymm (by simpa [← htr] using rowLattice_le_inf Mᵀ) fun y ⟨⟨z, hz⟩, hy_sp⟩ ↦ ?_
  obtain ⟨d, hyd⟩ := (mem_colSpace_iff M).mp hy_sp
  let w : E (Fin n) := ∑ j, d j • b j
  have hwa : ∀ i, ⟪w, a i⟫_ℝ = (z i : ℝ) := fun i ↦ by
    have hyi : y i = (z i : ℝ) := by rw [← hz]; simp
    rw [← hyi, hyd, real_inner_comm]; simp [w, M, inner_sum, inner_smul_right, ← hentry i _]
  have hw_sp : w ∈ latticeSpan (diffLattice Γ) := by
    rw [← hΓ.1.2.latticeSpan_dualLattice, ← diffLattice_dualSemigroup hΓ,
      ← span_range_eq_latticeSpan_of_closure_eq hb]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have hw_dlat : w ∈ dualLattice (diffLattice Γ) := by
    refine mem_dualLattice_iff.mpr ⟨hw_sp, fun v hv ↦ ?_⟩
    rw [← ha, diffLattice_closure] at hv
    exact AddSubgroup.closure_induction (p := fun u _ ↦ ∃ m : ℤ, ⟪w, u⟫_ℝ = (m : ℝ))
      (by rintro _ ⟨i, rfl⟩; exact ⟨z i, hwa i⟩) ⟨0, by simp⟩
      (fun _ _ _ _ ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ ↦ ⟨m₁ + m₂, by rw [inner_add_right, h₁, h₂, Int.cast_add]⟩)
      (fun _ _ ⟨m, hm⟩ ↦ ⟨-m, by rw [inner_neg_right, hm, Int.cast_neg]⟩) hv
  rw [← diffLattice_dualSemigroup hΓ, ← hb, diffLattice_closure] at hw_dlat
  obtain ⟨m, hw_eq⟩ := exists_zsmul_of_mem_closure_range b hw_dlat
  refine (mem_colLattice_iff M).mpr ⟨m, ?_⟩
  ext i; have hyi : y i = (z i : ℝ) := by rw [← hz]; simp
  rw [hyi, ← hwa i, hw_eq, real_inner_comm]
  simp [M, inner_sum, inner_smul_right, ← Int.cast_smul_eq_zsmul ℝ, ← hentry i _]

/-- **Row lattice generating condition for slack matrices**: if `S` is a slack matrix of a positive
affine semigroup `Γ`, then `rowLattice (S.map Nat.cast) = stdLattice l ⊓ rowSpace`. -/
theorem IsSlackMatrixOf.hasRowLatticeGenerating {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ}
    (hS : IsSlackMatrixOf Γ S) : HasRowLatticeGenerating S :=
  hasRowLatticeGenerating_of_generating hΓ hS.hasGeneratingSlackFactorization

/-- **Column lattice generating condition for slack matrices**: if `S` is a slack matrix of a
positive affine semigroup `Γ`, then `colLattice (S.map Nat.cast) = stdLattice k ⊓ colSpace`. -/
theorem IsSlackMatrixOf.hasColLatticeGenerating {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ}
    (hS : IsSlackMatrixOf Γ S) : HasColLatticeGenerating S :=
  hasColLatticeGenerating_of_generating hΓ hS.hasGeneratingSlackFactorization

end ConeAndLatticeGenerating

/-! ### 2. Intrinsic Classification of Integer Slack Matrices and Redundancy Erasure -/

section SlackMatrixClassification
variable {k l : ℕ}

/-- When `HasRowConeGenerating S` and `HasRowLatticeGenerating S` hold, the Gordan normalization of
`rowSemigroup (S.map Nat.cast)` equals `stdOrthantSemigroup l ⊓ rowSpace`. -/
theorem semigroupNormalization_rowSemigroup_eq_of_cone_and_lattice {S : Matrix (Fin k) (Fin l) ℕ}
    (hRC : HasRowConeGenerating S) (hRL : HasRowLatticeGenerating S) :
    semigroupNormalization (rowSemigroup (S.map (Nat.cast : ℕ → ℤ))) =
      stdOrthantSemigroup l ⊓ (rowSpace (S.map (Nat.cast : ℕ → ℤ))).toAddSubmonoid := by
  ext x
  rw [mem_semigroupNormalization_iff, diffLattice_rowSemigroup, realCone_rowSemigroup,
    hasRowLatticeGenerating_iff.mp hRL, hasRowConeGenerating_iff.mp hRC, AddSubmonoid.mem_inf,
    mem_stdOrthantSemigroup_iff]
  refine ⟨fun ⟨⟨hxL, hxW⟩, ⟨hxC, _⟩⟩ ↦ ⟨⟨hxL, mem_stdOrthantCone_iff.mp hxC⟩, hxW⟩,
    fun ⟨⟨hxL, hxC⟩, hxW⟩ ↦ ⟨⟨hxL, hxW⟩, ⟨mem_stdOrthantCone_iff.mpr hxC, hxW⟩⟩⟩

private lemma colSemigroup_eq_of_generating {n : ℕ} {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S : Matrix (Fin k) (Fin l) ℕ}
    (hS : HasGeneratingSlackFactorization Γ S) :
    colSemigroup (S.map (Nat.cast : ℕ → ℤ)) =
      stdOrthantSemigroup k ⊓ (colSpace (S.map (Nat.cast : ℕ → ℤ))).toAddSubmonoid := by
  let M := S.map (Nat.cast : ℕ → ℤ)
  have hCL := hasColLatticeGenerating_of_generating hΓ hS
  obtain ⟨a, b, ha, hb, hentry⟩ := hS
  refine le_antisymm
    (le_inf (colSemigroup_natCast_le_stdOrthantSemigroup S)
      (by
        rw [colSemigroup_def M, colSpace_def M, AddSubmonoid.closure_le]
        exact Submodule.subset_span))
    fun z hz ↦ ?_
  obtain ⟨hz_orth, hz_sp⟩ := hz
  obtain ⟨hz_lat, hz_nn⟩ := mem_stdOrthantSemigroup_iff.mp hz_orth
  have hz_clat : z ∈ colLattice M := by
    rw [hasColLatticeGenerating_iff.mp hCL]; exact ⟨hz_lat, hz_sp⟩
  obtain ⟨m, rfl⟩ := (mem_colLattice_iff M).mp hz_clat
  let w : E (Fin n) := ∑ j, m j • b j
  have hw_lat : w ∈ dualLattice (diffLattice Γ) := sum_mem fun j _ ↦ zsmul_mem
    (mem_dualSemigroup_iff.mp (hb ▸ AddSubmonoid.subset_closure (Set.mem_range_self j))).1 _
  have haw : ∀ i, ⟪a i, w⟫_ℝ = (∑ j, m j • colVec M j) i := fun i ↦ by
    simp [w, M, inner_sum, inner_smul_right, ← Int.cast_smul_eq_zsmul ℝ, ← hentry i _]
  have hw_dual : w ∈ dualSemigroup Γ := mem_dualSemigroup_iff_forall_mem.mpr ⟨hw_lat, fun x hx ↦ by
    rw [← ha] at hx
    exact AddSubmonoid.closure_induction (motive := fun u _ ↦ 0 ≤ ⟪u, w⟫_ℝ)
      (by rintro _ ⟨i, rfl⟩; rw [haw i]; exact hz_nn i) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left]; exact add_nonneg h₁ h₂) hx⟩
  have hmem : evalLinearMap a w ∈ colSemigroup M := by
    rw [← hb] at hw_dual
    refine AddSubmonoid.closure_induction (motive := fun z _ ↦ evalLinearMap a z ∈ colSemigroup M)
      (by
        rintro _ ⟨j, rfl⟩
        have hgb : evalLinearMap a (b j) = colVec M j := by
          ext i; simp [M, real_inner_comm, hentry i j]
        rw [hgb, colSemigroup_def]; exact AddSubmonoid.subset_closure (Set.mem_range_self j))
      (by rw [map_zero]; exact zero_mem _)
      (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv) hw_dual
  have heq : evalLinearMap a w = ∑ j, m j • colVec M j := by
    ext i; rw [evalLinearMap_apply, real_inner_comm, haw i]
  exact heq ▸ hmem

private lemma exists_dualEquiv_of_colSemigroup_eq {S : Matrix (Fin k) (Fin l) ℕ}
    (hColEq : colSemigroup (S.map (Nat.cast : ℕ → ℤ)) =
      stdOrthantSemigroup k ⊓ (colSpace (S.map (Nat.cast : ℕ → ℤ))).toAddSubmonoid) :
    ∃ (b : Fin l → E (Fin l))
      (hb : ∀ j, b j ∈ dualSemigroup (rowSemigroup (S.map (Nat.cast : ℕ → ℤ))))
      (e : dualSemigroup (rowSemigroup (S.map (Nat.cast : ℕ → ℤ))) ≃+
        colSemigroup (S.map (Nat.cast : ℕ → ℤ))),
      (∀ i j, ((S i j : ℕ) : ℝ) = ⟪rowVec (S.map (Nat.cast : ℕ → ℤ)) i, b j⟫_ℝ) ∧
      ∀ j, (e ⟨b j, hb j⟩ : E (Fin k)) = colVec (S.map (Nat.cast : ℕ → ℤ)) j := by
  let M := S.map (Nat.cast : ℕ → ℤ)
  let Γ := rowSemigroup M
  let W := rowSpace M
  let φ (j : Fin l) : Module.Dual ℝ W :=
    { toFun := fun w ↦ (w : E (Fin l)) j
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  let bW (j : Fin l) : W := (rieszEquiv W).symm (φ j)
  let b (j : Fin l) : E (Fin l) := (bW j).1
  have hb_inner : ∀ {x : E (Fin l)}, x ∈ W → ∀ j : Fin l, ⟪x, b j⟫_ℝ = x j :=
    fun {x} hx j ↦ by
      have h : ⟪bW j, (⟨x, hx⟩ : W)⟫_ℝ = φ j ⟨x, hx⟩ := by
        change rieszEquiv W ((rieszEquiv W).symm (φ j)) ⟨x, hx⟩ = φ j ⟨x, hx⟩; simp
      exact (real_inner_comm _ _).trans h
  have hrowW : ∀ i, rowVec M i ∈ W := fun i ↦ by
    change rowVec M i ∈ rowSpace M
    rw [rowSpace_def M]; exact Submodule.subset_span (Set.mem_range_self i)
  have hentry : ∀ i j, ((S i j : ℕ) : ℝ) = ⟪rowVec M i, b j⟫_ℝ := fun i j ↦ by
    rw [hb_inner (hrowW i) j]; simp [M]
  have hspanW : latticeSpan (diffLattice Γ) = W := by
    rw [diffLattice_rowSemigroup, latticeSpan_rowLattice]
  have hb : ∀ j, b j ∈ dualSemigroup Γ := fun j ↦ by
    rw [mem_dualSemigroup_iff_forall_mem]
    refine ⟨mem_dualLattice_iff.mpr ⟨hspanW ▸ (bW j).2, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
    · rw [diffLattice_rowSemigroup] at hx
      obtain ⟨z, hz⟩ := rowLattice_le_stdLattice M hx
      refine ⟨z j, ?_⟩
      rw [real_inner_comm, hb_inner (rowLattice_le_inf M hx).2 j, ← hz, intVecToEuclidean_apply]
    · have hxW : x ∈ W := (rowLattice_le_inf M (diffLattice_rowSemigroup M ▸
        AddSubgroup.subset_closure hx)).2
      rw [hb_inner hxW j]
      exact (mem_stdOrthantSemigroup_iff.mp
        (rowSemigroup_natCast_le_stdOrthantSemigroup S hx)).2 j
  have hψ_mem : ∀ y ∈ dualSemigroup Γ, evalLinearMap (rowVec M) y ∈ colSemigroup M :=
    fun y hy ↦ by
      rw [hColEq]
      refine ⟨?_, (mem_colSpace_iff M).mpr ⟨fun j ↦ y j, ?_⟩⟩
      · rw [← mrange_natVecToEuclidean]
        refine ⟨fun i ↦ ⌊⟪rowVec M i, y⟫_ℝ⌋₊, ?_⟩
        ext i
        have hrowΓ : rowVec M i ∈ Γ := by
          change rowVec M i ∈ rowSemigroup M
          rw [rowSemigroup_def M]; exact AddSubmonoid.subset_closure (Set.mem_range_self i)
        rw [natVecToEuclidean_apply, coe_natFloor_inner_dualSemigroup ⟨y, hy⟩ ⟨rowVec M i, hrowΓ⟩,
          evalLinearMap_apply, real_inner_comm]
      · ext i
        rw [evalLinearMap_apply, PiLp.inner_apply]
        simp only [rowVec_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
          Pi.smul_apply, colVec_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hψ_b : ∀ j, evalLinearMap (rowVec M) (b j) = colVec M j := fun j ↦ by
    ext i; rw [evalLinearMap_apply, real_inner_comm, ← hentry i j]; simp [M]
  let hom : dualSemigroup Γ →+ colSemigroup M :=
    { toFun := fun y ↦ ⟨evalLinearMap (rowVec M) y.1, hψ_mem y.1 y.2⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun _ _ ↦ Subtype.ext (by simp) }
  refine ⟨b, hb, AddEquiv.ofBijective hom ⟨fun x y hxy ↦ Subtype.ext ?_, fun z ↦ ?_⟩,
    hentry, fun j ↦ hψ_b j⟩
  · have hdiff : evalLinearMap (rowVec M) (x.1 - y.1) = 0 := by
      rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hxy
    exact sub_eq_zero.mp <| eq_zero_of_evalLinearMap_eq_zero
      (span_range_eq_latticeSpan_of_closure_eq (rowSemigroup_def M).symm)
      (sub_mem (mem_dualSemigroup_iff.mp x.2).1.1 (mem_dualSemigroup_iff.mp y.2).1.1) hdiff
  · obtain ⟨c, hc⟩ := (mem_colSemigroup_iff M).mp z.2
    refine ⟨⟨∑ j, c j • b j, sum_mem fun j _ ↦ nsmul_mem (hb j) (c j)⟩, Subtype.ext ?_⟩
    change evalLinearMap (rowVec M) (∑ j, c j • b j) = z.1
    rw [map_sum, hc]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_nsmul, hψ_b j]

/-- **Intrinsic classification of integer slack matrices**: a nonnegative integer matrix
`S : Matrix (Fin k) (Fin l) ℕ` is a slack matrix of some positive affine semigroup if and only if
(1) `S` satisfies the row cone and row lattice generating conditions and its rows form a minimal
generating family of `rowSemigroup (S.map Nat.cast)`, and (2) its columns form a minimal generating
family of `stdOrthantSemigroup k ⊓ colSpace (S.map Nat.cast)`. -/
theorem exists_isSlackMatrixOf_iff (S : Matrix (Fin k) (Fin l) ℕ) :
    (∃ (d : ℕ) (Γ : AddSubmonoid (E (Fin d))),
      IsPositiveAffineSemigroup Γ ∧ IsSlackMatrixOf Γ S) ↔
      (HasRowConeGenerating S ∧ HasRowLatticeGenerating S ∧
        IsMinimalGeneratingFamily (rowSemigroup (S.map (Nat.cast : ℕ → ℤ)))
          (rowVec (S.map (Nat.cast : ℕ → ℤ)))) ∧
      IsMinimalGeneratingFamily
        (stdOrthantSemigroup k ⊓ (colSpace (S.map (Nat.cast : ℕ → ℤ))).toAddSubmonoid)
        (colVec (S.map (Nat.cast : ℕ → ℤ))) := by
  let M := S.map (Nat.cast : ℕ → ℤ)
  refine ⟨?_, ?_⟩
  · rintro ⟨d, Γ, hΓ, hS⟩
    have hColEq := colSemigroup_eq_of_generating hΓ hS.hasGeneratingSlackFactorization
    have hRC := hS.hasRowConeGenerating hΓ
    have hRL := hS.hasRowLatticeGenerating hΓ
    obtain ⟨a, b, ha, hb, hentry⟩ := isSlackMatrixOf_iff.mp hS
    have hRowMin : IsMinimalGeneratingFamily (rowSemigroup M) (rowVec M) := by
      have h := isMinimalGeneratingFamily_map_addEquiv hΓ
        (isPositiveAffineSemigroup_rowSemigroup_natCast S)
        (slackRowAddEquivOfGenerators hΓ ha hb hentry) ha
      simpa only [slackRowAddEquivOfGenerators_generator hΓ ha hb hentry] using h
    have hColMin : IsMinimalGeneratingFamily (colSemigroup M) (colVec M) := by
      have h := isMinimalGeneratingFamily_map_addEquiv hΓ.dualSemigroup
        (isPositiveAffineSemigroup_colSemigroup_natCast S)
        (slackColAddEquivOfGenerators ha hb hentry) hb
      simpa only [slackColAddEquivOfGenerators_generator ha hb hentry] using h
    exact ⟨⟨hRC, hRL, hRowMin⟩, hColEq ▸ hColMin⟩
  · rintro ⟨⟨-, -, hRowMin⟩, hColMin⟩
    have hColEq : colSemigroup M = stdOrthantSemigroup k ⊓ (colSpace M).toAddSubmonoid :=
      colSemigroup_def M ▸ hColMin.1
    obtain ⟨b, hb, e, hentry, heb⟩ := exists_dualEquiv_of_colSemigroup_eq hColEq
    have hΓ := isPositiveAffineSemigroup_rowSemigroup_natCast S
    have hb_min : IsMinimalGeneratingFamily (dualSemigroup (rowSemigroup M)) b := by
      have h := isMinimalGeneratingFamily_map_addEquiv
        (isPositiveAffineSemigroup_colSemigroup_natCast S) hΓ.dualSemigroup e.symm
        (hColEq.symm ▸ hColMin)
      have heq : (fun j ↦ (e.symm ⟨colVec M j, colSemigroup_def M ▸
          AddSubmonoid.subset_closure (Set.mem_range_self j)⟩ : E (Fin l))) = b :=
        funext fun j ↦ by
          have hsub : (⟨colVec M j, colSemigroup_def M ▸
              AddSubmonoid.subset_closure (Set.mem_range_self j)⟩ : colSemigroup M) =
              e ⟨b j, hb j⟩ := Subtype.ext (heb j).symm
          rw [hsub, e.symm_apply_apply]
      rwa [heq] at h
    exact ⟨l, rowSemigroup M, hΓ, isSlackMatrixOf_iff.mpr ⟨rowVec M, b, hRowMin, hb_min, hentry⟩⟩

private lemma exists_minimalGenerating_subfamily {n m : ℕ} {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {v : Fin m → E (Fin n)}
    (hv : AddSubmonoid.closure (Set.range v) = Γ) :
    ∃ (m' : ℕ) (r : Fin m' ↪ Fin m), IsMinimalGeneratingFamily Γ (v ∘ r) := by
  have hsub := minGenSet_subset_of_closure_eq hΓ hv
  let ea := (minGenSet Γ).equivFin.symm
  choose f hf using fun i : Fin (minGenSet Γ).card ↦ hsub (ea i).2
  have hfinj : Injective f := fun i₁ i₂ h ↦ ea.injective <| Subtype.ext <| by
    rw [← hf i₁, ← hf i₂, h]
  refine ⟨(minGenSet Γ).card, ⟨f, hfinj⟩, (isMinimalGeneratingFamily_iff hΓ).mpr ⟨?_, ?_⟩⟩
  · intro i₁ i₂ h
    exact ea.injective <| Subtype.ext <| by simpa [Function.comp_apply, hf] using h
  · ext x; simp only [Set.mem_range, Function.comp_apply, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hf i ▸ (ea i).2,
      fun hx ↦ ⟨ea.symm ⟨x, hx⟩, by simp [hf]⟩⟩

/-- Every nonnegative integer matrix admits row and column index embeddings erasing redundant rows
and columns so that the remaining rows and columns minimally generate `rowSemigroup` and
`colSemigroup`. -/
theorem exists_minimalGenerating_submatrix_indices (S : Matrix (Fin k) (Fin l) ℕ) :
    ∃ (k' l' : ℕ) (r : Fin k' ↪ Fin k) (c : Fin l' ↪ Fin l),
      IsMinimalGeneratingFamily (rowSemigroup (S.map (Nat.cast : ℕ → ℤ)))
        (rowVec (S.map (Nat.cast : ℕ → ℤ)) ∘ r) ∧
      IsMinimalGeneratingFamily (colSemigroup (S.map (Nat.cast : ℕ → ℤ)))
        (colVec (S.map (Nat.cast : ℕ → ℤ)) ∘ c) := by
  let M := S.map (Nat.cast : ℕ → ℤ)
  obtain ⟨k', r, hr⟩ := exists_minimalGenerating_subfamily
    (isPositiveAffineSemigroup_rowSemigroup_natCast S) (rowSemigroup_def M).symm
  obtain ⟨l', c, hc⟩ := exists_minimalGenerating_subfamily
    (isPositiveAffineSemigroup_colSemigroup_natCast S) (colSemigroup_def M).symm
  exact ⟨k', l', r, c, hr, hc⟩

private lemma exists_nsmul_of_mem_closure_range {n m : ℕ} (v : Fin m → E (Fin n)) {u : E (Fin n)}
    (hu : u ∈ AddSubmonoid.closure (Set.range v)) : ∃ c : Fin m → ℕ, u = ∑ i, c i • v i :=
  AddSubmonoid.closure_induction (motive := fun w _ ↦ ∃ c : Fin m → ℕ, w = ∑ i, c i • v i)
    (by rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i 1, by simp [Pi.single_apply]⟩) ⟨0, by simp⟩
    (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by
      rw [h₁, h₂, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (add_nsmul _ _ _).symm⟩) hu

private lemma hasGeneratingSlackFactorization_of_submatrix {d k' l' : ℕ}
    {Γ₀ : AddSubmonoid (E (Fin d))} {S : Matrix (Fin k) (Fin l) ℕ}
    {r : Fin k' → Fin k} {c : Fin l' → Fin l}
    (hr : IsMinimalGeneratingFamily (rowSemigroup (S.map (Nat.cast : ℕ → ℤ)))
      (rowVec (S.map (Nat.cast : ℕ → ℤ)) ∘ r))
    (hc : IsMinimalGeneratingFamily (colSemigroup (S.map (Nat.cast : ℕ → ℤ)))
      (colVec (S.map (Nat.cast : ℕ → ℤ)) ∘ c))
    (hS' : IsSlackMatrixOf Γ₀ (S.submatrix r c)) :
    HasGeneratingSlackFactorization Γ₀ S := by
  classical
  let M := S.map (Nat.cast : ℕ → ℤ)
  obtain ⟨a₀, b₀, ha₀, hb₀, hentry₀⟩ := isSlackMatrixOf_iff.mp hS'
  have hinj_r : Injective r := Injective.of_comp
    ((isMinimalGeneratingFamily_iff (isPositiveAffineSemigroup_rowSemigroup_natCast S)).mp hr).1
  have hinj_c : Injective c := Injective.of_comp
    ((isMinimalGeneratingFamily_iff (isPositiveAffineSemigroup_colSemigroup_natCast S)).mp hc).1
  have hrow_ex : ∀ i : Fin k, ∃ u : Fin k' → ℕ, rowVec M i = ∑ i', u i' • rowVec M (r i') :=
    fun i ↦ exists_nsmul_of_mem_closure_range (rowVec M ∘ r)
      (hr.1.symm ▸ rowSemigroup_def M ▸ AddSubmonoid.subset_closure (Set.mem_range_self i))
  have hcol_ex : ∀ j : Fin l, ∃ v : Fin l' → ℕ, colVec M j = ∑ j', v j' • colVec M (c j') :=
    fun j ↦ exists_nsmul_of_mem_closure_range (colVec M ∘ c)
      (hc.1.symm ▸ colSemigroup_def M ▸ AddSubmonoid.subset_closure (Set.mem_range_self j))
  let A (i : Fin k) : Fin k' → ℕ :=
    if h : ∃ i', r i' = i then Pi.single h.choose 1 else (hrow_ex i).choose
  let B (j : Fin l) : Fin l' → ℕ :=
    if h : ∃ j', c j' = j then Pi.single h.choose 1 else (hcol_ex j).choose
  have hA : ∀ i, rowVec M i = ∑ i', A i i' • rowVec M (r i') := fun i ↦ by
    dsimp only [A]; split_ifs with h
    · simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, h.choose_spec]
    · exact (hrow_ex i).choose_spec
  have hB : ∀ j, colVec M j = ∑ j', B j j' • colVec M (c j') := fun j ↦ by
    dsimp only [B]; split_ifs with h
    · simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, h.choose_spec]
    · exact (hcol_ex j).choose_spec
  let a (i : Fin k) : E (Fin d) := ∑ i', A i i' • a₀ i'
  let b (j : Fin l) : E (Fin d) := ∑ j', B j j' • b₀ j'
  have har : ∀ i', a (r i') = a₀ i' := fun i' ↦ by
    dsimp only [a, A]; split_ifs with h
    · rw [hinj_r h.choose_spec]; simp [Pi.single_apply]
    · exact (h ⟨i', rfl⟩).elim
  have hbc : ∀ j', b (c j') = b₀ j' := fun j' ↦ by
    dsimp only [b, B]; split_ifs with h
    · rw [hinj_c h.choose_spec]; simp [Pi.single_apply]
    · exact (h ⟨j', rfl⟩).elim
  refine ⟨a, b, ?_, ?_, fun i j ↦ ?_⟩
  · refine le_antisymm (AddSubmonoid.closure_le.mpr ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact sum_mem fun i' _ ↦
        nsmul_mem (ha₀.1 ▸ AddSubmonoid.subset_closure (Set.mem_range_self i')) (A i i')
    · rw [← ha₀.1]; refine AddSubmonoid.closure_mono ?_
      rintro _ ⟨i', rfl⟩; exact ⟨r i', har i'⟩
  · refine le_antisymm (AddSubmonoid.closure_le.mpr ?_) ?_
    · rintro _ ⟨j, rfl⟩
      exact sum_mem fun j' _ ↦
        nsmul_mem (hb₀.1 ▸ AddSubmonoid.subset_closure (Set.mem_range_self j')) (B j j')
    · rw [← hb₀.1]; refine AddSubmonoid.closure_mono ?_
      rintro _ ⟨j', rfl⟩; exact ⟨c j', hbc j'⟩
  · calc
      ((S i j : ℕ) : ℝ) = ∑ i', (A i i' : ℝ) * rowVec M (r i') j := by
        have h := congrArg (fun v : E (Fin l) ↦ v j) (hA i)
        simpa [M, ← Nat.cast_smul_eq_nsmul ℝ] using h
      _ = ∑ i', (A i i' : ℝ) * ∑ j', (B j j' : ℝ) * ⟪a₀ i', b₀ j'⟫_ℝ :=
        Finset.sum_congr rfl fun i' _ ↦ by
          have h := congrArg (fun v : E (Fin k) ↦ v (r i')) (hB j)
          have h2 : rowVec M (r i') j = ∑ j', (B j j' : ℝ) * ((S (r i') (c j') : ℕ) : ℝ) := by
            simpa [M, ← Nat.cast_smul_eq_nsmul ℝ] using h
          rw [h2]
          exact congrArg ((A i i' : ℝ) * ·)
            (Finset.sum_congr rfl fun j' _ ↦ by rw [← hentry₀ i' j', submatrix_apply])
      _ = ⟪a i, b j⟫_ℝ := by
        simp only [a, b, ← Nat.cast_smul_eq_nsmul ℝ, sum_inner, inner_smul_left,
          RCLike.conj_to_real]
        exact Finset.sum_congr rfl fun i' _ ↦ congrArg ((A i i' : ℝ) * ·) <| by
          rw [inner_sum]
          exact Finset.sum_congr rfl fun j' _ ↦ by rw [inner_smul_right]

/-- **Redundancy-erasure characterization of slack matrices**: after restricting a nonnegative
integer matrix `S` to minimal generating row and column subfamilies `r` and `c` of `rowSemigroup`
and `colSemigroup`, the reduced submatrix `S.submatrix r c` is a slack matrix of some positive
affine semigroup if and only if
`semigroupNormalization (rowSemigroup (S.map Nat.cast)) = stdOrthantSemigroup l ⊓ rowSpace` and
`colSemigroup (S.map Nat.cast) = stdOrthantSemigroup k ⊓ colSpace`. -/
theorem isSlackMatrixOf_submatrix_iff_normalization_and_colSemigroup
    (S : Matrix (Fin k) (Fin l) ℕ) {k' l' : ℕ} {r : Fin k' → Fin k} {c : Fin l' → Fin l}
    (hr : IsMinimalGeneratingFamily (rowSemigroup (S.map (Nat.cast : ℕ → ℤ)))
      (rowVec (S.map (Nat.cast : ℕ → ℤ)) ∘ r))
    (hc : IsMinimalGeneratingFamily (colSemigroup (S.map (Nat.cast : ℕ → ℤ)))
      (colVec (S.map (Nat.cast : ℕ → ℤ)) ∘ c)) :
    (∃ (d : ℕ) (Γ : AddSubmonoid (E (Fin d))),
      IsPositiveAffineSemigroup Γ ∧ IsSlackMatrixOf Γ (S.submatrix r c)) ↔
      semigroupNormalization (rowSemigroup (S.map (Nat.cast : ℕ → ℤ))) =
        stdOrthantSemigroup l ⊓ (rowSpace (S.map (Nat.cast : ℕ → ℤ))).toAddSubmonoid ∧
      colSemigroup (S.map (Nat.cast : ℕ → ℤ)) =
        stdOrthantSemigroup k ⊓ (colSpace (S.map (Nat.cast : ℕ → ℤ))).toAddSubmonoid := by
  let M := S.map (Nat.cast : ℕ → ℤ)
  refine ⟨?_, ?_⟩
  · rintro ⟨d, Γ₀, hΓ₀, hS'⟩
    have hgen := hasGeneratingSlackFactorization_of_submatrix hr hc hS'
    exact ⟨semigroupNormalization_rowSemigroup_eq_of_cone_and_lattice
      (hasRowConeGenerating_of_generating hΓ₀ hgen)
      (hasRowLatticeGenerating_of_generating hΓ₀ hgen),
      colSemigroup_eq_of_generating hΓ₀ hgen⟩
  · rintro ⟨-, hColEq⟩
    obtain ⟨b, hb, e, hentry, heb⟩ := exists_dualEquiv_of_colSemigroup_eq hColEq
    have hΓ := isPositiveAffineSemigroup_rowSemigroup_natCast S
    have hb_min : IsMinimalGeneratingFamily (dualSemigroup (rowSemigroup M)) (b ∘ c) := by
      have h := isMinimalGeneratingFamily_map_addEquiv
        (isPositiveAffineSemigroup_colSemigroup_natCast S) hΓ.dualSemigroup e.symm hc
      have heq : (fun j' ↦ (e.symm ⟨(colVec M ∘ c) j', colSemigroup_def M ▸
          AddSubmonoid.subset_closure (Set.mem_range_self (c j'))⟩ : E (Fin l))) = b ∘ c :=
        funext fun j' ↦ by
          have hsub : (⟨(colVec M ∘ c) j', colSemigroup_def M ▸
              AddSubmonoid.subset_closure (Set.mem_range_self (c j'))⟩ : colSemigroup M) =
              e ⟨b (c j'), hb (c j')⟩ := Subtype.ext (heb (c j')).symm
          rw [hsub, e.symm_apply_apply]; rfl
      rwa [heq] at h
    exact ⟨l, rowSemigroup M, hΓ, isSlackMatrixOf_iff.mpr
      ⟨rowVec M ∘ r, b ∘ c, hr, hb_min, fun i' j' ↦ hentry (r i') (c j')⟩⟩

end SlackMatrixClassification

end Papers.arxiv_2407_14764
