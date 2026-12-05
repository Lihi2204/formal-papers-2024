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

public import PaperLib.LinearAlgebra.Matrix.NonnegRank
public import Papers.arxiv_2407_14764.SemigroupDuality

/-!
# Integer Slack Matrices and Matrix-Associated Semigroups, Lattices, and Cones

Integer slack matrices of positive affine semigroups in `EuclideanSpace ℝ (Fin n)` and
matrix-associated Euclidean semigroups, lattices, cones, and subspaces under standard Lean axioms:
- standard nonnegative orthant cones and semigroups (`natVecToEuclidean`, `stdOrthantCone`,
  `stdOrthantSemigroup`), positivity, normality, and self-duality;
- integer slack matrices (`IsSlackMatrixOf`), existence (`exists_isSlackMatrixOf`), uniqueness up
  to row and column permutations (`isSlackMatrixOf_unique_up_to_perm`), rank invariance
  (`isSlackMatrixOf_ranks_eq`), and the planar benchmark (`ex33SlackMatrix`,
  `isSlackMatrixOf_ex22Semigroup`);
- row and column semigroups, lattices, cones, and subspaces of integer matrices (`rowVec`,
  `colVec`, `rowSemigroup`, `colSemigroup`, `rowLattice`, `colLattice`, `rowCone`, `colCone`,
  `rowSpace`, `colSpace`), membership characterizations, and positivity of `rowSemigroup` and
  `colSemigroup` for nonnegative integer matrices.

## Main declarations

- `Papers.«arxiv-2407.14764».natVecToEuclidean`, `Papers.«arxiv-2407.14764».stdOrthantCone`,
  `Papers.«arxiv-2407.14764».stdOrthantSemigroup`,
  `Papers.«arxiv-2407.14764».isPositiveAffineSemigroup_stdOrthantSemigroup`,
  `Papers.«arxiv-2407.14764».isNormalSemigroup_stdOrthantSemigroup`,
  `Papers.«arxiv-2407.14764».dualSemigroup_stdOrthantSemigroup`
- `Papers.«arxiv-2407.14764».IsSlackMatrixOf`, `Papers.«arxiv-2407.14764».exists_isSlackMatrixOf`,
  `Papers.«arxiv-2407.14764».isSlackMatrixOf_unique_up_to_perm`,
  `Papers.«arxiv-2407.14764».isSlackMatrixOf_ranks_eq`,
  `Papers.«arxiv-2407.14764».ex33SlackMatrix`,
  `Papers.«arxiv-2407.14764».isSlackMatrixOf_ex22Semigroup`
- `Papers.«arxiv-2407.14764».rowVec`, `Papers.«arxiv-2407.14764».colVec`,
  `Papers.«arxiv-2407.14764».rowSemigroup`, `Papers.«arxiv-2407.14764».colSemigroup`,
  `Papers.«arxiv-2407.14764».rowLattice`, `Papers.«arxiv-2407.14764».colLattice`,
  `Papers.«arxiv-2407.14764».rowCone`, `Papers.«arxiv-2407.14764».colCone`,
  `Papers.«arxiv-2407.14764».rowSpace`, `Papers.«arxiv-2407.14764».colSpace`

## Source correspondence

Corresponds to `arXiv:2407.14764` (`Integer_slack.tex`):
- `\label{sec:slack}`, Definition 3.2 (lines 208–211, 226): `IsSlackMatrixOf`,
  `exists_isSlackMatrixOf`, `isSlackMatrixOf_unique_up_to_perm`, `IsSlackMatrixOf.submatrix`,
  `isSlackMatrixOf_ranks_eq`.
- `\label{ex:slackmatrixex}` (lines 216–223): `ex33SlackMatrix`, `minGenSet_ex22Semigroup`,
  `minGenSet_dualSemigroup_ex22Semigroup`, `ex22PrimalGen`, `ex22DualGen`,
  `isSlackMatrixOf_ex22Semigroup`.
- Matrix-associated semigroups, cones, and lattices (lines 228, 258–262): `rowVec`, `colVec`,
  `rowSemigroup`, `colSemigroup`, `rowLattice`, `colLattice`, `rowCone`, `colCone`, `rowSpace`,
  `colSpace`, `isPositiveAffineSemigroup_rowSemigroup_natCast`,
  `isPositiveAffineSemigroup_colSemigroup_natCast`.
-/

public section

namespace Papers.arxiv_2407_14764

open Function Matrix
open scoped InnerProductSpace NNReal
local notation "E" => EuclideanSpace ℝ

/-! ### 1. Standard Orthant Cone and Semigroup in `ℝⁿ` -/

section StdOrthant
variable {n : ℕ}

/-- Additive monoid homomorphism embedding `Fin n → ℕ` coordinatewise into `ℝⁿ`. -/
noncomputable def natVecToEuclidean : (Fin n → ℕ) →+ E (Fin n) where
  toFun u := intVecToEuclidean (fun i ↦ (u i : ℤ))
  map_zero' := by ext i; simp
  map_add' _ _ := by ext i; simp
lemma natVecToEuclidean_def (u : Fin n → ℕ) :
    natVecToEuclidean u = intVecToEuclidean (fun i ↦ (u i : ℤ)) := by rfl
@[simp, grind =] theorem natVecToEuclidean_apply (u : Fin n → ℕ) (i : Fin n) :
    natVecToEuclidean u i = (u i : ℝ) := by simp [natVecToEuclidean_def]

/-- Coordinatewise `ℕ`-vector embedding into `EuclideanSpace ℝ (Fin n)` is injective. -/
theorem natVecToEuclidean_injective : Injective (natVecToEuclidean (n := n)) := fun _ _ huv ↦
  funext fun i ↦ Nat.cast_injective (R := ℝ) (by simpa using congrArg (fun x ↦ x i) huv)

/-- The standard nonnegative orthant cone `ℝ_+ⁿ = {x ∈ ℝⁿ | ∀ i, 0 ≤ x i}`. -/
noncomputable def stdOrthantCone (n : ℕ) : PointedCone ℝ (E (Fin n)) where
  carrier := {x | ∀ i, 0 ≤ x i}
  zero_mem' _ := by simp
  add_mem' hx hy i := add_nonneg (hx i) (hy i)
  smul_mem' c {x} hx i := by change 0 ≤ (c : ℝ) * x i; exact mul_nonneg c.2 (hx i)
lemma stdOrthantCone_def (n : ℕ) :
    (stdOrthantCone n : Set (E (Fin n))) = {x | ∀ i, 0 ≤ x i} := by rfl
@[simp, grind =] theorem mem_stdOrthantCone_iff {x : E (Fin n)} :
    x ∈ stdOrthantCone n ↔ ∀ i, 0 ≤ x i := by rfl

/-- The standard nonnegative integer orthant semigroup `ℤ_+ⁿ = ℤⁿ ∩ ℝ_+ⁿ` in `ℝⁿ`. -/
noncomputable def stdOrthantSemigroup (n : ℕ) : AddSubmonoid (E (Fin n)) :=
  (stdLattice n).toAddSubmonoid ⊓ (stdOrthantCone n).toAddSubmonoid
lemma stdOrthantSemigroup_def (n : ℕ) : stdOrthantSemigroup n =
    (stdLattice n).toAddSubmonoid ⊓ (stdOrthantCone n).toAddSubmonoid := by rfl
@[simp, grind =] theorem mem_stdOrthantSemigroup_iff {x : E (Fin n)} :
    x ∈ stdOrthantSemigroup n ↔ x ∈ stdLattice n ∧ ∀ i, 0 ≤ x i := by rfl

/-- `stdOrthantSemigroup n` coincides with the monoid range of `natVecToEuclidean`. -/
theorem mrange_natVecToEuclidean (n : ℕ) :
    AddMonoidHom.mrange (natVecToEuclidean (n := n)) = stdOrthantSemigroup n := by
  ext x; rw [AddMonoidHom.mem_mrange, mem_stdOrthantSemigroup_iff, mem_stdLattice_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ hu ▸ ⟨⟨fun i ↦ (u i : ℤ), rfl⟩, fun i ↦ by simp⟩,
    fun ⟨⟨z, hz⟩, hx⟩ ↦ ⟨fun i ↦ (z i).toNat, ?_⟩⟩
  subst hz; ext i; simp only [natVecToEuclidean_apply, intVecToEuclidean_apply]
  have hzi : 0 ≤ z i := by exact_mod_cast (by simpa using hx i : (0 : ℝ) ≤ (z i : ℝ))
  exact_mod_cast Int.toNat_of_nonneg hzi

/-- `stdOrthantSemigroup n` is generated by the standard coordinate basis vectors. -/
theorem stdOrthantSemigroup_eq_closure (n : ℕ) : stdOrthantSemigroup n =
    AddSubmonoid.closure (Set.range fun i : Fin n ↦ natVecToEuclidean (Pi.single i 1)) := by
  rw [← mrange_natVecToEuclidean]
  refine le_antisymm ?_ (AddSubmonoid.closure_le.mpr <| by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
  rintro _ ⟨u, rfl⟩
  rw [show u = ∑ i : Fin n, u i • Pi.single i 1 by ext j; simp [Pi.single_apply], map_sum]
  exact sum_mem fun i _ ↦ by
    rw [map_nsmul]; exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) (u i)

/-- The difference lattice of `stdOrthantSemigroup n` is `stdLattice n`. -/
@[simp] theorem diffLattice_stdOrthantSemigroup (n : ℕ) :
    diffLattice (stdOrthantSemigroup n) = stdLattice n := by
  rw [stdOrthantSemigroup_eq_closure, diffLattice_closure]
  refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_) fun x ⟨z, hz⟩ ↦ ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨fun j ↦ ((Pi.single i 1 : Fin n → ℕ) j : ℤ),
      (natVecToEuclidean_def (Pi.single i 1)).symm⟩
  · subst hz
    rw [show intVecToEuclidean z = ∑ i : Fin n, z i • natVecToEuclidean (Pi.single i 1) by
      ext j; simp [Pi.single_apply]]
    exact sum_mem fun i _ ↦ zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) (z i)

/-- The real cone of `stdOrthantSemigroup n` is `stdOrthantCone n`. -/
@[simp] theorem realCone_stdOrthantSemigroup (n : ℕ) :
    realCone (stdOrthantSemigroup n) = stdOrthantCone n := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx ↦ hx.2) fun x hx ↦ ?_
  rw [show x = ∑ i : Fin n, x i • natVecToEuclidean (Pi.single i 1) by
    ext j; simp [Pi.single_apply]]
  exact Submodule.sum_mem _ fun i _ ↦ PointedCone.smul_mem _ (hx i) <|
    PointedCone.subset_hull (stdOrthantSemigroup_eq_closure n ▸
      AddSubmonoid.subset_closure (Set.mem_range_self i))

/-- `stdOrthantCone n` is self-dual under the ambient Euclidean inner product. -/
@[simp] theorem ambientDualCone_stdOrthantCone (n : ℕ) :
    ambientDualCone (stdOrthantCone n) = stdOrthantCone n := by
  ext y; simp only [mem_ambientDualCone_iff, mem_stdOrthantCone_iff]
  refine ⟨fun hy i ↦ by
      simpa [PiLp.inner_apply, Pi.single_apply] using
        hy (natVecToEuclidean (Pi.single i 1)) fun j ↦ by
          simp only [natVecToEuclidean_apply, Pi.single_apply]; split_ifs <;> norm_num,
    fun hy x hx ↦ by
      rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (hx i)⟩

/-- `stdOrthantSemigroup n` is a positive affine semigroup in `ℝⁿ`. -/
theorem isPositiveAffineSemigroup_stdOrthantSemigroup (n : ℕ) :
    IsPositiveAffineSemigroup (stdOrthantSemigroup n) := by
  refine ⟨⟨?_, ?_⟩, fun x hx hnx ↦ ?_⟩
  · classical rw [stdOrthantSemigroup_eq_closure]
    exact AddSubmonoid.isAddFG_iff.mpr
      ⟨Finset.univ.image fun i : Fin n ↦ natVecToEuclidean (Pi.single i 1), by simp⟩
  · rw [diffLattice_stdOrthantSemigroup]; exact isEuclideanLattice_stdLattice n
  · ext i; simp only [PiLp.zero_apply]
    have h1 := hx.2 i; have h2 := hnx.2 i; simp only [PiLp.neg_apply] at h2; linarith

/-- `stdOrthantSemigroup n` is a normal affine semigroup. -/
theorem isNormalSemigroup_stdOrthantSemigroup (n : ℕ) :
    IsNormalSemigroup (stdOrthantSemigroup n) := by ext x; simp [mem_semigroupNormalization_iff]

/-- `stdOrthantSemigroup n` is self-dual: `(ℤ_+ⁿ)* = ℤ_+ⁿ`. -/
@[simp] theorem dualSemigroup_stdOrthantSemigroup (n : ℕ) :
    dualSemigroup (stdOrthantSemigroup n) = stdOrthantSemigroup n := by
  ext y; rw [mem_dualSemigroup_iff, diffLattice_stdOrthantSemigroup, dualLattice_stdLattice,
    realCone_stdOrthantSemigroup, ambientDualCone_stdOrthantCone, mem_stdOrthantSemigroup_iff,
    mem_stdOrthantCone_iff]

end StdOrthant

/-! ### 2. Slack Matrix of a Positive Affine Semigroup, Uniqueness, and Planar Benchmark -/

section SlackMatrixDef
variable {n k l : ℕ}

/-- `S : Matrix (Fin k) (Fin l) ℕ` is a *slack matrix* of `Γ ⊆ ℝⁿ` if there exist minimal
generating families `a` of `Γ` and `b` of `dualSemigroup Γ` with `S i j = ⟨a i, b j⟩`. -/
def IsSlackMatrixOf (Γ : AddSubmonoid (E (Fin n))) (S : Matrix (Fin k) (Fin l) ℕ) : Prop :=
  ∃ (a : Fin k → E (Fin n)) (b : Fin l → E (Fin n)),
    IsMinimalGeneratingFamily Γ a ∧ IsMinimalGeneratingFamily (dualSemigroup Γ) b ∧
    ∀ i j, ((S i j : ℕ) : ℝ) = ⟪a i, b j⟫_ℝ
lemma isSlackMatrixOf_def (Γ : AddSubmonoid (E (Fin n))) (S : Matrix (Fin k) (Fin l) ℕ) :
    IsSlackMatrixOf Γ S = ∃ (a : Fin k → E (Fin n)) (b : Fin l → E (Fin n)),
      IsMinimalGeneratingFamily Γ a ∧ IsMinimalGeneratingFamily (dualSemigroup Γ) b ∧
      ∀ i j, ((S i j : ℕ) : ℝ) = ⟪a i, b j⟫_ℝ := by rfl
@[grind =] theorem isSlackMatrixOf_iff {Γ : AddSubmonoid (E (Fin n))}
    {S : Matrix (Fin k) (Fin l) ℕ} :
    IsSlackMatrixOf Γ S ↔ ∃ (a : Fin k → E (Fin n)) (b : Fin l → E (Fin n)),
      IsMinimalGeneratingFamily Γ a ∧ IsMinimalGeneratingFamily (dualSemigroup Γ) b ∧
      ∀ i j, ((S i j : ℕ) : ℝ) = ⟪a i, b j⟫_ℝ := by rfl

/-- Every positive affine semigroup admits a slack matrix of dimensions
`#(minGenSet Γ) × #(minGenSet (dualSemigroup Γ))`. -/
theorem exists_isSlackMatrixOf {Γ : AddSubmonoid (E (Fin n))} (hΓ : IsPositiveAffineSemigroup Γ) :
    ∃ S : Matrix (Fin (minGenSet Γ).card) (Fin (minGenSet (dualSemigroup Γ)).card) ℕ,
      IsSlackMatrixOf Γ S := by
  let ea := (minGenSet Γ).equivFin.symm; let eb := (minGenSet (dualSemigroup Γ)).equivFin.symm
  let a : Fin (minGenSet Γ).card → E (Fin n) := fun i ↦ (ea i).1
  let b : Fin (minGenSet (dualSemigroup Γ)).card → E (Fin n) := fun j ↦ (eb j).1
  have ha : IsMinimalGeneratingFamily Γ a := (isMinimalGeneratingFamily_iff hΓ).mpr
    ⟨fun _ _ h ↦ ea.injective (Subtype.ext h),
     Set.ext fun x ↦ ⟨fun ⟨i, hi⟩ ↦ hi ▸ (ea i).2, fun hx ↦ ⟨ea.symm ⟨x, hx⟩, by simp [a]⟩⟩⟩
  have hb : IsMinimalGeneratingFamily (dualSemigroup Γ) b :=
    (isMinimalGeneratingFamily_iff hΓ.dualSemigroup).mpr
      ⟨fun _ _ h ↦ eb.injective (Subtype.ext h),
       Set.ext fun x ↦ ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eb j).2, fun hx ↦ ⟨eb.symm ⟨x, hx⟩, by simp [b]⟩⟩⟩
  refine ⟨Matrix.of fun i j ↦ ⌊⟪a i, b j⟫_ℝ⌋₊, a, b, ha, hb, fun i j ↦
    coe_natFloor_inner_dualSemigroup ⟨b j, mem_of_mem_minGenSet (eb j).2⟩
      ⟨a i, mem_of_mem_minGenSet (ea i).2⟩⟩

private lemma exists_equiv_of_injective_range_eq {α : Type*} {k₁ k₂ : ℕ}
    {f₁ : Fin k₁ → α} {f₂ : Fin k₂ → α} (hf₁ : Injective f₁) (hf₂ : Injective f₂)
    (hr : Set.range f₁ = Set.range f₂) :
    k₁ = k₂ ∧ ∃ σ : Fin k₁ ≃ Fin k₂, ∀ i, f₁ i = f₂ (σ i) := by
  choose g hg using fun i ↦ (hr ▸ Set.mem_range_self i : f₁ i ∈ Set.range f₂)
  choose g' hg' using fun j ↦ (hr.symm ▸ Set.mem_range_self j : f₂ j ∈ Set.range f₁)
  let σ : Fin k₁ ≃ Fin k₂ := ⟨g, g', fun i ↦ hf₁ (by rw [hg', hg]), fun j ↦ hf₂ (by rw [hg, hg'])⟩
  exact ⟨Fintype.card_fin k₁ ▸ Fintype.card_fin k₂ ▸ Fintype.card_congr σ, σ, fun i ↦ (hg i).symm⟩

/-- **Uniqueness of the slack matrix up to permutation**: any two slack matrices of a positive
affine semigroup `Γ` have identical dimensions and differ by row and column permutations. -/
theorem isSlackMatrixOf_unique_up_to_perm {k₁ l₁ k₂ l₂ : ℕ} {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S₁ : Matrix (Fin k₁) (Fin l₁) ℕ}
    {S₂ : Matrix (Fin k₂) (Fin l₂) ℕ} (h₁ : IsSlackMatrixOf Γ S₁) (h₂ : IsSlackMatrixOf Γ S₂) :
    k₁ = k₂ ∧ l₁ = l₂ ∧ ∃ (σ : Fin k₁ ≃ Fin k₂) (τ : Fin l₁ ≃ Fin l₂),
      S₁ = S₂.submatrix σ τ := by
  obtain ⟨a₁, b₁, ha₁, hb₁, hS₁⟩ := h₁; obtain ⟨a₂, b₂, ha₂, hb₂, hS₂⟩ := h₂
  obtain ⟨ha₁_inj, ha₁_rng⟩ := (isMinimalGeneratingFamily_iff hΓ).mp ha₁
  obtain ⟨ha₂_inj, ha₂_rng⟩ := (isMinimalGeneratingFamily_iff hΓ).mp ha₂
  obtain ⟨hb₁_inj, hb₁_rng⟩ := (isMinimalGeneratingFamily_iff hΓ.dualSemigroup).mp hb₁
  obtain ⟨hb₂_inj, hb₂_rng⟩ := (isMinimalGeneratingFamily_iff hΓ.dualSemigroup).mp hb₂
  obtain ⟨hk, σ, hσ⟩ := exists_equiv_of_injective_range_eq ha₁_inj ha₂_inj
    (ha₁_rng.trans ha₂_rng.symm)
  obtain ⟨hl, τ, hτ⟩ := exists_equiv_of_injective_range_eq hb₁_inj hb₂_inj
    (hb₁_rng.trans hb₂_rng.symm)
  refine ⟨hk, hl, σ, τ, Matrix.ext fun i j ↦ Nat.cast_injective (R := ℝ) ?_⟩
  rw [submatrix_apply, hS₁, hS₂, hσ i, hτ j]

/-- Permutation invariance of `IsSlackMatrixOf` under row and column equivalences. -/
theorem IsSlackMatrixOf.submatrix {k' l' : ℕ} {Γ : AddSubmonoid (E (Fin n))}
    {S : Matrix (Fin k) (Fin l) ℕ} (hS : IsSlackMatrixOf Γ S)
    (σ : Fin k' ≃ Fin k) (τ : Fin l' ≃ Fin l) : IsSlackMatrixOf Γ (S.submatrix σ τ) := by
  obtain ⟨a, b, ⟨ha_gen, ha_min⟩, ⟨hb_gen, hb_min⟩, hentry⟩ := hS
  refine ⟨a ∘ σ, b ∘ τ, ⟨by rwa [Set.range_comp, σ.range_eq_univ, Set.image_univ],
      fun i hmem ↦ ha_min (σ i) (AddSubmonoid.closure_mono
        (by rintro _ ⟨i', hi', rfl⟩; exact ⟨σ i', fun h ↦ hi' (σ.injective h), rfl⟩) hmem)⟩,
    ⟨by rwa [Set.range_comp, τ.range_eq_univ, Set.image_univ],
      fun j hmem ↦ hb_min (τ j) (AddSubmonoid.closure_mono
        (by rintro _ ⟨j', hj', rfl⟩; exact ⟨τ j', fun h ↦ hj' (τ.injective h), rfl⟩) hmem)⟩,
    fun i j ↦ hentry (σ i) (τ j)⟩

/-- Any two slack matrices of a positive affine semigroup have equal nonnegative integer rank,
nonnegative rank, and real rank. -/
theorem isSlackMatrixOf_ranks_eq {k₁ l₁ k₂ l₂ : ℕ} {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsPositiveAffineSemigroup Γ) {S₁ : Matrix (Fin k₁) (Fin l₁) ℕ}
    {S₂ : Matrix (Fin k₂) (Fin l₂) ℕ} (h₁ : IsSlackMatrixOf Γ S₁) (h₂ : IsSlackMatrixOf Γ S₂) :
    S₁.nonnegIntRank = S₂.nonnegIntRank ∧
      (S₁.map (Nat.cast : ℕ → ℝ≥0)).nonnegRank = (S₂.map (Nat.cast : ℕ → ℝ≥0)).nonnegRank ∧
      (S₁.map (Nat.cast : ℕ → ℝ)).rank = (S₂.map (Nat.cast : ℕ → ℝ)).rank := by
  obtain ⟨_, _, σ, τ, rfl⟩ := isSlackMatrixOf_unique_up_to_perm hΓ h₁ h₂
  exact ⟨Matrix.nonnegIntRank_submatrix σ τ S₂,
    by change ((S₂.map (Nat.cast : ℕ → ℝ≥0)).submatrix σ τ).nonnegRank = _; simp,
    by change ((S₂.map (Nat.cast : ℕ → ℝ)).submatrix σ τ).rank = _; simp⟩

/-- The `3 × 2` slack matrix `[[0, 1], [2, 0], [3, 0]]` of the planar semigroup `ex22Semigroup`. -/
def ex33SlackMatrix : Matrix (Fin 3) (Fin 2) ℕ :=
  Matrix.of fun i j ↦
    match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 0 | 2, 0 => 3 | 2, 1 => 0
lemma ex33SlackMatrix_def : ex33SlackMatrix = Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
    match i, j with
    | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 0 | 2, 0 => 3 | 2, 1 => 0 := by rfl
@[simp, grind =] theorem ex33SlackMatrix_apply (i : Fin 3) (j : Fin 2) : ex33SlackMatrix i j =
    match i, j with
    | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 0 | 2, 0 => 3 | 2, 1 => 0 := by rfl

private lemma coord_sub_and_nonneg_of_mem_ex22Semigroup {v : E (Fin 2)} (hv : v ∈ ex22Semigroup) :
    0 ≤ v 1 ∧ v 1 ≤ v 0 := by
  rw [ex22Semigroup_def] at hv
  refine AddSubmonoid.closure_induction (motive := fun x _ ↦ 0 ≤ x 1 ∧ x 1 ≤ x 0)
    (fun x hx ↦ ?_) ⟨by simp, by simp⟩
    (fun _ _ _ _ ha hb ↦ ⟨by simp; linarith, by simp; linarith⟩) hv
  rcases hx with rfl | rfl | rfl
  · simp
  · simp
  · simp; norm_num

/-- The minimal generating set of `ex22Semigroup` is `{(1, 0), (1, 1), (3/2, 3/2)}`. -/
theorem minGenSet_ex22Semigroup : minGenSet ex22Semigroup =
    {realVecToEuclidean ![1, 0], realVecToEuclidean ![1, 1],
      realVecToEuclidean ![3 / 2, 3 / 2]} := by
  classical symm
  rw [← finset_closure_eq_and_minimal_iff_eq_minGenSet isPositiveAffineSemigroup_ex22Semigroup]
  have hgen : AddSubmonoid.closure
      (({realVecToEuclidean ![1, 0], realVecToEuclidean ![1, 1],
        realVecToEuclidean ![3 / 2, 3 / 2]} : Finset (E (Fin 2))) : Set (E (Fin 2))) =
      ex22Semigroup := by simp [ex22Semigroup_def]
  refine ⟨hgen, fun T hT hTgen ↦ Finset.Subset.antisymm hT fun g hg ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl <;> by_contra hnot
  · have hmem : realVecToEuclidean ![1, 0] ∈ AddSubmonoid.closure (T : Set (E (Fin 2))) :=
      hTgen.symm ▸ hgen ▸ AddSubmonoid.subset_closure (by simp)
    have hzero := AddSubmonoid.closure_induction (motive := fun y _ ↦ y 0 - y 1 = 0)
      (fun y hy ↦ by
        have hyS := hT hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
        rcases hyS with rfl | rfl | rfl; · exact (hnot hy).elim
        · simp
        · simp)
      (by simp) (fun _ _ _ _ ha hb ↦ by simp; linarith) hmem
    simp at hzero
  · have hmem : realVecToEuclidean ![1, 1] ∈ AddSubmonoid.closure (T : Set (E (Fin 2))) :=
      hTgen.symm ▸ hgen ▸ AddSubmonoid.subset_closure (by simp)
    have hprop := AddSubmonoid.closure_induction (motive := fun y _ ↦ y 1 = 0 ∨ 3 / 2 ≤ y 1)
      (fun y hy ↦ by
        have hyS := hT hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
        rcases hyS with rfl | rfl | rfl
        · exact Or.inl (by simp)
        · exact (hnot hy).elim
        · exact Or.inr (by simp))
      (Or.inl (by simp))
      (fun _ _ haM hbM ha hb ↦ by
        have ha0 := (coord_sub_and_nonneg_of_mem_ex22Semigroup (hTgen ▸ haM)).1
        have hb0 := (coord_sub_and_nonneg_of_mem_ex22Semigroup (hTgen ▸ hbM)).1
        rcases ha with ha1 | ha2
        · rcases hb with hb1 | hb2
          · exact Or.inl (by simp [ha1, hb1])
          · exact Or.inr (by simp; linarith)
        · exact Or.inr (by simp; linarith)) hmem
    rcases hprop with h1 | h2
    · simp at h1
    · simp at h2; linarith
  · have hmem : realVecToEuclidean ![3 / 2, 3 / 2] ∈ AddSubmonoid.closure (T : Set (E (Fin 2))) :=
      hTgen.symm ▸ hgen ▸ AddSubmonoid.subset_closure (by simp)
    obtain ⟨m, hm⟩ := AddSubmonoid.closure_induction (motive := fun y _ ↦ ∃ m : ℤ, y 0 = (m : ℝ))
      (fun y hy ↦ by
        have hyS := hT hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
        rcases hyS with rfl | rfl | rfl
        · exact ⟨1, by simp⟩
        · exact ⟨1, by simp⟩
        · exact (hnot hy).elim)
      ⟨0, by simp⟩ (fun _ _ _ _ ⟨ma, ha⟩ ⟨mb, hb⟩ ↦ ⟨ma + mb, by simp [ha, hb]⟩) hmem
    simp only [realVecToEuclidean_apply, Matrix.cons_val_zero] at hm
    have hmZ : 2 * m = 3 := by exact_mod_cast (by linarith : (2 * m : ℝ) = 3)
    omega

/-- The minimal generating set of `dualSemigroup ex22Semigroup` is `{(0, 2), (1, -1)}`. -/
theorem minGenSet_dualSemigroup_ex22Semigroup : minGenSet (dualSemigroup ex22Semigroup) =
    {realVecToEuclidean ![0, 2], realVecToEuclidean ![1, -1]} := by
  classical symm
  rw [← finset_closure_eq_and_minimal_iff_eq_minGenSet
    isPositiveAffineSemigroup_ex22Semigroup.dualSemigroup]
  have hgen : AddSubmonoid.closure
      (({realVecToEuclidean ![0, 2], realVecToEuclidean ![1, -1]} : Finset (E (Fin 2))) :
        Set (E (Fin 2))) = dualSemigroup ex22Semigroup := by simp [dualSemigroup_ex22Semigroup]
  refine ⟨hgen, fun T hT hTgen ↦ Finset.Subset.antisymm hT fun g hg ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl <;> by_contra hnot
  · have hmem : realVecToEuclidean ![0, 2] ∈ AddSubmonoid.closure (T : Set (E (Fin 2))) :=
      hTgen.symm ▸ hgen ▸ AddSubmonoid.subset_closure (by simp)
    have hzero := AddSubmonoid.closure_induction (motive := fun y _ ↦ y 0 + y 1 = 0)
      (fun y hy ↦ by
        have hyS := hT hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
        rcases hyS with rfl | rfl; · exact (hnot hy).elim
        · simp)
      (by simp) (fun _ _ _ _ ha hb ↦ by simp; linarith) hmem
    simp at hzero
  · have hmem : realVecToEuclidean ![1, -1] ∈ AddSubmonoid.closure (T : Set (E (Fin 2))) :=
      hTgen.symm ▸ hgen ▸ AddSubmonoid.subset_closure (by simp)
    have hzero := AddSubmonoid.closure_induction (motive := fun y _ ↦ y 0 = 0)
      (fun y hy ↦ by
        have hyS := hT hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hyS
        rcases hyS with rfl | rfl; · simp
        · exact (hnot hy).elim)
      (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) hmem
    simp at hzero

/-- Ordered minimal generating family `((1, 0), (1, 1), (3/2, 3/2))` of `ex22Semigroup`. -/
noncomputable def ex22PrimalGen (i : Fin 3) : E (Fin 2) :=
  match i with
  | 0 => realVecToEuclidean ![1, 0]
  | 1 => realVecToEuclidean ![1, 1]
  | 2 => realVecToEuclidean ![3 / 2, 3 / 2]
lemma ex22PrimalGen_def (i : Fin 3) : ex22PrimalGen i =
  match i with
  | 0 => realVecToEuclidean ![1, 0]
  | 1 => realVecToEuclidean ![1, 1]
  | 2 => realVecToEuclidean ![3 / 2, 3 / 2] := by rfl

/-- Ordered minimal generating family `((0, 2), (1, -1))` of `dualSemigroup ex22Semigroup`. -/
noncomputable def ex22DualGen (j : Fin 2) : E (Fin 2) :=
  match j with | 0 => realVecToEuclidean ![0, 2] | 1 => realVecToEuclidean ![1, -1]
lemma ex22DualGen_def (j : Fin 2) : ex22DualGen j =
  match j with | 0 => realVecToEuclidean ![0, 2] | 1 => realVecToEuclidean ![1, -1] := by rfl

/-- `ex22PrimalGen` is a minimal generating family of `ex22Semigroup`. -/
theorem isMinimalGeneratingFamily_ex22PrimalGen :
    IsMinimalGeneratingFamily ex22Semigroup ex22PrimalGen := by
  refine (isMinimalGeneratingFamily_iff isPositiveAffineSemigroup_ex22Semigroup).mpr ⟨?_, ?_⟩
  · intro i₁ i₂ h
    have h0 := congrArg (fun v : E (Fin 2) ↦ v 0) h; have h1 := congrArg (fun v : E (Fin 2) ↦ v 1) h
    fin_cases i₁ <;> fin_cases i₂ <;> simp [ex22PrimalGen_def] at h0 h1 ⊢ <;> norm_num at h0
  · rw [minGenSet_ex22Semigroup]; ext x
    simp only [Set.mem_range, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨by rintro ⟨i, rfl⟩; fin_cases i <;> simp [ex22PrimalGen_def], ?_⟩
    rintro (rfl | rfl | rfl); · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- `ex22DualGen` is a minimal generating family of `dualSemigroup ex22Semigroup`. -/
theorem isMinimalGeneratingFamily_ex22DualGen :
    IsMinimalGeneratingFamily (dualSemigroup ex22Semigroup) ex22DualGen := by
  refine (isMinimalGeneratingFamily_iff isPositiveAffineSemigroup_ex22Semigroup.dualSemigroup).mpr
    ⟨?_, ?_⟩
  · intro j₁ j₂ h; have h0 := congrArg (fun v : E (Fin 2) ↦ v 0) h
    fin_cases j₁ <;> fin_cases j₂ <;> simp [ex22DualGen_def] at h0 ⊢
  · rw [minGenSet_dualSemigroup_ex22Semigroup]; ext x
    simp only [Set.mem_range, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨by rintro ⟨j, rfl⟩; fin_cases j <;> simp [ex22DualGen_def], ?_⟩
    rintro (rfl | rfl); · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- Entrywise pairing identity `ex33SlackMatrix i j = ⟨ex22PrimalGen i, ex22DualGen j⟩`. -/
theorem ex33SlackMatrix_eq_inner (i : Fin 3) (j : Fin 2) :
    ((ex33SlackMatrix i j : ℕ) : ℝ) = ⟪ex22PrimalGen i, ex22DualGen j⟫_ℝ := by
  fin_cases i <;> fin_cases j <;>
    norm_num [ex22PrimalGen_def, ex22DualGen_def, ex33SlackMatrix_apply, PiLp.inner_apply,
      Fin.sum_univ_two, realVecToEuclidean_apply]

/-- `ex33SlackMatrix` is a slack matrix of `ex22Semigroup`. -/
theorem isSlackMatrixOf_ex22Semigroup : IsSlackMatrixOf ex22Semigroup ex33SlackMatrix :=
  ⟨ex22PrimalGen, ex22DualGen, isMinimalGeneratingFamily_ex22PrimalGen,
    isMinimalGeneratingFamily_ex22DualGen, ex33SlackMatrix_eq_inner⟩

end SlackMatrixDef

/-! ### 3. Matrix-Associated Euclidean Semigroups, Lattices, Cones, and Subspaces -/

section MatrixObjects
variable {k l : ℕ}

private lemma exists_nsmul_of_mem_closure_range {n m : ℕ} (v : Fin m → E (Fin n)) {u : E (Fin n)}
    (hu : u ∈ AddSubmonoid.closure (Set.range v)) : ∃ c : Fin m → ℕ, u = ∑ i, c i • v i :=
  AddSubmonoid.closure_induction (motive := fun w _ ↦ ∃ c : Fin m → ℕ, w = ∑ i, c i • v i)
    (by rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i 1, by simp [Pi.single_apply]⟩) ⟨0, by simp⟩
    (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by
      rw [h₁, h₂, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (add_nsmul _ _ _).symm⟩) hu

private lemma exists_zsmul_of_mem_closure_range {n m : ℕ} (v : Fin m → E (Fin n)) {u : E (Fin n)}
    (hu : u ∈ AddSubgroup.closure (Set.range v)) : ∃ c : Fin m → ℤ, u = ∑ i, c i • v i :=
  AddSubgroup.closure_induction (p := fun w _ ↦ ∃ c : Fin m → ℤ, w = ∑ i, c i • v i)
    (by rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i 1, by simp [Pi.single_apply]⟩) ⟨0, by simp⟩
    (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by
      rw [h₁, h₂, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (add_zsmul _ _ _).symm⟩)
    (fun _ _ ⟨c, hc⟩ ↦ ⟨-c, by
      rw [hc, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (neg_zsmul _ _).symm⟩) hu

/-- The `i`-th row of an integer matrix `M : Matrix (Fin k) (Fin l) ℤ` embedded in `ℝˡ`. -/
noncomputable def rowVec (M : Matrix (Fin k) (Fin l) ℤ) (i : Fin k) : E (Fin l) :=
  intVecToEuclidean (M i)
lemma rowVec_def (M : Matrix (Fin k) (Fin l) ℤ) (i : Fin k) :
    rowVec M i = intVecToEuclidean (M i) := by rfl
@[simp, grind =] theorem rowVec_apply (M : Matrix (Fin k) (Fin l) ℤ) (i : Fin k) (j : Fin l) :
    rowVec M i j = (M i j : ℝ) := by simp [rowVec_def]

/-- The `j`-th column of an integer matrix `M : Matrix (Fin k) (Fin l) ℤ` embedded in `ℝᵏ`. -/
noncomputable def colVec (M : Matrix (Fin k) (Fin l) ℤ) (j : Fin l) : E (Fin k) :=
  intVecToEuclidean (fun i ↦ M i j)
lemma colVec_def (M : Matrix (Fin k) (Fin l) ℤ) (j : Fin l) :
    colVec M j = intVecToEuclidean (fun i ↦ M i j) := by rfl
@[simp, grind =] theorem colVec_apply (M : Matrix (Fin k) (Fin l) ℤ) (j : Fin l) (i : Fin k) :
    colVec M j i = (M i j : ℝ) := by simp [colVec_def]

@[simp] theorem rowVec_transpose (M : Matrix (Fin k) (Fin l) ℤ) (j : Fin l) :
    rowVec Mᵀ j = colVec M j := by ext i; simp
@[simp] theorem colVec_transpose (M : Matrix (Fin k) (Fin l) ℤ) (i : Fin k) :
    colVec Mᵀ i = rowVec M i := by ext j; simp

/-- The affine semigroup `Γ_M^{\mathrm{row}} ⊆ ℤˡ` generated by the rows of `M`. -/
noncomputable def rowSemigroup (M : Matrix (Fin k) (Fin l) ℤ) : AddSubmonoid (E (Fin l)) :=
  AddSubmonoid.closure (Set.range (rowVec M))
lemma rowSemigroup_def (M : Matrix (Fin k) (Fin l) ℤ) :
    rowSemigroup M = AddSubmonoid.closure (Set.range (rowVec M)) := by rfl

/-- The affine semigroup `Γ_M^{\mathrm{col}} ⊆ ℤᵏ` generated by the columns of `M`. -/
noncomputable def colSemigroup (M : Matrix (Fin k) (Fin l) ℤ) : AddSubmonoid (E (Fin k)) :=
  AddSubmonoid.closure (Set.range (colVec M))
lemma colSemigroup_def (M : Matrix (Fin k) (Fin l) ℤ) :
    colSemigroup M = AddSubmonoid.closure (Set.range (colVec M)) := by rfl

@[simp] theorem rowSemigroup_transpose (M : Matrix (Fin k) (Fin l) ℤ) :
    rowSemigroup Mᵀ = colSemigroup M := by
  rw [rowSemigroup_def, colSemigroup_def, funext (rowVec_transpose M)]

/-- The lattice `Λ_M^{\mathrm{row}} ⊆ ℤˡ` spanned over `ℤ` by the rows of `M`. -/
noncomputable def rowLattice (M : Matrix (Fin k) (Fin l) ℤ) : AddSubgroup (E (Fin l)) :=
  AddSubgroup.closure (Set.range (rowVec M))
lemma rowLattice_def (M : Matrix (Fin k) (Fin l) ℤ) :
    rowLattice M = AddSubgroup.closure (Set.range (rowVec M)) := by rfl

/-- The lattice `Λ_M^{\mathrm{col}} ⊆ ℤᵏ` spanned over `ℤ` by the columns of `M`. -/
noncomputable def colLattice (M : Matrix (Fin k) (Fin l) ℤ) : AddSubgroup (E (Fin k)) :=
  AddSubgroup.closure (Set.range (colVec M))
lemma colLattice_def (M : Matrix (Fin k) (Fin l) ℤ) :
    colLattice M = AddSubgroup.closure (Set.range (colVec M)) := by rfl

@[simp] theorem rowLattice_transpose (M : Matrix (Fin k) (Fin l) ℤ) :
    rowLattice Mᵀ = colLattice M := by
  rw [rowLattice_def, colLattice_def, funext (rowVec_transpose M)]
@[simp] theorem diffLattice_rowSemigroup (M : Matrix (Fin k) (Fin l) ℤ) :
    diffLattice (rowSemigroup M) = rowLattice M := by
  rw [rowSemigroup_def, rowLattice_def, diffLattice_closure]
@[simp] theorem diffLattice_colSemigroup (M : Matrix (Fin k) (Fin l) ℤ) :
    diffLattice (colSemigroup M) = colLattice M := by
  rw [colSemigroup_def, colLattice_def, diffLattice_closure]

/-- The pointed real cone `K_M^{\mathrm{row}} ⊆ ℝˡ` generated by the rows of `M`. -/
noncomputable def rowCone (M : Matrix (Fin k) (Fin l) ℤ) : PointedCone ℝ (E (Fin l)) :=
  PointedCone.hull ℝ (Set.range (rowVec M))
lemma rowCone_def (M : Matrix (Fin k) (Fin l) ℤ) :
    rowCone M = PointedCone.hull ℝ (Set.range (rowVec M)) := by rfl

/-- The pointed real cone `K_M^{\mathrm{col}} ⊆ ℝᵏ` generated by the columns of `M`. -/
noncomputable def colCone (M : Matrix (Fin k) (Fin l) ℤ) : PointedCone ℝ (E (Fin k)) :=
  PointedCone.hull ℝ (Set.range (colVec M))
lemma colCone_def (M : Matrix (Fin k) (Fin l) ℤ) :
    colCone M = PointedCone.hull ℝ (Set.range (colVec M)) := by rfl

@[simp] theorem rowCone_transpose (M : Matrix (Fin k) (Fin l) ℤ) : rowCone Mᵀ = colCone M := by
  rw [rowCone_def, colCone_def, funext (rowVec_transpose M)]
@[simp] theorem realCone_rowSemigroup (M : Matrix (Fin k) (Fin l) ℤ) :
    realCone (rowSemigroup M) = rowCone M := by rw [rowSemigroup_def, rowCone_def, realCone_closure]
@[simp] theorem realCone_colSemigroup (M : Matrix (Fin k) (Fin l) ℤ) :
    realCone (colSemigroup M) = colCone M := by rw [colSemigroup_def, colCone_def, realCone_closure]

/-- The real row space `\mathrm{Row}(M) ⊆ ℝˡ` spanned over `ℝ` by the rows of `M`. -/
noncomputable def rowSpace (M : Matrix (Fin k) (Fin l) ℤ) : Submodule ℝ (E (Fin l)) :=
  Submodule.span ℝ (Set.range (rowVec M))
lemma rowSpace_def (M : Matrix (Fin k) (Fin l) ℤ) :
    rowSpace M = Submodule.span ℝ (Set.range (rowVec M)) := by rfl

/-- The real column space `\mathrm{Col}(M) ⊆ ℝᵏ` spanned over `ℝ` by the columns of `M`. -/
noncomputable def colSpace (M : Matrix (Fin k) (Fin l) ℤ) : Submodule ℝ (E (Fin k)) :=
  Submodule.span ℝ (Set.range (colVec M))
lemma colSpace_def (M : Matrix (Fin k) (Fin l) ℤ) :
    colSpace M = Submodule.span ℝ (Set.range (colVec M)) := by rfl

@[simp] theorem rowSpace_transpose (M : Matrix (Fin k) (Fin l) ℤ) : rowSpace Mᵀ = colSpace M := by
  rw [rowSpace_def, colSpace_def, funext (rowVec_transpose M)]
@[simp] theorem latticeSpan_rowLattice (M : Matrix (Fin k) (Fin l) ℤ) :
    latticeSpan (rowLattice M) = rowSpace M := by
  rw [← diffLattice_rowSemigroup, latticeSpan_diffLattice, rowSemigroup_def, rowSpace_def]
  exact le_antisymm (Submodule.span_le.mpr (AddSubmonoid.closure_le.mpr Submodule.subset_span))
    (Submodule.span_mono AddSubmonoid.subset_closure)
@[simp] theorem latticeSpan_colLattice (M : Matrix (Fin k) (Fin l) ℤ) :
    latticeSpan (colLattice M) = colSpace M := by
  rw [← rowLattice_transpose, latticeSpan_rowLattice, rowSpace_transpose]

/-- Membership characterization for `rowSemigroup M` via `ℕ`-linear combinations of rows. -/
theorem mem_rowSemigroup_iff (M : Matrix (Fin k) (Fin l) ℤ) {x : E (Fin l)} :
    x ∈ rowSemigroup M ↔ ∃ c : Fin k → ℕ, x = ∑ i, c i • rowVec M i :=
  ⟨exists_nsmul_of_mem_closure_range (rowVec M), fun ⟨c, hc⟩ ↦ hc ▸ sum_mem fun i _ ↦
    nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) (c i)⟩

/-- Membership characterization for `colSemigroup M` via `ℕ`-linear combinations of columns. -/
theorem mem_colSemigroup_iff (M : Matrix (Fin k) (Fin l) ℤ) {x : E (Fin k)} :
    x ∈ colSemigroup M ↔ ∃ c : Fin l → ℕ, x = ∑ j, c j • colVec M j := by
  simpa using mem_rowSemigroup_iff Mᵀ (x := x)

/-- Membership characterization for `rowLattice M` via `ℤ`-linear combinations of rows. -/
theorem mem_rowLattice_iff (M : Matrix (Fin k) (Fin l) ℤ) {x : E (Fin l)} :
    x ∈ rowLattice M ↔ ∃ c : Fin k → ℤ, x = ∑ i, c i • rowVec M i :=
  ⟨exists_zsmul_of_mem_closure_range (rowVec M), fun ⟨c, hc⟩ ↦ hc ▸ sum_mem fun i _ ↦
    zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) (c i)⟩

/-- Membership characterization for `colLattice M` via `ℤ`-linear combinations of columns. -/
theorem mem_colLattice_iff (M : Matrix (Fin k) (Fin l) ℤ) {x : E (Fin k)} :
    x ∈ colLattice M ↔ ∃ c : Fin l → ℤ, x = ∑ j, c j • colVec M j := by
  simpa using mem_rowLattice_iff Mᵀ (x := x)

/-- Membership characterization for `rowCone M` via nonnegative real combinations of rows. -/
theorem mem_rowCone_iff (M : Matrix (Fin k) (Fin l) ℤ) {x : E (Fin l)} :
    x ∈ rowCone M ↔ ∃ c : Fin k → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • rowVec M i := by
  rw [← realCone_rowSemigroup, rowSemigroup_def, mem_realCone_closure_range_iff]

/-- Membership characterization for `colCone M` via nonnegative real combinations of columns. -/
theorem mem_colCone_iff (M : Matrix (Fin k) (Fin l) ℤ) {x : E (Fin k)} :
    x ∈ colCone M ↔ ∃ c : Fin l → ℝ, (∀ j, 0 ≤ c j) ∧ x = ∑ j, c j • colVec M j := by
  simpa using mem_rowCone_iff Mᵀ (x := x)

/-- Membership characterization for `rowSpace M` via real linear combinations of rows. -/
theorem mem_rowSpace_iff (M : Matrix (Fin k) (Fin l) ℤ) {x : E (Fin l)} :
    x ∈ rowSpace M ↔ ∃ c : Fin k → ℝ, x = ∑ i, c i • rowVec M i := by
  rw [rowSpace_def, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- Membership characterization for `colSpace M` via real linear combinations of columns. -/
theorem mem_colSpace_iff (M : Matrix (Fin k) (Fin l) ℤ) {x : E (Fin k)} :
    x ∈ colSpace M ↔ ∃ c : Fin l → ℝ, x = ∑ j, c j • colVec M j := by
  simpa using mem_rowSpace_iff Mᵀ (x := x)

/-- Every row lattice `rowLattice M` is contained in `stdLattice l`. -/
theorem rowLattice_le_stdLattice (M : Matrix (Fin k) (Fin l) ℤ) : rowLattice M ≤ stdLattice l := by
  rw [rowLattice_def, AddSubgroup.closure_le]; rintro _ ⟨i, rfl⟩; exact ⟨M i, rfl⟩

/-- Every column lattice `colLattice M` is contained in `stdLattice k`. -/
theorem colLattice_le_stdLattice (M : Matrix (Fin k) (Fin l) ℤ) : colLattice M ≤ stdLattice k := by
  simpa using rowLattice_transpose M ▸ rowLattice_le_stdLattice Mᵀ

/-- `rowLattice M` is a Euclidean lattice in `ℝˡ`. -/
theorem isEuclideanLattice_rowLattice (M : Matrix (Fin k) (Fin l) ℤ) :
    IsEuclideanLattice (rowLattice M) :=
  (isEuclideanLattice_stdLattice l).mono (rowLattice_le_stdLattice M)

/-- `colLattice M` is a Euclidean lattice in `ℝᵏ`. -/
theorem isEuclideanLattice_colLattice (M : Matrix (Fin k) (Fin l) ℤ) :
    IsEuclideanLattice (colLattice M) :=
  (isEuclideanLattice_stdLattice k).mono (colLattice_le_stdLattice M)

/-- For any integer matrix `M`, `rowSemigroup M` is an affine semigroup. -/
theorem isAffineSemigroup_rowSemigroup (M : Matrix (Fin k) (Fin l) ℤ) :
    IsAffineSemigroup (rowSemigroup M) :=
  isAffineSemigroup_iff_exists_generators.mpr
    ⟨k, rowVec M, rowSemigroup_def M, isEuclideanLattice_rowLattice M⟩

/-- For any integer matrix `M`, `colSemigroup M` is an affine semigroup. -/
theorem isAffineSemigroup_colSemigroup (M : Matrix (Fin k) (Fin l) ℤ) :
    IsAffineSemigroup (colSemigroup M) := by simpa using isAffineSemigroup_rowSemigroup Mᵀ

/-- For any nonnegative integer matrix `S`, `rowSemigroup (S.map Nat.cast)` is contained in
`stdOrthantSemigroup l`. -/
theorem rowSemigroup_natCast_le_stdOrthantSemigroup (S : Matrix (Fin k) (Fin l) ℕ) :
    rowSemigroup (S.map (Nat.cast : ℕ → ℤ)) ≤ stdOrthantSemigroup l := by
  rw [rowSemigroup_def, AddSubmonoid.closure_le]
  rintro _ ⟨i, rfl⟩; exact ⟨⟨(S.map (Nat.cast : ℕ → ℤ)) i, rfl⟩, fun j ↦ by simp⟩

/-- For any nonnegative integer matrix `S`, `colSemigroup (S.map Nat.cast)` is contained in
`stdOrthantSemigroup k`. -/
theorem colSemigroup_natCast_le_stdOrthantSemigroup (S : Matrix (Fin k) (Fin l) ℕ) :
    colSemigroup (S.map (Nat.cast : ℕ → ℤ)) ≤ stdOrthantSemigroup k := by
  rw [← rowSemigroup_transpose]; exact rowSemigroup_natCast_le_stdOrthantSemigroup Sᵀ

/-- For any `S : Matrix (Fin k) (Fin l) ℕ`, `rowSemigroup (S.map Nat.cast)` is a positive affine
semigroup. -/
theorem isPositiveAffineSemigroup_rowSemigroup_natCast (S : Matrix (Fin k) (Fin l) ℕ) :
    IsPositiveAffineSemigroup (rowSemigroup (S.map (Nat.cast : ℕ → ℤ))) :=
  ⟨isAffineSemigroup_rowSemigroup _, fun x hx hnx ↦
    (isPositiveAffineSemigroup_stdOrthantSemigroup l).2 x
      (rowSemigroup_natCast_le_stdOrthantSemigroup S hx)
      (rowSemigroup_natCast_le_stdOrthantSemigroup S hnx)⟩

/-- For any `S : Matrix (Fin k) (Fin l) ℕ`, `colSemigroup (S.map Nat.cast)` is a positive affine
semigroup. -/
theorem isPositiveAffineSemigroup_colSemigroup_natCast (S : Matrix (Fin k) (Fin l) ℕ) :
    IsPositiveAffineSemigroup (colSemigroup (S.map (Nat.cast : ℕ → ℤ))) := by
  rw [← rowSemigroup_transpose]; exact isPositiveAffineSemigroup_rowSemigroup_natCast Sᵀ

end MatrixObjects

end Papers.arxiv_2407_14764
