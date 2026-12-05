module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
"Noncommutative Donoho-Elad-Gribonval-Nielsen-Fuchs Sparsity Theorem",
arXiv:2409.09060 (v1), https://arxiv.org/abs/2409.09060 (DOI: 10.7153/mia-2025-28-33).
Original paper copyright (c) 2024 K. Mahesh Krishna, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2409_09060/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FiniteFrame

/-!
# Classical Hilbert-Space Sparsity and the Donoho--Elad--Gribonval--Nielsen--Fuchs Theorem

Finite frames and normalized frames in inner product spaces over `𝕜` (`[RCLike 𝕜]`), automatic
finite-dimensionality and surjectivity of the synthesis operator, coordinate `ℓ₀` support count and
`ℓ₁` norm on `EuclideanSpace 𝕜 ι`, coordinate restriction and off-diagonal mutual coherence, the
`ℓ₀` and `ℓ₁` sparse representation problems, the classical null space property equivalence, the
Donoho--Elad--Gribonval--Nielsen--Fuchs sparsity theorem, and a concrete non-degenerate 3-vector
normalized Mercedes-Benz tight frame witness and boundary sharpness counterexample on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2409_09060.FiniteFrame`.

* `isFrame_iff_exists_pos`: characterization of `FiniteFrame.IsFrame` by positive
  lower and upper frame constants `a, b > 0`.
* `IsUnitNorm`, `IsNormalizedFrame`: unit-norm families and normalized finite frames.
* `IsFrame.injective_analysisMap`, `IsFrame.finiteDimensional`, `IsFrame.surjective_synthesisMap`:
  injectivity of analysis, automatic finite-dimensionality of the ambient space, and surjectivity
  of synthesis for any finite frame.
* `l0Count`, `l1Norm`, `restrict`, `mutualCoherence`: coordinate `ℓ₀` support count, `ℓ₁` norm,
  coordinate restriction on `EuclideanSpace 𝕜 ι`, and off-diagonal mutual coherence
  `max_{j ≠ k} ‖⟪τ j, τ k⟫_𝕜‖`.
* `IsUniqueL0Solution`, `IsUniqueL1Solution`: unique solutions to the `ℓ₀` and `ℓ₁` sparse
  representation problems under `TauCeti.synthesisMap`.
* `HasNullSpaceProperty`, `hasNullSpaceProperty_iff_isUniqueL1Solution`: the classical null space
  property of order `k` and its exact equivalence with uniform unique `ℓ₁` recovery of `k`-sparse
  vectors.
* `coherence_ennreal_lt_iff_mul_lt`, `coherence_ennreal_lt_iff_real_lt`: equivalence between the
  extended-nonnegative-real, product, and positive-real forms of the mutual-coherence sparsity
  bound.
* `isUniqueL1Solution_and_isUniqueL0Solution_of_coherence_ennreal`,
  `isUniqueL1Solution_and_isUniqueL0Solution_of_coherence`,
  `IsNormalizedFrame.exists_synthesis_and_unique_l1_l0_of_coherence_ennreal`,
  `IsNormalizedFrame.exists_synthesis_and_unique_l1_l0_of_coherence`: the
  Donoho--Elad--Gribonval--Nielsen--Fuchs sparsity theorem over `𝕜`.
* `mercedesBenzNormalized`, `isNormalizedFrame_mercedesBenzNormalized`,
  `mutualCoherence_mercedesBenzNormalized`, `ker_synthesisMap_mercedesBenzNormalized_ne_bot`,
  `unique_l1_l0_single_mercedesBenzNormalized`,
  `not_unique_l1_l0_boundary_mercedesBenzNormalized`: concrete overcomplete witness on
  `EuclideanSpace ℝ (Fin 2)` and sharpness at the strict threshold `‖c‖₀ = 2 = ⌈3 / 2⌉`.

## Source correspondence

Corresponds to `DONOHOELAD.tex` (`arXiv:2409.09060v1`), Section 1 (lines 94--140):
* Finite frames, normalized frames, analysis/synthesis operators, and surjectivity of `θ_τ*`
  (lines 96--108, 124): `isFrame_iff_exists_pos`, `IsUnitNorm`, `IsNormalizedFrame`,
  `IsFrame.injective_analysisMap`, `IsFrame.finiteDimensional`, `IsFrame.surjective_synthesisMap`.
* Problem 1.1 (lines 109--122): `l0Count`, `IsUniqueL0Solution`.
* Problem 1.2 (lines 125--130) and classical null space property: `l1Norm`, `restrict`,
  `IsUniqueL1Solution`, `HasNullSpaceProperty`, `hasNullSpaceProperty_iff_isUniqueL1Solution`.
* Theorem 1.3 (lines 133--140, Donoho--Elad--Gribonval--Nielsen--Fuchs Sparsity Theorem):
  `mutualCoherence`, `coherence_ennreal_lt_iff_mul_lt`, `coherence_ennreal_lt_iff_real_lt`,
  `isUniqueL1Solution_and_isUniqueL0Solution_of_coherence_ennreal`,
  `isUniqueL1Solution_and_isUniqueL0Solution_of_coherence`,
  `IsNormalizedFrame.exists_synthesis_and_unique_l1_l0_of_coherence_ennreal`,
  `IsNormalizedFrame.exists_synthesis_and_unique_l1_l0_of_coherence`.
-/

@[expose] public section

open scoped InnerProductSpace ENNReal
open FiniteFrame

namespace Papers.arxiv_2409_09060.FiniteFrame

/-! ### Normalized Frames, Automatic Finite-Dimensionality, and Synthesis Surjectivity -/

section UnitNorm

variable {E ι : Type*} [Norm E]

/-- A family `τ : ι → E` is unit-norm if `‖τ j‖ = 1` for every index `j : ι`. -/
def IsUnitNorm (τ : ι → E) : Prop :=
  ∀ j : ι, ‖τ j‖ = 1

/-- Definitional equation for `FiniteFrame.IsUnitNorm`. -/
theorem isUnitNorm_def (τ : ι → E) :
    IsUnitNorm τ = (∀ j : ι, ‖τ j‖ = 1) := rfl

@[simp, grind =]
theorem isUnitNorm_iff {τ : ι → E} :
    IsUnitNorm τ ↔ ∀ j : ι, ‖τ j‖ = 1 := Iff.rfl

/-- Every vector in a unit-norm family has norm `1`. -/
theorem IsUnitNorm.norm_eq_one {τ : ι → E} (hτ : IsUnitNorm τ) (j : ι) :
    ‖τ j‖ = 1 :=
  hτ j

end UnitNorm

section NormalizedFrame

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every vector in a unit-norm family in an inner product space has unit self-inner product
`⟪τ j, τ j⟫_𝕜 = 1`. -/
theorem IsUnitNorm.inner_self_eq_one {τ : ι → H} (hτ : IsUnitNorm τ) (j : ι) :
    ⟪τ j, τ j⟫_𝕜 = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hτ j, RCLike.ofReal_one, one_pow]

variable [Fintype ι]

/-- A finite family `τ : ι → H` is a frame over `𝕜` if and only if there exist positive constants
`a, b > 0` such that `a * ‖h‖ ^ 2 ≤ ∑ j, ‖⟪τ j, h⟫_𝕜‖ ^ 2 ≤ b * ‖h‖ ^ 2` for every `h : H`. -/
theorem isFrame_iff_exists_pos {τ : ι → H} :
    IsFrame 𝕜 τ ↔ ∃ a > 0, ∃ b > 0, ∀ h : H,
      a * ‖h‖ ^ 2 ≤ ∑ j, ‖⟪τ j, h⟫_𝕜‖ ^ 2 ∧ ∑ j, ‖⟪τ j, h⟫_𝕜‖ ^ 2 ≤ b * ‖h‖ ^ 2 := by
  rw [isFrame_iff]
  refine ⟨fun ⟨a, b, hab⟩ ↦ ⟨a, hab.pos_lower, b, hab.pos_upper,
    fun h ↦ ⟨hab.lower_bound h, hab.upper_bound h⟩⟩, ?_⟩
  rintro ⟨a, ha, b, -, hbd⟩
  exact ⟨a, max a b, hasBounds_iff.mpr ⟨ha, le_max_left a b, fun h ↦
    ⟨(hbd h).1, (hbd h).2.trans (mul_le_mul_of_nonneg_right (le_max_right a b) (sq_nonneg ‖h‖))⟩⟩⟩

variable (𝕜) in
/-- A finite family `τ : ι → H` is a normalized frame over `𝕜` if it is a frame and every member
has unit norm. -/
def IsNormalizedFrame (τ : ι → H) : Prop :=
  IsFrame 𝕜 τ ∧ IsUnitNorm τ

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.IsNormalizedFrame`. -/
theorem isNormalizedFrame_def (τ : ι → H) :
    IsNormalizedFrame 𝕜 τ = (IsFrame 𝕜 τ ∧ IsUnitNorm τ) := rfl

@[simp, grind =]
theorem isNormalizedFrame_iff {τ : ι → H} :
    IsNormalizedFrame 𝕜 τ ↔ IsFrame 𝕜 τ ∧ IsUnitNorm τ := Iff.rfl

/-- Every normalized frame is a finite frame. -/
theorem IsNormalizedFrame.isFrame {τ : ι → H} (hτ : IsNormalizedFrame 𝕜 τ) :
    IsFrame 𝕜 τ :=
  hτ.1

/-- Every normalized frame has unit-norm vectors. -/
theorem IsNormalizedFrame.isUnitNorm {τ : ι → H} (hτ : IsNormalizedFrame 𝕜 τ) :
    IsUnitNorm τ :=
  hτ.2

/-- For any finite frame `τ`, the analysis map `TauCeti.analysisMap 𝕜 τ` is injective. -/
theorem IsFrame.injective_analysisMap {τ : ι → H} (hτ : IsFrame 𝕜 τ) :
    Function.Injective (TauCeti.analysisMap 𝕜 τ) := by
  obtain ⟨a, b, hab⟩ := isFrame_iff.mp hτ
  refine (injective_iff_map_eq_zero (TauCeti.analysisMap 𝕜 τ)).mpr fun x hx ↦ ?_
  have hlow := hab.lower_bound x
  rw [← TauCeti.norm_analysisMap_sq, hx, norm_zero, zero_pow two_ne_zero] at hlow
  have hsq : ‖x‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hlow hab.pos_lower) (sq_nonneg ‖x‖)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Any inner product space admitting a finite frame is finite-dimensional over `𝕜`. -/
theorem IsFrame.finiteDimensional {τ : ι → H} (hτ : IsFrame 𝕜 τ) :
    FiniteDimensional 𝕜 H :=
  FiniteDimensional.of_injective (TauCeti.analysisMap 𝕜 τ) (IsFrame.injective_analysisMap hτ)

/-- For any finite frame `τ`, the synthesis map `TauCeti.synthesisMap 𝕜 τ` is surjective. -/
theorem IsFrame.surjective_synthesisMap {τ : ι → H} (hτ : IsFrame 𝕜 τ) :
    Function.Surjective (TauCeti.synthesisMap 𝕜 τ) := by
  have : FiniteDimensional 𝕜 H := IsFrame.finiteDimensional hτ
  have hinj : Function.Injective (TauCeti.frameOperator 𝕜 τ) := by
    refine (injective_iff_map_eq_zero (TauCeti.frameOperator 𝕜 τ)).mpr fun x hx ↦ ?_
    have h0 : ⟪TauCeti.analysisMap 𝕜 τ x, TauCeti.analysisMap 𝕜 τ x⟫_𝕜 = 0 := by
      rw [← TauCeti.inner_frameOperator_left, hx, inner_zero_left]
    exact IsFrame.injective_analysisMap hτ
      (by rw [inner_self_eq_zero.mp h0, map_zero])
  have hsurj : Function.Surjective (TauCeti.frameOperator 𝕜 τ) :=
    LinearMap.surjective_of_injective hinj
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨TauCeti.analysisMap 𝕜 τ x, by rw [TauCeti.frameOperator_def, LinearMap.comp_apply]⟩

end NormalizedFrame

/-! ### Coordinate `ℓ₀` Support Count, `ℓ₁` Norm, Restriction, and Mutual Coherence -/

section L0Count

/-- Coordinate `ℓ₀` count `‖d‖₀ = |{j : ι | d j ≠ 0}|` of `d : EuclideanSpace 𝕜 ι`. -/
noncomputable def l0Count {𝕜 ι : Type*} [Zero 𝕜] (d : EuclideanSpace 𝕜 ι) : ℕ :=
  (Function.support (⇑d : ι → 𝕜)).ncard

/-- Definitional equation for `FiniteFrame.l0Count`. -/
theorem l0Count_def {𝕜 ι : Type*} [Zero 𝕜] (d : EuclideanSpace 𝕜 ι) :
    l0Count d = (Function.support (⇑d : ι → 𝕜)).ncard := rfl

@[simp, grind =]
theorem l0Count_zero {𝕜 ι : Type*} [AddCommGroup 𝕜] :
    l0Count (0 : EuclideanSpace 𝕜 ι) = 0 := by
  rw [l0Count_def]
  change (Function.support (0 : ι → 𝕜)).ncard = 0
  rw [Function.support_zero, Set.ncard_empty]

@[simp, grind =]
theorem l0Count_neg {𝕜 ι : Type*} [AddCommGroup 𝕜] (d : EuclideanSpace 𝕜 ι) :
    l0Count (-d) = l0Count d := by
  rw [l0Count_def, l0Count_def]
  change (Function.support (-⇑d : ι → 𝕜)).ncard = (Function.support (⇑d : ι → 𝕜)).ncard
  rw [Function.support_neg]

@[simp, grind =]
theorem l0Count_eq_zero_iff {𝕜 ι : Type*} [AddCommGroup 𝕜] [Finite ι] {d : EuclideanSpace 𝕜 ι} :
    l0Count d = 0 ↔ d = 0 := by
  rw [l0Count_def, Set.ncard_eq_zero, Function.support_eq_empty_iff]
  exact ⟨fun h ↦ PiLp.ext fun j ↦ congr_fun h j, fun h ↦ by rw [h]; rfl⟩

/-- On a finite index type `ι`, `l0Count d ≤ Fintype.card ι`. -/
theorem l0Count_le_card {𝕜 ι : Type*} [Zero 𝕜] [Fintype ι] (d : EuclideanSpace 𝕜 ι) :
    l0Count d ≤ Fintype.card ι := by
  rw [l0Count_def, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _)

/-- On a finite index type with decidable equality on `𝕜`, `l0Count d` equals the cardinality of
the filtered finset `{j | d j ≠ 0}`. -/
theorem l0Count_eq_card_filter {𝕜 ι : Type*} [Zero 𝕜] [Fintype ι] [DecidableEq 𝕜]
    (d : EuclideanSpace 𝕜 ι) :
    l0Count d = (Finset.univ.filter fun j : ι ↦ d j ≠ 0).card := by
  rw [l0Count_def, ← Set.ncard_coe_finset]
  congr 1
  ext j
  simp [Function.mem_support]

end L0Count

section L1NormSeminormed

variable {𝕜 ι : Type*} [SeminormedAddCommGroup 𝕜] [Fintype ι]

/-- Coordinate `ℓ₁` norm `‖d‖₁ = ∑ j, ‖d j‖` of `d : EuclideanSpace 𝕜 ι`. -/
noncomputable def l1Norm (d : EuclideanSpace 𝕜 ι) : ℝ :=
  ∑ j, ‖d j‖

/-- Definitional equation for `FiniteFrame.l1Norm`. -/
theorem l1Norm_def (d : EuclideanSpace 𝕜 ι) :
    l1Norm d = ∑ j, ‖d j‖ := rfl

@[simp, grind =]
theorem l1Norm_zero : l1Norm (0 : EuclideanSpace 𝕜 ι) = 0 := by
  simp [l1Norm_def]

@[simp, grind =]
theorem l1Norm_neg (d : EuclideanSpace 𝕜 ι) : l1Norm (-d) = l1Norm d := by
  simp [l1Norm_def]

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg (d : EuclideanSpace 𝕜 ι) : 0 ≤ l1Norm d :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- Subadditivity (triangle inequality) of `l1Norm`. -/
theorem l1Norm_add_le (c d : EuclideanSpace 𝕜 ι) : l1Norm (c + d) ≤ l1Norm c + l1Norm d := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ norm_add_le (c j) (d j)

/-- Reverse triangle inequality `l1Norm c - l1Norm d ≤ l1Norm (c - d)`. -/
theorem sub_l1Norm_le (c d : EuclideanSpace 𝕜 ι) : l1Norm c - l1Norm d ≤ l1Norm (c - d) := by
  have h := l1Norm_add_le (c - d) d
  rw [sub_add_cancel] at h
  linarith

end L1NormSeminormed

section L1NormNormed

variable {𝕜 ι : Type*} [NormedAddCommGroup 𝕜] [Fintype ι]

@[simp, grind =]
theorem l1Norm_eq_zero_iff {d : EuclideanSpace 𝕜 ι} : l1Norm d = 0 ↔ d = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _]
  refine ⟨fun h ↦ PiLp.ext fun j ↦ norm_eq_zero.mp (h j (Finset.mem_univ j)),
    fun h ↦ by subst h; simp⟩

/-- Strict positivity `0 < l1Norm d` for any nonzero `d : EuclideanSpace 𝕜 ι`. -/
theorem l1Norm_pos_of_ne_zero {d : EuclideanSpace 𝕜 ι} (hd : d ≠ 0) : 0 < l1Norm d :=
  (l1Norm_nonneg d).lt_of_ne' (l1Norm_eq_zero_iff.not.mpr hd)

end L1NormNormed

section Restrict

/-- Coordinate restriction `d_s` of `d : EuclideanSpace 𝕜 ι` to a subset `s : Set ι`, equal to
`d j` for `j ∈ s` and `0` outside `s`. -/
noncomputable def restrict {𝕜 ι : Type*} [Zero 𝕜] (s : Set ι)
    (d : EuclideanSpace 𝕜 ι) : EuclideanSpace 𝕜 ι :=
  WithLp.toLp 2 (s.indicator ⇑d)

/-- Definitional equation for `FiniteFrame.restrict`. -/
theorem restrict_def {𝕜 ι : Type*} [Zero 𝕜] (s : Set ι) (d : EuclideanSpace 𝕜 ι) :
    restrict s d = WithLp.toLp 2 (s.indicator ⇑d) := rfl

@[simp, grind =]
theorem restrict_apply {𝕜 ι : Type*} [Zero 𝕜] (s : Set ι) (d : EuclideanSpace 𝕜 ι) (j : ι) :
    restrict s d j = s.indicator (⇑d) j := rfl

/-- Decomposition `d_s + d_{sᶜ} = d` into complementary coordinate restrictions. -/
theorem restrict_add_restrict_compl {𝕜 ι : Type*} [AddCommGroup 𝕜] (s : Set ι)
    (d : EuclideanSpace 𝕜 ι) :
    restrict s d + restrict sᶜ d = d := by
  ext j
  change s.indicator (⇑d) j + sᶜ.indicator (⇑d) j = d j
  by_cases hj : j ∈ s <;> simp [hj]

private lemma restrict_sub {𝕜 ι : Type*} [AddCommGroup 𝕜] (s : Set ι)
    (c d : EuclideanSpace 𝕜 ι) :
    restrict s (c - d) = restrict s c - restrict s d := by
  ext j
  change s.indicator (⇑c - ⇑d) j = s.indicator (⇑c) j - s.indicator (⇑d) j
  by_cases hj : j ∈ s <;> simp [hj]

/-- Exact `ℓ₁` additivity `l1Norm (restrict s d) + l1Norm (restrict sᶜ d) = l1Norm d` across
complementary coordinate sets. -/
theorem l1Norm_restrict_add_l1Norm_restrict_compl {𝕜 ι : Type*} [SeminormedAddCommGroup 𝕜]
    [Fintype ι] (s : Set ι) (d : EuclideanSpace 𝕜 ι) :
    l1Norm (restrict s d) + l1Norm (restrict sᶜ d) = l1Norm d := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j ∈ s <;> simp [hj]

private lemma l1Norm_restrict_finset {𝕜 ι : Type*} [SeminormedAddCommGroup 𝕜] [Fintype ι]
    (M : Finset ι) (d : EuclideanSpace 𝕜 ι) :
    l1Norm (restrict (↑M : Set ι) d) = ∑ j ∈ M, ‖d j‖ := by
  classical
  rw [l1Norm_def]
  simp only [restrict_apply, Set.indicator_apply, Finset.mem_coe, apply_ite norm, norm_zero,
    Finset.sum_ite_mem, Finset.univ_inter]

/-- Restricting `d` to a finset `M` leaves at most `M.card` nonzero coordinates. -/
theorem l0Count_restrict_finset_le_card {𝕜 ι : Type*} [Zero 𝕜] (M : Finset ι)
    (d : EuclideanSpace 𝕜 ι) :
    l0Count (restrict (↑M : Set ι) d) ≤ M.card := by
  rw [l0Count_def, ← Set.ncard_coe_finset M]
  refine Set.ncard_le_ncard (fun j hj ↦ ?_) M.finite_toSet
  by_contra hjM
  exact hj (Set.indicator_of_notMem hjM _)

/-- Restricting `d` to its own support leaves `d` unchanged. -/
theorem restrict_support_self {𝕜 ι : Type*} [Zero 𝕜] (d : EuclideanSpace 𝕜 ι) :
    restrict (Function.support (⇑d : ι → 𝕜)) d = d := by
  ext j
  by_cases hj : d j = 0 <;> simp [Function.mem_support, hj]

/-- Restricting `d` to the complement of its support yields `0`. -/
theorem restrict_compl_support_self {𝕜 ι : Type*} [AddCommGroup 𝕜] (d : EuclideanSpace 𝕜 ι) :
    restrict (Function.support (⇑d : ι → 𝕜))ᶜ d = 0 := by
  ext j
  change (Function.support (⇑d : ι → 𝕜))ᶜ.indicator (⇑d) j = 0
  by_cases hj : d j = 0 <;> simp [Function.mem_support, hj]

/-- For any nonzero vector `d ≠ 0`, `restrict s d ≠ -restrict sᶜ d`. -/
theorem restrict_ne_neg_restrict_compl_of_ne_zero {𝕜 ι : Type*} [AddCommGroup 𝕜] (s : Set ι)
    {d : EuclideanSpace 𝕜 ι} (hd : d ≠ 0) :
    restrict s d ≠ -restrict sᶜ d := by
  intro h
  apply hd
  rw [← restrict_add_restrict_compl s d, h, neg_add_cancel]

end Restrict

section MutualCoherence

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- Off-diagonal mutual coherence `max_{j ≠ k} ‖⟪τ j, τ k⟫_𝕜‖` of a family `τ : ι → H`, defined as
the real supremum over `{p : ι × ι | p.1 ≠ p.2}` (taking the value `0` when `ι` has at most one
element). -/
noncomputable def mutualCoherence (τ : ι → H) : ℝ :=
  sSup ((fun p : ι × ι ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖) '' {p : ι × ι | p.1 ≠ p.2})

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.mutualCoherence`. -/
theorem mutualCoherence_def (τ : ι → H) :
    mutualCoherence 𝕜 τ =
      sSup ((fun p : ι × ι ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖) '' {p : ι × ι | p.1 ≠ p.2}) := rfl

/-- Nonnegativity of `mutualCoherence 𝕜 τ`. -/
theorem mutualCoherence_nonneg (τ : ι → H) : 0 ≤ mutualCoherence 𝕜 τ := by
  rw [mutualCoherence_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, -, rfl⟩
  exact norm_nonneg _

variable [Finite ι]

/-- Every off-diagonal inner product `‖⟪τ j, τ k⟫_𝕜‖` (`j ≠ k`) of a finite family is bounded
above by `mutualCoherence 𝕜 τ`. -/
theorem norm_inner_le_mutualCoherence (τ : ι → H) {j k : ι} (hjk : j ≠ k) :
    ‖⟪τ j, τ k⟫_𝕜‖ ≤ mutualCoherence 𝕜 τ := by
  rw [mutualCoherence_def]
  exact le_csSup (Set.toFinite _).bddAbove ⟨(j, k), hjk, rfl⟩

/-- For any nonnegative threshold `0 ≤ C`, `mutualCoherence 𝕜 τ ≤ C` if and only if
`‖⟪τ j, τ k⟫_𝕜‖ ≤ C` for all distinct indices `j ≠ k`. -/
theorem mutualCoherence_le_iff {τ : ι → H} {C : ℝ} (hC : 0 ≤ C) :
    mutualCoherence 𝕜 τ ≤ C ↔ ∀ j k : ι, j ≠ k → ‖⟪τ j, τ k⟫_𝕜‖ ≤ C := by
  refine ⟨fun h j k hjk ↦ (norm_inner_le_mutualCoherence τ hjk).trans h, fun h ↦ ?_⟩
  rw [mutualCoherence_def]
  refine Real.sSup_le ?_ hC
  rintro _ ⟨⟨j, k⟩, hjk, rfl⟩
  exact h j k hjk

/-- On a finite index type with at least two elements, `mutualCoherence 𝕜 τ` is attained at some
off-diagonal pair `j ≠ k`. -/
theorem exists_ne_norm_inner_eq_mutualCoherence [Nontrivial ι] (τ : ι → H) :
    ∃ j k : ι, j ≠ k ∧ ‖⟪τ j, τ k⟫_𝕜‖ = mutualCoherence 𝕜 τ := by
  obtain ⟨j₀, k₀, hne₀⟩ := exists_pair_ne ι
  set S : Set ℝ := (fun p : ι × ι ↦ ‖⟪τ p.1, τ p.2⟫_𝕜‖) '' {p : ι × ι | p.1 ≠ p.2}
  have hne : S.Nonempty := ⟨‖⟪τ j₀, τ k₀⟫_𝕜‖, ⟨(j₀, k₀), hne₀, rfl⟩⟩
  obtain ⟨⟨j, k⟩, hjk, heq⟩ := S.toFinite.isCompact.sSup_mem hne
  exact ⟨j, k, hjk, heq⟩

end MutualCoherence

/-! ### Sparse Representation Problems, Null Space Property, and Sparsity Theorem -/

section Sparsity

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype ι]

variable (𝕜) in
/-- `c : EuclideanSpace 𝕜 ι` is the unique solution to the `ℓ₀`-minimization problem
`minimize ‖d‖₀ subject to θ_τ* d = h` if `θ_τ* c = h` and every `d ≠ c` with `θ_τ* d = h`
satisfies `l0Count c < l0Count d`. -/
def IsUniqueL0Solution (τ : ι → H) (h : H) (c : EuclideanSpace 𝕜 ι) : Prop :=
  TauCeti.synthesisMap 𝕜 τ c = h ∧
    ∀ d : EuclideanSpace 𝕜 ι, TauCeti.synthesisMap 𝕜 τ d = h → d ≠ c → l0Count c < l0Count d

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.IsUniqueL0Solution`. -/
theorem isUniqueL0Solution_def (τ : ι → H) (h : H) (c : EuclideanSpace 𝕜 ι) :
    IsUniqueL0Solution 𝕜 τ h c = (TauCeti.synthesisMap 𝕜 τ c = h ∧
      ∀ d : EuclideanSpace 𝕜 ι,
        TauCeti.synthesisMap 𝕜 τ d = h → d ≠ c → l0Count c < l0Count d) := rfl

@[simp, grind =]
theorem isUniqueL0Solution_iff {τ : ι → H} {h : H} {c : EuclideanSpace 𝕜 ι} :
    IsUniqueL0Solution 𝕜 τ h c ↔ TauCeti.synthesisMap 𝕜 τ c = h ∧
      ∀ d : EuclideanSpace 𝕜 ι,
        TauCeti.synthesisMap 𝕜 τ d = h → d ≠ c → l0Count c < l0Count d := Iff.rfl

/-- Feasibility `TauCeti.synthesisMap 𝕜 τ c = h` of a unique `ℓ₀` solution. -/
theorem IsUniqueL0Solution.synthesisMap_eq {τ : ι → H} {h : H} {c : EuclideanSpace 𝕜 ι}
    (hc : IsUniqueL0Solution 𝕜 τ h c) :
    TauCeti.synthesisMap 𝕜 τ c = h :=
  hc.1

/-- Strict `ℓ₀` optimality `l0Count c < l0Count d` against any distinct feasible `d ≠ c`. -/
theorem IsUniqueL0Solution.lt_of_ne {τ : ι → H} {h : H} {c d : EuclideanSpace 𝕜 ι}
    (hc : IsUniqueL0Solution 𝕜 τ h c) (hd : TauCeti.synthesisMap 𝕜 τ d = h) (hne : d ≠ c) :
    l0Count c < l0Count d :=
  hc.2 d hd hne

/-- Weak `ℓ₀` optimality `l0Count c ≤ l0Count d` against any feasible `d`. -/
theorem IsUniqueL0Solution.le {τ : ι → H} {h : H} {c d : EuclideanSpace 𝕜 ι}
    (hc : IsUniqueL0Solution 𝕜 τ h c) (hd : TauCeti.synthesisMap 𝕜 τ d = h) :
    l0Count c ≤ l0Count d := by
  by_cases hne : d = c
  · subst hne; exact le_rfl
  · exact (hc.lt_of_ne hd hne).le

/-- Any feasible `d` with `l0Count d ≤ l0Count c` coincides with the unique `ℓ₀` solution `c`. -/
theorem IsUniqueL0Solution.eq_of_l0Count_le {τ : ι → H} {h : H} {c d : EuclideanSpace 𝕜 ι}
    (hc : IsUniqueL0Solution 𝕜 τ h c) (hd : TauCeti.synthesisMap 𝕜 τ d = h)
    (hle : l0Count d ≤ l0Count c) :
    d = c := by
  by_contra hne
  exact (hc.lt_of_ne hd hne).not_ge hle

/-- Uniqueness of solutions satisfying `IsUniqueL0Solution 𝕜 τ h`. -/
theorem IsUniqueL0Solution.unique {τ : ι → H} {h : H} {c d : EuclideanSpace 𝕜 ι}
    (hc : IsUniqueL0Solution 𝕜 τ h c) (hd : IsUniqueL0Solution 𝕜 τ h d) :
    c = d :=
  hd.eq_of_l0Count_le hc.synthesisMap_eq (hc.le hd.synthesisMap_eq)

variable (𝕜) in
/-- `c : EuclideanSpace 𝕜 ι` is the unique solution to the `ℓ₁`-minimization problem
`minimize ‖d‖₁ subject to θ_τ* d = h` if `θ_τ* c = h` and every `d ≠ c` with `θ_τ* d = h`
satisfies `l1Norm c < l1Norm d`. -/
def IsUniqueL1Solution (τ : ι → H) (h : H) (c : EuclideanSpace 𝕜 ι) : Prop :=
  TauCeti.synthesisMap 𝕜 τ c = h ∧
    ∀ d : EuclideanSpace 𝕜 ι, TauCeti.synthesisMap 𝕜 τ d = h → d ≠ c → l1Norm c < l1Norm d

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.IsUniqueL1Solution`. -/
theorem isUniqueL1Solution_def (τ : ι → H) (h : H) (c : EuclideanSpace 𝕜 ι) :
    IsUniqueL1Solution 𝕜 τ h c = (TauCeti.synthesisMap 𝕜 τ c = h ∧
      ∀ d : EuclideanSpace 𝕜 ι,
        TauCeti.synthesisMap 𝕜 τ d = h → d ≠ c → l1Norm c < l1Norm d) := rfl

@[simp, grind =]
theorem isUniqueL1Solution_iff {τ : ι → H} {h : H} {c : EuclideanSpace 𝕜 ι} :
    IsUniqueL1Solution 𝕜 τ h c ↔ TauCeti.synthesisMap 𝕜 τ c = h ∧
      ∀ d : EuclideanSpace 𝕜 ι,
        TauCeti.synthesisMap 𝕜 τ d = h → d ≠ c → l1Norm c < l1Norm d := Iff.rfl

/-- Feasibility `TauCeti.synthesisMap 𝕜 τ c = h` of a unique `ℓ₁` solution. -/
theorem IsUniqueL1Solution.synthesisMap_eq {τ : ι → H} {h : H} {c : EuclideanSpace 𝕜 ι}
    (hc : IsUniqueL1Solution 𝕜 τ h c) :
    TauCeti.synthesisMap 𝕜 τ c = h :=
  hc.1

/-- Strict `ℓ₁` optimality `l1Norm c < l1Norm d` against any distinct feasible `d ≠ c`. -/
theorem IsUniqueL1Solution.lt_of_ne {τ : ι → H} {h : H} {c d : EuclideanSpace 𝕜 ι}
    (hc : IsUniqueL1Solution 𝕜 τ h c) (hd : TauCeti.synthesisMap 𝕜 τ d = h) (hne : d ≠ c) :
    l1Norm c < l1Norm d :=
  hc.2 d hd hne

/-- Weak `ℓ₁` optimality `l1Norm c ≤ l1Norm d` against any feasible `d`. -/
theorem IsUniqueL1Solution.le {τ : ι → H} {h : H} {c d : EuclideanSpace 𝕜 ι}
    (hc : IsUniqueL1Solution 𝕜 τ h c) (hd : TauCeti.synthesisMap 𝕜 τ d = h) :
    l1Norm c ≤ l1Norm d := by
  by_cases hne : d = c
  · subst hne; exact le_rfl
  · exact (hc.lt_of_ne hd hne).le

/-- Any feasible `d` with `l1Norm d ≤ l1Norm c` coincides with the unique `ℓ₁` solution `c`. -/
theorem IsUniqueL1Solution.eq_of_l1Norm_le {τ : ι → H} {h : H} {c d : EuclideanSpace 𝕜 ι}
    (hc : IsUniqueL1Solution 𝕜 τ h c) (hd : TauCeti.synthesisMap 𝕜 τ d = h)
    (hle : l1Norm d ≤ l1Norm c) :
    d = c := by
  by_contra hne
  exact (hc.lt_of_ne hd hne).not_ge hle

/-- Uniqueness of solutions satisfying `IsUniqueL1Solution 𝕜 τ h`. -/
theorem IsUniqueL1Solution.unique {τ : ι → H} {h : H} {c d : EuclideanSpace 𝕜 ι}
    (hc : IsUniqueL1Solution 𝕜 τ h c) (hd : IsUniqueL1Solution 𝕜 τ h d) :
    c = d :=
  hd.eq_of_l1Norm_le hc.synthesisMap_eq (hc.le hd.synthesisMap_eq)

variable (𝕜) in
/-- A finite family `τ : ι → H` satisfies the classical null space property of order `k` over `𝕜`
if for every coordinate subset `M : Finset ι` with `M.card ≤ k` and every nonzero vector `d ≠ 0` in
`LinearMap.ker (TauCeti.synthesisMap 𝕜 τ)`, `l1Norm (restrict M d) < (1 / 2) * l1Norm d`. -/
def HasNullSpaceProperty (k : ℕ) (τ : ι → H) : Prop :=
  ∀ M : Finset ι, M.card ≤ k →
    ∀ d ∈ LinearMap.ker (TauCeti.synthesisMap 𝕜 τ), d ≠ 0 →
      l1Norm (restrict (↑M : Set ι) d) < (1 / 2 : ℝ) * l1Norm d

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.HasNullSpaceProperty`. -/
theorem hasNullSpaceProperty_def (k : ℕ) (τ : ι → H) :
    HasNullSpaceProperty 𝕜 k τ = (∀ M : Finset ι, M.card ≤ k →
      ∀ d ∈ LinearMap.ker (TauCeti.synthesisMap 𝕜 τ), d ≠ 0 →
        l1Norm (restrict (↑M : Set ι) d) < (1 / 2 : ℝ) * l1Norm d) := rfl

@[simp, grind =]
theorem hasNullSpaceProperty_iff {k : ℕ} {τ : ι → H} :
    HasNullSpaceProperty 𝕜 k τ ↔ ∀ M : Finset ι, M.card ≤ k →
      ∀ d ∈ LinearMap.ker (TauCeti.synthesisMap 𝕜 τ), d ≠ 0 →
        l1Norm (restrict (↑M : Set ι) d) < (1 / 2 : ℝ) * l1Norm d := Iff.rfl

/-- Classical null space property equivalence: `τ` satisfies `HasNullSpaceProperty 𝕜 k τ` if and
only if every `c : EuclideanSpace 𝕜 ι` with `l0Count c ≤ k` is the unique `ℓ₁` solution for
`h = TauCeti.synthesisMap 𝕜 τ c`. -/
theorem hasNullSpaceProperty_iff_isUniqueL1Solution {k : ℕ} {τ : ι → H} :
    HasNullSpaceProperty 𝕜 k τ ↔
      ∀ (h : H) (c : EuclideanSpace 𝕜 ι),
        h = TauCeti.synthesisMap 𝕜 τ c → l0Count c ≤ k → IsUniqueL1Solution 𝕜 τ h c := by
  refine ⟨fun hnsp h c hh hc ↦ ?_, fun huniq M hM d hd_ker hd0 ↦ ?_⟩
  · refine ⟨hh.symm, fun b hb hne ↦ ?_⟩
    classical
    set M : Finset ι := Finset.univ.filter fun j : ι ↦ c j ≠ 0
    have hM_set : (↑M : Set ι) = Function.support (⇑c : ι → 𝕜) := by
      ext j
      simp [M, Function.mem_support]
    have hM_card : M.card ≤ k := by
      rw [← l0Count_eq_card_filter c]
      exact hc
    set a : EuclideanSpace 𝕜 ι := b - c
    have ha0 : a ≠ 0 := sub_ne_zero.mpr hne
    have ha_ker : a ∈ LinearMap.ker (TauCeti.synthesisMap 𝕜 τ) := by
      rw [LinearMap.mem_ker, map_sub, hb, ← hh, sub_self]
    have ha_nsp : l1Norm (restrict (↑M : Set ι) a) < (1 / 2 : ℝ) * l1Norm a :=
      hnsp M hM_card a ha_ker ha0
    have ha_split : l1Norm (restrict (↑M : Set ι) a) + l1Norm (restrict (↑M : Set ι)ᶜ a) =
        l1Norm a :=
      l1Norm_restrict_add_l1Norm_restrict_compl (↑M : Set ι) a
    have ha_lt : l1Norm (restrict (↑M : Set ι) a) < l1Norm (restrict (↑M : Set ι)ᶜ a) := by
      linarith
    have hc_M : restrict (↑M : Set ι) c = c := by
      rw [hM_set, restrict_support_self]
    have hc_Mc : restrict (↑M : Set ι)ᶜ c = 0 := by
      rw [hM_set, restrict_compl_support_self]
    have ha_Mc : restrict (↑M : Set ι)ᶜ a = restrict (↑M : Set ι)ᶜ b := by
      rw [show a = b - c from rfl, restrict_sub, hc_Mc, sub_zero]
    have hdiff_M : l1Norm c - l1Norm (restrict (↑M : Set ι) b) ≤
        l1Norm (restrict (↑M : Set ι) a) := by
      calc l1Norm c - l1Norm (restrict (↑M : Set ι) b)
          = l1Norm (restrict (↑M : Set ι) c) - l1Norm (restrict (↑M : Set ι) b) := by rw [hc_M]
        _ ≤ l1Norm (restrict (↑M : Set ι) c - restrict (↑M : Set ι) b) := sub_l1Norm_le _ _
        _ = l1Norm (-(restrict (↑M : Set ι) a)) := by
              rw [show a = b - c from rfl, restrict_sub, neg_sub]
        _ = l1Norm (restrict (↑M : Set ι) a) := l1Norm_neg _
    have hb_split : l1Norm (restrict (↑M : Set ι) b) + l1Norm (restrict (↑M : Set ι)ᶜ b) =
        l1Norm b :=
      l1Norm_restrict_add_l1Norm_restrict_compl (↑M : Set ι) b
    rw [ha_Mc] at ha_lt
    linarith
  · set c : EuclideanSpace 𝕜 ι := restrict (↑M : Set ι) d
    set b : EuclideanSpace 𝕜 ι := -restrict (↑M : Set ι)ᶜ d
    have hc_le : l0Count c ≤ k := (l0Count_restrict_finset_le_card M d).trans hM
    have hcu : IsUniqueL1Solution 𝕜 τ (TauCeti.synthesisMap 𝕜 τ c) c :=
      huniq (TauCeti.synthesisMap 𝕜 τ c) c rfl hc_le
    have hb_syn : TauCeti.synthesisMap 𝕜 τ b = TauCeti.synthesisMap 𝕜 τ c := by
      have hsum : TauCeti.synthesisMap 𝕜 τ c + TauCeti.synthesisMap 𝕜 τ (restrict (↑M : Set ι)ᶜ d) =
          0 := by
        rw [← map_add, restrict_add_restrict_compl, LinearMap.mem_ker.mp hd_ker]
      rw [show b = -restrict (↑M : Set ι)ᶜ d from rfl, map_neg]
      exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hsum)
    have hbc : b ≠ c :=
      (restrict_ne_neg_restrict_compl_of_ne_zero (↑M : Set ι) hd0).symm
    have hlt : l1Norm c < l1Norm (restrict (↑M : Set ι)ᶜ d) := by
      have h := hcu.lt_of_ne hb_syn hbc
      rwa [show b = -restrict (↑M : Set ι)ᶜ d from rfl, l1Norm_neg] at h
    have hsplit : l1Norm c + l1Norm (restrict (↑M : Set ι)ᶜ d) = l1Norm d :=
      l1Norm_restrict_add_l1Norm_restrict_compl (↑M : Set ι) d
    linarith

end Sparsity

section CoherenceBounds

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Equivalence between the extended-nonnegative-real coherence bound
`(l0Count c : ℝ≥0∞) < (1 / 2) * (1 + 1 / ENNReal.ofReal (mutualCoherence 𝕜 τ))` (which handles
`mutualCoherence 𝕜 τ = 0` via `1 / 0 = ⊤` in `ℝ≥0∞`) and the division-free real inequality
`(2 * l0Count c - 1) * mutualCoherence 𝕜 τ < 1`. -/
theorem coherence_ennreal_lt_iff_mul_lt {τ : ι → H} {c : EuclideanSpace 𝕜 ι} :
    ((l0Count c : ℝ≥0∞) <
      (1 / 2 : ℝ≥0∞) * (1 + 1 / ENNReal.ofReal (mutualCoherence 𝕜 τ))) ↔
      (2 * (l0Count c : ℝ) - 1) * mutualCoherence 𝕜 τ < 1 := by
  set μ : ℝ := mutualCoherence 𝕜 τ
  have hμ_nn : 0 ≤ μ := mutualCoherence_nonneg τ
  rcases hμ_nn.eq_or_lt with h0 | hpos
  · rw [← h0, ENNReal.ofReal_zero, ENNReal.div_zero one_ne_zero, add_top,
      ENNReal.mul_top (by simp), mul_zero]
    exact ⟨fun _ ↦ zero_lt_one, fun _ ↦ ENNReal.natCast_lt_top (l0Count c)⟩
  · have hrhs_pos : 0 < (1 / 2 : ℝ) * (1 + 1 / μ) := by positivity
    have heq : (1 / 2 : ℝ≥0∞) * (1 + 1 / ENNReal.ofReal μ) =
        ENNReal.ofReal ((1 / 2 : ℝ) * (1 + 1 / μ)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos zero_lt_two,
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_one]
    rw [heq, ← ENNReal.ofReal_natCast (l0Count c), ENNReal.ofReal_lt_ofReal_iff hrhs_pos,
      ← lt_div_iff₀ hpos]
    constructor <;> intro h <;> linarith

/-- When `0 < mutualCoherence 𝕜 τ`, the `ℝ≥0∞` coherence bound is equivalent to the real inequality
`(l0Count c : ℝ) < (1 / 2) * (1 + 1 / mutualCoherence 𝕜 τ)`. -/
theorem coherence_ennreal_lt_iff_real_lt {τ : ι → H} {c : EuclideanSpace 𝕜 ι}
    (hμ : 0 < mutualCoherence 𝕜 τ) :
    ((l0Count c : ℝ≥0∞) <
      (1 / 2 : ℝ≥0∞) * (1 + 1 / ENNReal.ofReal (mutualCoherence 𝕜 τ))) ↔
      (l0Count c : ℝ) < (1 / 2 : ℝ) * (1 + 1 / mutualCoherence 𝕜 τ) := by
  rw [coherence_ennreal_lt_iff_mul_lt, ← lt_div_iff₀ hμ]
  constructor <;> intro h <;> linarith

end CoherenceBounds

section DEGNTheorem

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Fintype ι]

private lemma one_add_mutualCoherence_mul_norm_le {τ : ι → H} (hunit : IsUnitNorm τ)
    {d : EuclideanSpace 𝕜 ι} (hd_ker : d ∈ LinearMap.ker (TauCeti.synthesisMap 𝕜 τ)) (k : ι) :
    (1 + mutualCoherence 𝕜 τ) * ‖d k‖ ≤ mutualCoherence 𝕜 τ * l1Norm d := by
  classical
  have hsyn : ∑ j : ι, d j • τ j = 0 := by
    rw [← TauCeti.synthesisMap_apply]
    exact LinearMap.mem_ker.mp hd_ker
  have hinner : ∑ j : ι, d j * ⟪τ k, τ j⟫_𝕜 = 0 := by
    have h0 : ⟪τ k, ∑ j : ι, d j • τ j⟫_𝕜 = 0 := by rw [hsyn, inner_zero_right]
    rwa [inner_sum, Finset.sum_congr rfl fun j _ ↦ inner_smul_right (τ k) (τ j) (d j)] at h0
  have hsplit : ∑ j ∈ Finset.univ.erase k, d j * ⟪τ k, τ j⟫_𝕜 + d k = 0 := by
    have he := Finset.sum_erase_add Finset.univ (fun j ↦ d j * ⟪τ k, τ j⟫_𝕜) (Finset.mem_univ k)
    rw [hunit.inner_self_eq_one k, mul_one, hinner] at he
    exact he
  have hdk : d k = -∑ j ∈ Finset.univ.erase k, d j * ⟪τ k, τ j⟫_𝕜 :=
    eq_neg_of_add_eq_zero_right hsplit
  have hnorm : ‖d k‖ ≤ (l1Norm d - ‖d k‖) * mutualCoherence 𝕜 τ := by
    calc ‖d k‖
        = ‖∑ j ∈ Finset.univ.erase k, d j * ⟪τ k, τ j⟫_𝕜‖ := by rw [hdk, norm_neg]
      _ ≤ ∑ j ∈ Finset.univ.erase k, ‖d j * ⟪τ k, τ j⟫_𝕜‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.univ.erase k, ‖d j‖ * ‖⟪τ k, τ j⟫_𝕜‖ :=
            Finset.sum_congr rfl fun j _ ↦ norm_mul _ _
      _ ≤ ∑ j ∈ Finset.univ.erase k, ‖d j‖ * mutualCoherence 𝕜 τ := by
            refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact norm_inner_le_mutualCoherence τ (Finset.ne_of_mem_erase hj).symm
      _ = (∑ j ∈ Finset.univ.erase k, ‖d j‖) * mutualCoherence 𝕜 τ := (Finset.sum_mul _ _ _).symm
      _ = (l1Norm d - ‖d k‖) * mutualCoherence 𝕜 τ := by
            have hl1 := Finset.sum_erase_add Finset.univ (fun j ↦ ‖d j‖) (Finset.mem_univ k)
            rw [← l1Norm_def] at hl1
            rw [eq_sub_of_add_eq hl1]
  linarith

private lemma hasNullSpaceProperty_of_mul_mutualCoherence_lt_one {τ : ι → H} {m : ℕ}
    (hunit : IsUnitNorm τ) (hm : (2 * (m : ℝ) - 1) * mutualCoherence 𝕜 τ < 1) :
    HasNullSpaceProperty 𝕜 m τ := by
  intro M hM d hd_ker hd0
  set μ : ℝ := mutualCoherence 𝕜 τ
  have hμ_nn : 0 ≤ μ := mutualCoherence_nonneg τ
  have h1μ_pos : 0 < 1 + μ := by linarith
  have hd_pos : 0 < l1Norm d := l1Norm_pos_of_ne_zero hd0
  have hsum : (1 + μ) * l1Norm (restrict (↑M : Set ι) d) ≤ (M.card : ℝ) * (μ * l1Norm d) := by
    rw [l1Norm_restrict_finset, Finset.mul_sum]
    calc ∑ k ∈ M, (1 + μ) * ‖d k‖
        ≤ ∑ _k ∈ M, μ * l1Norm d :=
          Finset.sum_le_sum fun k _ ↦ one_add_mutualCoherence_mul_norm_le hunit hd_ker k
      _ = (M.card : ℝ) * (μ * l1Norm d) := by simp
  have hcard_le : (M.card : ℝ) * (μ * l1Norm d) ≤ ((m : ℝ) * μ) * l1Norm d := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (mul_nonneg hμ_nn hd_pos.le)
  have hm_lt : ((m : ℝ) * μ) * l1Norm d < (1 + μ) * ((1 / 2 : ℝ) * l1Norm d) := by
    have hcoeff : (m : ℝ) * μ < (1 + μ) * (1 / 2 : ℝ) := by linarith
    have hmul := mul_lt_mul_of_pos_right hcoeff hd_pos
    linarith
  exact lt_of_mul_lt_mul_left (hsum.trans_lt (hcard_le.trans_lt hm_lt)) h1μ_pos.le

/-- **Donoho--Elad--Gribonval--Nielsen--Fuchs Sparsity Theorem** (`ℝ≥0∞` coherence form, valid
for any unit-norm finite dictionary `τ`, including orthonormal bases with `mutualCoherence = 0`):
if `h = TauCeti.synthesisMap 𝕜 τ c` and
`(l0Count c : ℝ≥0∞) < (1 / 2) * (1 + 1 / ENNReal.ofReal (mutualCoherence 𝕜 τ))`, then `c` is the
unique solution to both the `ℓ₁` and `ℓ₀` sparse representation problems. -/
theorem isUniqueL1Solution_and_isUniqueL0Solution_of_coherence_ennreal
    {τ : ι → H} {h : H} {c : EuclideanSpace 𝕜 ι}
    (hunit : IsUnitNorm τ) (hh : h = TauCeti.synthesisMap 𝕜 τ c)
    (hc : (l0Count c : ℝ≥0∞) <
      (1 / 2 : ℝ≥0∞) * (1 + 1 / ENNReal.ofReal (mutualCoherence 𝕜 τ))) :
    IsUniqueL1Solution 𝕜 τ h c ∧ IsUniqueL0Solution 𝕜 τ h c := by
  have hnsp : HasNullSpaceProperty 𝕜 (l0Count c) τ :=
    hasNullSpaceProperty_of_mul_mutualCoherence_lt_one hunit
      (coherence_ennreal_lt_iff_mul_lt.mp hc)
  have hc1 : IsUniqueL1Solution 𝕜 τ h c :=
    hasNullSpaceProperty_iff_isUniqueL1Solution.mp hnsp h c hh le_rfl
  refine ⟨hc1, hh.symm, fun d hd hne ↦ ?_⟩
  by_contra hnot_lt
  have hd1 : IsUniqueL1Solution 𝕜 τ h d :=
    hasNullSpaceProperty_iff_isUniqueL1Solution.mp hnsp h d hd.symm (not_lt.mp hnot_lt)
  exact hne (hd1.unique hc1)

/-- **Donoho--Elad--Gribonval--Nielsen--Fuchs Sparsity Theorem** (real coherence form): for any
unit-norm finite dictionary `τ` with `0 < mutualCoherence 𝕜 τ`, if `h = TauCeti.synthesisMap 𝕜 τ c`
and `(l0Count c : ℝ) < (1 / 2) * (1 + 1 / mutualCoherence 𝕜 τ)`, then `c` is the unique solution to
both the `ℓ₁` and `ℓ₀` sparse representation problems. -/
theorem isUniqueL1Solution_and_isUniqueL0Solution_of_coherence
    {τ : ι → H} {h : H} {c : EuclideanSpace 𝕜 ι}
    (hunit : IsUnitNorm τ) (hμ : 0 < mutualCoherence 𝕜 τ)
    (hh : h = TauCeti.synthesisMap 𝕜 τ c)
    (hc : (l0Count c : ℝ) < (1 / 2 : ℝ) * (1 + 1 / mutualCoherence 𝕜 τ)) :
    IsUniqueL1Solution 𝕜 τ h c ∧ IsUniqueL0Solution 𝕜 τ h c :=
  isUniqueL1Solution_and_isUniqueL0Solution_of_coherence_ennreal hunit hh
    ((coherence_ennreal_lt_iff_real_lt hμ).mpr hc)

/-- Combined normalized-frame synthesis surjectivity and unique `ℓ₁`/`ℓ₀` sparse recovery (`ℝ≥0∞`
coherence form): every `y : H` admits a synthesis representation `θ_τ* d = y`, and any `c` with
`h = θ_τ* c` satisfying `(l0Count c : ℝ≥0∞) < (1 / 2) * (1 + 1 / ENNReal.ofReal μ)` is the unique
`ℓ₁` and `ℓ₀` solution for `h`. -/
theorem IsNormalizedFrame.exists_synthesis_and_unique_l1_l0_of_coherence_ennreal
    {τ : ι → H} {h : H} {c : EuclideanSpace 𝕜 ι}
    (hτ : IsNormalizedFrame 𝕜 τ) (hh : h = TauCeti.synthesisMap 𝕜 τ c)
    (hc : (l0Count c : ℝ≥0∞) <
      (1 / 2 : ℝ≥0∞) * (1 + 1 / ENNReal.ofReal (mutualCoherence 𝕜 τ))) :
    (∀ y : H, ∃ d : EuclideanSpace 𝕜 ι, TauCeti.synthesisMap 𝕜 τ d = y) ∧
      (IsUniqueL1Solution 𝕜 τ h c ∧ IsUniqueL0Solution 𝕜 τ h c) :=
  ⟨IsFrame.surjective_synthesisMap hτ.isFrame,
    isUniqueL1Solution_and_isUniqueL0Solution_of_coherence_ennreal hτ.isUnitNorm hh hc⟩

/-- Combined normalized-frame synthesis surjectivity and unique `ℓ₁`/`ℓ₀` sparse recovery (real
coherence form): for any normalized frame `τ` with `0 < mutualCoherence 𝕜 τ`, every `y : H` admits
a synthesis representation `θ_τ* d = y`, and any `c` with `h = θ_τ* c` satisfying
`(l0Count c : ℝ) < (1 / 2) * (1 + 1 / mutualCoherence 𝕜 τ)` is the unique `ℓ₁` and `ℓ₀` solution
for `h`. -/
theorem IsNormalizedFrame.exists_synthesis_and_unique_l1_l0_of_coherence
    {τ : ι → H} {h : H} {c : EuclideanSpace 𝕜 ι}
    (hτ : IsNormalizedFrame 𝕜 τ) (hμ : 0 < mutualCoherence 𝕜 τ)
    (hh : h = TauCeti.synthesisMap 𝕜 τ c)
    (hc : (l0Count c : ℝ) < (1 / 2 : ℝ) * (1 + 1 / mutualCoherence 𝕜 τ)) :
    (∀ y : H, ∃ d : EuclideanSpace 𝕜 ι, TauCeti.synthesisMap 𝕜 τ d = y) ∧
      (IsUniqueL1Solution 𝕜 τ h c ∧ IsUniqueL0Solution 𝕜 τ h c) :=
  ⟨IsFrame.surjective_synthesisMap hτ.isFrame,
    isUniqueL1Solution_and_isUniqueL0Solution_of_coherence hτ.isUnitNorm hμ hh hc⟩

end DEGNTheorem

/-! ### Concrete Overcomplete Witness and Boundary Sharpness on `EuclideanSpace ℝ (Fin 2)` -/

section MercedesBenzWitness

/-- The 3-vector normalized Mercedes-Benz frame `((1, 0), (-1/2, √3/2), (-1/2, -√3/2))` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def mercedesBenzNormalized : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 0]
  | 1 => WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2]
  | 2 => WithLp.toLp 2 ![-1 / 2, -Real.sqrt 3 / 2]

private lemma norm_sq_finTwo_real (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- `mercedesBenzNormalized` is a `(3 / 2)`-tight frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isTight_mercedesBenzNormalized : IsTight ℝ (3 / 2) mercedesBenzNormalized := by
  rw [isTight_iff]
  refine ⟨by norm_num, fun x ↦ ?_⟩
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : ⟪mercedesBenzNormalized 0, x⟫_ℝ = x 0 := by
    simp [mercedesBenzNormalized, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  have h1 : ⟪mercedesBenzNormalized 1, x⟫_ℝ = -1 / 2 * x 0 + Real.sqrt 3 / 2 * x 1 := by
    simp [mercedesBenzNormalized, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    ring
  have h2 : ⟪mercedesBenzNormalized 2, x⟫_ℝ = -1 / 2 * x 0 + -(Real.sqrt 3 / 2) * x 1 := by
    simp [mercedesBenzNormalized, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    ring
  rw [Fin.sum_univ_three, h0, h1, h2, norm_sq_finTwo_real]
  simp only [Real.norm_eq_abs, sq_abs]
  calc x 0 ^ 2 + (-1 / 2 * x 0 + Real.sqrt 3 / 2 * x 1) ^ 2 +
        (-1 / 2 * x 0 + -(Real.sqrt 3 / 2) * x 1) ^ 2
      = 3 / 2 * x 0 ^ 2 + 1 / 2 * Real.sqrt 3 ^ 2 * x 1 ^ 2 := by ring
    _ = 3 / 2 * (x 0 ^ 2 + x 1 ^ 2) := by rw [hsq3]; ring

/-- Every vector of `mercedesBenzNormalized` has unit Euclidean norm. -/
theorem isUnitNorm_mercedesBenzNormalized : IsUnitNorm mercedesBenzNormalized := by
  intro j
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ‖mercedesBenzNormalized j‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_finTwo_real]
    fin_cases j
    · simp [mercedesBenzNormalized]
    · simp only [mercedesBenzNormalized, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [hsq3]
    · simp only [mercedesBenzNormalized, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      nlinarith [hsq3]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- `mercedesBenzNormalized` is a normalized frame on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isNormalizedFrame_mercedesBenzNormalized :
    IsNormalizedFrame ℝ mercedesBenzNormalized :=
  ⟨isTight_mercedesBenzNormalized.isFrame, isUnitNorm_mercedesBenzNormalized⟩

private lemma inner_mercedesBenzNormalized_of_ne {j k : Fin 3} (hjk : j ≠ k) :
    ⟪mercedesBenzNormalized j, mercedesBenzNormalized k⟫_ℝ = -1 / 2 := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases j <;> fin_cases k <;> try contradiction
  all_goals
    simp only [mercedesBenzNormalized, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [hsq3]

/-- The off-diagonal mutual coherence of `mercedesBenzNormalized` equals `1 / 2`, so the sparsity
threshold `(1 / 2) * (1 + 1 / μ)` equals `3 / 2`. -/
theorem mutualCoherence_mercedesBenzNormalized :
    mutualCoherence ℝ mercedesBenzNormalized = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [mutualCoherence_le_iff (by norm_num)]
    intro j k hjk
    rw [inner_mercedesBenzNormalized_of_ne hjk, Real.norm_eq_abs]
    norm_num
  · have h01 : (0 : Fin 3) ≠ 1 := by decide
    have hle := norm_inner_le_mutualCoherence (𝕜 := ℝ) mercedesBenzNormalized h01
    rw [inner_mercedesBenzNormalized_of_ne h01, Real.norm_eq_abs] at hle
    norm_num at hle
    exact hle

/-- `mercedesBenzNormalized` is genuinely overcomplete: the kernel of its synthesis map is
nontrivial (`(1, 1, 1)` synthesizes to `0`). -/
theorem ker_synthesisMap_mercedesBenzNormalized_ne_bot :
    LinearMap.ker (TauCeti.synthesisMap ℝ mercedesBenzNormalized) ≠ ⊥ := by
  intro hbot
  set w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  have hw_ker : w ∈ LinearMap.ker (TauCeti.synthesisMap ℝ mercedesBenzNormalized) := by
    rw [LinearMap.mem_ker, TauCeti.synthesisMap_apply, Fin.sum_univ_three]
    ext i
    fin_cases i <;>
      simp [w, mercedesBenzNormalized] <;> ring
  have hw0 : w = 0 := (Submodule.mem_bot ℝ).mp (hbot ▸ hw_ker)
  have h10 : (1 : ℝ) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hw0
  norm_num at h10

/-- Positive 1-sparse recovery witness: `c = EuclideanSpace.single 0 2` satisfies
`l0Count c = 1 < 3 / 2` and is the unique `ℓ₁` and `ℓ₀` solution for its synthesized signal under
the overcomplete frame `mercedesBenzNormalized`. -/
theorem unique_l1_l0_single_mercedesBenzNormalized :
    l0Count (EuclideanSpace.single (0 : Fin 3) (2 : ℝ)) = 1 ∧
      IsUniqueL1Solution ℝ mercedesBenzNormalized
        (TauCeti.synthesisMap ℝ mercedesBenzNormalized (EuclideanSpace.single 0 2))
        (EuclideanSpace.single 0 2) ∧
      IsUniqueL0Solution ℝ mercedesBenzNormalized
        (TauCeti.synthesisMap ℝ mercedesBenzNormalized (EuclideanSpace.single 0 2))
        (EuclideanSpace.single 0 2) := by
  classical
  set c : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 2
  have hc0 : l0Count c = 1 := by
    rw [l0Count_eq_card_filter]
    have hfilt : (Finset.univ.filter fun j : Fin 3 ↦ c j ≠ 0) = {0} := by
      ext j
      fin_cases j <;> simp [c]
    rw [hfilt, Finset.card_singleton]
  have hμ : 0 < mutualCoherence ℝ mercedesBenzNormalized := by
    rw [mutualCoherence_mercedesBenzNormalized]
    norm_num
  have hbound : (l0Count c : ℝ) <
      (1 / 2 : ℝ) * (1 + 1 / mutualCoherence ℝ mercedesBenzNormalized) := by
    rw [hc0, mutualCoherence_mercedesBenzNormalized]
    norm_num
  exact ⟨hc0,
    (isNormalizedFrame_mercedesBenzNormalized.exists_synthesis_and_unique_l1_l0_of_coherence
      hμ rfl hbound).2⟩

/-- Boundary sharpness at `l0Count c = 2 = ⌈3 / 2⌉`: for `c = (1, 1, 0)` and `d = (0, 0, -1)` on
`mercedesBenzNormalized`, `θ_τ* c = θ_τ* d` while `l0Count d = 1 < 2 = l0Count c` and
`l1Norm d = 1 < 2 = l1Norm c`, refuting both `IsUniqueL1Solution` and `IsUniqueL0Solution` once the
strict bound `l0Count c < 3 / 2` is relaxed. -/
theorem not_unique_l1_l0_boundary_mercedesBenzNormalized :
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
    let d : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -1]
    l0Count c = 2 ∧ l0Count d = 1 ∧ l1Norm c = 2 ∧ l1Norm d = 1 ∧
      TauCeti.synthesisMap ℝ mercedesBenzNormalized c =
        TauCeti.synthesisMap ℝ mercedesBenzNormalized d ∧
      ¬ IsUniqueL1Solution ℝ mercedesBenzNormalized
          (TauCeti.synthesisMap ℝ mercedesBenzNormalized c) c ∧
      ¬ IsUniqueL0Solution ℝ mercedesBenzNormalized
          (TauCeti.synthesisMap ℝ mercedesBenzNormalized c) c := by
  classical
  set c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 0]
  set d : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, -1]
  have hc0 : l0Count c = 2 := by
    rw [l0Count_eq_card_filter]
    have hfilt : (Finset.univ.filter fun j : Fin 3 ↦ c j ≠ 0) = {0, 1} := by
      ext j
      fin_cases j <;> simp [c]
    rw [hfilt]
    decide
  have hd0 : l0Count d = 1 := by
    rw [l0Count_eq_card_filter]
    have hfilt : (Finset.univ.filter fun j : Fin 3 ↦ d j ≠ 0) = {2} := by
      ext j
      fin_cases j <;> simp [d]
    rw [hfilt]
    decide
  have hc1 : l1Norm c = 2 := by
    rw [l1Norm_def, Fin.sum_univ_three]
    simp [c]
    norm_num
  have hd1 : l1Norm d = 1 := by
    rw [l1Norm_def, Fin.sum_univ_three]
    simp [d]
  have hsyn : TauCeti.synthesisMap ℝ mercedesBenzNormalized c =
      TauCeti.synthesisMap ℝ mercedesBenzNormalized d := by
    rw [TauCeti.synthesisMap_apply, TauCeti.synthesisMap_apply, Fin.sum_univ_three,
      Fin.sum_univ_three]
    ext i
    fin_cases i <;> simp [c, d, mercedesBenzNormalized] <;> ring
  have hnu1 : ¬ IsUniqueL1Solution ℝ mercedesBenzNormalized
      (TauCeti.synthesisMap ℝ mercedesBenzNormalized c) c := by
    intro hu
    have hle := hu.le hsyn.symm
    linarith
  have hnu0 : ¬ IsUniqueL0Solution ℝ mercedesBenzNormalized
      (TauCeti.synthesisMap ℝ mercedesBenzNormalized c) c := by
    intro hu
    have hle := hu.le hsyn.symm
    omega
  exact ⟨hc0, hd0, hc1, hd1, hsyn, hnu1, hnu0⟩

end MercedesBenzWitness

end Papers.arxiv_2409_09060.FiniteFrame
