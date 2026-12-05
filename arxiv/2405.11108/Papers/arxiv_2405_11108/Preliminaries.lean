module

public import PaperLib.Algebra.Lie.DeltaDerivation.Graded
public import PaperLib.Algebra.TransposedPoisson.LieStructure
public import Mathlib.Analysis.Complex.Basic

/-!
# Preliminaries for Transposed Poisson Structures on Witt-Type Algebras

Shared definitions, canonical bridges to `PaperLib.Algebra.TransposedPoisson` and
`PaperLib.Algebra.Lie.DeltaDerivation`, and Section 1 preliminaries for `arXiv:2405.11108`.

## Main declarations

- `Papers.arxiv_2405_11108.IsHalfDerivation`: `(2 : K)⁻¹`-derivations of a Lie `K`-algebra.
- `Papers.arxiv_2405_11108.IsHalfDerivation.mem_derivedSeries_one`,
  `Papers.arxiv_2405_11108.IsHalfDerivation.mem_center`: invariance of `[L, L]` and the center
  `Ann(L) = LieAlgebra.center K L` under any `1/2`-derivation (`main.tex:367`).
- `Papers.arxiv_2405_11108.IsPoissonMul`: commutative associative Poisson multiplication on `L`.
- `Papers.arxiv_2405_11108.IsHalfDerivation.comm_ad`: commutator `[φ, ad y]` of a
  `1/2`-derivation with an inner derivation is a `1/2`-derivation.
- `Papers.arxiv_2405_11108.not_isPoissonMul_of_isTransposedPoissonMul`: orthogonality between
  transposed Poisson and Poisson structures when `mul z ⁅x, y⁆ ≠ 0`.
- `Papers.arxiv_2405_11108.eq_sum_gradeProj_of_mem`: finiteness-free finite-support
  decomposition of `φ x` on homogeneous elements.
- `Papers.arxiv_2405_11108.lemma_l01_counterexample`: counterexample to the unguarded statement
  of Lemma `l01` (`main.tex:374-379`) without finite generation.

## Source correspondence

From `main.tex` (`\section{Preliminaries}`):
- Definitions 1--3 (`main.tex:339-361`): `LieAlgebra.IsTransposedPoissonMul`,
  `LieAlgebra.IsTransposedPoissonAlgebra`, `IsHalfDerivation`.
- Trivial `1/2`-derivations (`main.tex:366`): `IsTrivialHalfDerivation`, `isHalfDerivation_smul_id`.
- Invariance of `[L, L]` and `Ann(L)` (`main.tex:367`): `IsHalfDerivation.mem_derivedSeries_one`,
  `IsHalfDerivation.map_derivedSeries_one_le`, `IsHalfDerivation.mem_center`,
  `IsHalfDerivation.map_center_le`.
- Lemma `\label{l01}` (`main.tex:374-379`): `lemma_l01_counterexample` (unguarded statement) and
  repaired version `LieAlgebra.isInternal_homogeneousDeltaDerivationSubmodule` under finite
  generation.
- Lemma `\label{l1}` (`main.tex:431-434`):
  `LieAlgebra.IsTransposedPoissonMul.isDeltaDerivation_mulLeft`.
- Lemma (`main.tex:437-439`):
  `LieAlgebra.not_isTransposedPoissonAlgebra_of_forall_isDeltaDerivation_eq_smul_id`.

## Formalization Notes

Lemma `\label{l01}` (`main.tex:374-379`) omits a finite-generation hypothesis on `L` (and is
invoked at `main.tex:905-906` and `1098-1099` on infinitely generated algebras). See
`lemma_l01_counterexample` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2405_11108

open scoped DirectSum

section BasicDefs

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- A `1/2`-derivation of a Lie `K`-algebra `L` (for `2 ≠ 0` in `K`), realized canonically as
`LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹)`. -/
@[expose]
def IsHalfDerivation (φ : L →ₗ[K] L) : Prop :=
  LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ

/-- Definitional unfolding of `IsHalfDerivation`. -/
theorem isHalfDerivation_def (φ : L →ₗ[K] L) :
    IsHalfDerivation φ = LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ := rfl

/-- Characterization of `IsHalfDerivation` in `2 • φ ⁅x, y⁆ = ⁅φ x, y⁆ + ⁅x, φ y⁆` form when
`(2 : K) ≠ 0`. -/
@[simp]
theorem isHalfDerivation_iff (h2 : (2 : K) ≠ 0) {φ : L →ₗ[K] L} :
    IsHalfDerivation φ ↔ ∀ x y : L, (2 : K) • φ ⁅x, y⁆ = ⁅φ x, y⁆ + ⁅x, φ y⁆ := by
  rw [isHalfDerivation_def, LieAlgebra.isDeltaDerivation_iff]
  refine forall₂_congr fun x y ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, smul_smul, mul_inv_cancel₀ h2, one_smul]
  · rw [← h, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- A `1/2`-derivation `φ` is *trivial* if it is a scalar multiple `c • LinearMap.id`. -/
@[expose]
def IsTrivialHalfDerivation (φ : L →ₗ[K] L) : Prop :=
  ∃ c : K, φ = c • LinearMap.id

/-- Definitional unfolding of `IsTrivialHalfDerivation`. -/
theorem isTrivialHalfDerivation_def (φ : L →ₗ[K] L) :
    IsTrivialHalfDerivation φ = (∃ c : K, φ = c • LinearMap.id) := rfl

/-- Characterization of `IsTrivialHalfDerivation`. -/
@[simp]
theorem isTrivialHalfDerivation_iff {φ : L →ₗ[K] L} :
    IsTrivialHalfDerivation φ ↔ ∃ c : K, φ = c • LinearMap.id := Iff.rfl

/-- Every scalar multiple `c • LinearMap.id` is a `1/2`-derivation when `(2 : K) ≠ 0`. -/
theorem isHalfDerivation_smul_id (h2 : (2 : K) ≠ 0) (c : K) :
    IsHalfDerivation (c • (LinearMap.id : L →ₗ[K] L)) :=
  LieAlgebra.IsDeltaDerivation.smul_id_of_two_mul_eq_one (mul_inv_cancel₀ h2) c

/-- The commutator ideal `[L, L]` (`LieAlgebra.derivedSeries K L 1`) is invariant under every
`1/2`-derivation of `L` (`main.tex:367`). -/
theorem IsHalfDerivation.mem_derivedSeries_one {φ : L →ₗ[K] L} (hφ : IsHalfDerivation φ)
    {x : L} (hx : x ∈ LieAlgebra.derivedSeries K L 1) :
    φ x ∈ LieAlgebra.derivedSeries K L 1 := by
  have hle : (LieAlgebra.derivedSeries K L 1).toSubmodule ≤
      (LieAlgebra.derivedSeries K L 1).toSubmodule.comap φ := by
    conv_lhs => rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq]
    rw [Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hφ a b]
    refine (LieAlgebra.derivedSeries K L 1).smul_mem ((2 : K)⁻¹)
      ((LieAlgebra.derivedSeries K L 1).add_mem ?_ ?_) <;>
    · change _ ∈ (↑(LieAlgebra.derivedSeries K L 1) : LieSubalgebra K L).toSubmodule
      rw [LieAlgebra.coe_derivedSeries_one_eq]
      exact Submodule.subset_span ⟨_, _, rfl⟩
  exact hle hx

/-- Subspace inclusion form of `IsHalfDerivation.mem_derivedSeries_one`:
`φ([L, L]) ⊆ [L, L]` (`main.tex:367`). -/
theorem IsHalfDerivation.map_derivedSeries_one_le {φ : L →ₗ[K] L} (hφ : IsHalfDerivation φ) :
    Submodule.map φ (LieAlgebra.derivedSeries K L 1).toSubmodule ≤
      (LieAlgebra.derivedSeries K L 1).toSubmodule :=
  Submodule.map_le_iff_le_comap.mpr fun _ hx ↦ hφ.mem_derivedSeries_one hx

/-- The Lie algebra center `Ann(L) = LieAlgebra.center K L` is invariant under every
`1/2`-derivation of `L` when `(2 : K) ≠ 0` (`main.tex:367`). -/
theorem IsHalfDerivation.mem_center (h2 : (2 : K) ≠ 0) {φ : L →ₗ[K] L}
    (hφ : IsHalfDerivation φ) {x : L} (hx : x ∈ LieAlgebra.center K L) :
    φ x ∈ LieAlgebra.center K L := by
  rw [LieModule.mem_maxTrivSubmodule] at hx ⊢
  intro y
  have h := (isHalfDerivation_iff h2).mp hφ y x
  rw [hx y, map_zero, smul_zero, hx (φ y), zero_add] at h
  exact h.symm

/-- Subspace inclusion form of `IsHalfDerivation.mem_center`: `φ(Ann(L)) ⊆ Ann(L)`
(`main.tex:367`). -/
theorem IsHalfDerivation.map_center_le (h2 : (2 : K) ≠ 0) {φ : L →ₗ[K] L}
    (hφ : IsHalfDerivation φ) :
    Submodule.map φ (LieAlgebra.center K L).toSubmodule ≤ (LieAlgebra.center K L).toSubmodule :=
  Submodule.map_le_iff_le_comap.mpr fun _ hx ↦ hφ.mem_center h2 hx

/-- Commutator `[φ, ad y] = φ ∘ ad y - ad y ∘ φ` of a `1/2`-derivation `φ` with the inner
derivation `ad y = ⁅y, ·⁆` is again a `1/2`-derivation. -/
theorem IsHalfDerivation.comm_ad (h2 : (2 : K) ≠ 0) {φ : L →ₗ[K] L}
    (hφ : IsHalfDerivation φ) (y : L) :
    IsHalfDerivation (φ.comp (LieAlgebra.ad K L y) - (LieAlgebra.ad K L y).comp φ) := by
  rw [isHalfDerivation_iff h2] at hφ ⊢
  intro a b
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LieAlgebra.ad_apply]
  have hab := hφ a b
  have hj1 : ⁅y, ⁅a, b⁆⁆ = ⁅⁅y, a⁆, b⁆ + ⁅a, ⁅y, b⁆⁆ := leibniz_lie y a b
  have hj2 : ⁅y, ⁅φ a, b⁆⁆ = ⁅⁅y, φ a⁆, b⁆ + ⁅φ a, ⁅y, b⁆⁆ := leibniz_lie y (φ a) b
  have hj3 : ⁅y, ⁅a, φ b⁆⁆ = ⁅⁅y, a⁆, φ b⁆ + ⁅a, ⁅y, φ b⁆⁆ := leibniz_lie y a (φ b)
  rw [smul_sub, hj1, map_add, smul_add, hφ ⁅y, a⁆ b, hφ a ⁅y, b⁆, ← lie_smul, hab, lie_add, hj2,
    hj3]
  simp only [sub_lie, lie_sub]
  abel

/-- A commutative associative `K`-bilinear multiplication `mul` on a Lie `K`-algebra `L` makes
`(L, mul, ⁅·, ·⁆)` a *Poisson algebra* if the Lie bracket acts as a derivation of `mul`. -/
@[expose]
def IsPoissonMul (mul : L →ₗ[K] L →ₗ[K] L) : Prop :=
  (∀ x y : L, mul x y = mul y x) ∧
    (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
    (∀ x y z : L, ⁅x, mul y z⁆ = mul ⁅x, y⁆ z + mul y ⁅x, z⁆)

/-- Definitional unfolding of `IsPoissonMul`. -/
theorem isPoissonMul_def (mul : L →ₗ[K] L →ₗ[K] L) :
    IsPoissonMul mul =
      ((∀ x y : L, mul x y = mul y x) ∧
        (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
        (∀ x y z : L, ⁅x, mul y z⁆ = mul ⁅x, y⁆ z + mul y ⁅x, z⁆)) := rfl

/-- Characterization of `IsPoissonMul`. -/
@[simp]
theorem isPoissonMul_iff {mul : L →ₗ[K] L →ₗ[K] L} :
    IsPoissonMul mul ↔
      (∀ x y : L, mul x y = mul y x) ∧
        (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
        (∀ x y z : L, ⁅x, mul y z⁆ = mul ⁅x, y⁆ z + mul y ⁅x, z⁆) := Iff.rfl

/-- Orthogonality of Poisson and transposed Poisson structures: if `mul` is a transposed Poisson
multiplication on `L` (with `2 ≠ 0` in `K`) and `mul z ⁅x, y⁆ ≠ 0` for some `x, y, z : L`, then
`(L, mul, ⁅·, ·⁆)` is not a Poisson algebra. -/
theorem not_isPoissonMul_of_isTransposedPoissonMul (h2 : (2 : K) ≠ 0)
    {mul : L →ₗ[K] L →ₗ[K] L} (hmul : LieAlgebra.IsTransposedPoissonMul mul)
    (hne : ∃ x y z : L, mul z ⁅x, y⁆ ≠ 0) : ¬ IsPoissonMul mul := by
  intro hp
  have _ : Invertible (2 : K) := invertibleOfNonzero h2
  let _ := LieAlgebra.nonUnitalCommRingOfMul mul hmul.mul_comm hmul.mul_assoc
  have htp := hmul.isTransposedPoissonBracket
  have hr : ∀ a b c : LieAlgebra.TransposedCarrier L,
      LieAlgebra.lieBracketLinearMap K L a (b * c) =
        LieAlgebra.lieBracketLinearMap K L a b * c +
          b * LieAlgebra.lieBracketLinearMap K L a c := fun a b c ↦ by
    ext
    simp only [LieAlgebra.lieBracketLinearMap_val, LieAlgebra.TransposedCarrier.add_val]
    change ⁅a.val, mul b.val c.val⁆ = mul ⁅a.val, b.val⁆ c.val + mul b.val ⁅a.val, c.val⁆
    exact hp.2.2 a.val b.val c.val
  have h0 := (LinearMap.rightLeibniz_and_isTransposedPoissonBracket_iff
    (LieAlgebra.lieBracketLinearMap K L)).mp ⟨hr, htp⟩
  obtain ⟨x, y, z, hne⟩ := hne
  have hz := congrArg LieAlgebra.TransposedCarrier.val (h0.2 ⟨z⟩ ⟨x⟩ ⟨y⟩).1
  exact hne hz

end BasicDefs

section GradedComponents

variable {G K L : Type*} [AddCommGroup G] [DecidableEq G]
  [Field K] [LieRing L] [LieAlgebra K L]
  (ℒ : G → Submodule K L) [GradedLieAlgebra ℒ]

/-- Every homogeneous projection `LieAlgebra.gradeProj ℒ φ g` of a `1/2`-derivation `φ` on a
`G`-graded Lie algebra `(L, ℒ)` is again a `1/2`-derivation (without finite generation). -/
theorem IsHalfDerivation.gradeProj {φ : L →ₗ[K] L} (hφ : IsHalfDerivation φ) (g : G) :
    IsHalfDerivation (LieAlgebra.gradeProj ℒ φ g) :=
  (LieAlgebra.IsDeltaDerivation.isHomogeneousDeltaDerivation_gradeProj ℒ hφ g).1

/-- Finiteness-free decomposition on any homogeneous element `x ∈ ℒ h`: `φ x` is the finite sum of
`gradeProj ℒ φ (k - h) x` over `k ∈ (DirectSum.decompose ℒ (φ x)).support`. -/
theorem eq_sum_gradeProj_of_mem (φ : L →ₗ[K] L) {h : G} {x : L} (hx : x ∈ ℒ h) :
    ∃ S : Finset G, φ x = ∑ k ∈ S, LieAlgebra.gradeProj ℒ φ (k - h) x := by
  classical
  refine ⟨(DirectSum.decompose ℒ (φ x)).support, ?_⟩
  conv_lhs => rw [← DirectSum.sum_support_decompose ℒ (φ x)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LieAlgebra.gradeProj_of_mem ℒ φ (k - h) hx, sub_add_cancel]

end GradedComponents

section LemmaL01Counterexample

/-- Explicit infinite-dimensional `ℤ`-graded abelian Lie algebra over `ℂ` (`ℤ →₀ ℂ`) used to
refute the unguarded statement of Lemma `l01` (`main.tex:374-379`). -/
@[ext]
structure AbelianGradedLie where
  /-- Underlying `ℤ →₀ ℂ` coordinate vector. -/
  toFinsupp : ℤ →₀ ℂ

noncomputable instance AbelianGradedLie.instAddCommGroup :
    AddCommGroup AbelianGradedLie where
  zero := ⟨0⟩
  add x y := ⟨x.toFinsupp + y.toFinsupp⟩
  neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩
  nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul z x := ⟨z • x.toFinsupp⟩
  add_assoc _ _ _ := AbelianGradedLie.ext (add_assoc _ _ _)
  zero_add _ := AbelianGradedLie.ext (zero_add _)
  add_zero _ := AbelianGradedLie.ext (add_zero _)
  nsmul_zero x := AbelianGradedLie.ext (zero_nsmul x.toFinsupp)
  nsmul_succ n x := AbelianGradedLie.ext (succ_nsmul x.toFinsupp n)
  zsmul_zero' x := AbelianGradedLie.ext (zero_zsmul x.toFinsupp)
  zsmul_succ' n x := AbelianGradedLie.ext (SubNegMonoid.zsmul_succ' n x.toFinsupp)
  zsmul_neg' n x := AbelianGradedLie.ext (SubNegMonoid.zsmul_neg' n x.toFinsupp)
  neg_add_cancel _ := AbelianGradedLie.ext (neg_add_cancel _)
  add_comm _ _ := AbelianGradedLie.ext (add_comm _ _)
  sub_eq_add_neg _ _ := AbelianGradedLie.ext (sub_eq_add_neg _ _)

@[simp]
theorem AbelianGradedLie.zero_toFinsupp : (0 : AbelianGradedLie).toFinsupp = 0 := rfl

noncomputable instance AbelianGradedLie.instModule :
    Module ℂ AbelianGradedLie where
  smul r x := ⟨r • x.toFinsupp⟩
  one_smul _ := AbelianGradedLie.ext (one_smul _ _)
  mul_smul _ _ _ := AbelianGradedLie.ext (mul_smul _ _ _)
  smul_zero _ := AbelianGradedLie.ext (smul_zero _)
  smul_add _ _ _ := AbelianGradedLie.ext (smul_add _ _ _)
  add_smul _ _ _ := AbelianGradedLie.ext (add_smul _ _ _)
  zero_smul x := AbelianGradedLie.ext (zero_smul ℂ x.toFinsupp)

noncomputable instance AbelianGradedLie.instLieRing :
    LieRing AbelianGradedLie where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero _).symm
  lie_add _ _ _ := (add_zero _).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (add_zero _).symm

@[simp]
theorem AbelianGradedLie.bracket_eq (a b : AbelianGradedLie) : ⁅a, b⁆ = 0 := rfl

noncomputable instance AbelianGradedLie.instLieAlgebra :
    LieAlgebra ℂ AbelianGradedLie where
  lie_smul _ _ _ := (smul_zero _).symm

/-- Basis element `e_g` of `AbelianGradedLie`. -/
noncomputable def abelianBasis (g : ℤ) : AbelianGradedLie :=
  ⟨Finsupp.single g (1 : ℂ)⟩

/-- Canonical `ℤ`-grading of `AbelianGradedLie` by one-dimensional coordinate subspaces. -/
noncomputable def abelianGradedLieGrading (g : ℤ) : Submodule ℂ AbelianGradedLie :=
  Submodule.span ℂ {abelianBasis g}

private lemma mem_abelianGradedLieGrading_iff {g : ℤ} {x : AbelianGradedLie} :
    x ∈ abelianGradedLieGrading g ↔ ∀ k : ℤ, k ≠ g → x.toFinsupp k = 0 := by
  rw [abelianGradedLieGrading, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩ k hk
    change (c • Finsupp.single g (1 : ℂ)) k = 0
    simp [Finsupp.single_eq_of_ne hk]
  · intro hx
    refine ⟨x.toFinsupp g, AbelianGradedLie.ext (Finsupp.ext fun k ↦ ?_)⟩
    change (x.toFinsupp g • Finsupp.single g (1 : ℂ)) k = x.toFinsupp k
    by_cases hk : k = g
    · subst hk; simp
    · simp [hx k hk, Finsupp.single_eq_of_ne hk]

theorem abelianBasis_mem_grading (g : ℤ) : abelianBasis g ∈ abelianGradedLieGrading g :=
  Submodule.subset_span rfl

noncomputable instance instGradedLieAlgebraAbelianGradedLie :
    GradedLieAlgebra abelianGradedLieGrading where
  decompose' x := x.toFinsupp.sum fun g c ↦
    DirectSum.of (fun k ↦ abelianGradedLieGrading k) g
      ⟨c • abelianBasis g, (abelianGradedLieGrading g).smul_mem c (abelianBasis_mem_grading g)⟩
  left_inv x := by
    dsimp only
    rw [map_finsuppSum]
    simp only [DirectSum.coeAddMonoidHom_of]
    apply AbelianGradedLie.ext
    have hto : ∀ s : Finset ℤ, (∑ g ∈ s, x.toFinsupp g • abelianBasis g).toFinsupp =
        ∑ g ∈ s, x.toFinsupp g • Finsupp.single g (1 : ℂ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg₂ (· + ·) rfl ih
    rw [Finsupp.sum, hto]
    conv_rhs => rw [← Finsupp.sum_single x.toFinsupp, Finsupp.sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [Finsupp.smul_single]
  right_inv d := by
    let dec : AbelianGradedLie →ₗ[ℂ] ⨁ k : ℤ, abelianGradedLieGrading k :=
      { toFun := fun x ↦ x.toFinsupp.sum fun g c ↦
          DirectSum.of (fun k ↦ abelianGradedLieGrading k) g
            ⟨c • abelianBasis g,
              (abelianGradedLieGrading g).smul_mem c (abelianBasis_mem_grading g)⟩
        map_add' := fun u v ↦ by
          refine Finsupp.sum_add_index' (fun g ↦ ?_) (fun g c₁ c₂ ↦ ?_)
          · have hz : (⟨(0 : ℂ) • abelianBasis g,
                (abelianGradedLieGrading g).smul_mem 0 (abelianBasis_mem_grading g)⟩ :
                abelianGradedLieGrading g) = 0 := Subtype.ext (zero_smul ℂ _)
            rw [hz, map_zero]
          · rw [← map_add]; congr 1; apply Subtype.ext
            rw [Submodule.coe_add]; exact add_smul c₁ c₂ (abelianBasis g)
        map_smul' := fun r x ↦ by
          change (r • x.toFinsupp).sum _ = _
          rw [Finsupp.sum_smul_index' (fun g ↦ by
            have hz : (⟨(0 : ℂ) • abelianBasis g,
                (abelianGradedLieGrading g).smul_mem 0 (abelianBasis_mem_grading g)⟩ :
                abelianGradedLieGrading g) = 0 := Subtype.ext (zero_smul ℂ _)
            rw [hz, map_zero])]
          rw [Finsupp.smul_sum]
          refine Finsupp.sum_congr fun g _ ↦ ?_
          rw [← DirectSum.of_smul]
          congr 1; apply Subtype.ext
          simp only [Submodule.coe_smul, RingHom.id_apply, smul_eq_mul, mul_smul] }
    change dec (DirectSum.coeLinearMap abelianGradedLieGrading d) = d
    suffices h : dec.comp (DirectSum.coeLinearMap abelianGradedLieGrading) =
        LinearMap.id from DFunLike.congr_fun h d
    refine DirectSum.linearMap_ext ℂ fun g ↦ LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply,
      dec, LinearMap.coe_mk, AddHom.coe_mk]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.2
    have hx : v.1.toFinsupp = Finsupp.single g c := by
      rw [← hc]
      change (c • Finsupp.single g (1 : ℂ)) = Finsupp.single g c
      simp [Finsupp.smul_single]
    rw [hx, Finsupp.sum_single_index]
    · rw [DirectSum.lof_eq_of]; congr 1; exact Subtype.ext hc
    · have hz : (⟨(0 : ℂ) • abelianBasis g,
          (abelianGradedLieGrading g).smul_mem 0 (abelianBasis_mem_grading g)⟩ :
          abelianGradedLieGrading g) = 0 := Subtype.ext (zero_smul ℂ _)
      rw [hz, map_zero]
  bracket_mem {_ _ _ _} _ _ := Submodule.zero_mem _

/-- Linear map `e_k ↦ e_{2k}` on `AbelianGradedLie`, which is a `1/2`-derivation with
infinitely many nonzero homogeneous components. -/
noncomputable def doubleIndexEnd : AbelianGradedLie →ₗ[ℂ] AbelianGradedLie where
  toFun x := ⟨Finsupp.mapDomain (2 * ·) x.toFinsupp⟩
  map_add' _ _ := AbelianGradedLie.ext Finsupp.mapDomain_add
  map_smul' r x := AbelianGradedLie.ext (Finsupp.mapDomain_smul r x.toFinsupp)

private lemma doubleIndexEnd_abelianBasis (g : ℤ) :
    doubleIndexEnd (abelianBasis g) = abelianBasis (2 * g) :=
  AbelianGradedLie.ext (Finsupp.mapDomain_single)

/-- Counterexample to the unguarded statement of Lemma `l01` (`main.tex:374-379`): without a
finite-generation hypothesis, there exists a `ℤ`-graded Lie algebra over `ℂ` and a
`1/2`-derivation whose homogeneous components are nonzero for every `g : ℤ`, so it does not lie in
`⨆ g : ℤ, homogeneousDeltaDerivationEndSubmodule ℂ L ℒ (2⁻¹) g`. -/
theorem lemma_l01_counterexample :
    IsHalfDerivation doubleIndexEnd ∧
      (∀ g : ℤ, LieAlgebra.gradeProj abelianGradedLieGrading doubleIndexEnd g ≠ 0) ∧
      doubleIndexEnd ∉
        ⨆ g : ℤ, LieAlgebra.homogeneousDeltaDerivationEndSubmodule ℂ AbelianGradedLie
          abelianGradedLieGrading ((2 : ℂ)⁻¹) g := by
  have hne : ∀ g : ℤ, LieAlgebra.gradeProj abelianGradedLieGrading doubleIndexEnd g ≠ 0 :=
    fun g h0 ↦ by
      have hg : abelianBasis g ∈ abelianGradedLieGrading g := Submodule.subset_span rfl
      have hval := DFunLike.congr_fun h0 (abelianBasis g)
      rw [LieAlgebra.gradeProj_of_mem abelianGradedLieGrading doubleIndexEnd g hg,
        doubleIndexEnd_abelianBasis g, DirectSum.decompose_of_mem_same abelianGradedLieGrading
        (show abelianBasis (2 * g) ∈ abelianGradedLieGrading (g + g) by
          rw [← two_mul]; exact Submodule.subset_span rfl)] at hval
      have hcoeff := congrArg (fun z : AbelianGradedLie ↦ z.toFinsupp (2 * g)) hval
      change (Finsupp.single (2 * g) (1 : ℂ)) (2 * g) = (0 : AbelianGradedLie).toFinsupp (2 * g)
        at hcoeff
      simp at hcoeff
  refine ⟨fun _ _ ↦ by simp, hne, fun hmem ↦ ?_⟩
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hmem
  obtain ⟨g, hg⟩ := Infinite.exists_notMem_finset f.support
  have hproj : LieAlgebra.gradeProj abelianGradedLieGrading doubleIndexEnd g = 0 := by
    rw [← hsum]
    have hmap : ∀ s : Finset ℤ,
        LieAlgebra.gradeProj abelianGradedLieGrading (∑ i ∈ s, f i) g =
          ∑ i ∈ s, LieAlgebra.gradeProj abelianGradedLieGrading (f i) g := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.sum_insert has, LieAlgebra.gradeProj_add, ih, Finset.sum_insert has]
    rw [Finsupp.sum, hmap, Finset.sum_eq_zero]
    intro i hi
    have hne_ig : i ≠ g := fun heq ↦ hg (heq ▸ hi)
    exact LieAlgebra.gradeProj_eq_zero_of_mapsTo_ne abelianGradedLieGrading hne_ig (hf i).2
  exact hne g hproj

end LemmaL01Counterexample

end Papers.arxiv_2405_11108
