module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ualbai Umirbaev, "Erroneous proofs of the
   wildness of some automorphisms of free metabelian Lie algebras", arXiv:2401.07182 (v1),
   https://arxiv.org/abs/2401.07182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.FreeMetabelian.Defs
public import PaperLib.Algebra.Lie.FreeMetabelian.Jacobian
public import PaperLib.Algebra.Lie.FreeMetabelian.Shmelkin
public import PaperLib.Algebra.Lie.FreeMetabelian.Tame

/-!
# Section 1: Introduction, Rank-2 Inner Wildness, and the Tameness Problem

This module formalizes Section 1 ("Introduction") of Ualbai Umirbaev, *"Erroneous proofs of the
wildness of some automorphisms of free metabelian Lie algebras"* (`arXiv:2401.07182v1`), covering
elementary, tame, and wild automorphisms of `LieAlgebra.FreeMetabelianLie K (Fin n)`, index-2
nilpotency of `ad z` and inner exponential automorphisms `exp(ad z) = id + ad z`, the rank-2
identification `TAut(M₂) ≃* GL₂(K)` and wildness of nontrivial inner automorphisms, the
Bryant–Drensky density property, and the open tameness problem (`Problem 1`).

## Main declarations

* `Papers.arxiv_2401_07182.metabelianGen`, `Papers.arxiv_2401_07182.IsWildAutomorphism`,
  `Papers.arxiv_2401_07182.elemLieEquiv_mem_TAut`,
  `Papers.arxiv_2401_07182.linearLieEquiv_mem_TAut`
* `Papers.arxiv_2401_07182.ad_ad_eq_zero`, `Papers.arxiv_2401_07182.ad_sq_eq_zero`,
  `Papers.arxiv_2401_07182.expAd_apply`, `Papers.arxiv_2401_07182.expAd_mul`,
  `Papers.arxiv_2401_07182.expAd_inv`, `Papers.arxiv_2401_07182.expAd_mem_IAut_one`,
  `Papers.arxiv_2401_07182.expAd_ne_one_of_ne_zero`, `Papers.arxiv_2401_07182.innerAutSubgroup`
* `Papers.arxiv_2401_07182.linearAutSubgroup`,
  `Papers.arxiv_2401_07182.tameAut_fin_two_eq_linearAut`,
  `Papers.arxiv_2401_07182.tameAutFinTwoMulEquivGL`,
  `Papers.arxiv_2401_07182.inner_aut_isWild_fin_two`,
  `Papers.arxiv_2401_07182.inner_bracket_isWild_fin_two`
* `Papers.arxiv_2401_07182.BryantDrenskyDensityProperty`,
  `Papers.arxiv_2401_07182.Problem1Statement`,
  `Papers.arxiv_2401_07182.problem1Statement_iff_TAut_eq_top`,
  `Papers.arxiv_2401_07182.problem1Statement_implies_density`,
  `Papers.arxiv_2401_07182.not_problem1Statement_fin_two`,
  `Papers.arxiv_2401_07182.not_bryantDrenskyDensityProperty_fin_two`

## Source correspondence

In `main.tex` (`arXiv:2401.07182v1`, Section 1, lines 108–194):
* Lines 112–123, 163–166: `metabelianGen`, `metabelianGen_eq_mk_of`, `metabelian_lie_lie_eq_zero`,
  `IsWildAutomorphism`, `isWildAutomorphism_iff`, `elemLieEquiv_mem_TAut`,
  `linearLieEquiv_mem_TAut`.
* Lines 167–172: `ad_ad_eq_zero`, `ad_sq_eq_zero`, `ad_ne_zero_of_ne_zero`, `expAd_apply`,
  `expAd_toLinearMap_eq_one_add_ad`, `expAd_mul`, `expAd_inv`, `expAd_mem_IAut_one`,
  `expAd_ne_one_of_ne_zero`, `innerAutSubgroup`.
* Line 174: `tameAut_fin_two_eq_linearAut`, `tameAutFinTwoMulEquivGL`, `inner_aut_isWild_fin_two`,
  `isWildAutomorphism_of_mem_innerAutSubgroup_fin_two`, `inner_bracket_isWild_fin_two`.
* Lines 177–188: `BryantDrenskyDensityProperty`,
  `bryantDrenskyDensityProperty_iff_approx_metabelianGen`, `Problem1Statement`,
  `problem1Statement_iff_TAut_eq_top`, `problem1Statement_implies_density`,
  `problem1Statement_fin_zero`, `problem1Statement_fin_one`, `not_problem1Statement_fin_two`,
  `not_bryantDrenskyDensityProperty_fin_two`.
-/

public section

open scoped DirectSum Matrix

namespace Papers.arxiv_2401_07182

open LieAlgebra

/-! ### 1. Free metabelian Lie algebra and elementary, tame, and wild automorphisms -/

/-- The `i`-th canonical generator `yᵢ = xᵢ + Lₙ''` of `FreeMetabelianLie K (Fin n)`. -/
noncomputable abbrev metabelianGen (K : Type*) [CommRing K] {n : ℕ} (i : Fin n) :
    FreeMetabelianLie K (Fin n) :=
  FreeMetabelianLie.of K i

/-- Each generator `metabelianGen K i` is the quotient image of `FreeLieAlgebra.of K i` modulo
the second derived ideal. -/
theorem metabelianGen_eq_mk_of (K : Type*) [CommRing K] {n : ℕ} (i : Fin n) :
    metabelianGen K i = FreeMetabelianLie.mk K (Fin n) (FreeLieAlgebra.of K i) := rfl

/-- Every Lie bracket of two commutators vanishes in `FreeMetabelianLie K (Fin n)`. -/
theorem metabelian_lie_lie_eq_zero {K : Type*} [CommRing K] {n : ℕ}
    (a b c d : FreeMetabelianLie K (Fin n)) : ⁅⁅a, b⁆, ⁅c, d⁆⁆ = 0 :=
  LieAlgebra.isMetabelian_lie_lie (R := K) a b c d

/-- A Lie automorphism of `FreeMetabelianLie K (Fin n)` is *wild* if it does not belong to the
tame automorphism subgroup `FreeMetabelianLie.TAut K (Fin n)`. -/
def IsWildAutomorphism {K : Type*} [CommRing K] {n : ℕ}
    (φ : FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n)) : Prop :=
  φ ∉ FreeMetabelianLie.TAut K (Fin n)

/-- Simp characterization of `IsWildAutomorphism` as non-membership in `TAut`. -/
@[simp] theorem isWildAutomorphism_iff {K : Type*} [CommRing K] {n : ℕ}
    {φ : FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n)} :
    IsWildAutomorphism φ ↔ φ ∉ FreeMetabelianLie.TAut K (Fin n) := Iff.rfl

/-- Wildness is invariant under group inversion in the automorphism group. -/
theorem isWildAutomorphism_inv_iff {K : Type*} [CommRing K] {n : ℕ}
    {φ : FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n)} :
    IsWildAutomorphism φ⁻¹ ↔ IsWildAutomorphism φ := by
  rw [isWildAutomorphism_iff, isWildAutomorphism_iff, not_iff_not, Subgroup.inv_mem_iff]

/-- Every elementary automorphism `FreeMetabelianLie.elemLieEquiv i α f` belongs to
`FreeMetabelianLie.TAut K (Fin n)`. -/
theorem elemLieEquiv_mem_TAut {K : Type*} [CommRing K] {n : ℕ} (i : Fin n) (α : Kˣ)
    (f : LieSubalgebra.lieSpan K (FreeMetabelianLie K (Fin n))
      (FreeMetabelianLie.of K '' {j : Fin n | j ≠ i})) :
    FreeMetabelianLie.elemLieEquiv i α f ∈ FreeMetabelianLie.TAut K (Fin n) :=
  FreeMetabelianLie.elemLieEquiv_mem_TAut i α f

/-- Over a field `K`, every invertible linear change of generators `linearLieEquiv K (Fin n) M`
belongs to `FreeMetabelianLie.TAut K (Fin n)`. -/
theorem linearLieEquiv_mem_TAut {K : Type*} [Field K] {n : ℕ} (M : GL (Fin n) K) :
    FreeMetabelianLie.linearLieEquiv K (Fin n) M ∈ FreeMetabelianLie.TAut K (Fin n) :=
  FreeMetabelianLie.linearLieEquiv_mem_TAut_of_field K M

/-! ### 2. Adjoint nilpotency and inner exponential automorphisms -/

/-- For `z` in the derived ideal `[Mₙ, Mₙ]`, nested adjoint action vanishes: `⁅z, ⁅z, m⁆⁆ = 0`. -/
theorem ad_ad_eq_zero {K : Type*} [CommRing K] {n : ℕ} {z : FreeMetabelianLie K (Fin n)}
    (hz : z ∈ LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1)
    (m : FreeMetabelianLie K (Fin n)) : ⁅z, ⁅z, m⁆⁆ = 0 :=
  FreeMetabelianLie.ad_ad_eq_zero hz m

/-- For `z` in the derived ideal `[Mₙ, Mₙ]`, the adjoint endomorphism satisfies `(ad z)² = 0`. -/
theorem ad_sq_eq_zero {K : Type*} [CommRing K] {n : ℕ} {z : FreeMetabelianLie K (Fin n)}
    (hz : z ∈ LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1) :
    (LieAlgebra.ad K (FreeMetabelianLie K (Fin n)) z) ^ 2 = 0 := by
  ext m; simp [sq, FreeMetabelianLie.ad_ad_eq_zero hz m]

/-- Any nonzero `z ∈ [Mₙ, Mₙ]` induces a nonzero adjoint derivation `ad z ≠ 0` (exact nilpotency
index `2`). -/
theorem ad_ne_zero_of_ne_zero {K : Type*} [CommRing K] {n : ℕ} {z : FreeMetabelianLie K (Fin n)}
    (hz : z ∈ LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1) (hz0 : z ≠ 0) :
    LieAlgebra.ad K (FreeMetabelianLie K (Fin n)) z ≠ 0 := by
  intro had
  apply FreeMetabelianLie.expAd_ne_one_of_ne_zero hz hz0
  ext m; simpa using LinearMap.congr_fun had m

/-- Pointwise formula `exp(ad z)(m) = m + ⁅z, m⁆` for an inner exponential automorphism. -/
theorem expAd_apply {K : Type*} [CommRing K] {n : ℕ} {z : FreeMetabelianLie K (Fin n)}
    (hz : z ∈ LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1)
    (m : FreeMetabelianLie K (Fin n)) : FreeMetabelianLie.expAd hz m = m + ⁅z, m⁆ := rfl

/-- As a `K`-linear endomorphism of `FreeMetabelianLie K (Fin n)`, `exp(ad z) = 1 + ad z`. -/
theorem expAd_toLinearMap_eq_one_add_ad {K : Type*} [CommRing K] {n : ℕ}
    {z : FreeMetabelianLie K (Fin n)}
    (hz : z ∈ LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1) :
    (FreeMetabelianLie.expAd hz).toLinearMap =
      1 + LieAlgebra.ad K (FreeMetabelianLie K (Fin n)) z := by
  ext m; rfl

/-- Composition of inner exponential automorphisms adds their exponents in `[Mₙ, Mₙ]`. -/
theorem expAd_mul {K : Type*} [CommRing K] {n : ℕ} {z₁ z₂ : FreeMetabelianLie K (Fin n)}
    (hz₁ : z₁ ∈ LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1)
    (hz₂ : z₂ ∈ LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1) :
    FreeMetabelianLie.expAd hz₁ * FreeMetabelianLie.expAd hz₂ =
      FreeMetabelianLie.expAd
        ((LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1).add_mem hz₁ hz₂) :=
  (FreeMetabelianLie.expAd_add hz₁ hz₂).symm

/-- The inverse of `exp(ad z)` is `exp(ad (-z))`. -/
theorem expAd_inv {K : Type*} [CommRing K] {n : ℕ} {z : FreeMetabelianLie K (Fin n)}
    (hz : z ∈ LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1) :
    (FreeMetabelianLie.expAd hz)⁻¹ =
      FreeMetabelianLie.expAd
        ((LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1).neg_mem hz) :=
  FreeMetabelianLie.expAd_inv hz

/-- Every inner exponential automorphism `exp(ad z)` belongs to `LieEquiv.IAut K _ 1`. -/
theorem expAd_mem_IAut_one {K : Type*} [CommRing K] {n : ℕ} {z : FreeMetabelianLie K (Fin n)}
    (hz : z ∈ LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1) :
    FreeMetabelianLie.expAd hz ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin n)) 1 :=
  FreeMetabelianLie.expAd_mem_IAut_one hz

/-- Any nonzero element `z ∈ [Mₙ, Mₙ]` defines a nontrivial inner automorphism `exp(ad z) ≠ 1`. -/
theorem expAd_ne_one_of_ne_zero {K : Type*} [CommRing K] {n : ℕ} {z : FreeMetabelianLie K (Fin n)}
    (hz : z ∈ LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1) (hz0 : z ≠ 0) :
    FreeMetabelianLie.expAd hz ≠ 1 :=
  FreeMetabelianLie.expAd_ne_one_of_ne_zero hz hz0

/-- The subgroup of inner exponential automorphisms `{exp(ad z) | z ∈ [Mₙ, Mₙ]}` of
`FreeMetabelianLie K (Fin n)`. -/
def innerAutSubgroup (K : Type*) [CommRing K] (n : ℕ) :
    Subgroup (FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n)) where
  carrier := {φ | ∃ (z : FreeMetabelianLie K (Fin n))
    (hz : z ∈ LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1),
    FreeMetabelianLie.expAd hz = φ}
  one_mem' := ⟨0, (LieAlgebra.derivedSeries K _ 1).zero_mem, FreeMetabelianLie.expAd_zero⟩
  mul_mem' := by
    rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
    exact ⟨z₁ + z₂, (LieAlgebra.derivedSeries K _ 1).add_mem hz₁ hz₂,
      FreeMetabelianLie.expAd_add hz₁ hz₂⟩
  inv_mem' := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨-z, (LieAlgebra.derivedSeries K _ 1).neg_mem hz, (FreeMetabelianLie.expAd_inv hz).symm⟩

/-- Membership characterization for `innerAutSubgroup`. -/
@[simp] theorem mem_innerAutSubgroup_iff {K : Type*} [CommRing K] {n : ℕ}
    {φ : FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n)} :
    φ ∈ innerAutSubgroup K n ↔
      ∃ (z : FreeMetabelianLie K (Fin n))
        (hz : z ∈ LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1),
        FreeMetabelianLie.expAd hz = φ := Iff.rfl

/-! ### 3. Rank-2 tame automorphisms and wildness of nontrivial inner automorphisms -/

/-- The subgroup of linear Lie automorphisms of `FreeMetabelianLie K (Fin n)`. -/
noncomputable abbrev linearAutSubgroup (K : Type*) [CommRing K] (n : ℕ) :
    Subgroup (FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n)) :=
  (FreeMetabelianLie.linearLieEquiv K (Fin n)).range

/-- Over any field `K`, the tame automorphism group of `FreeMetabelianLie K (Fin 2)` coincides
with the subgroup of linear automorphisms `linearAutSubgroup K 2`. -/
theorem tameAut_fin_two_eq_linearAut (K : Type*) [Field K] :
    FreeMetabelianLie.TAut K (Fin 2) = linearAutSubgroup K 2 :=
  FreeMetabelianLie.TAut_fin_two_eq_range_of_field K

/-- Explicit group isomorphism `TAut K (Fin 2) ≃* GL (Fin 2) K` identifying the rank-`2` tame
automorphism group over a field `K` with `GL₂(K)`. -/
noncomputable def tameAutFinTwoMulEquivGL (K : Type*) [Field K] :
    FreeMetabelianLie.TAut K (Fin 2) ≃* GL (Fin 2) K where
  toFun φ := FreeMetabelianLie.abelianizationGLHom K (Fin 2) φ.1
  invFun M := ⟨FreeMetabelianLie.linearLieEquiv K (Fin 2) M, linearLieEquiv_mem_TAut M⟩
  left_inv := by
    rintro ⟨φ, hφ⟩
    rw [tameAut_fin_two_eq_linearAut] at hφ
    obtain ⟨M, rfl⟩ := hφ; ext1; simp
  right_inv M := FreeMetabelianLie.abelianizationGLHom_linearLieEquiv M
  map_mul' φ ψ := map_mul (FreeMetabelianLie.abelianizationGLHom K (Fin 2)) φ.1 ψ.1

/-- Forward evaluation of `tameAutFinTwoMulEquivGL` via `abelianizationGLHom`. -/
@[simp] theorem tameAutFinTwoMulEquivGL_apply {K : Type*} [Field K]
    (φ : FreeMetabelianLie.TAut K (Fin 2)) :
    tameAutFinTwoMulEquivGL K φ = FreeMetabelianLie.abelianizationGLHom K (Fin 2) φ.1 := by
  exact Eq.refl _

/-- Inverse evaluation of `tameAutFinTwoMulEquivGL` via `linearLieEquiv`. -/
@[simp] theorem coe_tameAutFinTwoMulEquivGL_symm {K : Type*} [Field K] (M : GL (Fin 2) K) :
    ((tameAutFinTwoMulEquivGL K).symm M :
      FreeMetabelianLie K (Fin 2) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin 2)) =
      FreeMetabelianLie.linearLieEquiv K (Fin 2) M := by
  exact Eq.refl _

/-- For any commutative ring `K` and any nonzero `z` in `[M₂, M₂]`, the inner automorphism
`exp(ad z)` of `FreeMetabelianLie K (Fin 2)` is wild. -/
theorem inner_aut_isWild_fin_two {K : Type*} [CommRing K] {z : FreeMetabelianLie K (Fin 2)}
    (hz : z ∈ LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin 2)) 1) (hz0 : z ≠ 0) :
    IsWildAutomorphism (FreeMetabelianLie.expAd hz) :=
  FreeMetabelianLie.expAd_not_mem_TAut_fin_two hz hz0

/-- Every nontrivial automorphism in `innerAutSubgroup K 2` is wild. -/
theorem isWildAutomorphism_of_mem_innerAutSubgroup_fin_two {K : Type*} [CommRing K]
    {φ : FreeMetabelianLie K (Fin 2) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin 2)}
    (hφ : φ ∈ innerAutSubgroup K 2) (hφ1 : φ ≠ 1) : IsWildAutomorphism φ := by
  obtain ⟨z, hz, rfl⟩ := hφ
  refine inner_aut_isWild_fin_two hz fun hz0 ↦ hφ1 ?_
  subst hz0; exact FreeMetabelianLie.expAd_zero

/-- The commutator `⁅yᵢ, yⱼ⁆` of any two generators lies in the derived ideal `[Mₙ, Mₙ]`. -/
theorem lie_metabelianGen_mem_derivedSeries_one (K : Type*) [CommRing K] {n : ℕ} (i j : Fin n) :
    ⁅metabelianGen K i, metabelianGen K j⁆ ∈
      LieAlgebra.derivedSeries K (FreeMetabelianLie K (Fin n)) 1 := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero]
  exact LieSubmodule.lie_mem_lie trivial trivial

/-- Explicit rank-`2` wildness witness over any nontrivial commutative ring `K`: the inner
automorphism `exp(ad ⁅y₀, y₁⁆)` of `FreeMetabelianLie K (Fin 2)` is wild. -/
theorem inner_bracket_isWild_fin_two (K : Type*) [CommRing K] [Nontrivial K] :
    IsWildAutomorphism
      (FreeMetabelianLie.expAd
        (lie_metabelianGen_mem_derivedSeries_one K (0 : Fin 2) (1 : Fin 2))) :=
  FreeMetabelianLie.expAd_lie_of_not_mem_TAut_fin_two

/-! ### 4. Bryant–Drensky density property and the open tameness problem -/

/-- The Bryant–Drensky density property for `FreeMetabelianLie K (Fin n)` over a field `K`:
every automorphism `ψ` can be approximated modulo `LieEquiv.IAut K _ k` (`k ≥ 1`) by a tame
automorphism `φ`. -/
def BryantDrenskyDensityProperty (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ (ψ : FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n)) (k : ℕ), 1 ≤ k →
    ∃ φ : FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n),
      φ ∈ FreeMetabelianLie.TAut K (Fin n) ∧
        φ⁻¹ * ψ ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin n)) k

/-- Simp characterization of `BryantDrenskyDensityProperty`. -/
@[simp] theorem bryantDrenskyDensityProperty_iff {K : Type*} [Field K] {n : ℕ} :
    BryantDrenskyDensityProperty K n ↔
      ∀ (ψ : FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n)) (k : ℕ), 1 ≤ k →
        ∃ φ : FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n),
          φ ∈ FreeMetabelianLie.TAut K (Fin n) ∧
            φ⁻¹ * ψ ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin n)) k := Iff.rfl

private lemma lieEquiv_mem_tailSubmodule_iff {K : Type*} [CommRing K] {n : ℕ}
    (e : FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n)) (k : ℕ)
    (u : FreeMetabelianLie K (Fin n)) :
    e u ∈ FreeMetabelianLie.tailSubmodule K (Fin n) k ↔
      u ∈ FreeMetabelianLie.tailSubmodule K (Fin n) k := by
  rw [FreeMetabelianLie.tailSubmodule_eq_lowerCentralSeries]
  refine ⟨fun hu ↦ ?_, fun hu ↦ LieIdeal.map_lowerCentralSeries_le
    (f := (e : FreeMetabelianLie K (Fin n) →ₗ⁅K⁆ FreeMetabelianLie K (Fin n))) k
    (LieIdeal.mem_map hu)⟩
  simpa using LieIdeal.map_lowerCentralSeries_le
    (f := (e.symm : FreeMetabelianLie K (Fin n) →ₗ⁅K⁆ FreeMetabelianLie K (Fin n))) k
    (LieIdeal.mem_map hu)

/-- Generator-level power-series characterization of `BryantDrenskyDensityProperty`: for every
automorphism `ψ` and `k ≥ 1`, some tame `φ` agrees with `ψ` on every generator modulo terms of
word length strictly greater than `k`. -/
theorem bryantDrenskyDensityProperty_iff_approx_metabelianGen (K : Type*) [Field K] (n : ℕ) :
    BryantDrenskyDensityProperty K n ↔
      ∀ (ψ : FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n)) (k : ℕ), 1 ≤ k →
        ∃ φ ∈ FreeMetabelianLie.TAut K (Fin n), ∀ i : Fin n,
          ψ (metabelianGen K i) - φ (metabelianGen K i) ∈
            FreeMetabelianLie.tailSubmodule K (Fin n) k := by
  rw [bryantDrenskyDensityProperty_iff]
  refine forall_congr' fun ψ ↦ forall_congr' fun k ↦ imp_congr_right fun _ ↦
    exists_congr fun φ ↦ and_congr_right fun _ ↦ ?_
  rw [FreeMetabelianLie.mem_IAut_iff_of]
  refine forall_congr' fun i ↦ ?_
  have hid : (φ⁻¹ * ψ) (FreeMetabelianLie.of K i) - FreeMetabelianLie.of K i =
      φ.symm (ψ (metabelianGen K i) - φ (metabelianGen K i)) := by
    rw [LieEquiv.aut_mul_apply, map_sub, φ.symm_apply_apply]; rfl
  rw [hid, lieEquiv_mem_tailSubmodule_iff]

/-- Tameness statement for `FreeMetabelianLie K (Fin n)` over a field `K`: every Lie algebra
automorphism of `FreeMetabelianLie K (Fin n)` belongs to `FreeMetabelianLie.TAut K (Fin n)`. -/
def Problem1Statement (K : Type*) [Field K] (n : ℕ) : Prop :=
  ∀ ψ : FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n),
    ψ ∈ FreeMetabelianLie.TAut K (Fin n)

/-- Simp characterization of `Problem1Statement`. -/
@[simp] theorem problem1Statement_iff {K : Type*} [Field K] {n : ℕ} :
    Problem1Statement K n ↔
      ∀ ψ : FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n),
        ψ ∈ FreeMetabelianLie.TAut K (Fin n) := Iff.rfl

/-- `Problem1Statement K n` holds if and only if the tame subgroup `TAut K (Fin n)` is `⊤`. -/
theorem problem1Statement_iff_TAut_eq_top (K : Type*) [Field K] (n : ℕ) :
    Problem1Statement K n ↔ FreeMetabelianLie.TAut K (Fin n) = ⊤ := by
  rw [problem1Statement_iff, Subgroup.eq_top_iff']

/-- `Problem1Statement K n` implies `BryantDrenskyDensityProperty K n`. -/
theorem problem1Statement_implies_density {K : Type*} [Field K] {n : ℕ}
    (h : Problem1Statement K n) : BryantDrenskyDensityProperty K n := by
  intro ψ k _; exact ⟨ψ, h ψ, by simp⟩

/-- Every automorphism of `FreeMetabelianLie K (Fin 0)` is tame. -/
theorem problem1Statement_fin_zero (K : Type*) [Field K] : Problem1Statement K 0 := by
  intro ψ
  have hhom : (ψ : FreeMetabelianLie K (Fin 0) →ₗ⁅K⁆ FreeMetabelianLie K (Fin 0)) =
      (1 : FreeMetabelianLie K (Fin 0) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin 0)).toLieHom :=
    FreeMetabelianLie.hom_ext fun i ↦ Fin.elim0 i
  rw [show ψ = 1 from LieEquiv.ext fun x ↦ DFunLike.congr_fun hhom x]
  exact (FreeMetabelianLie.TAut K (Fin 0)).one_mem

/-- Every automorphism of `FreeMetabelianLie K (Fin 1)` is tame. -/
theorem problem1Statement_fin_one (K : Type*) [Field K] : Problem1Statement K 1 := by
  intro ψ
  let S : LieSubalgebra K (FreeMetabelianLie K (Fin 1)) :=
    { carrier := Submodule.span K {FreeMetabelianLie.of K (0 : Fin 1)}
      zero_mem' := Submodule.zero_mem _
      add_mem' := Submodule.add_mem _
      smul_mem' := fun c {_} hx ↦ Submodule.smul_mem _ c hx
      lie_mem' := fun {a b} ha hb ↦ by
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 ha
        obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hb
        change ⁅r • FreeMetabelianLie.of K 0, s • FreeMetabelianLie.of K 0⁆ ∈ Submodule.span K _
        simp [smul_lie, lie_smul, lie_self] }
  have htop : (⊤ : LieSubalgebra K (FreeMetabelianLie K (Fin 1))) ≤ S := by
    rw [← FreeMetabelianLie.lieSpan_range_of_eq_top, LieSubalgebra.lieSpan_le]
    rintro _ ⟨i, rfl⟩; rw [Fin.eq_zero i]; exact Submodule.subset_span rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (htop (LieSubalgebra.mem_top (ψ (.of K 0))))
  obtain ⟨d, hd⟩ :=
    Submodule.mem_span_singleton.1 (htop (LieSubalgebra.mem_top (ψ.symm (.of K 0))))
  have hdc_of : (c * d) • FreeMetabelianLie.of K (0 : Fin 1) = .of K 0 := by
    rw [mul_smul, hd, ← map_smul, hc, ψ.symm_apply_apply]
  have hdc : c * d = 1 := by
    simpa using congrArg (fun u ↦ FreeMetabelianLie.abelianizationLinearEquiv K (Fin 1)
      (LieAlgebra.Abelianization.mk K _ u) 0) hdc_of
  have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one hdc
  have hhom : (ψ : FreeMetabelianLie K (Fin 1) →ₗ⁅K⁆ FreeMetabelianLie K (Fin 1)) =
      (FreeMetabelianLie.elemLieEquiv (0 : Fin 1) (Units.mk0 c hc0) 0).toLieHom :=
    FreeMetabelianLie.hom_ext fun i ↦ by
      rw [Fin.eq_zero i]
      change ψ (.of K 0) = FreeMetabelianLie.elemLieEquiv 0 (Units.mk0 c hc0) 0 (.of K 0)
      simp [hc]
  rw [show ψ = FreeMetabelianLie.elemLieEquiv (0 : Fin 1) (Units.mk0 c hc0) 0 from
    LieEquiv.ext fun x ↦ DFunLike.congr_fun hhom x]
  exact FreeMetabelianLie.elemLieEquiv_mem_TAut _ _ _

/-- `Problem1Statement` fails in rank `2` over every field `K` via `exp(ad ⁅y₀, y₁⁆)`. -/
theorem not_problem1Statement_fin_two (K : Type*) [Field K] : ¬ Problem1Statement K 2 := by
  intro h; exact inner_bracket_isWild_fin_two K (h _)

/-- In rank `2` over any field `K`, tame automorphisms are not dense in the full automorphism
group (`¬ BryantDrenskyDensityProperty K 2`), contrasting with rank `n ≥ 4`. -/
theorem not_bryantDrenskyDensityProperty_fin_two (K : Type*) [Field K] :
    ¬ BryantDrenskyDensityProperty K 2 := by
  intro hdens
  let hz := lie_metabelianGen_mem_derivedSeries_one K (0 : Fin 2) (1 : Fin 2)
  let ψ := FreeMetabelianLie.expAd hz
  obtain ⟨φ, hφ_tame, hφ_approx⟩ := hdens ψ 3 (by decide)
  have hφ_iaut1 : φ ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin 2)) 1 := by
    have hprod1 : φ⁻¹ * ψ ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin 2)) 1 :=
      LieEquiv.IAut_antitone (by decide : 1 ≤ 3) hφ_approx
    have hψ1 : ψ ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin 2)) 1 :=
      FreeMetabelianLie.expAd_mem_IAut_one hz
    have hinv : φ⁻¹ ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin 2)) 1 := by
      simpa [mul_assoc] using mul_mem hprod1 (inv_mem hψ1)
    simpa using inv_mem hinv
  rw [tameAut_fin_two_eq_linearAut] at hφ_tame
  obtain ⟨M, rfl⟩ := hφ_tame
  have hM1 : M = 1 := by
    rwa [← FreeMetabelianLie.ker_abelianizationGLHom, MonoidHom.mem_ker,
      FreeMetabelianLie.abelianizationGLHom_linearLieEquiv] at hφ_iaut1
  subst hM1
  have hψ3 : ψ ∈ LieEquiv.IAut K (FreeMetabelianLie K (Fin 2)) 3 := by simpa using hφ_approx
  let w := ⁅⁅FreeMetabelianLie.of K (0 : Fin 2), FreeMetabelianLie.of K (1 : Fin 2)⁆,
    FreeMetabelianLie.of K (0 : Fin 2)⁆
  have htail : w ∈ FreeMetabelianLie.tailSubmodule K (Fin 2) 3 := by
    have h0 := (FreeMetabelianLie.mem_IAut_iff_of.1 hψ3) (0 : Fin 2)
    rwa [FreeMetabelianLie.expAd_apply, add_sub_cancel_left] at h0
  have hhom : ∀ i : Fin 2,
      FreeMetabelianLie.of K i ∈ FreeMetabelianLie.homogeneousSubmodule K (Fin 2) 1 := fun i ↦ by
    rw [FreeMetabelianLie.homogeneousSubmodule_one]; exact Submodule.subset_span ⟨i, rfl⟩
  have hhom3 : w ∈ FreeMetabelianLie.homogeneousSubmodule K (Fin 2) 3 :=
    SetLike.GradedBracket.bracket_mem (SetLike.GradedBracket.bracket_mem (hhom 0) (hhom 1)) (hhom 0)
  have hbr_zero : w = 0 := by
    have hdec := ((FreeMetabelianLie.mem_tailSubmodule_iff K (Fin 2)).1 htail) 3 le_rfl
    rwa [DirectSum.decompose_of_mem_same _ hhom3] at hdec
  have hfox := congrArg (FreeMetabelianLie.foxDeriv (1 : Fin 2)) hbr_zero
  rw [FreeMetabelianLie.foxDeriv_lie_of_mem_derivedSeries_one hz, FreeMetabelianLie.foxDeriv_lie,
    FreeMetabelianLie.shmelkinHom_of, FreeMetabelianLie.shmelkinHom_of,
    FreeMetabelianLie.finsuppToMvPolynomial_single, FreeMetabelianLie.finsuppToMvPolynomial_single,
    one_smul, one_smul, FreeMetabelianLie.foxDeriv_of_self,
    FreeMetabelianLie.foxDeriv_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_one, mul_zero, sub_zero,
    FreeMetabelianLie.foxDeriv_zero] at hfox
  simpa using congrArg (MvPolynomial.aeval (fun _ : Fin 2 ↦ (1 : K))) hfox

end Papers.arxiv_2401_07182
