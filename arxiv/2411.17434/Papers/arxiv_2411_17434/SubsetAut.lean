module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Brantley Vose, "Recovering
   a group from few orbits", arXiv:2411.17434v1, https://arxiv.org/abs/2411.17434v1 (2024 preprint;
   journal version DOI: https://doi.org/10.1016/j.acha.2025.101836). Original preprint copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17434.Genericity
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Field Extension Degree, Subset Automorphisms, and Generic Orbit Cardinality

Foundational algebraic and group-action definitions for *Recovering a group from few orbits*
(`arXiv:2411.17434`) by Dustin G. Mixon and Brantley Vose:

1. **Field extension degree `[ℂ : F]` (`\label{sec:concrete recovery}`)**: the canonical ring
   homomorphism `rclikeToComplex : 𝕜 →+* ℂ` and the extension degree `complexExtDegree 𝕜` equal to
   `1` for `ℂ` and `2` for `ℝ`.
2. **Subset automorphism groups $\mathrm{Aut}(S)$ (`\label{subsec:conventions}`)**: permutations of
   `S ⊆ V` extending to linear isometric equivalences (equivalently linear isometries in finite
   dimensions), canonical action homomorphisms from `G ≤ (V ≃ₗᵢ[𝕜] V)` to `subsetAut 𝕜 S` on single
   and multi-orbits, subset restrictions, and orbit-cardinality injectivity criteria.
3. **Generic orbit cardinality (`\label{lem.distinct points}`)**: for a finite subgroup `G` of
   linear equivalences (or linear isometries) of a finite-dimensional real or complex normed space
   `V`, generic points `x ∈ V` have orbit cardinality `Nat.card (MulAction.orbit G x) = Nat.card G`,
   which determines groups of prime order up to isomorphism from a single generic orbit.

## Main declarations

- Extension degree `[ℂ : F]`: `Papers.arxiv_2411_17434.rclikeToComplex`,
  `Papers.arxiv_2411_17434.complexExtDegree`,
  `Papers.arxiv_2411_17434.complexExtDegree_complex`,
  `Papers.arxiv_2411_17434.complexExtDegree_real`,
  `Papers.arxiv_2411_17434.complexExtDegree_eq_one_or_two`,
  `Papers.arxiv_2411_17434.one_le_complexExtDegree`.
- Subset automorphisms: `Papers.arxiv_2411_17434.toLinearEquivMulHom`,
  `Papers.arxiv_2411_17434.subsetAut`,
  `Papers.arxiv_2411_17434.mem_subsetAut_iff_exists_linearIsometry`,
  `Papers.arxiv_2411_17434.subsetAutUnivMulEquiv`, `Papers.arxiv_2411_17434.toSubsetAut`,
  `Papers.arxiv_2411_17434.orbitToSubsetAut`, `Papers.arxiv_2411_17434.multiOrbitUnion`,
  `Papers.arxiv_2411_17434.multiOrbitToSubsetAut`, `Papers.arxiv_2411_17434.subsetAutRestrict`,
  `Papers.arxiv_2411_17434.subsetAutRestrictOfFinite`,
  `Papers.arxiv_2411_17434.orbitToSubsetAut_injective_of_natCard_eq`,
  `Papers.arxiv_2411_17434.multiOrbitToSubsetAut_injective_of_natCard_eq`.
- Generic orbit size: `Papers.arxiv_2411_17434.natCard_orbit_eq_iff_smul_injective`,
  `Papers.arxiv_2411_17434.generic_smul_injective_of_linearEquiv`,
  `Papers.arxiv_2411_17434.generic_natCard_orbit_eq_of_linearEquiv`,
  `Papers.arxiv_2411_17434.generic_smul_injective`,
  `Papers.arxiv_2411_17434.generic_natCard_orbit_eq`,
  `Papers.arxiv_2411_17434.mulEquiv_of_prime_natCard_orbit`.

## Source correspondence

- Section 1.2 (`\label{subsec:conventions}`): `subsetAut`, `toSubsetAut`, `orbitToSubsetAut`.
- Section 2 (`\label{lem.distinct points}` and prime-order remark):
  `generic_natCard_orbit_eq_of_linearEquiv`, `generic_natCard_orbit_eq`,
  `mulEquiv_of_prime_natCard_orbit`.
- Section 3.1 (`[ℂ : F]` degree notation): `rclikeToComplex`, `complexExtDegree`,
  `multiOrbitUnion`, `multiOrbitToSubsetAut`.
-/

@[expose] public section

open Set Topology
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2411_17434

/-! ### 1. Field Extension Degree `[ℂ : F]` -/

section ComplexExtDegree

/-- The canonical ring homomorphism `𝕜 →+* ℂ` for `[RCLike 𝕜]`, sending
`z ↦ (RCLike.re z : ℂ) + (RCLike.im z : ℂ) * Complex.I`. -/
def rclikeToComplex (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun z := (RCLike.re z : ℂ) + (RCLike.im z : ℂ) * Complex.I
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add, Complex.ofReal_add]
    ring
  map_mul' x y := by
    simp only [RCLike.mul_re, RCLike.mul_im, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_mul]
    calc
      ((RCLike.re x : ℂ) * RCLike.re y - (RCLike.im x : ℂ) * RCLike.im y) +
          ((RCLike.re x : ℂ) * RCLike.im y + (RCLike.im x : ℂ) * RCLike.re y) * Complex.I
        = ((RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I) *
            ((RCLike.re y : ℂ) + (RCLike.im y : ℂ) * Complex.I) -
            (RCLike.im x : ℂ) * (RCLike.im y : ℂ) * (Complex.I ^ 2 + 1) := by ring
      _ = ((RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I) *
            ((RCLike.re y : ℂ) + (RCLike.im y : ℂ) * Complex.I) := by simp [Complex.I_sq]

theorem rclikeToComplex_apply (𝕜 : Type*) [RCLike 𝕜] (z : 𝕜) :
    rclikeToComplex 𝕜 z = (RCLike.re z : ℂ) + (RCLike.im z : ℂ) * Complex.I := rfl

@[simp]
theorem rclikeToComplex_complex (z : ℂ) : rclikeToComplex ℂ z = z :=
  Complex.re_add_im z

@[simp]
theorem rclikeToComplex_real (r : ℝ) : rclikeToComplex ℝ r = (r : ℂ) := by
  simp [rclikeToComplex_apply]

/-- The field extension degree `[ℂ : 𝕜]` for `[RCLike 𝕜]`, defined as the `𝕜`-dimension of `ℂ`
along `rclikeToComplex 𝕜`. Equals `1` for `𝕜 = ℂ` and `2` for `ℝ`. -/
noncomputable def complexExtDegree (𝕜 : Type*) [RCLike 𝕜] : ℕ :=
  @Module.finrank 𝕜 ℂ _ _ (rclikeToComplex 𝕜).toAlgebra.toModule

theorem complexExtDegree_def (𝕜 : Type*) [RCLike 𝕜] :
    complexExtDegree 𝕜 = @Module.finrank 𝕜 ℂ _ _ (rclikeToComplex 𝕜).toAlgebra.toModule := rfl

/-- If `(RCLike.I : 𝕜) ≠ 0`, then `rclikeToComplex 𝕜` is surjective and `complexExtDegree 𝕜 = 1`. -/
theorem complexExtDegree_eq_one_of_I_ne_zero {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) ≠ 0) : complexExtDegree 𝕜 = 1 := by
  let _ : Algebra 𝕜 ℂ := (rclikeToComplex 𝕜).toAlgebra
  have him : RCLike.im (RCLike.I : 𝕜) = 1 :=
    (RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜)).resolve_left hI
  have hsurj : Function.Surjective (rclikeToComplex 𝕜) := fun w ↦
    ⟨(w.re : 𝕜) + (w.im : 𝕜) * RCLike.I, by
      simp [rclikeToComplex_apply, him, Complex.re_add_im]⟩
  let e : 𝕜 ≃ₗ[𝕜] ℂ :=
    { RingEquiv.ofBijective (rclikeToComplex 𝕜) ⟨(rclikeToComplex 𝕜).injective, hsurj⟩ with
      map_smul' := fun c x ↦ map_mul (rclikeToComplex 𝕜) c x }
  simpa [complexExtDegree_def] using e.finrank_eq.symm.trans (Module.finrank_self 𝕜)

/-- If `(RCLike.I : 𝕜) = 0`, then `𝕜` is `1`-dimensional over `ℝ` and `complexExtDegree 𝕜 = 2`. -/
theorem complexExtDegree_eq_two_of_I_eq_zero {𝕜 : Type*} [RCLike 𝕜]
    (hI : (RCLike.I : 𝕜) = 0) : complexExtDegree 𝕜 = 2 := by
  let _ : Algebra 𝕜 ℂ := (rclikeToComplex 𝕜).toAlgebra
  have : IsScalarTower ℝ 𝕜 ℂ :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change (r : ℂ) = rclikeToComplex 𝕜 (algebraMap ℝ 𝕜 r)
      simp [RCLike.algebraMap_eq_ofReal, rclikeToComplex_apply]
  have : Module.Finite 𝕜 ℂ := Module.Finite.of_restrictScalars_finite ℝ 𝕜 ℂ
  have hsurj : Function.Surjective (algebraMap ℝ 𝕜) := fun z ↦
    ⟨RCLike.re z, by simpa [hI] using RCLike.re_add_im z⟩
  let eR : ℝ ≃ₗ[ℝ] 𝕜 :=
    { RingEquiv.ofBijective (algebraMap ℝ 𝕜) ⟨(algebraMap ℝ 𝕜).injective, hsurj⟩ with
      map_smul' := fun r x ↦ by
        change algebraMap ℝ 𝕜 (r * x) = r • algebraMap ℝ 𝕜 x
        rw [map_mul, Algebra.smul_def] }
  have hfinR : Module.finrank ℝ 𝕜 = 1 := eR.finrank_eq.symm.trans (Module.finrank_self ℝ)
  have hmul : Module.finrank ℝ 𝕜 * complexExtDegree 𝕜 = Module.finrank ℝ ℂ :=
    Module.finrank_mul_finrank ℝ 𝕜 ℂ
  rw [hfinR, one_mul, Complex.finrank_real_complex] at hmul
  exact hmul

@[simp]
theorem complexExtDegree_complex : complexExtDegree ℂ = 1 :=
  complexExtDegree_eq_one_of_I_ne_zero Complex.I_ne_zero

@[simp]
theorem complexExtDegree_real : complexExtDegree ℝ = 2 :=
  complexExtDegree_eq_two_of_I_eq_zero rfl

/-- For any `[RCLike 𝕜]`, the extension degree `[ℂ : 𝕜]` is either `1` or `2`. -/
theorem complexExtDegree_eq_one_or_two (𝕜 : Type*) [RCLike 𝕜] :
    complexExtDegree 𝕜 = 1 ∨ complexExtDegree 𝕜 = 2 := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · exact Or.inr (complexExtDegree_eq_two_of_I_eq_zero hI)
  · refine Or.inl (complexExtDegree_eq_one_of_I_ne_zero fun h0 ↦ ?_)
    simp [h0] at hI

/-- For any `[RCLike 𝕜]`, `1 ≤ complexExtDegree 𝕜`. -/
theorem one_le_complexExtDegree (𝕜 : Type*) [RCLike 𝕜] : 1 ≤ complexExtDegree 𝕜 := by
  rcases complexExtDegree_eq_one_or_two 𝕜 with h | h <;> omega

end ComplexExtDegree

/-! ### 2. Evaluation Action of Linear Isometry Equivalences and Subset Automorphisms -/

section LinearIsometryAction

variable {R S E : Type*} [Semiring R] [SeminormedAddCommGroup E] [Module R E]

/-- Evaluation endows `E` with a `DistribMulAction` of its linear isometric automorphism group
`E ≃ₗᵢ[R] E`. -/
scoped instance instDistribMulActionLinearIsometryEquiv : DistribMulAction (E ≃ₗᵢ[R] E) E where
  smul e x := e x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero e := e.map_zero
  smul_add e := e.map_add

@[scoped simp, scoped grind =]
theorem linearIsometryEquiv_smul_def (e : E ≃ₗᵢ[R] E) (x : E) : e • x = e x := rfl

/-- The evaluation action of `E ≃ₗᵢ[R] E` on `E` is faithful. -/
scoped instance instFaithfulSMulLinearIsometryEquiv : FaithfulSMul (E ≃ₗᵢ[R] E) E :=
  ⟨fun h ↦ LinearIsometryEquiv.ext h⟩

/-- Scalar multiplication on `E` commutes with `E ≃ₗᵢ[R] E` whenever it forms a scalar tower with
`R`. -/
scoped instance instSMulCommClassLinearIsometryEquivLeft [SMul S R] [SMul S E]
    [IsScalarTower S R E] : SMulCommClass S (E ≃ₗᵢ[R] E) E where
  smul_comm s e x := (e.toLinearEquiv.map_smul_of_tower s x).symm

/-- `E ≃ₗᵢ[R] E` commutes with scalar multiplication on `E`. -/
scoped instance instSMulCommClassLinearIsometryEquivRight [SMul S R] [SMul S E]
    [IsScalarTower S R E] : SMulCommClass (E ≃ₗᵢ[R] E) S E :=
  SMulCommClass.symm _ _ _

/-- Each `e : E ≃ₗᵢ[R] E` acts on `E` by isometries. -/
scoped instance instIsIsometricSMulLinearIsometryEquiv : IsIsometricSMul (E ≃ₗᵢ[R] E) E where
  isometry_smul e := e.isometry

end LinearIsometryAction

/-- Forgetting the norm preservation gives a group homomorphism `(E ≃ₗᵢ[R] E) →* (E ≃ₗ[R] E)`. -/
def toLinearEquivMulHom (R E : Type*) [Semiring R] [SeminormedAddCommGroup E] [Module R E] :
    (E ≃ₗᵢ[R] E) →* (E ≃ₗ[R] E) where
  toFun e := e.toLinearEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem toLinearEquivMulHom_apply {R E : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [Module R E] (e : E ≃ₗᵢ[R] E) :
    toLinearEquivMulHom R E e = e.toLinearEquiv := rfl

section OrbitCardinality

/-- For a finite group `α` acting on `X`, the orbit of `x` has cardinality `Nat.card α` if and only
if the orbit map `g ↦ g • x` is injective. -/
theorem natCard_orbit_eq_iff_smul_injective {α X : Type*} [Group α] [MulAction α X] [Finite α]
    {x : X} :
    Nat.card (MulAction.orbit α x) = Nat.card α ↔ Function.Injective (fun g : α ↦ g • x) := by
  cases nonempty_fintype α
  let f : α → MulAction.orbit α x := fun g ↦ ⟨g • x, MulAction.mem_orbit x g⟩
  have hf_surj : Function.Surjective f := fun ⟨_, ⟨g, rfl⟩⟩ ↦ ⟨g, rfl⟩
  have : Finite (MulAction.orbit α x) := Finite.of_surjective f hf_surj
  cases nonempty_fintype (MulAction.orbit α x)
  have hf_inj_iff : Function.Injective f ↔ Function.Injective (fun g : α ↦ g • x) := by
    simp [f, Function.Injective, Subtype.ext_iff]
  rw [← hf_inj_iff, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact ⟨fun hcard ↦ ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hf_surj, hcard.symm⟩).1,
    fun hinj ↦ (((Fintype.bijective_iff_surjective_and_card f).1 ⟨hinj, hf_surj⟩).2).symm⟩

section MultiOrbitSet

variable {𝕜 V : Type*} [Semiring 𝕜] [SeminormedAddCommGroup V] [Module 𝕜 V]

/-- The union $\bigcup_{i=1}^k G v_i$ of `k` orbits of `G ≤ (V ≃ₗᵢ[𝕜] V)`. -/
def multiOrbitUnion (G : Subgroup (V ≃ₗᵢ[𝕜] V)) {k : ℕ} (v : Fin k → V) : Set V :=
  ⋃ i : Fin k, MulAction.orbit G (v i)

theorem multiOrbitUnion_def (G : Subgroup (V ≃ₗᵢ[𝕜] V)) {k : ℕ} (v : Fin k → V) :
    multiOrbitUnion G v = ⋃ i : Fin k, MulAction.orbit G (v i) := rfl

@[simp, grind =] theorem mem_multiOrbitUnion_iff {G : Subgroup (V ≃ₗᵢ[𝕜] V)} {k : ℕ}
    {v : Fin k → V} {x : V} :
    x ∈ multiOrbitUnion G v ↔ ∃ i : Fin k, x ∈ MulAction.orbit G (v i) :=
  Set.mem_iUnion

/-- Each individual orbit `MulAction.orbit G (v i)` is contained in `multiOrbitUnion G v`. -/
theorem orbit_subset_multiOrbitUnion (G : Subgroup (V ≃ₗᵢ[𝕜] V)) {k : ℕ} (v : Fin k → V)
    (i : Fin k) : MulAction.orbit G (v i) ⊆ multiOrbitUnion G v :=
  Set.subset_iUnion (fun j ↦ MulAction.orbit G (v j)) i

/-- Each generator `v i` belongs to `multiOrbitUnion G v`. -/
theorem self_mem_multiOrbitUnion (G : Subgroup (V ≃ₗᵢ[𝕜] V)) {k : ℕ} (v : Fin k → V) (i : Fin k) :
    v i ∈ multiOrbitUnion G v :=
  orbit_subset_multiOrbitUnion G v i (MulAction.mem_orbit_self (v i))

/-- When `G` is finite, every orbit `MulAction.orbit G v` is finite. -/
scoped instance instFiniteOrbit (G : Subgroup (V ≃ₗᵢ[𝕜] V)) [Finite G] (v : V) :
    Finite (MulAction.orbit G v) :=
  Finite.of_surjective (fun g : G ↦ ⟨g • v, MulAction.mem_orbit v g⟩) fun ⟨_, ⟨g, rfl⟩⟩ ↦ ⟨g, rfl⟩

/-- When `G` is finite, `multiOrbitUnion G v` is finite. -/
instance instFiniteMultiOrbitUnion (G : Subgroup (V ≃ₗᵢ[𝕜] V)) [Finite G] {k : ℕ}
    (v : Fin k → V) : Finite (multiOrbitUnion G v) :=
  Set.finite_iUnion fun i ↦ Set.toFinite (MulAction.orbit G (v i))

end MultiOrbitSet

end OrbitCardinality

section SubsetAut

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

variable (𝕜) in
/-- For a subset `S ⊆ V` of an inner product space over `𝕜`, `subsetAut 𝕜 S` ($\mathrm{Aut}(S)$) is
the subgroup of permutations of `S` that extend to a linear isometric equivalence `M : V ≃ₗᵢ[𝕜] V`.
-/
def subsetAut (S : Set V) : Subgroup (Equiv.Perm S) where
  carrier := {σ : Equiv.Perm S | ∃ M : V ≃ₗᵢ[𝕜] V, ∀ x : S, M x.1 = (σ x).1}
  one_mem' := ⟨1, fun _ ↦ rfl⟩
  mul_mem' := by
    rintro σ τ ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨M * N, fun x ↦ by simp [hN x, hM (τ x)]⟩
  inv_mem' := by
    rintro σ ⟨M, hM⟩
    refine ⟨M⁻¹, fun x ↦ M.symm_apply_eq.2 ?_⟩
    exact ((hM (σ⁻¹ x)).trans (congrArg Subtype.val (σ.apply_symm_apply x))).symm

theorem subsetAut_def (S : Set V) :
    (subsetAut 𝕜 S : Set (Equiv.Perm S)) =
      {σ : Equiv.Perm S | ∃ M : V ≃ₗᵢ[𝕜] V, ∀ x : S, M x.1 = (σ x).1} := rfl

@[simp, grind =] theorem mem_subsetAut_iff {S : Set V} {σ : Equiv.Perm S} :
    σ ∈ subsetAut 𝕜 S ↔ ∃ M : V ≃ₗᵢ[𝕜] V, ∀ x : S, M x.1 = (σ x).1 := Iff.rfl

/-- On a finite-dimensional inner product space `V`, a permutation `σ` of `S` belongs to
`subsetAut 𝕜 S` if and only if `σ` extends to a (not necessarily a priori surjective) linear
isometry `V →ₗᵢ[𝕜] V`. -/
theorem mem_subsetAut_iff_exists_linearIsometry [FiniteDimensional 𝕜 V] {S : Set V}
    {σ : Equiv.Perm S} :
    σ ∈ subsetAut 𝕜 S ↔ ∃ M : V →ₗᵢ[𝕜] V, ∀ x : S, M x.1 = (σ x).1 := by
  rw [mem_subsetAut_iff]
  refine ⟨fun ⟨M, hM⟩ ↦ ⟨M.toLinearIsometry, hM⟩, fun ⟨M, hM⟩ ↦ ?_⟩
  have hsurj : Function.Surjective M := LinearMap.injective_iff_surjective.1 M.injective
  exact ⟨LinearIsometryEquiv.ofSurjective M hsurj, fun x ↦ by simpa using hM x⟩

/-- Every element of `subsetAut 𝕜 S` preserves pairwise inner products on `S`. -/
@[simp, grind =] theorem subsetAut_inner_eq {S : Set V} (σ : subsetAut 𝕜 S) (x y : S) :
    ⟪(σ.1 x).1, (σ.1 y).1⟫_𝕜 = ⟪x.1, y.1⟫_𝕜 := by
  obtain ⟨M, hM⟩ := σ.2; rw [← hM x, ← hM y, M.inner_map_map]

/-- Every element of `subsetAut 𝕜 S` preserves norms on `S`. -/
@[simp, grind =] theorem subsetAut_norm_eq {S : Set V} (σ : subsetAut 𝕜 S) (x : S) :
    ‖(σ.1 x).1‖ = ‖x.1‖ := by
  obtain ⟨M, hM⟩ := σ.2; rw [← hM x, M.norm_map]

/-- When `S` is finite, `subsetAut 𝕜 S` is a finite group. -/
instance instFiniteSubsetAut (S : Set V) [Finite S] : Finite (subsetAut 𝕜 S) := inferInstance

variable (𝕜 V) in
/-- The subset automorphism group `subsetAut 𝕜 Set.univ` is canonically isomorphic to the linear
isometric automorphism group `V ≃ₗᵢ[𝕜] V`. -/
noncomputable def subsetAutUnivMulEquiv : subsetAut 𝕜 (Set.univ : Set V) ≃* (V ≃ₗᵢ[𝕜] V) := by
  let invHom : (V ≃ₗᵢ[𝕜] V) →* subsetAut 𝕜 (Set.univ : Set V) :=
    { toFun := fun M ↦
        ⟨{ toFun := fun x ↦ ⟨M x.1, trivial⟩
           invFun := fun x ↦ ⟨M.symm x.1, trivial⟩
           left_inv := fun x ↦ Subtype.ext (M.symm_apply_apply x.1)
           right_inv := fun x ↦ Subtype.ext (M.apply_symm_apply x.1) }, ⟨M, fun _ ↦ rfl⟩⟩
      map_one' := by ext x; rfl
      map_mul' := fun _ _ ↦ by ext x; rfl }
  refine (MulEquiv.ofBijective invHom ⟨?_, ?_⟩).symm
  · intro M N hMN; ext v
    exact congrArg (fun σ : subsetAut 𝕜 (Set.univ : Set V) ↦ (σ.1 ⟨v, trivial⟩).1) hMN
  · intro σ; obtain ⟨M, hM⟩ := σ.2; exact ⟨M, by ext x; exact hM x⟩

@[simp, grind =] theorem subsetAutUnivMulEquiv_apply (σ : subsetAut 𝕜 (Set.univ : Set V)) (v : V) :
    subsetAutUnivMulEquiv 𝕜 V σ v = (σ.1 ⟨v, Set.mem_univ v⟩).1 := by
  let e := subsetAutUnivMulEquiv 𝕜 V
  have hsymm : (e.symm (e σ)).1 ⟨v, Set.mem_univ v⟩ = σ.1 ⟨v, Set.mem_univ v⟩ := by
    rw [e.symm_apply_apply]
  exact congrArg Subtype.val hsymm

@[simp, grind =] theorem subsetAutUnivMulEquiv_symm_apply_coe (M : V ≃ₗᵢ[𝕜] V)
    (x : (Set.univ : Set V)) : (((subsetAutUnivMulEquiv 𝕜 V).symm M).1 x).1 = M x.1 := rfl

/-- Any subgroup `G ≤ (V ≃ₗᵢ[𝕜] V)` leaving a subset `S ⊆ V` invariant maps canonically into
`subsetAut 𝕜 S`. -/
def toSubsetAut (G : Subgroup (V ≃ₗᵢ[𝕜] V)) (S : Set V)
    (hS : ∀ g : G, ∀ x ∈ S, g.1 x ∈ S) : G →* subsetAut 𝕜 S where
  toFun g :=
    ⟨{ toFun := fun x ↦ ⟨g.1 x.1, hS g x.1 x.2⟩
       invFun := fun x ↦ ⟨g⁻¹.1 x.1, hS g⁻¹ x.1 x.2⟩
       left_inv := fun x ↦ Subtype.ext (g.1.symm_apply_apply x.1)
       right_inv := fun x ↦ Subtype.ext (g.1.apply_symm_apply x.1) },
     ⟨g.1, fun _ ↦ rfl⟩⟩
  map_one' := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

@[simp, grind =]
theorem toSubsetAut_apply_coe (G : Subgroup (V ≃ₗᵢ[𝕜] V)) (S : Set V)
    (hS : ∀ g : G, ∀ x ∈ S, g.1 x ∈ S) (g : G) (x : S) :
    ((toSubsetAut G S hS g).1 x).1 = g • x.1 := rfl

/-- The canonical group homomorphism `G →* subsetAut 𝕜 (MulAction.orbit G v)` induced by the
isometric action of `G` on the orbit of `v`. -/
def orbitToSubsetAut (G : Subgroup (V ≃ₗᵢ[𝕜] V)) (v : V) :
    G →* subsetAut 𝕜 (MulAction.orbit G v) :=
  toSubsetAut G (MulAction.orbit G v) fun g _ hx ↦ by
    obtain ⟨h, rfl⟩ := hx
    exact ⟨g * h, (mul_smul g h v).symm⟩

theorem orbitToSubsetAut_def (G : Subgroup (V ≃ₗᵢ[𝕜] V)) (v : V) :
    orbitToSubsetAut G v =
      toSubsetAut G (MulAction.orbit G v) (fun g _ hx ↦ by
        obtain ⟨h, rfl⟩ := hx
        exact ⟨g * h, (mul_smul g h v).symm⟩) := rfl

@[simp, grind =] theorem orbitToSubsetAut_apply_coe (G : Subgroup (V ≃ₗᵢ[𝕜] V)) (v : V) (g : G)
    (x : MulAction.orbit G v) : ((orbitToSubsetAut G v g).1 x).1 = g • x.1 := rfl

/-- The canonical group homomorphism `G →* subsetAut 𝕜 (multiOrbitUnion G v)` induced by the
simultaneous action of `G` on `k` orbits. -/
def multiOrbitToSubsetAut (G : Subgroup (V ≃ₗᵢ[𝕜] V)) {k : ℕ} (v : Fin k → V) :
    G →* subsetAut 𝕜 (multiOrbitUnion G v) :=
  toSubsetAut G (multiOrbitUnion G v) fun g _ hx ↦ by
    rw [mem_multiOrbitUnion_iff] at hx ⊢
    obtain ⟨i, h, rfl⟩ := hx
    exact ⟨i, g * h, (mul_smul g h (v i)).symm⟩

theorem multiOrbitToSubsetAut_def (G : Subgroup (V ≃ₗᵢ[𝕜] V)) {k : ℕ} (v : Fin k → V) :
    multiOrbitToSubsetAut G v =
      toSubsetAut G (multiOrbitUnion G v) (fun g _ hx ↦ by
        rw [mem_multiOrbitUnion_iff] at hx ⊢
        obtain ⟨i, h, rfl⟩ := hx
        exact ⟨i, g * h, (mul_smul g h (v i)).symm⟩) := rfl

@[simp, grind =]
theorem multiOrbitToSubsetAut_apply_coe (G : Subgroup (V ≃ₗᵢ[𝕜] V)) {k : ℕ} (v : Fin k → V)
    (g : G) (x : multiOrbitUnion G v) :
    ((multiOrbitToSubsetAut G v g).1 x).1 = g • x.1 := rfl

/-- Restricts an element `σ : subsetAut 𝕜 T` to an invariant subset `S ⊆ T` stabilized by both `σ`
and `σ⁻¹`. -/
def subsetAutRestrict {S T : Set V} (hST : S ⊆ T) (σ : subsetAut 𝕜 T)
    (hσ : ∀ x : S, (σ.1 ⟨x.1, hST x.2⟩).1 ∈ S)
    (hσ_inv : ∀ x : S, ((σ⁻¹).1 ⟨x.1, hST x.2⟩).1 ∈ S) : subsetAut 𝕜 S :=
  ⟨{ toFun := fun x ↦ ⟨(σ.1 ⟨x.1, hST x.2⟩).1, hσ x⟩
     invFun := fun x ↦ ⟨((σ⁻¹).1 ⟨x.1, hST x.2⟩).1, hσ_inv x⟩
     left_inv := fun x ↦ by
       apply Subtype.ext
       dsimp only
       have h1 : (σ⁻¹).1 (σ.1 ⟨x.1, hST x.2⟩) = ⟨x.1, hST x.2⟩ := σ.1.symm_apply_apply _
       exact congrArg Subtype.val h1
     right_inv := fun x ↦ by
       apply Subtype.ext
       dsimp only
       have h1 : σ.1 ((σ⁻¹).1 ⟨x.1, hST x.2⟩) = ⟨x.1, hST x.2⟩ := σ.1.apply_symm_apply _
       exact congrArg Subtype.val h1 },
   by
     obtain ⟨M, hM⟩ := σ.2
     exact ⟨M, fun x ↦ hM ⟨x.1, hST x.2⟩⟩⟩

@[simp, grind =]
theorem subsetAutRestrict_apply_coe {S T : Set V} (hST : S ⊆ T) (σ : subsetAut 𝕜 T)
    (hσ : ∀ x : S, (σ.1 ⟨x.1, hST x.2⟩).1 ∈ S)
    (hσ_inv : ∀ x : S, ((σ⁻¹).1 ⟨x.1, hST x.2⟩).1 ∈ S) (x : S) :
    ((subsetAutRestrict hST σ hσ hσ_inv).1 x).1 = (σ.1 ⟨x.1, hST x.2⟩).1 := rfl

/-- When `S` is finite, any `σ : subsetAut 𝕜 T` mapping `S ⊆ T` into `S` automatically maps `S`
bijectively onto `S`, yielding a restriction `subsetAutRestrictOfFinite hST σ hσ : subsetAut 𝕜 S`
without a separate inverse-invariance hypothesis. -/
noncomputable def subsetAutRestrictOfFinite {S T : Set V} [Finite S] (hST : S ⊆ T)
    (σ : subsetAut 𝕜 T) (hσ : ∀ x : S, (σ.1 ⟨x.1, hST x.2⟩).1 ∈ S) : subsetAut 𝕜 S :=
  subsetAutRestrict hST σ hσ <| by
    let f : S → S := fun x ↦ ⟨(σ.1 ⟨x.1, hST x.2⟩).1, hσ x⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have hv : (f x).1 = (f y).1 := congrArg Subtype.val hxy
      have hT_eq : (⟨x.1, hST x.2⟩ : T) = ⟨y.1, hST y.2⟩ := σ.1.injective (Subtype.ext hv)
      exact Subtype.ext (congrArg (Subtype.val : T → V) hT_eq)
    have hf_surj : Function.Surjective f := (Finite.injective_iff_bijective.1 hf_inj).2
    intro x
    obtain ⟨y, hy⟩ := hf_surj x
    have hv : (σ.1 ⟨y.1, hST y.2⟩).1 = x.1 := congrArg Subtype.val hy
    have hinv : (σ⁻¹).1 ⟨x.1, hST x.2⟩ = ⟨y.1, hST y.2⟩ :=
      σ.1.symm_apply_eq.2 (Subtype.ext hv.symm)
    rw [congrArg Subtype.val hinv]
    exact y.2

@[simp, grind =]
theorem subsetAutRestrictOfFinite_apply_coe {S T : Set V} [Finite S] (hST : S ⊆ T)
    (σ : subsetAut 𝕜 T) (hσ : ∀ x : S, (σ.1 ⟨x.1, hST x.2⟩).1 ∈ S) (x : S) :
    ((subsetAutRestrictOfFinite hST σ hσ).1 x).1 = (σ.1 ⟨x.1, hST x.2⟩).1 := rfl

/-- Restricting the induced action `toSubsetAut G T hT g` to an invariant subset `S ⊆ T` recovers
`toSubsetAut G S hS g`. -/
@[simp]
theorem subsetAutRestrictOfFinite_toSubsetAut (G : Subgroup (V ≃ₗᵢ[𝕜] V)) {S T : Set V} [Finite S]
    (hST : S ⊆ T) (hS : ∀ g : G, ∀ x ∈ S, g.1 x ∈ S) (hT : ∀ g : G, ∀ x ∈ T, g.1 x ∈ T)
    (g : G) (hσ : ∀ x : S, ((toSubsetAut G T hT g).1 ⟨x.1, hST x.2⟩).1 ∈ S) :
    subsetAutRestrictOfFinite hST (toSubsetAut G T hT g) hσ = toSubsetAut G S hS g := by
  ext x
  rfl

/-- If `G` is finite and `Nat.card (MulAction.orbit G v) = Nat.card G`, then the canonical map
`orbitToSubsetAut G v : G →* subsetAut 𝕜 (MulAction.orbit G v)` is injective. -/
theorem orbitToSubsetAut_injective_of_natCard_eq (G : Subgroup (V ≃ₗᵢ[𝕜] V)) [Finite G] {v : V}
    (hcard : Nat.card (MulAction.orbit G v) = Nat.card G) :
    Function.Injective (orbitToSubsetAut G v) := by
  have hsmul_inj := natCard_orbit_eq_iff_smul_injective.1 hcard
  intro g h hgh
  apply hsmul_inj
  have hv := congrArg (fun σ : subsetAut 𝕜 (MulAction.orbit G v) ↦
    (σ.1 ⟨v, MulAction.mem_orbit_self v⟩).1) hgh
  simpa using hv

/-- If `G` is finite and at least one orbit `MulAction.orbit G (v i)` has full cardinality
`Nat.card G`, then `multiOrbitToSubsetAut G v` is injective. -/
theorem multiOrbitToSubsetAut_injective_of_natCard_eq (G : Subgroup (V ≃ₗᵢ[𝕜] V)) [Finite G]
    {k : ℕ} {v : Fin k → V}
    (hcard : ∃ i : Fin k, Nat.card (MulAction.orbit G (v i)) = Nat.card G) :
    Function.Injective (multiOrbitToSubsetAut G v) := by
  obtain ⟨i, hi⟩ := hcard
  have hsmul_inj := natCard_orbit_eq_iff_smul_injective.1 hi
  intro g h hgh
  apply hsmul_inj
  have hv := congrArg (fun σ : subsetAut 𝕜 (multiOrbitUnion G v) ↦
    (σ.1 ⟨v i, self_mem_multiOrbitUnion G v i⟩).1) hgh
  simpa using hv

end SubsetAut

/-! ### 3. Generic Orbit Cardinality and Prime-Order Group Recovery -/

section GenericOrbitCardinality

/-- For any finite subgroup `G ≤ (V ≃ₗ[𝕜] V)` on a finite-dimensional normed space `V` over
`𝕜 ∈ {ℝ, ℂ}`, the evaluation map `g ↦ g • x` is injective on `G` for generic `x ∈ V`. -/
theorem generic_smul_injective_of_linearEquiv {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (G : Subgroup (V ≃ₗ[𝕜] V)) [Finite G] :
    IsGenericCond fun x : V ↦ Function.Injective (fun g : G ↦ (g • x : V)) := by
  have hpair : ∀ p : {p : G × G // p.1 ≠ p.2},
      IsGenericCond (fun x : V ↦ (p.1.1 • x : V) ≠ p.1.2 • x) := by
    intro p
    have hlin_ne : p.1.1.1.toLinearMap - p.1.2.1.toLinearMap ≠ 0 := by
      rw [sub_ne_zero]
      intro heq
      exact p.2 (Subtype.ext (LinearEquiv.toLinearMap_inj.1 heq))
    refine (isGeneric_linearMap_ne_zero hlin_ne).isGenericCond.mono fun x hx ↦ ?_
    simpa [LinearMap.sub_apply, sub_ne_zero, Subgroup.smul_def] using hx
  refine (isGenericCond_forall_finite hpair).mono fun x hx g h hgh ↦ ?_
  by_contra hne
  exact hx ⟨(g, h), hne⟩ hgh

/-- For any finite subgroup `G ≤ (V ≃ₗ[𝕜] V)` on a finite-dimensional normed space `V` over
`𝕜 ∈ {ℝ, ℂ}`, a generic point `x ∈ V` has orbit cardinality
`Nat.card (MulAction.orbit G x) = Nat.card G`. -/
theorem generic_natCard_orbit_eq_of_linearEquiv {𝕜 V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (G : Subgroup (V ≃ₗ[𝕜] V)) [Finite G] :
    IsGenericCond fun x : V ↦ Nat.card (MulAction.orbit G x) = Nat.card G :=
  (generic_smul_injective_of_linearEquiv G).mono fun _ hx ↦
    natCard_orbit_eq_iff_smul_injective.2 hx

/-- Specialization of `generic_smul_injective_of_linearEquiv` to a finite subgroup
`G ≤ (V ≃ₗᵢ[𝕜] V)` of linear isometric equivalences. -/
theorem generic_smul_injective {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V] (G : Subgroup (V ≃ₗᵢ[𝕜] V)) [Finite G] :
    IsGenericCond fun x : V ↦ Function.Injective (fun g : G ↦ (g • x : V)) := by
  let φ := toLinearEquivMulHom 𝕜 V
  have hφ_inj : Function.Injective φ := fun _ _ h ↦ LinearIsometryEquiv.toLinearEquiv_injective h
  let G' : Subgroup (V ≃ₗ[𝕜] V) := G.map φ
  have : Finite G' := Finite.of_surjective (G.equivMapOfInjective φ hφ_inj)
    (G.equivMapOfInjective φ hφ_inj).surjective
  refine (generic_smul_injective_of_linearEquiv G').mono fun x hx g h hgh ↦ ?_
  have hmap : (⟨φ g.1, Subgroup.mem_map_of_mem φ g.2⟩ : G') • x =
      (⟨φ h.1, Subgroup.mem_map_of_mem φ h.2⟩ : G') • x := hgh
  exact Subtype.ext (hφ_inj (congrArg Subtype.val (hx hmap)))

/-- Specialization of `generic_natCard_orbit_eq_of_linearEquiv` to a finite subgroup
`G ≤ (V ≃ₗᵢ[𝕜] V)` of linear isometric equivalences: for generic `x ∈ V`,
`Nat.card (MulAction.orbit G x) = Nat.card G`. -/
theorem generic_natCard_orbit_eq {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V]
    [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V] (G : Subgroup (V ≃ₗᵢ[𝕜] V)) [Finite G] :
    IsGenericCond fun x : V ↦ Nat.card (MulAction.orbit G x) = Nat.card G :=
  (generic_smul_injective G).mono fun _ hx ↦ natCard_orbit_eq_iff_smul_injective.2 hx

/-- A finite linear group `G₁ ≤ \mathrm{GL}(V₁)` of prime order is determined up to group
isomorphism among finite linear groups `G₂ ≤ \mathrm{GL}(V₂)` by the cardinality of a single
generic orbit. -/
theorem mulEquiv_of_prime_natCard_orbit {𝕜₁ V₁ 𝕜₂ V₂ : Type*}
    [RCLike 𝕜₁] [NormedAddCommGroup V₁] [NormedSpace 𝕜₁ V₁] [FiniteDimensional 𝕜₁ V₁]
    [RCLike 𝕜₂] [NormedAddCommGroup V₂] [NormedSpace 𝕜₂ V₂] [FiniteDimensional 𝕜₂ V₂]
    (G₁ : Subgroup (V₁ ≃ₗ[𝕜₁] V₁)) [Finite G₁]
    (G₂ : Subgroup (V₂ ≃ₗ[𝕜₂] V₂)) [Finite G₂] (hp : (Nat.card G₁).Prime) :
    IsGenericCond fun p : V₁ × V₂ ↦
      Nat.card (MulAction.orbit G₁ p.1) = Nat.card (MulAction.orbit G₂ p.2) →
        Nonempty (G₁ ≃* G₂) := by
  refine ((generic_natCard_orbit_eq_of_linearEquiv G₁).prod
    (generic_natCard_orbit_eq_of_linearEquiv G₂)).mono fun p ⟨h₁, h₂⟩ hcard ↦ ?_
  have : Fact (Nat.card G₁).Prime := ⟨hp⟩
  exact ⟨mulEquivOfPrimeCardEq rfl (h₂.symm.trans (hcard.symm.trans h₁))⟩

end GenericOrbitCardinality

end Papers.arxiv_2411_17434
