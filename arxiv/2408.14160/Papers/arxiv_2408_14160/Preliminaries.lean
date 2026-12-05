module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zarina Shermatova, "Transposed Poisson
   structures on the extended Schr\"odinger-Virasoro and the original deformative
   Schr\"odinger-Virasoro algebras", arXiv:2408.14160, https://arxiv.org/abs/2408.14160v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_14160/README.md.
-/

public import PaperLib.Algebra.Lie.DeltaDerivation.Graded
public import PaperLib.Algebra.TransposedPoisson.LieStructure
public import PaperLib.Algebra.Virasoro.HalfDerivations
public import TauCeti.Algebra.Lie.Sl2.Basic

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries on $\frac{1}{2}$-Derivations, Transposed Poisson Structures, and Gradings

Formalizes Section 1 (`L314-368`) and the commutator stability property from Section 2 (`L665`) of
`main.tex` (`arXiv:2408.14160v1`):

1. **Bridges (`L318-368`)**: characterizations of `LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹)`,
   `LieAlgebra.IsTransposedPoissonMul`, and `LieAlgebra.IsTransposedPoissonAlgebra`, left
   multiplication, and rigidity (`L366`).
2. **Invariance and commutators (`L345-346`, `L665`)**: invariance of `derivedSeries R L 1` and
   `LieAlgebra.center R L`, plus commutator stability with `LieDerivation R L L` and `ad R L z`.
3. **Graded helpers**: minimal finite-support `gradeProj` decompositions, rigidity reduction, and
   the `ZMod 2` parity coarsening `parityGrading ℒ` of a `ℤ`-graded Lie algebra.
4. **Source Erratum 1 (`L353-358`)**: non-abelian `ℤ`-graded counterexample `CounterexampleLie K`
   ($\mathfrak{sl}_2(K) \oplus \bigoplus_{n \ge 0} K e_n$) and `2⁻¹`-derivation
   `counterexampleHalfDeriv` ($e_n \mapsto e_{2n+1}$) refuting
   $\Delta(\mathfrak{L}) = \bigoplus_{g \in G} \Delta_g(\mathfrak{L})$ without finite generation,
   paired with the repaired theorem `isInternal_homogeneousDeltaDerivationSubmodule_of_fg`.

## Formalization Notes

* **Erratum 1 (`main.tex:353-358`)**: The lemma asserts $\Delta(\mathfrak{L}) = \bigoplus_{g \in G}
  \Delta_g(\mathfrak{L})$ without assuming finite generation of $\mathfrak{L}$ (or finite support).
  On `CounterexampleLie K`, `counterexampleHalfDeriv` has nonzero homogeneous projection in every
  degree $n + 1$ ($n \ge 0$) and lies outside the direct sum of homogeneous components; finite
  generation repairs the statement (`isInternal_homogeneousDeltaDerivationSubmodule_of_fg`).
-/

public section

namespace Papers.arxiv_2408_14160

/-! ### 1. Bridges, invariance, and commutator stability -/

section FieldBridges

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Over a field `K` with `2 ≠ 0`, `φ` is a `(2 : K)⁻¹`-derivation if and only if
`(2 : K) • φ ⁅x, y⁆ = ⁅φ x, y⁆ + ⁅x, φ y⁆` for all `x, y : L`. -/
theorem isDeltaDerivation_inv_two_iff (h2 : (2 : K) ≠ 0) {φ : L →ₗ[K] L} :
    LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ ↔
      ∀ x y : L, (2 : K) • φ ⁅x, y⁆ = ⁅φ x, y⁆ + ⁅x, φ y⁆ := by
  refine ⟨fun hφ x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hmul := congrArg ((2 : K) • ·) (hφ x y)
    rwa [smul_smul, mul_inv_cancel₀ h2, one_smul] at hmul
  · rw [← h x y, smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- Characterization of `LieAlgebra.IsTransposedPoissonMul` using `(2 : K) • ·` over a field. -/
theorem isTransposedPoissonMul_iff_two_smul {mul : L →ₗ[K] L →ₗ[K] L} :
    LieAlgebra.IsTransposedPoissonMul mul ↔
      (∀ x y : L, mul x y = mul y x) ∧
        (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
        (∀ x y z : L, (2 : K) • mul z ⁅x, y⁆ = ⁅mul z x, y⁆ + ⁅x, mul z y⁆) := by
  simp only [LieAlgebra.isTransposedPoissonMul_iff, ← Nat.cast_smul_eq_nsmul K 2, Nat.cast_ofNat]

/-- Characterization of `LieAlgebra.IsTransposedPoissonAlgebra` using `(2 : K) • ·` over a
field. -/
theorem isTransposedPoissonAlgebra_iff_two_smul {mul : L →ₗ[K] L →ₗ[K] L} :
    LieAlgebra.IsTransposedPoissonAlgebra mul ↔
      mul ≠ 0 ∧ (∃ x y : L, ⁅x, y⁆ ≠ 0) ∧ (∀ x y : L, mul x y = mul y x) ∧
        (∀ x y z : L, mul (mul x y) z = mul x (mul y z)) ∧
        (∀ x y z : L, (2 : K) • mul z ⁅x, y⁆ = ⁅mul z x, y⁆ + ⁅x, mul z y⁆) := by
  simp only [LieAlgebra.isTransposedPoissonAlgebra_iff, isTransposedPoissonMul_iff_two_smul]

/-- Left multiplication in a transposed Poisson algebra gives a `(2 : K)⁻¹`-derivation when
`2 ≠ 0`. -/
theorem isDeltaDerivation_inv_two_mulLeft (h2 : (2 : K) ≠ 0)
    {mul : L →ₗ[K] L →ₗ[K] L} (hmul : LieAlgebra.IsTransposedPoissonMul mul) (z : L) :
    LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) (mul z) :=
  hmul.isDeltaDerivation_mulLeft (mul_inv_cancel₀ h2) z

/-- If `Module.rank K L ≠ 1`, `2 ≠ 0`, and every `(2 : K)⁻¹`-derivation of `L` is scalar, then
every transposed Poisson multiplication on `L` is zero. -/
theorem eq_zero_of_isTransposedPoissonMul_of_forall_inv_two (h2 : (2 : K) ≠ 0)
    (hrank : Module.rank K L ≠ 1) (hscal : ∀ φ : L →ₗ[K] L,
      LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ → ∃ c : K, φ = c • LinearMap.id)
    {mul : L →ₗ[K] L →ₗ[K] L} (hmul : LieAlgebra.IsTransposedPoissonMul mul) : mul = 0 :=
  hmul.eq_zero_of_forall_isDeltaDerivation_eq_smul_id h2 hrank hscal

/-- Any non-abelian Lie algebra has `Module.rank K L ≠ 1`, so if `2 ≠ 0` and every
`(2 : K)⁻¹`-derivation is scalar, every transposed Poisson multiplication on `L` is zero. -/
theorem eq_zero_of_isTransposedPoissonMul_of_nonabelian_of_forall_inv_two (h2 : (2 : K) ≠ 0)
    (hne : ∃ x y : L, ⁅x, y⁆ ≠ 0)
    (hscal : ∀ φ : L →ₗ[K] L, LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ →
      ∃ c : K, φ = c • LinearMap.id)
    {mul : L →ₗ[K] L →ₗ[K] L} (hmul : LieAlgebra.IsTransposedPoissonMul mul) : mul = 0 := by
  refine eq_zero_of_isTransposedPoissonMul_of_forall_inv_two h2 ?_ hscal hmul
  intro hrank
  obtain ⟨x, y, hxy⟩ := hne
  have hfin : Module.finrank K L = 1 := by simp [Module.finrank, hrank]
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.mp hfin
  obtain ⟨a, ha⟩ := hv x
  obtain ⟨b, hb⟩ := hv y
  exact hxy (by rw [← ha, ← hb, smul_lie, lie_smul, lie_self, smul_zero, smul_zero])

/-- If `2 ≠ 0` and every `(2 : K)⁻¹`-derivation of `L` is scalar, then `L` admits no nontrivial
transposed Poisson algebra structure. -/
theorem not_isTransposedPoissonAlgebra_of_forall_inv_two (h2 : (2 : K) ≠ 0)
    (hscal : ∀ φ : L →ₗ[K] L, LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ →
      ∃ c : K, φ = c • LinearMap.id)
    (mul : L →ₗ[K] L →ₗ[K] L) : ¬ LieAlgebra.IsTransposedPoissonAlgebra mul :=
  LieAlgebra.not_isTransposedPoissonAlgebra_of_forall_isDeltaDerivation_eq_smul_id h2 hscal mul

/-- Over a field `K` with `2 ≠ 0`, `LieAlgebra.center K L` is invariant under every
`(2 : K)⁻¹`-derivation. -/
theorem mem_center_of_mem_inv_two (h2 : (2 : K) ≠ 0)
    {φ : L →ₗ[K] L} (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ)
    {z : L} (hz : z ∈ LieAlgebra.center K L) : φ z ∈ LieAlgebra.center K L := by
  rw [LieModule.mem_maxTrivSubmodule] at hz ⊢; intro x
  have h := hφ x z
  rw [hz x, map_zero, hz (φ x), zero_add] at h
  exact (inv_ne_zero h2).isUnit.smul_eq_zero.mp h.symm

/-- If a `(2 : K)⁻¹`-derivation `φ` agrees with `c • LinearMap.id` modulo `LieAlgebra.center K L`,
then `φ ⁅x, y⁆ = c • ⁅x, y⁆` on every Lie bracket `⁅x, y⁆`. -/
theorem eq_smul_on_bracket_of_sub_mem_center (h2 : (2 : K) ≠ 0)
    {φ : L →ₗ[K] L} (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ) {c : K}
    (hc : ∀ z : L, φ z - c • z ∈ LieAlgebra.center K L) (x y : L) :
    φ ⁅x, y⁆ = c • ⁅x, y⁆ := by
  have hcx : ⁅φ x, y⁆ = c • ⁅x, y⁆ := by
    have hz := hc x
    rw [LieModule.mem_maxTrivSubmodule] at hz
    have hzx := hz y
    rw [← lie_skew y (φ x - c • x), neg_eq_zero, sub_lie, smul_lie, sub_eq_zero] at hzx
    exact hzx
  have hcy : ⁅x, φ y⁆ = c • ⁅x, y⁆ := by
    have hz := hc y
    rw [LieModule.mem_maxTrivSubmodule] at hz
    have hzy := hz x
    rw [lie_sub, lie_smul, sub_eq_zero] at hzy
    exact hzy
  have h2eq : (2 : K) • φ ⁅x, y⁆ = (2 : K) • (c • ⁅x, y⁆) := by
    rw [(isDeltaDerivation_inv_two_iff h2).mp hφ x y, hcx, hcy, two_smul]
  exact smul_right_injective L h2 h2eq

/-- If `φ - c • LinearMap.id` takes values in `LieAlgebra.center K L`, then `φ x = c • x` on the
entire derived ideal `derivedSeries K L 1`. -/
theorem eq_smul_of_mem_derivedSeries_one_of_sub_mem_center (h2 : (2 : K) ≠ 0)
    {φ : L →ₗ[K] L} (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ) {c : K}
    (hc : ∀ z : L, φ z - c • z ∈ LieAlgebra.center K L)
    {x : L} (hx : x ∈ LieAlgebra.derivedSeries K L 1) :
    φ x = c • x := by
  have hmem : x ∈ Submodule.span K {z : L | ∃ a b : L, ⁅a, b⁆ = z} := by
    rwa [← LieAlgebra.coe_derivedSeries_one_eq, LieIdeal.toLieSubalgebra_toSubmodule]
  refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
    rw [map_add, hu, hv, smul_add]) (fun r u _ hu ↦ by rw [map_smul, hu, smul_comm]) hmem
  rintro _ ⟨a, b, rfl⟩
  exact eq_smul_on_bracket_of_sub_mem_center h2 hφ hc a b

/-- If `L` is perfect (`derivedSeries K L 1 = ⊤`) and `φ - c • LinearMap.id` has central image,
then `φ = c • LinearMap.id`. -/
theorem eq_smul_id_of_sub_mem_center_of_derived_eq_top (h2 : (2 : K) ≠ 0)
    (hder : LieAlgebra.derivedSeries K L 1 = ⊤) {φ : L →ₗ[K] L}
    (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ) {c : K}
    (hc : ∀ z : L, φ z - c • z ∈ LieAlgebra.center K L) :
    φ = c • LinearMap.id :=
  LinearMap.ext fun x ↦
    eq_smul_of_mem_derivedSeries_one_of_sub_mem_center h2 hφ hc (hder ▸ LieSubmodule.mem_top x)

/-- If `L` is perfect and `φ` takes values in `LieAlgebra.center K L`, then `φ = 0`. -/
theorem eq_zero_of_isDeltaDerivation_of_range_subset_center_of_derived_eq_top (h2 : (2 : K) ≠ 0)
    (hder : LieAlgebra.derivedSeries K L 1 = ⊤) {φ : L →ₗ[K] L}
    (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ)
    (hc : ∀ z : L, φ z ∈ LieAlgebra.center K L) :
    φ = 0 := by
  simpa only [zero_smul] using eq_smul_id_of_sub_mem_center_of_derived_eq_top h2 hder hφ
    (c := 0) (fun z ↦ by simpa only [zero_smul, sub_zero] using hc z)

end FieldBridges

section RingInvarianceAndCommutators

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The derived ideal `derivedSeries R L 1` is invariant under every `δ`-derivation. -/
theorem mem_derivedSeries_one_of_mem {δ : R} {φ : L →ₗ[R] L}
    (hφ : LieAlgebra.IsDeltaDerivation δ φ) {x : L} (hx : x ∈ LieAlgebra.derivedSeries R L 1) :
    φ x ∈ LieAlgebra.derivedSeries R L 1 := by
  have hle : (LieAlgebra.derivedSeries R L 1).toSubmodule ≤
      (LieAlgebra.derivedSeries R L 1).toSubmodule.comap φ := by
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, LieAlgebra.coe_derivedSeries_one_eq,
      Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hφ a b]
    exact Submodule.smul_mem _ δ (Submodule.add_mem _
      (Submodule.subset_span ⟨φ a, b, rfl⟩) (Submodule.subset_span ⟨a, φ b, rfl⟩))
  exact hle hx

/-- If `IsUnit δ`, the center `LieAlgebra.center R L` is invariant under every `δ`-derivation. -/
theorem mem_center_of_mem_of_isUnit {δ : R} (hδ : IsUnit δ) {φ : L →ₗ[R] L}
    (hφ : LieAlgebra.IsDeltaDerivation δ φ) {z : L} (hz : z ∈ LieAlgebra.center R L) :
    φ z ∈ LieAlgebra.center R L := by
  rw [LieModule.mem_maxTrivSubmodule] at hz ⊢; intro x
  have h := hφ x z
  rw [hz x, map_zero, hz (φ x), zero_add] at h
  exact hδ.smul_eq_zero.mp h.symm

/-- The commutator `D.toLinearMap ∘ₗ φ - φ ∘ₗ D.toLinearMap` of a derivation `D` and a
`δ`-derivation `φ` is again a `δ`-derivation. -/
theorem isDeltaDerivation_commutator_lieDerivation {δ : R} (D : LieDerivation R L L)
    {φ : L →ₗ[R] L} (hφ : LieAlgebra.IsDeltaDerivation δ φ) :
    LieAlgebra.IsDeltaDerivation δ (D.toLinearMap ∘ₗ φ - φ ∘ₗ D.toLinearMap) := by
  intro x y
  simp only [LinearMap.sub_apply, LinearMap.comp_apply]
  change D (φ ⁅x, y⁆) - φ (D ⁅x, y⁆) = δ • (⁅D (φ x) - φ (D x), y⁆ + ⁅x, D (φ y) - φ (D y)⁆)
  rw [hφ x y, map_smul, map_add, D.apply_lie_eq_add, D.apply_lie_eq_add, D.apply_lie_eq_add,
    map_add φ, hφ x (D y), hφ (D x) y]
  simp only [smul_add, smul_sub, sub_lie, lie_sub]
  abel

/-- Evaluation of `LieAlgebra.ad R L z ∘ₗ φ - φ ∘ₗ LieAlgebra.ad R L z` as
`φ ⁅y, z⁆ - ⁅φ y, z⁆`. -/
theorem commutator_ad_apply (z : L) (φ : L →ₗ[R] L) (y : L) :
    (LieAlgebra.ad R L z ∘ₗ φ - φ ∘ₗ LieAlgebra.ad R L z) y = φ ⁅y, z⁆ - ⁅φ y, z⁆ := by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LieAlgebra.ad_apply,
    ← lie_skew z (φ y), ← lie_skew z y, map_neg]
  abel

/-- The commutator `LieAlgebra.ad R L z ∘ₗ φ - φ ∘ₗ LieAlgebra.ad R L z` of an inner derivation
with a `δ`-derivation `φ` is again a `δ`-derivation. -/
theorem isDeltaDerivation_commutator_ad {δ : R} (z : L) {φ : L →ₗ[R] L}
    (hφ : LieAlgebra.IsDeltaDerivation δ φ) :
    LieAlgebra.IsDeltaDerivation δ (LieAlgebra.ad R L z ∘ₗ φ - φ ∘ₗ LieAlgebra.ad R L z) := by
  have had : (LieDerivation.ad R L z).toLinearMap = LieAlgebra.ad R L z :=
    LieDerivation.coe_ad_apply_eq_ad_apply z
  simpa only [had] using isDeltaDerivation_commutator_lieDerivation (LieDerivation.ad R L z) hφ

/-- The commutator `φ ∘ₗ LieAlgebra.ad R L z - LieAlgebra.ad R L z ∘ₗ φ` is also a
`δ`-derivation. -/
theorem isDeltaDerivation_ad_commutator {δ : R} (z : L) {φ : L →ₗ[R] L}
    (hφ : LieAlgebra.IsDeltaDerivation δ φ) :
    LieAlgebra.IsDeltaDerivation δ (φ ∘ₗ LieAlgebra.ad R L z - LieAlgebra.ad R L z ∘ₗ φ) := by
  simpa only [neg_sub] using (isDeltaDerivation_commutator_ad z hφ).neg

/-- If `φ` is a homogeneous `δ`-derivation of degree `g` and `z ∈ ℒ k`, then
`LieAlgebra.ad R L z ∘ₗ φ - φ ∘ₗ LieAlgebra.ad R L z` is homogeneous of degree `g + k`. -/
theorem isHomogeneousDeltaDerivation_commutator_ad {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (ℒ : G → Submodule R L) [GradedLieAlgebra ℒ] {δ : R} {g k : G} {z : L} (hz : z ∈ ℒ k)
    {φ : L →ₗ[R] L} (hφ : LieAlgebra.IsHomogeneousDeltaDerivation ℒ δ g φ) :
    LieAlgebra.IsHomogeneousDeltaDerivation ℒ δ (g + k)
      (LieAlgebra.ad R L z ∘ₗ φ - φ ∘ₗ LieAlgebra.ad R L z) := by
  refine ⟨isDeltaDerivation_commutator_ad z hφ.1, fun h x hx ↦ ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LieAlgebra.ad_apply]
  refine (ℒ ((g + k) + h)).sub_mem ?_ ?_
  · rw [show (g + k) + h = k + (g + h) by abel]
    simpa only [vadd_eq_add] using SetLike.GradedBracket.bracket_mem hz (hφ.map_mem hx)
  · rw [show (g + k) + h = g + (k + h) by abel]
    exact hφ.map_mem (by simpa only [vadd_eq_add] using SetLike.GradedBracket.bracket_mem hz hx)

end RingInvarianceAndCommutators

/-! ### 2. Graded projection and `ZMod 2` parity coarsening helpers -/

section GradedHelpers

open scoped DirectSum

/-- Finite additivity of `LieAlgebra.gradeProj`. -/
theorem gradeProj_sum {R L G ι : Type*} [CommSemiring R] [AddCommMonoid L] [Module R L]
    [Add G] [DecidableEq G] (ℒ : G → Submodule R L) [DirectSum.Decomposition ℒ]
    (s : Finset ι) (f : ι → L →ₗ[R] L) (g : G) :
    LieAlgebra.gradeProj ℒ (∑ i ∈ s, f i) g = ∑ i ∈ s, LieAlgebra.gradeProj ℒ (f i) g := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp only [Finset.sum_insert ha, LieAlgebra.gradeProj_add, ih]

/-- On a finitely generated graded Lie algebra, if `gradeProj ℒ φ g = 0` for all `g ≠ 0`, then
`φ = gradeProj ℒ φ 0`. -/
theorem eq_gradeProj_zero_of_forall_ne_zero {R L G : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [AddCommGroup G] [DecidableEq G] (ℒ : G → Submodule R L)
    [GradedLieAlgebra ℒ] {S : Finset L} (hS : LieSubalgebra.lieSpan R L (S : Set L) = ⊤)
    {δ : R} {φ : L →ₗ[R] L} (hφ : LieAlgebra.IsDeltaDerivation δ φ)
    (hzero : ∀ g : G, g ≠ 0 → LieAlgebra.gradeProj ℒ φ g = 0) :
    φ = LieAlgebra.gradeProj ℒ φ 0 := by
  classical
  obtain ⟨T, hT⟩ := hφ.exists_finset_sum_gradeProj ℒ hS
  by_cases h0 : (0 : G) ∈ T
  · conv_lhs => rw [hT]
    exact Finset.sum_eq_single 0 (fun g _ hg ↦ hzero g hg) (fun h ↦ absurd h0 h)
  · have hφ0 : φ = 0 := by
      rw [hT]; exact Finset.sum_eq_zero fun g hg ↦ hzero g fun h ↦ h0 (h ▸ hg)
    rw [hφ0, LieAlgebra.gradeProj_zero]

/-- Rigidity reduction on a finitely generated `G`-graded Lie algebra from homogeneous components.
-/
theorem exists_eq_smul_id_of_gradeProj {K L G : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup G] [DecidableEq G] (ℒ : G → Submodule K L) [GradedLieAlgebra ℒ]
    (hgen : ∃ S : Finset L, LieSubalgebra.lieSpan K L (S : Set L) = ⊤) {δ : K}
    (hne : ∀ g : G, g ≠ 0 → ∀ ψ : L →ₗ[K] L,
      LieAlgebra.IsHomogeneousDeltaDerivation ℒ δ g ψ → ψ = 0)
    (h0 : ∀ ψ : L →ₗ[K] L, LieAlgebra.IsHomogeneousDeltaDerivation ℒ δ 0 ψ →
      ∃ c : K, ψ = c • LinearMap.id)
    {φ : L →ₗ[K] L} (hφ : LieAlgebra.IsDeltaDerivation δ φ) :
    ∃ c : K, φ = c • LinearMap.id := by
  obtain ⟨S, hS⟩ := hgen
  rw [eq_gradeProj_zero_of_forall_ne_zero ℒ hS hφ fun g hg ↦
    hne g hg _ (hφ.isHomogeneousDeltaDerivation_gradeProj ℒ g)]
  exact h0 _ (hφ.isHomogeneousDeltaDerivation_gradeProj ℒ 0)

/-- Minimal finite-support decomposition of any `δ`-derivation on a finitely generated `G`-graded
Lie algebra. -/
theorem exists_finset_sum_gradeProj_minimal {R L G : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] [AddCommGroup G] [DecidableEq G] (ℒ : G → Submodule R L)
    [GradedLieAlgebra ℒ] {S : Finset L} (hS : LieSubalgebra.lieSpan R L (S : Set L) = ⊤)
    {δ : R} {φ : L →ₗ[R] L} (hφ : LieAlgebra.IsDeltaDerivation δ φ) :
    ∃ T : Finset G,
      (∀ g ∈ T, LieAlgebra.gradeProj ℒ φ g ≠ 0) ∧
      (∀ g ∉ T, LieAlgebra.gradeProj ℒ φ g = 0) ∧
      φ = ∑ g ∈ T, LieAlgebra.gradeProj ℒ φ g := by
  classical
  obtain ⟨T₀, hT₀⟩ := hφ.exists_finset_sum_gradeProj ℒ hS
  let T : Finset G := T₀.filter fun g ↦ LieAlgebra.gradeProj ℒ φ g ≠ 0
  have hsum : φ = ∑ g ∈ T, LieAlgebra.gradeProj ℒ φ g := by
    rw [Finset.sum_filter]
    exact hT₀.trans (Finset.sum_congr rfl fun g _ ↦ by
      split_ifs with h <;> [rfl; exact not_not.mp h])
  refine ⟨T, fun g hg ↦ (Finset.mem_filter.mp hg).2, fun g₀ hg₀ ↦ ?_, hsum⟩
  conv_lhs => rw [hsum, gradeProj_sum]
  exact Finset.sum_eq_zero fun g hg ↦ LieAlgebra.gradeProj_eq_zero_of_mapsTo_ne ℒ
    (fun (hc : g = g₀) ↦ hg₀ (hc ▸ hg)) fun _ _ hx ↦ LieAlgebra.gradeProj_mem ℒ φ g hx

section Parity

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] (ℒ : ℤ → Submodule R L)

/-- Coarsening of a `ℤ`-grading `ℒ : ℤ → Submodule R L` to `ZMod 2`, grouping even degrees into
degree `0` and odd degrees into degree `1`. -/
def parityGrading (p : ZMod 2) : Submodule R L :=
  ⨆ n : {n : ℤ // (n : ZMod 2) = p}, ℒ n.1

/-- Definitional unfolding of `parityGrading`. -/
theorem parityGrading_def (p : ZMod 2) :
    parityGrading ℒ p = ⨆ n : {n : ℤ // (n : ZMod 2) = p}, ℒ n.1 := by rfl

/-- Every `ℒ n` is contained in `parityGrading ℒ (n : ZMod 2)`. -/
theorem le_parityGrading (n : ℤ) : ℒ n ≤ parityGrading ℒ (n : ZMod 2) :=
  le_iSup (fun m : {m : ℤ // (m : ZMod 2) = (n : ZMod 2)} ↦ ℒ m.1) ⟨n, rfl⟩

/-- Any element of `ℒ n` belongs to `parityGrading ℒ (n : ZMod 2)`. -/
theorem mem_parityGrading_of_mem {n : ℤ} {x : L} (hx : x ∈ ℒ n) :
    x ∈ parityGrading ℒ (n : ZMod 2) :=
  le_parityGrading ℒ n hx

/-- Any element of an even degree `ℒ n` lies in `parityGrading ℒ 0`. -/
theorem mem_parityGrading_zero_of_even {n : ℤ} (hn : Even n) {x : L} (hx : x ∈ ℒ n) :
    x ∈ parityGrading ℒ 0 :=
  let ⟨_, hk⟩ := hn
  (show (n : ZMod 2) = 0 by rw [hk]; push_cast; exact CharTwo.add_self_eq_zero _) ▸
    mem_parityGrading_of_mem ℒ hx

/-- Any element of an odd degree `ℒ n` lies in `parityGrading ℒ 1`. -/
theorem mem_parityGrading_one_of_odd {n : ℤ} (hn : Odd n) {x : L} (hx : x ∈ ℒ n) :
    x ∈ parityGrading ℒ 1 :=
  let ⟨_, hk⟩ := hn
  (show (n : ZMod 2) = 1 by
    rw [hk]; push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]) ▸
    mem_parityGrading_of_mem ℒ hx

/-- Direct-sum decomposition map associated with `parityGrading ℒ`. -/
noncomputable def parityDecomp [DirectSum.Decomposition ℒ] :
    L →ₗ[R] ⨁ p : ZMod 2, parityGrading ℒ p :=
  (DirectSum.toModule R ℤ (⨁ p : ZMod 2, parityGrading ℒ p) fun m ↦
    DirectSum.lof R (ZMod 2) (fun p ↦ parityGrading ℒ p) (m : ZMod 2) ∘ₗ
      (ℒ m).inclusion (le_parityGrading ℒ m)) ∘ₗ
    (DirectSum.decomposeLinearEquiv ℒ).toLinearMap

private lemma parityDecomp_of_mem [DirectSum.Decomposition ℒ] {n : ℤ} {x : L} (hx : x ∈ ℒ n) :
    parityDecomp ℒ x = DirectSum.lof R (ZMod 2) (fun p ↦ parityGrading ℒ p) (n : ZMod 2)
      ⟨x, mem_parityGrading_of_mem ℒ hx⟩ := by
  change (DirectSum.toModule R ℤ (⨁ p : ZMod 2, parityGrading ℒ p) _)
      (DirectSum.decomposeLinearEquiv ℒ x) = _
  rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem ℒ hx,
    ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]; rfl

/-- An element of `parityGrading ℒ p` has vanishing `ℒ k`-component when `(k : ZMod 2) ≠ p`. -/
theorem decompose_eq_zero_of_mem_parityGrading_ne [DirectSum.Decomposition ℒ]
    {p : ZMod 2} {w : L} (hw : w ∈ parityGrading ℒ p) {k : ℤ} (hk : (k : ZMod 2) ≠ p) :
    (DirectSum.decompose ℒ w k : L) = 0 :=
  Submodule.iSup_induction (fun m : {m : ℤ // (m : ZMod 2) = p} ↦ ℒ m.1)
    (motive := fun u ↦ (DirectSum.decompose ℒ u k : L) = 0) hw
    (fun ⟨_, hm⟩ _ hu ↦ DirectSum.decompose_of_mem_ne ℒ hu fun h ↦ hk (h ▸ hm))
    (by simp) (fun _ _ hu hv ↦ by simp [DirectSum.decompose_add, hu, hv])

end Parity

section ParityLie

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (ℒ : ℤ → Submodule R L)

/-- Coarsening a `ℤ`-graded Lie algebra to `ZMod 2` yields `GradedLieAlgebra (parityGrading ℒ)`.
-/
noncomputable instance instGradedLieAlgebraParityGrading [GradedLieAlgebra ℒ] :
    GradedLieAlgebra (parityGrading ℒ) where
  __ := DirectSum.Decomposition.ofLinearMap (parityGrading ℒ) (parityDecomp ℒ)
    (DirectSum.decompose_lhom_ext ℒ fun _ ↦ LinearMap.ext fun ⟨_, hv⟩ ↦ by
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.id_apply,
        parityDecomp_of_mem ℒ hv, DirectSum.coeLinearMap_lof])
    (DirectSum.linearMap_ext R fun p ↦ LinearMap.ext fun ⟨v, hv⟩ ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      refine Submodule.iSup_induction' (fun m : {m : ℤ // (m : ZMod 2) = p} ↦ ℒ m.1)
        (motive := fun w hw ↦
          parityDecomp ℒ w = DirectSum.lof R (ZMod 2) (fun q ↦ parityGrading ℒ q) p ⟨w, hw⟩)
        (fun ⟨_, hn⟩ _ hw ↦ by subst hn; exact parityDecomp_of_mem ℒ hw)
        (by simp only [map_zero]
            exact (map_zero (DirectSum.lof R (ZMod 2) (fun q ↦ parityGrading ℒ q) p)).symm)
        (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2, ← map_add]; rfl) hv)
  bracket_mem {i j _ _} hx hy := by
    rw [vadd_eq_add]
    refine Submodule.iSup_induction (fun m : {m : ℤ // (m : ZMod 2) = i} ↦ ℒ m.1)
      (motive := fun u ↦ ⁅u, _⁆ ∈ parityGrading ℒ (i + j)) hx
      (fun ⟨m, hm⟩ u hu ↦ Submodule.iSup_induction
        (fun n : {n : ℤ // (n : ZMod 2) = j} ↦ ℒ n.1)
        (motive := fun v ↦ ⁅u, v⁆ ∈ parityGrading ℒ (i + j)) hy
        (fun ⟨n, hn⟩ v hv ↦ (show ((m + n : ℤ) : ZMod 2) = i + j by rw [Int.cast_add, hm, hn]) ▸
          mem_parityGrading_of_mem ℒ
            (by simpa only [vadd_eq_add] using SetLike.GradedBracket.bracket_mem hu hv))
        (by simp) (fun _ _ h₁ h₂ ↦ by rw [lie_add]; exact (parityGrading ℒ (i + j)).add_mem h₁ h₂))
      (by simp) (fun _ _ h₁ h₂ ↦ by rw [add_lie]; exact (parityGrading ℒ (i + j)).add_mem h₁ h₂)

/-- A homogeneous `δ`-derivation of `ℤ`-degree `g` is homogeneous of `ZMod 2`-degree
`(g : ZMod 2)` with respect to `parityGrading ℒ`. -/
theorem isHomogeneousDeltaDerivation_parityGrading {δ : R} {g : ℤ} {φ : L →ₗ[R] L}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation ℒ δ g φ) :
    LieAlgebra.IsHomogeneousDeltaDerivation (parityGrading ℒ) δ (g : ZMod 2) φ := by
  refine ⟨hφ.1, fun p x hx ↦ Submodule.iSup_induction
    (fun m : {m : ℤ // (m : ZMod 2) = p} ↦ ℒ m.1)
    (motive := fun w ↦ φ w ∈ parityGrading ℒ ((g : ZMod 2) + p)) hx
    (fun ⟨m, hm⟩ w hw ↦
      (show ((g + m : ℤ) : ZMod 2) = (g : ZMod 2) + p by rw [Int.cast_add, hm]) ▸
        mem_parityGrading_of_mem ℒ (hφ.map_mem hw))
    (by simp) (fun _ _ hu hv ↦ by
      rw [map_add]; exact (parityGrading ℒ ((g : ZMod 2) + p)).add_mem hu hv)⟩

/-- If `φ` is homogeneous of `ZMod 2`-degree `p₀`, then `gradeProj ℒ φ g = 0` whenever
`(g : ZMod 2) ≠ p₀`. -/
theorem gradeProj_eq_zero_of_isHomogeneous_parityGrading_ne [DirectSum.Decomposition ℒ]
    {δ : R} {p₀ : ZMod 2} {φ : L →ₗ[R] L}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (parityGrading ℒ) δ p₀ φ)
    {g : ℤ} (hg : (g : ZMod 2) ≠ p₀) : LieAlgebra.gradeProj ℒ φ g = 0 := by
  refine DirectSum.decompose_lhom_ext ℒ fun h ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ ?_
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.zero_apply]
  rw [LieAlgebra.gradeProj_of_mem ℒ φ g hx]
  exact decompose_eq_zero_of_mem_parityGrading_ne ℒ (hφ.map_mem (mem_parityGrading_of_mem ℒ hx))
    (by rw [Int.cast_add]; exact fun heq ↦ hg (add_right_cancel heq))

/-- If `φ` preserves `parityGrading ℒ`, then `gradeProj ℒ φ g = 0` for every odd `g : ℤ`. -/
theorem gradeProj_eq_zero_of_odd_of_parityZero [DirectSum.Decomposition ℒ]
    {δ : R} {φ : L →ₗ[R] L}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (parityGrading ℒ) δ 0 φ)
    {g : ℤ} (hg : Odd g) : LieAlgebra.gradeProj ℒ φ g = 0 :=
  let ⟨_, hk⟩ := hg
  gradeProj_eq_zero_of_isHomogeneous_parityGrading_ne ℒ hφ (by
    rw [hk]; push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]; decide)

/-- If `φ` reverses `parityGrading ℒ`, then `gradeProj ℒ φ g = 0` for every even `g : ℤ`. -/
theorem gradeProj_eq_zero_of_even_of_parityOne [DirectSum.Decomposition ℒ]
    {δ : R} {φ : L →ₗ[R] L}
    (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (parityGrading ℒ) δ 1 φ)
    {g : ℤ} (hg : Even g) : LieAlgebra.gradeProj ℒ φ g = 0 :=
  let ⟨_, hk⟩ := hg
  gradeProj_eq_zero_of_isHomogeneous_parityGrading_ne ℒ hφ
    (by rw [hk]; push_cast; rw [CharTwo.add_self_eq_zero]; decide)

end ParityLie

/-- On a finitely generated `ℤ`-graded Lie algebra over `K`, if nonzero even-degree homogeneous
`δ`-derivations vanish and degree-`0` ones are scalar, then every parity-preserving `δ`-derivation
is scalar. -/
theorem exists_eq_smul_id_of_isHomogeneous_parityGrading_zero
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (ℒ : ℤ → Submodule K L)
    [GradedLieAlgebra ℒ] {S : Finset L} (hS : LieSubalgebra.lieSpan K L (S : Set L) = ⊤) {δ : K}
    (heven : ∀ k : ℤ, k ≠ 0 → ∀ ψ : L →ₗ[K] L,
      LieAlgebra.IsHomogeneousDeltaDerivation ℒ δ (2 * k) ψ → ψ = 0)
    (h0 : ∀ ψ : L →ₗ[K] L, LieAlgebra.IsHomogeneousDeltaDerivation ℒ δ 0 ψ →
      ∃ c : K, ψ = c • LinearMap.id)
    {φ : L →ₗ[K] L} (hφ : LieAlgebra.IsHomogeneousDeltaDerivation (parityGrading ℒ) δ 0 φ) :
    ∃ c : K, φ = c • LinearMap.id := by
  rw [eq_gradeProj_zero_of_forall_ne_zero ℒ hS hφ.1 fun g hg ↦ by
    rcases Int.even_or_odd g with ⟨k, rfl⟩ | hodd
    · rw [show k + k = 2 * k by omega]
      exact heven k (fun h ↦ hg (by subst h; rfl)) _
        (hφ.1.isHomogeneousDeltaDerivation_gradeProj ℒ (2 * k))
    · exact gradeProj_eq_zero_of_odd_of_parityZero ℒ hφ hodd]
  exact h0 _ (hφ.1.isHomogeneousDeltaDerivation_gradeProj ℒ 0)

end GradedHelpers

/-! ### 3. Source Erratum 1: non-finitely-generated counterexample and repaired theorem -/

section ErratumOne

open scoped DirectSum

/-- Non-abelian infinitely generated `ℤ`-graded Lie algebra over `K`:
`sl (Fin 2) K` in degree `0` together with a central abelian tail `ℕ →₀ K` where basis element
`e_n` sits in degree `n + 1`. -/
@[ext]
structure CounterexampleLie (K : Type*) [CommRing K] where
  /-- Trace-zero `2 × 2` matrix component in degree `0`. -/
  slPart : LieAlgebra.SpecialLinear.sl (Fin 2) K
  /-- Finitely supported coefficients for the central abelian tail (`e_n` in degree `n + 1`). -/
  tailPart : ℕ →₀ K

namespace CounterexampleLie

section AlgebraicInstances

variable {K : Type*} [CommRing K]

/-- Zero element of `CounterexampleLie K`. -/
instance instZero : Zero (CounterexampleLie K) := ⟨⟨0, 0⟩⟩
/-- Default inhabitant of `CounterexampleLie K`. -/
instance instInhabited : Inhabited (CounterexampleLie K) := ⟨0⟩
/-- Componentwise addition on `CounterexampleLie K`. -/
noncomputable instance instAdd : Add (CounterexampleLie K) :=
  ⟨fun x y ↦ ⟨x.slPart + y.slPart, x.tailPart + y.tailPart⟩⟩
/-- Componentwise negation on `CounterexampleLie K`. -/
noncomputable instance instNeg : Neg (CounterexampleLie K) :=
  ⟨fun x ↦ ⟨-x.slPart, -x.tailPart⟩⟩
/-- Scalar multiplication by `K` on `CounterexampleLie K`. -/
noncomputable instance instSMul : SMul K (CounterexampleLie K) :=
  ⟨fun r x ↦ ⟨r • x.slPart, r • x.tailPart⟩⟩
/-- Lie bracket on `CounterexampleLie K`, nontrivial only on `sl (Fin 2) K`. -/
instance instBracket : Bracket (CounterexampleLie K) (CounterexampleLie K) :=
  ⟨fun x y ↦ ⟨⁅x.slPart, y.slPart⁆, 0⟩⟩

@[simp, grind =] theorem zero_slPart : (0 : CounterexampleLie K).slPart = 0 := by rfl
@[simp, grind =] theorem zero_tailPart : (0 : CounterexampleLie K).tailPart = 0 := by rfl
@[simp, grind =] theorem add_slPart (x y : CounterexampleLie K) :
    (x + y).slPart = x.slPart + y.slPart := by rfl
@[simp, grind =] theorem add_tailPart (x y : CounterexampleLie K) :
    (x + y).tailPart = x.tailPart + y.tailPart := by rfl
@[simp, grind =] theorem neg_slPart (x : CounterexampleLie K) :
    (-x).slPart = -x.slPart := by rfl
@[simp, grind =] theorem neg_tailPart (x : CounterexampleLie K) :
    (-x).tailPart = -x.tailPart := by rfl
@[simp, grind =] theorem smul_slPart (r : K) (x : CounterexampleLie K) :
    (r • x).slPart = r • x.slPart := by rfl
@[simp, grind =] theorem smul_tailPart (r : K) (x : CounterexampleLie K) :
    (r • x).tailPart = r • x.tailPart := by rfl
@[simp, grind =] theorem bracket_slPart (x y : CounterexampleLie K) :
    ⁅x, y⁆.slPart = ⁅x.slPart, y.slPart⁆ := by rfl
@[simp, grind =] theorem bracket_tailPart (x y : CounterexampleLie K) :
    ⁅x, y⁆.tailPart = 0 := by rfl

/-- `AddCommGroup` instance on `CounterexampleLie K`. -/
noncomputable instance instAddCommGroup : AddCommGroup (CounterexampleLie K) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]

/-- `Module K` instance on `CounterexampleLie K`. -/
noncomputable instance instModule : Module K (CounterexampleLie K) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp
  add_smul _ _ _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp

/-- `LieRing` instance on `CounterexampleLie K`. -/
noncomputable instance instLieRing : LieRing (CounterexampleLie K) where
  add_lie _ _ _ := by ext <;> simp [add_lie]
  lie_add _ _ _ := by ext <;> simp [lie_add]
  lie_self _ := by ext <;> simp
  leibniz_lie x y z := CounterexampleLie.ext
    (by simp only [bracket_slPart, add_slPart]; exact leibniz_lie x.slPart y.slPart z.slPart)
    (by simp)

/-- `LieAlgebra K` instance on `CounterexampleLie K`. -/
noncomputable instance instLieAlgebra : LieAlgebra K (CounterexampleLie K) where
  lie_smul _ _ _ := by ext <;> simp [lie_smul]

/-- Embed an element of `sl (Fin 2) K` into degree `0` of `CounterexampleLie K`. -/
def ofSl (A : LieAlgebra.SpecialLinear.sl (Fin 2) K) : CounterexampleLie K := ⟨A, 0⟩

@[simp, grind =] theorem ofSl_slPart (A : LieAlgebra.SpecialLinear.sl (Fin 2) K) :
    (ofSl A).slPart = A := by rfl
@[simp, grind =] theorem ofSl_tailPart (A : LieAlgebra.SpecialLinear.sl (Fin 2) K) :
    (ofSl A).tailPart = 0 := by rfl

variable (K)

/-- The `n`-th central basis element `e_n` of `CounterexampleLie K` (sitting in degree `n + 1`). -/
noncomputable def tailGen (n : ℕ) : CounterexampleLie K := ⟨0, Finsupp.single n 1⟩

@[simp, grind =] theorem tailGen_slPart (n : ℕ) : (tailGen K n).slPart = 0 := by rfl
@[simp, grind =] theorem tailGen_tailPart (n : ℕ) :
    (tailGen K n).tailPart = Finsupp.single n 1 := by rfl

/-- Every basis vector `tailGen K n` is nonzero whenever `K` is nontrivial. -/
theorem tailGen_ne_zero [Nontrivial K] (n : ℕ) : tailGen K n ≠ 0 := fun h ↦ by
  have h1 := congrArg (fun x : CounterexampleLie K ↦ x.tailPart n) h; simp at h1

end AlgebraicInstances

end CounterexampleLie

/-- `CounterexampleLie K` is genuinely non-abelian whenever `K` is nontrivial. -/
theorem exists_lie_ne_zero_counterexampleLie (K : Type*) [CommRing K] [Nontrivial K] :
    ∃ x y : CounterexampleLie K, ⁅x, y⁆ ≠ 0 := by
  refine ⟨CounterexampleLie.ofSl (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1),
    CounterexampleLie.ofSl (LieAlgebra.SpecialLinear.single 1 0 one_ne_zero 1), fun h ↦ ?_⟩
  have hsl := congrArg CounterexampleLie.slPart h
  simp only [CounterexampleLie.bracket_slPart, CounterexampleLie.ofSl_slPart,
    CounterexampleLie.zero_slPart, TauCeti.lie_single_single_eq_singleSubSingle] at hsl
  exact TauCeti.singleSubSingle_ne_zero zero_ne_one one_ne_zero hsl

section CounterexampleGrading

variable (K : Type*) [CommRing K]

/-- Canonical `ℤ`-grading on `CounterexampleLie K`, placing `sl (Fin 2) K` in degree `0` and
`tailGen K n` in degree `(n : ℤ) + 1` (with negative degrees trivial). -/
noncomputable def counterexampleGrading (g : ℤ) : Submodule K (CounterexampleLie K) where
  carrier := {x | (g = 0 → x.tailPart = 0) ∧
    (g ≠ 0 → x.slPart = 0 ∧ ∀ n : ℕ, (n : ℤ) + 1 ≠ g → x.tailPart n = 0)}
  zero_mem' := ⟨fun _ ↦ rfl, fun _ ↦ ⟨rfl, fun _ _ ↦ rfl⟩⟩
  add_mem' {x y} hx hy := ⟨fun hg ↦ by simp [hx.1 hg, hy.1 hg],
    fun hg ↦ ⟨by simp [(hx.2 hg).1, (hy.2 hg).1],
      fun n hn ↦ by simp [(hx.2 hg).2 n hn, (hy.2 hg).2 n hn]⟩⟩
  smul_mem' r {x} hx := ⟨fun hg ↦ by simp [hx.1 hg],
    fun hg ↦ ⟨by simp [(hx.2 hg).1], fun n hn ↦ by simp [(hx.2 hg).2 n hn]⟩⟩

variable {K}

/-- Membership characterization for `counterexampleGrading K`. -/
@[simp, grind =]
theorem mem_counterexampleGrading_iff {g : ℤ} {x : CounterexampleLie K} :
    x ∈ counterexampleGrading K g ↔ (g = 0 → x.tailPart = 0) ∧
      (g ≠ 0 → x.slPart = 0 ∧ ∀ n : ℕ, (n : ℤ) + 1 ≠ g → x.tailPart n = 0) := by rfl

/-- Every element of `sl (Fin 2) K` lies in degree `0` of `counterexampleGrading K`. -/
theorem ofSl_mem_counterexampleGrading_zero (A : LieAlgebra.SpecialLinear.sl (Fin 2) K) :
    CounterexampleLie.ofSl A ∈ counterexampleGrading K 0 :=
  (mem_counterexampleGrading_iff).mpr ⟨fun _ ↦ by simp, fun h ↦ absurd rfl h⟩

/-- Each `tailGen K n` lies in degree `(n : ℤ) + 1` of `counterexampleGrading K`. -/
theorem tailGen_mem_counterexampleGrading (n : ℕ) :
    CounterexampleLie.tailGen K n ∈ counterexampleGrading K ((n : ℤ) + 1) :=
  mem_counterexampleGrading_iff.mpr ⟨fun h ↦ by omega, fun _ ↦ ⟨by simp, fun m hm ↦ by
    have hmn : m ≠ n := fun h ↦ hm (by omega)
    rw [CounterexampleLie.tailGen_tailPart, Finsupp.single_eq_of_ne hmn]⟩⟩

variable (K)

/-- Direct-sum decomposition linear map for `counterexampleGrading K`. -/
noncomputable def counterexampleDecomp :
    CounterexampleLie K →ₗ[K] ⨁ g : ℤ, counterexampleGrading K g :=
  (DirectSum.lof K ℤ (fun g ↦ counterexampleGrading K g) 0 ∘ₗ
      { toFun := fun A ↦ ⟨CounterexampleLie.ofSl A, ofSl_mem_counterexampleGrading_zero A⟩
        map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp)
        map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp) } ∘ₗ
      { toFun := CounterexampleLie.slPart, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }) +
    ((Finsupp.lsum K fun n : ℕ ↦
      DirectSum.lof K ℤ (fun g ↦ counterexampleGrading K g) ((n : ℤ) + 1) ∘ₗ
        { toFun := fun q ↦ ⟨q • CounterexampleLie.tailGen K n,
            (counterexampleGrading K ((n : ℤ) + 1)).smul_mem q
              (tailGen_mem_counterexampleGrading n)⟩
          map_add' := fun _ _ ↦ Subtype.ext (by simp [add_smul])
          map_smul' := fun _ _ ↦ Subtype.ext (by simp [mul_smul]) }) ∘ₗ
      { toFun := CounterexampleLie.tailPart, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl })

variable {K}

private lemma counterexampleDecomp_ofSl (A : LieAlgebra.SpecialLinear.sl (Fin 2) K) :
    counterexampleDecomp K (CounterexampleLie.ofSl A) = DirectSum.lof K ℤ
      (fun g ↦ counterexampleGrading K g) 0 ⟨_, ofSl_mem_counterexampleGrading_zero A⟩ := by
  dsimp only [counterexampleDecomp]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    CounterexampleLie.ofSl_tailPart, map_zero, add_zero, CounterexampleLie.ofSl_slPart]

private lemma counterexampleDecomp_single (n : ℕ) (q : K) :
    counterexampleDecomp K ⟨0, Finsupp.single n q⟩ = DirectSum.lof K ℤ
      (fun g ↦ counterexampleGrading K g) ((n : ℤ) + 1) ⟨q • CounterexampleLie.tailGen K n,
        (counterexampleGrading K _).smul_mem q (tailGen_mem_counterexampleGrading n)⟩ := by
  dsimp only [counterexampleDecomp]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    map_zero, zero_add, Finsupp.lsum_single]

/-- `GradedLieAlgebra` instance on `CounterexampleLie K` for `counterexampleGrading K`. -/
noncomputable instance instGradedLieAlgebraCounterexample :
    GradedLieAlgebra (counterexampleGrading K) where
  __ := DirectSum.Decomposition.ofLinearMap (counterexampleGrading K) (counterexampleDecomp K)
    (LinearMap.ext fun x ↦ by
      have hx : x = CounterexampleLie.ofSl x.slPart + ⟨0, x.tailPart⟩ := by ext <;> simp
      have htail (t : ℕ →₀ K) : DirectSum.coeLinearMap (counterexampleGrading K)
          (counterexampleDecomp K ⟨0, t⟩) = ⟨0, t⟩ := by
        induction t using Finsupp.induction with
        | zero => exact map_zero (DirectSum.coeLinearMap (counterexampleGrading K) ∘ₗ
            counterexampleDecomp K)
        | single_add a b f _ _ ih =>
          rw [show (⟨0, Finsupp.single a b + f⟩ : CounterexampleLie K) =
              ⟨0, Finsupp.single a b⟩ + ⟨0, f⟩ by ext <;> simp,
            map_add, map_add, counterexampleDecomp_single, DirectSum.coeLinearMap_lof, ih]
          ext <;> simp
      rw [LinearMap.comp_apply, hx, map_add, map_add, counterexampleDecomp_ofSl,
        DirectSum.coeLinearMap_lof, htail x.tailPart, ← hx, LinearMap.id_apply])
    (DirectSum.linearMap_ext K fun g ↦ LinearMap.ext fun ⟨v, hv⟩ ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      obtain ⟨hv0, hvnz⟩ := mem_counterexampleGrading_iff.mp hv
      by_cases hg : g = 0
      · subst hg
        have hv_eq : v = CounterexampleLie.ofSl v.slPart := by ext <;> simp [hv0 rfl]
        conv_lhs => rw [hv_eq, counterexampleDecomp_ofSl]
        exact congrArg _ (Subtype.ext hv_eq.symm)
      · obtain ⟨hvsl, hvtail⟩ := hvnz hg
        by_cases hpos : 0 < g
        · obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) + 1 = g := ⟨(g - 1).toNat, by omega⟩
          subst hn
          have hsingle : v.tailPart = Finsupp.single n (v.tailPart n) := by
            ext m; by_cases hmn : m = n
            · subst hmn; simp
            · rw [hvtail m (by omega), Finsupp.single_eq_of_ne hmn]
          have hv_eq : v = ⟨0, Finsupp.single n (v.tailPart n)⟩ :=
            CounterexampleLie.ext hvsl hsingle
          conv_lhs => rw [hv_eq, counterexampleDecomp_single]
          exact congrArg _ (Subtype.ext
            (CounterexampleLie.ext (by simp [hvsl]) (by simp [← hsingle])))
        · have hv_eq : v = 0 := CounterexampleLie.ext hvsl (Finsupp.ext fun n ↦ hvtail n (by omega))
          have hsub : (⟨v, hv⟩ : counterexampleGrading K g) = 0 := Subtype.ext hv_eq
          rw [hsub, map_zero]; conv_lhs => rw [hv_eq, map_zero])
  bracket_mem {i j x y} hx hy := by
    rw [vadd_eq_add]
    obtain ⟨_, hxnz⟩ := mem_counterexampleGrading_iff.mp hx
    obtain ⟨_, hynz⟩ := mem_counterexampleGrading_iff.mp hy
    rcases eq_or_ne i 0 with rfl | hi
    · rcases eq_or_ne j 0 with rfl | hj
      · exact mem_counterexampleGrading_iff.mpr ⟨fun _ ↦ by simp, fun h ↦ absurd rfl h⟩
      · rw [show ⁅x, y⁆ = 0 by ext <;> simp [(hynz hj).1]]
        exact (counterexampleGrading K _).zero_mem
    · rw [show ⁅x, y⁆ = 0 by ext <;> simp [(hxnz hi).1]]
      exact (counterexampleGrading K _).zero_mem

variable (K)

/-- Concrete `(2⁻¹ : K)`-derivation on `CounterexampleLie K` annihilating `sl (Fin 2) K` and
doubling indices via `tailGen K n ↦ tailGen K (2 * n + 1)`. -/
noncomputable def counterexampleHalfDeriv : CounterexampleLie K →ₗ[K] CounterexampleLie K where
  toFun x := ⟨0, Finsupp.mapDomain (fun n : ℕ ↦ 2 * n + 1) x.tailPart⟩
  map_add' x y := CounterexampleLie.ext (by simp) (by simp [Finsupp.mapDomain_add])
  map_smul' r x := CounterexampleLie.ext (by simp) (by simp [Finsupp.mapDomain_smul])

variable {K}

/-- Pointwise formula for `counterexampleHalfDeriv K`. -/
@[simp, grind =]
theorem counterexampleHalfDeriv_apply (x : CounterexampleLie K) :
    counterexampleHalfDeriv K x =
      ⟨0, Finsupp.mapDomain (fun n : ℕ ↦ 2 * n + 1) x.tailPart⟩ := by rfl

/-- `counterexampleHalfDeriv K` maps `tailGen K n` to `tailGen K (2 * n + 1)`. -/
theorem counterexampleHalfDeriv_tailGen (n : ℕ) :
    counterexampleHalfDeriv K (CounterexampleLie.tailGen K n) =
      CounterexampleLie.tailGen K (2 * n + 1) := by ext <;> simp [Finsupp.mapDomain_single]

end CounterexampleGrading

section CounterexampleField

/-- `counterexampleHalfDeriv K` is a `(2⁻¹ : K)`-derivation of `CounterexampleLie K`. -/
theorem isDeltaDerivation_counterexampleHalfDeriv (K : Type*) [Field K] :
    LieAlgebra.IsDeltaDerivation (2⁻¹ : K) (counterexampleHalfDeriv K) := fun x y ↦ by
  ext <;> simp

/-- Every homogeneous projection `gradeProj (counterexampleGrading K) (counterexampleHalfDeriv K)
(n + 1)` for `n : ℕ` is nonzero whenever `K` is nontrivial. -/
theorem gradeProj_counterexampleHalfDeriv_succ_ne_zero (K : Type*) [Field K] (n : ℕ) :
    LieAlgebra.gradeProj (counterexampleGrading K)
      (counterexampleHalfDeriv K) ((n : ℤ) + 1) ≠ 0 := by
  intro h0
  have heval := DFunLike.congr_fun h0 (CounterexampleLie.tailGen K n)
  rw [LieAlgebra.gradeProj_of_mem (counterexampleGrading K) (counterexampleHalfDeriv K)
      ((n : ℤ) + 1) (tailGen_mem_counterexampleGrading n), counterexampleHalfDeriv_tailGen,
    show ((n : ℤ) + 1) + ((n : ℤ) + 1) = ((2 * n + 1 : ℕ) : ℤ) + 1 by omega,
    DirectSum.decompose_of_mem_same (counterexampleGrading K)
      (tailGen_mem_counterexampleGrading (2 * n + 1))] at heval
  exact CounterexampleLie.tailGen_ne_zero K (2 * n + 1) heval

/-- **Erratum 1 counterexample (`main.tex:353-358`)**: `counterexampleHalfDeriv K` does not belong
to the internal sum of homogeneous `2⁻¹`-derivation submodules in
`Module.End K (CounterexampleLie K)`. -/
theorem not_mem_iSup_homogeneousDeltaDerivationEndSubmodule (K : Type*) [Field K] :
    counterexampleHalfDeriv K ∉
      ⨆ g : ℤ, LieAlgebra.homogeneousDeltaDerivationEndSubmodule
        K (CounterexampleLie K) (counterexampleGrading K) (2⁻¹) g := by
  intro hmem
  obtain ⟨T, hT⟩ : ∃ T : Finset ℤ, ∀ k : ℤ, k ∉ T → ∀ n : ℕ,
      (DirectSum.decompose (counterexampleGrading K)
        (counterexampleHalfDeriv K (CounterexampleLie.tailGen K n))
          (k + ((n : ℤ) + 1)) : CounterexampleLie K) = 0 := by
    refine Submodule.iSup_induction (LieAlgebra.homogeneousDeltaDerivationEndSubmodule
        K (CounterexampleLie K) (counterexampleGrading K) (2⁻¹))
      (motive := fun ψ ↦ ∃ T : Finset ℤ, ∀ k : ℤ, k ∉ T → ∀ n : ℕ,
        (DirectSum.decompose (counterexampleGrading K) (ψ (CounterexampleLie.tailGen K n))
          (k + ((n : ℤ) + 1)) : CounterexampleLie K) = 0)
      hmem (fun g ψ hψ ↦ ⟨{g}, fun k hk n ↦ DirectSum.decompose_of_mem_ne (counterexampleGrading K)
        ((LieAlgebra.mem_homogeneousDeltaDerivationEndSubmodule_iff.mp hψ).map_mem
          (tailGen_mem_counterexampleGrading n))
        fun heq ↦ hk (Finset.mem_singleton.mpr (add_right_cancel heq).symm)⟩)
      ⟨∅, fun _ _ _ ↦ by simp⟩ fun ψ₁ ψ₂ ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩ ↦ ⟨T₁ ∪ T₂, fun k hk n ↦ by
        simp [hT₁ k (fun h ↦ hk (Finset.mem_union_left T₂ h)) n,
          hT₂ k (fun h ↦ hk (Finset.mem_union_right T₁ h)) n]⟩
  let N : ℕ := T.sup Int.natAbs + 1
  have hNnot : ((N : ℤ) + 1) ∉ T := fun hmemN ↦ by
    have hle : ((N : ℤ) + 1).natAbs ≤ T.sup Int.natAbs := Finset.le_sup hmemN; omega
  have hzero := hT ((N : ℤ) + 1) hNnot N
  rw [counterexampleHalfDeriv_tailGen,
    show ((N : ℤ) + 1) + ((N : ℤ) + 1) = ((2 * N + 1 : ℕ) : ℤ) + 1 by omega,
    DirectSum.decompose_of_mem_same (counterexampleGrading K)
      (tailGen_mem_counterexampleGrading (2 * N + 1))] at hzero
  exact CounterexampleLie.tailGen_ne_zero K (2 * N + 1) hzero

/-- `counterexampleHalfDeriv K` does not belong to the internal sum of homogeneous `2⁻¹`-derivation
submodules inside `deltaDerivationSubmodule K (CounterexampleLie K) (2⁻¹)`. -/
theorem not_mem_iSup_homogeneousDeltaDerivationSubmodule (K : Type*) [Field K] :
    (⟨counterexampleHalfDeriv K, LieAlgebra.mem_deltaDerivationSubmodule_iff.mpr
        (isDeltaDerivation_counterexampleHalfDeriv K)⟩ :
        LieAlgebra.deltaDerivationSubmodule K (CounterexampleLie K) (2⁻¹)) ∉
      ⨆ g : ℤ, LieAlgebra.homogeneousDeltaDerivationSubmodule
        K (CounterexampleLie K) (counterexampleGrading K) (2⁻¹) g := by
  intro hmem
  have hmap := Submodule.mem_map_of_mem
    (f := (LieAlgebra.deltaDerivationSubmodule K (CounterexampleLie K) (2⁻¹)).subtype) hmem
  rw [Submodule.map_iSup] at hmap
  exact not_mem_iSup_homogeneousDeltaDerivationEndSubmodule K
    (by simpa only [LieAlgebra.map_subtype_homogeneousDeltaDerivationSubmodule,
      Submodule.subtype_apply] using hmap)

/-- The homogeneous `2⁻¹`-derivation submodules of `CounterexampleLie K` do not form an internal
direct sum decomposition of `deltaDerivationSubmodule K (CounterexampleLie K) (2⁻¹)`. -/
theorem not_isInternal_homogeneousDeltaDerivationSubmodule (K : Type*) [Field K] :
    ¬ DirectSum.IsInternal (LieAlgebra.homogeneousDeltaDerivationSubmodule
        K (CounterexampleLie K) (counterexampleGrading K) (2⁻¹)) := fun hint ↦
  not_mem_iSup_homogeneousDeltaDerivationSubmodule K
    ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hint |>.2 ▸
      Submodule.mem_top)

/-- `counterexampleHalfDeriv K` cannot be written as a finite sum of homogeneous `2⁻¹`-derivations.
-/
theorem not_exists_finset_sum_homogeneous_counterexampleHalfDeriv (K : Type*) [Field K] :
    ¬ ∃ (T : Finset ℤ) (ψ : ℤ → CounterexampleLie K →ₗ[K] CounterexampleLie K),
      (∀ g ∈ T, LieAlgebra.IsHomogeneousDeltaDerivation (counterexampleGrading K) (2⁻¹) g (ψ g)) ∧
      counterexampleHalfDeriv K = ∑ g ∈ T, ψ g := by
  rintro ⟨T, ψ, hψ, heq⟩
  exact not_mem_iSup_homogeneousDeltaDerivationEndSubmodule K
    (heq ▸ Submodule.sum_mem _ fun g hg ↦
      Submodule.mem_iSup_of_mem g (LieAlgebra.mem_homogeneousDeltaDerivationEndSubmodule_iff.mpr
        (hψ g hg)))

/-- `CounterexampleLie K` is not finitely generated as a `K`-Lie algebra over any field `K`. -/
theorem not_finitelyGenerated_counterexampleLie (K : Type*) [Field K] :
    ¬ ∃ S : Finset (CounterexampleLie K),
      LieSubalgebra.lieSpan K (CounterexampleLie K) (S : Set (CounterexampleLie K)) = ⊤ :=
  fun hgen ↦ not_isInternal_homogeneousDeltaDerivationSubmodule K
    (LieAlgebra.isInternal_homogeneousDeltaDerivationSubmodule
      K (CounterexampleLie K) (counterexampleGrading K) (2⁻¹) hgen)

end CounterexampleField

/-- **Repaired Erratum 1 theorem (`main.tex:353-358`)**: on any finitely generated `G`-graded Lie
algebra, the submodules of homogeneous `δ`-derivations form an internal direct sum decomposition of
`deltaDerivationSubmodule R L δ`. -/
theorem isInternal_homogeneousDeltaDerivationSubmodule_of_fg
    {R L G : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup G] [DecidableEq G]
    (ℒ : G → Submodule R L) [GradedLieAlgebra ℒ] (δ : R)
    (hgen : ∃ S : Finset L, LieSubalgebra.lieSpan R L (S : Set L) = ⊤) :
    DirectSum.IsInternal (LieAlgebra.homogeneousDeltaDerivationSubmodule R L ℒ δ) :=
  LieAlgebra.isInternal_homogeneousDeltaDerivationSubmodule R L ℒ δ hgen

/-- **Repaired Erratum 1 theorem (explicit sum form)**: on any finitely generated `G`-graded Lie
algebra, every `δ`-derivation equals a finite sum of its homogeneous projections `gradeProj ℒ φ g`.
-/
theorem exists_finset_sum_gradeProj_of_fg
    {R L G : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [AddCommGroup G] [DecidableEq G]
    (ℒ : G → Submodule R L) [GradedLieAlgebra ℒ]
    (hgen : ∃ S : Finset L, LieSubalgebra.lieSpan R L (S : Set L) = ⊤)
    {δ : R} {φ : L →ₗ[R] L} (hφ : LieAlgebra.IsDeltaDerivation δ φ) :
    ∃ T : Finset G, φ = ∑ g ∈ T, LieAlgebra.gradeProj ℒ φ g :=
  hφ.exists_finset_sum_gradeProj ℒ hgen.choose_spec

end ErratumOne

end Papers.arxiv_2408_14160
