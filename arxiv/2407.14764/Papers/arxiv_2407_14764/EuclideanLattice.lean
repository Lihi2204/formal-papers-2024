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

public import PaperLib.Algebra.AffineMonoid.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Cone.Pointed
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness

import PaperLib.Algebra.AffineMonoid.Gordan
import TauCeti.Geometry.Convex.Cone.FiniteDuality
import TauCeti.Geometry.Convex.Cone.FiniteGeneration

/-!
# Euclidean Lattices, Affine Semigroups, Real Cones, and Normalization

Euclidean geometry of lattices and affine semigroups in `EuclideanSpace ℝ (Fin n)` under standard
Lean axioms: coordinate embeddings (`realVecToEuclidean`, `intVecToEuclidean`), discrete Euclidean
lattices (`IsEuclideanLattice`), lattice bases (`IsLatticeBasis`), intrinsic dual lattices
(`dualLattice`) and lattice biduality, difference lattices (`diffLattice`), affine semigroups
(`IsAffineSemigroup`), associated real cones (`realCone`), Gordan normalization
(`semigroupNormalization`, `IsNormalSemigroup`), and the planar benchmark examples (`ex21Lattice`,
`ex21DualLattice`, `ex22Semigroup`).

## Main declarations

- `Papers.«arxiv-2407.14764».realVecToEuclidean`, `Papers.«arxiv-2407.14764».intVecToEuclidean`
- `Papers.«arxiv-2407.14764».IsEuclideanLattice`, `Papers.«arxiv-2407.14764».IsLatticeBasis`,
  `Papers.«arxiv-2407.14764».latticeSpan`, `Papers.«arxiv-2407.14764».subspaceLattice`,
  `Papers.«arxiv-2407.14764».latticeSpanDualEquiv`, `Papers.«arxiv-2407.14764».dualLattice`,
  `Papers.«arxiv-2407.14764».stdLattice`, `Papers.«arxiv-2407.14764».ex21Lattice`,
  `Papers.«arxiv-2407.14764».ex21DualLattice`
- `Papers.«arxiv-2407.14764».diffLattice`, `Papers.«arxiv-2407.14764».IsAffineSemigroup`,
  `Papers.«arxiv-2407.14764».realCone`, `Papers.«arxiv-2407.14764».semigroupNormalization`,
  `Papers.«arxiv-2407.14764».IsAffineSemigroup.semigroupNormalization`,
  `Papers.«arxiv-2407.14764».IsNormalSemigroup`, `Papers.«arxiv-2407.14764».ex22Semigroup`

## Source correspondence

Corresponds to `arXiv:2407.14764` (`Integer_slack.tex`):
- `\label{sec:bg}`: `IsEuclideanLattice`, `isEuclideanLattice_iff_isolated`, `IsLatticeBasis`,
  `latticeSpan`, `IsEuclideanLattice.exists_isLatticeBasis`, `IsLatticeBasis.isEuclideanLattice`,
  `dualLattice`, `IsEuclideanLattice.dualLattice`, `IsEuclideanLattice.latticeSpan_dualLattice`,
  `IsEuclideanLattice.dualLattice_dualLattice`, `stdLattice`, `dualLattice_stdLattice`,
  `diffLattice`, `mem_diffLattice_iff`, `IsAffineSemigroup`, `realCone`, `semigroupNormalization`,
  `IsAffineSemigroup.semigroupNormalization`, `IsNormalSemigroup`.
- `\label{ex:latticedual}`: `ex21Lattice`, `ex21DualLattice`, `isLatticeBasis_ex21Lattice`,
  `dualLattice_ex21Lattice`.
- `\label{ex:affine}`: `ex22Semigroup`, `isAffineSemigroup_ex22Semigroup`,
  `diffLattice_ex22Semigroup`, `realCone_ex22Semigroup`,
  `half_half_mem_semigroupNormalization_ex22Semigroup_and_notMem`,
  `not_isNormalSemigroup_ex22Semigroup`.
-/

@[expose] public section

namespace Papers.arxiv_2407_14764

open Function
open scoped InnerProductSpace
local notation "E" => EuclideanSpace ℝ

/-! ### 1. Coordinate Embeddings and Euclidean Inner Product Helpers -/

section Coordinates
variable {n : ℕ}

/-- Linear equivalence from coordinate vectors `Fin n → ℝ` to `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def realVecToEuclidean : (Fin n → ℝ) ≃ₗ[ℝ] E (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm
lemma realVecToEuclidean_def :
    realVecToEuclidean (n := n) = (EuclideanSpace.equiv (Fin n) ℝ).symm := by rfl
@[simp, grind =] lemma realVecToEuclidean_apply (x : Fin n → ℝ) (i : Fin n) :
    realVecToEuclidean x i = x i := by rfl
@[simp, grind =] lemma realVecToEuclidean_symm_apply (x : E (Fin n)) (i : Fin n) :
    realVecToEuclidean.symm x i = x i := by rfl

/-- The Euclidean inner product of two real coordinate vectors equals their dot product. -/
@[simp, grind =] theorem inner_realVecToEuclidean (x y : Fin n → ℝ) :
    ⟪realVecToEuclidean x, realVecToEuclidean y⟫_ℝ = x ⬝ᵥ y := by
  rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- Additive homomorphism embedding integer coordinate vectors `Fin n → ℤ` into `ℝⁿ`. -/
noncomputable def intVecToEuclidean : (Fin n → ℤ) →+ E (Fin n) where
  toFun z := WithLp.toLp 2 fun i ↦ (z i : ℝ)
  map_zero' := by ext i; simp
  map_add' _ _ := by ext i; simp
lemma intVecToEuclidean_def (z : Fin n → ℤ) :
    intVecToEuclidean z = WithLp.toLp 2 (fun i ↦ (z i : ℝ)) := by rfl
@[simp, grind =] lemma intVecToEuclidean_apply (z : Fin n → ℤ) (i : Fin n) :
    intVecToEuclidean z i = (z i : ℝ) := by rfl

/-- Coordinatewise integer embedding into `EuclideanSpace ℝ (Fin n)` is injective. -/
theorem intVecToEuclidean_injective : Injective (intVecToEuclidean (n := n)) := fun _ _ huv ↦
  funext fun i ↦ Int.cast_injective (α := ℝ) (by simpa using congrArg (fun x ↦ x i) huv)

/-- The Euclidean inner product of two embedded integer vectors equals their cast dot product. -/
@[simp, grind =] theorem inner_intVecToEuclidean (u v : Fin n → ℤ) :
    ⟪intVecToEuclidean u, intVecToEuclidean v⟫_ℝ = ((u ⬝ᵥ v : ℤ) : ℝ) := by
  rw [PiLp.inner_apply, dotProduct, Int.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

end Coordinates

/-! ### 2. Lattices in `ℝⁿ`, Lattice Bases, and Dual Lattices -/

section Lattices
variable {n d : ℕ}

private lemma inner_eq_zero_of_mem_span {S : Set (E (Fin n))} {u z : E (Fin n)}
    (hS : ∀ x ∈ S, ⟪u, x⟫_ℝ = 0) (hz : z ∈ Submodule.span ℝ S) : ⟪u, z⟫_ℝ = 0 :=
  Submodule.span_induction hS (inner_zero_right u)
    (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
    (fun r _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hz

/-- An additive subgroup `Λ` of `ℝⁿ` is a Euclidean lattice if its subspace topology is discrete. -/
def IsEuclideanLattice (Λ : AddSubgroup (E (Fin n))) : Prop := DiscreteTopology Λ
lemma isEuclideanLattice_def (Λ : AddSubgroup (E (Fin n))) :
    IsEuclideanLattice Λ = DiscreteTopology Λ := by rfl
@[simp, grind =] lemma isEuclideanLattice_iff_discreteTopology {Λ : AddSubgroup (E (Fin n))} :
    IsEuclideanLattice Λ ↔ DiscreteTopology Λ := by rfl

/-- `Λ ⊆ ℝⁿ` is a Euclidean lattice iff every point of `Λ` is isolated in `Λ`. -/
theorem isEuclideanLattice_iff_isolated {Λ : AddSubgroup (E (Fin n))} :
    IsEuclideanLattice Λ ↔ ∀ x ∈ Λ, ∃ ε > 0, Metric.ball x ε ∩ (Λ : Set (E (Fin n))) = {x} := by
  rw [isEuclideanLattice_iff_discreteTopology, discreteTopology_iff_isOpen_singleton]
  refine ⟨fun h x hx ↦ ?_, fun h ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨U, hUo, hUe⟩ := isOpen_induced_iff.mp (h ⟨x, hx⟩)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hUo x
      (show (⟨x, hx⟩ : Λ) ∈ Subtype.val ⁻¹' U from hUe.symm ▸ rfl)
    refine ⟨ε, hε, Set.Subset.antisymm (fun y ⟨hyb, hyΛ⟩ ↦ ?_)
      (Set.singleton_subset_iff.mpr ⟨Metric.mem_ball_self hε, hx⟩)⟩
    have hyp : (⟨y, hyΛ⟩ : Λ) ∈ Subtype.val ⁻¹' U := hb hyb
    rw [hUe, Set.mem_singleton_iff] at hyp; exact congrArg Subtype.val hyp
  · obtain ⟨ε, hε, hb⟩ := h x hx
    refine isOpen_induced_iff.mpr ⟨Metric.ball x ε, Metric.isOpen_ball, Set.ext fun ⟨y, hy⟩ ↦ ?_⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
    exact ⟨fun hyb ↦ Set.mem_singleton_iff.mp (hb ▸ ⟨hyb, hy⟩),
      fun hyx ↦ hyx ▸ Metric.mem_ball_self hε⟩

/-- Every additive subgroup of a Euclidean lattice in `ℝⁿ` is itself a Euclidean lattice. -/
theorem IsEuclideanLattice.mono {Λ₁ Λ₂ : AddSubgroup (E (Fin n))} (h : Λ₁ ≤ Λ₂)
    (hΛ₂ : IsEuclideanLattice Λ₂) : IsEuclideanLattice Λ₁ := by
  let _ : DiscreteTopology Λ₂ := hΛ₂
  exact DiscreteTopology.of_continuous_injective (f := AddSubgroup.inclusion h)
    (continuous_inclusion h) (AddSubgroup.inclusion_injective h)

/-- `v : Fin d → ℝⁿ` is a lattice basis of `Λ` if it is `ℝ`-linearly independent and `ℤ`-spans
`Λ`. -/
def IsLatticeBasis (Λ : AddSubgroup (E (Fin n))) (v : Fin d → E (Fin n)) : Prop :=
  LinearIndependent ℝ v ∧ ∀ x, x ∈ Λ ↔ ∃ m : Fin d → ℤ, x = ∑ i, m i • v i
lemma isLatticeBasis_def (Λ : AddSubgroup (E (Fin n))) (v : Fin d → E (Fin n)) :
    IsLatticeBasis Λ v =
      (LinearIndependent ℝ v ∧ ∀ x, x ∈ Λ ↔ ∃ m : Fin d → ℤ, x = ∑ i, m i • v i) := by rfl
@[grind =] lemma isLatticeBasis_iff {Λ : AddSubgroup (E (Fin n))} {v : Fin d → E (Fin n)} :
    IsLatticeBasis Λ v ↔
      LinearIndependent ℝ v ∧ ∀ x, x ∈ Λ ↔ ∃ m : Fin d → ℤ, x = ∑ i, m i • v i := by rfl

/-- Every vector in a lattice basis of `Λ` belongs to `Λ`. -/
theorem IsLatticeBasis.apply_mem {Λ : AddSubgroup (E (Fin n))} {v : Fin d → E (Fin n)}
    (hv : IsLatticeBasis Λ v) (i : Fin d) : v i ∈ Λ :=
  (hv.2 _).mpr ⟨Pi.single i 1, by simp [Pi.single_apply]⟩

/-- The real linear subspace spanned by an additive subgroup `Λ` of `ℝⁿ`. -/
noncomputable def latticeSpan (Λ : AddSubgroup (E (Fin n))) : Submodule ℝ (E (Fin n)) :=
  Submodule.span ℝ (Λ : Set (E (Fin n)))
lemma latticeSpan_def (Λ : AddSubgroup (E (Fin n))) :
    latticeSpan Λ = Submodule.span ℝ (Λ : Set (E (Fin n))) := by rfl
@[simp, grind =] lemma mem_latticeSpan_iff {Λ : AddSubgroup (E (Fin n))} {x : E (Fin n)} :
    x ∈ latticeSpan Λ ↔ x ∈ Submodule.span ℝ (Λ : Set (E (Fin n))) := by rfl

/-- If `v` is a lattice basis of `Λ`, then `latticeSpan Λ = Submodule.span ℝ (Set.range v)`. -/
theorem IsLatticeBasis.latticeSpan_eq {Λ : AddSubgroup (E (Fin n))} {v : Fin d → E (Fin n)}
    (hv : IsLatticeBasis Λ v) : latticeSpan Λ = Submodule.span ℝ (Set.range v) := by
  refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_)
    (Submodule.span_mono <| by rintro _ ⟨i, rfl⟩; exact hv.apply_mem i)
  obtain ⟨m, rfl⟩ := (hv.2 x).mp hx; refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul ℝ]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- An additive subgroup `Λ ⊆ ℝⁿ` viewed as a `ℤ`-submodule inside its real linear span
`latticeSpan Λ`. -/
noncomputable def subspaceLattice (Λ : AddSubgroup (E (Fin n))) :
    Submodule ℤ (latticeSpan Λ) :=
  Λ.toIntSubmodule.comap ((latticeSpan Λ).subtype.restrictScalars ℤ)
lemma subspaceLattice_def (Λ : AddSubgroup (E (Fin n))) : subspaceLattice Λ =
    Λ.toIntSubmodule.comap ((latticeSpan Λ).subtype.restrictScalars ℤ) := by rfl
@[simp, grind =] lemma mem_subspaceLattice_iff {Λ : AddSubgroup (E (Fin n))} {x : latticeSpan Λ} :
    x ∈ subspaceLattice Λ ↔ (x : E (Fin n)) ∈ Λ := by rfl

/-- Every Euclidean lattice `Λ` in `ℝⁿ` forms a full-rank integral lattice inside
`latticeSpan Λ`. -/
theorem IsEuclideanLattice.isIntegralLattice_subspaceLattice {Λ : AddSubgroup (E (Fin n))}
    (hΛ : IsEuclideanLattice Λ) :
    TauCeti.Toric.IsIntegralLattice (subspaceLattice Λ).subtype.toAddMonoidHom := by
  let _ : DiscreteTopology Λ := hΛ
  let f : subspaceLattice Λ → Λ := fun x ↦ ⟨x.1.1, mem_subspaceLattice_iff.mp x.2⟩
  let _ : DiscreteTopology (subspaceLattice Λ) := DiscreteTopology.of_continuous_injective (f := f)
    (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
    fun _ _ hxy ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : Λ → E (Fin n)) hxy))
  let _ : IsZLattice ℝ (subspaceLattice Λ) := ⟨top_unique fun ⟨x, hx⟩ _ ↦ Submodule.span_induction
    (p := fun y hy ↦ (⟨y, hy⟩ : latticeSpan Λ) ∈
      Submodule.span ℝ (subspaceLattice Λ : Set (latticeSpan Λ)))
    (fun _ hy ↦ Submodule.subset_span (mem_subspaceLattice_iff.mpr hy)) (zero_mem _)
    (fun _ _ _ _ ↦ add_mem) (fun r _ _ ↦ Submodule.smul_mem _ r) hx⟩
  exact TauCeti.Toric.isIntegralLattice_subtype_of_isZLattice (subspaceLattice Λ)

/-- Every Euclidean lattice `Λ` in `ℝⁿ` admits a lattice basis of length `finrank ℝ (span Λ)`. -/
theorem IsEuclideanLattice.exists_isLatticeBasis {Λ : AddSubgroup (E (Fin n))}
    (hΛ : IsEuclideanLattice Λ) :
    ∃ v : Fin (Module.finrank ℝ (latticeSpan Λ)) → E (Fin n), IsLatticeBasis Λ v := by
  have hi := hΛ.isIntegralLattice_subspaceLattice; let _ := hi.free; let _ := hi.finite
  let b := Module.finBasisOfFinrankEq ℤ (subspaceLattice Λ) hi.finrank_eq
  let emb := (latticeSpan Λ).subtype.toAddMonoidHom.comp (subspaceLattice Λ).subtype.toAddMonoidHom
  refine ⟨fun i ↦ emb (b i),
    (hi.linearIndependent_basis b).map' (latticeSpan Λ).subtype (Submodule.ker_subtype _),
    fun x ↦ ⟨fun hx ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ Λ.sum_mem fun i _ ↦
      Λ.zsmul_mem (mem_subspaceLattice_iff.mp (b i).2) (m i)⟩⟩
  let y : subspaceLattice Λ := ⟨⟨x, Submodule.subset_span hx⟩, mem_subspaceLattice_iff.mpr hx⟩
  exact ⟨fun i ↦ b.repr y i, by
    change emb y = _; simpa only [map_sum, map_zsmul] using congrArg emb (b.sum_repr y).symm⟩

/-- The `ℤ`-span of any `ℝ`-linearly independent tuple in `ℝⁿ` is a Euclidean lattice. -/
theorem IsLatticeBasis.isEuclideanLattice {Λ : AddSubgroup (E (Fin n))} {v : Fin d → E (Fin n)}
    (hv : IsLatticeBasis Λ v) : IsEuclideanLattice Λ := by
  let W := Submodule.span ℝ (Set.range v); let c := Module.Basis.span hv.1
  let Z : Submodule ℤ W := Submodule.span ℤ (Set.range c)
  have hmem : ∀ x : Λ, x.1 ∈ W := fun x ↦ by
    change x.1 ∈ Submodule.span ℝ (Set.range v)
    rw [← hv.latticeSpan_eq]; exact Submodule.subset_span x.2
  have hZ : ∀ x : Λ, (⟨x.1, hmem x⟩ : W) ∈ Z := fun x ↦ by
    obtain ⟨m, hm⟩ := (hv.2 x.1).mp x.2
    have hcx : (⟨x.1, hmem x⟩ : W) = ∑ i, m i • c i := Subtype.ext <| by
      change x.1 = W.subtype.toAddMonoidHom (∑ i, m i • c i); rw [map_sum, hm]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_zsmul]; exact congrArg (m i • ·) (Module.Basis.coe_span_apply hv.1 i).symm
    exact hcx ▸ Z.sum_mem fun i _ ↦ Z.smul_mem (m i) (Submodule.subset_span ⟨i, rfl⟩)
  exact DiscreteTopology.of_continuous_injective (f := fun x : Λ ↦ (⟨⟨x.1, hmem x⟩, hZ x⟩ : Z))
    (Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _)
    fun _ _ hxy ↦ Subtype.ext (congrArg (fun z : Z ↦ z.1.1) hxy)

/-- The intrinsic dual lattice `Λ* = {w ∈ span(Λ) | ∀ v ∈ Λ, ⟨w, v⟩ ∈ ℤ}` of `Λ ⊆ ℝⁿ`. -/
noncomputable def dualLattice (Λ : AddSubgroup (E (Fin n))) : AddSubgroup (E (Fin n)) where
  carrier := {w | w ∈ latticeSpan Λ ∧ ∀ v ∈ Λ, ∃ k : ℤ, ⟪w, v⟫_ℝ = k}
  zero_mem' := ⟨zero_mem _, fun _ _ ↦ ⟨0, by simp⟩⟩
  add_mem' hw₁ hw₂ := ⟨add_mem hw₁.1 hw₂.1, fun v hv ↦ by
    obtain ⟨k₁, hk₁⟩ := hw₁.2 v hv; obtain ⟨k₂, hk₂⟩ := hw₂.2 v hv
    exact ⟨k₁ + k₂, by rw [inner_add_left, hk₁, hk₂, Int.cast_add]⟩⟩
  neg_mem' hw := ⟨neg_mem hw.1, fun v hv ↦ by
    obtain ⟨k, hk⟩ := hw.2 v hv; exact ⟨-k, by rw [inner_neg_left, hk, Int.cast_neg]⟩⟩
lemma dualLattice_def (Λ : AddSubgroup (E (Fin n))) : (dualLattice Λ : Set (E (Fin n))) =
    {w | w ∈ latticeSpan Λ ∧ ∀ v ∈ Λ, ∃ k : ℤ, ⟪w, v⟫_ℝ = k} := by rfl
@[simp, grind =] lemma mem_dualLattice_iff {Λ : AddSubgroup (E (Fin n))} {w : E (Fin n)} :
    w ∈ dualLattice Λ ↔ w ∈ latticeSpan Λ ∧ ∀ v ∈ Λ, ∃ k : ℤ, ⟪w, v⟫_ℝ = k := by rfl

/-- Riesz linear equivalence identifying a finite-dimensional real inner product space `W` with its
algebraic dual `Module.Dual ℝ W`. -/
noncomputable def rieszEquiv (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] : W ≃ₗ[ℝ] Module.Dual ℝ W := by
  let f : W →ₗ[ℝ] Module.Dual ℝ W :=
    { toFun := fun w ↦ { toFun := (⟪w, ·⟫_ℝ), map_add' := inner_add_right w,
                         map_smul' := fun _ _ ↦ by simp [inner_smul_right] }
      map_add' := fun w₁ w₂ ↦ LinearMap.ext (inner_add_left w₁ w₂)
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [inner_smul_left] }
  have hi : Injective f := (injective_iff_map_eq_zero f).mpr fun w hw ↦
    inner_self_eq_zero.mp (DFunLike.congr_fun hw w)
  exact LinearEquiv.ofBijective f ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := W)).symm).mp hi⟩

private lemma inner_rieszEquiv_symm {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (φ : Module.Dual ℝ W) (v : W) : ⟪(rieszEquiv W).symm φ, v⟫_ℝ = φ v := by
  change rieszEquiv W ((rieszEquiv W).symm φ) v = φ v; simp

/-- Riesz linear equivalence identifying `latticeSpan Λ` with its algebraic dual
`Module.Dual ℝ (latticeSpan Λ)` via the Euclidean inner product. -/
noncomputable def latticeSpanDualEquiv (Λ : AddSubgroup (E (Fin n))) :
    latticeSpan Λ ≃ₗ[ℝ] Module.Dual ℝ (latticeSpan Λ) :=
  rieszEquiv (latticeSpan Λ)
@[simp, grind =] lemma latticeSpanDualEquiv_apply {Λ : AddSubgroup (E (Fin n))}
    (w v : latticeSpan Λ) : latticeSpanDualEquiv Λ w v = ⟪w, v⟫_ℝ := by rfl
@[grind =] lemma inner_latticeSpanDualEquiv_symm {Λ : AddSubgroup (E (Fin n))}
    (φ : Module.Dual ℝ (latticeSpan Λ)) (v : latticeSpan Λ) :
    ⟪(latticeSpanDualEquiv Λ).symm φ, v⟫_ℝ = φ v :=
  inner_rieszEquiv_symm φ v

private lemma isLatticeBasis_dualLattice_of_biorthogonal {Λ : AddSubgroup (E (Fin n))}
    {v w : Fin d → E (Fin n)} (hv : IsLatticeBasis Λ v) (hw_span : ∀ i, w i ∈ latticeSpan Λ)
    (hbio : ∀ i j, ⟪w i, v j⟫_ℝ = if i = j then 1 else 0) :
    IsLatticeBasis (dualLattice Λ) w ∧ latticeSpan (dualLattice Λ) = latticeSpan Λ := by
  have hw_li : LinearIndependent ℝ w := Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
    simpa [sum_inner, inner_smul_left, hbio] using
      (by rw [hc, inner_zero_left] : ⟪∑ i, c i • w i, v j⟫_ℝ = 0)
  have hexpand : ∀ u ∈ latticeSpan Λ, u = ∑ i, ⟪u, v i⟫_ℝ • w i := fun u hu ↦ by
    let diff := u - ∑ i, ⟪u, v i⟫_ℝ • w i
    have hdiff : diff ∈ Submodule.span ℝ (Set.range v) := hv.latticeSpan_eq ▸
      sub_mem hu (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hw_span i))
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (inner_eq_zero_of_mem_span
      (by rintro _ ⟨j, rfl⟩; simp [inner_sub_left, sum_inner, inner_smul_left, hbio]) hdiff))
  have hbasis : IsLatticeBasis (dualLattice Λ) w := ⟨hw_li, fun u ↦ ⟨fun hu ↦ by
      choose m hm using fun i ↦ hu.2 (v i) (hv.apply_mem i)
      exact ⟨m, (hexpand u hu.1).trans (Finset.sum_congr rfl fun i _ ↦ by
        rw [hm i, Int.cast_smul_eq_zsmul])⟩,
    fun ⟨m, hm⟩ ↦ hm ▸ ⟨Submodule.sum_mem _ fun i _ ↦ zsmul_mem (hw_span i) (m i), fun x hx ↦ by
      obtain ⟨a, rfl⟩ := (hv.2 x).mp hx
      exact ⟨∑ i, m i * a i, by simp [sum_inner, inner_sum, ← Int.cast_smul_eq_zsmul ℝ,
        inner_smul_left, inner_smul_right, hbio, mul_comm]⟩⟩⟩⟩
  refine ⟨hbasis, le_antisymm ?_ fun u hu ↦ ?_⟩
  · rw [hbasis.latticeSpan_eq]; exact Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hw_span i
  · rw [hexpand u hu, hbasis.latticeSpan_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem exists_biorthogonal_dual_basis {Λ : AddSubgroup (E (Fin n))}
    {v : Fin d → E (Fin n)} (hv : IsLatticeBasis Λ v) : ∃ w : Fin d → E (Fin n),
      (∀ i, w i ∈ latticeSpan Λ) ∧ ∀ i j, ⟪w i, v j⟫_ℝ = if i = j then 1 else 0 := by
  let c := Module.Basis.span hv.1; let w' := fun i ↦ (rieszEquiv _).symm (c.coord i)
  refine ⟨fun i ↦ (w' i).1, fun i ↦ by rw [hv.latticeSpan_eq]; exact (w' i).2, fun i j ↦ ?_⟩
  rw [← Module.Basis.coe_span_apply hv.1 j]; change ⟪w' i, c j⟫_ℝ = if i = j then 1 else 0
  rw [inner_rieszEquiv_symm]; classical
  rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]; simp [eq_comm]

/-- The dual lattice of a Euclidean lattice in `ℝⁿ` is itself a Euclidean lattice. -/
theorem IsEuclideanLattice.dualLattice {Λ : AddSubgroup (E (Fin n))} (hΛ : IsEuclideanLattice Λ) :
    IsEuclideanLattice (Papers.arxiv_2407_14764.dualLattice Λ) := by
  obtain ⟨v, hv⟩ := hΛ.exists_isLatticeBasis; obtain ⟨w, hw, b⟩ := exists_biorthogonal_dual_basis hv
  exact (isLatticeBasis_dualLattice_of_biorthogonal hv hw b).1.isEuclideanLattice

/-- A Euclidean lattice and its dual lattice span the same real subspace of `ℝⁿ`. -/
theorem IsEuclideanLattice.latticeSpan_dualLattice {Λ : AddSubgroup (E (Fin n))}
    (hΛ : IsEuclideanLattice Λ) :
    latticeSpan (Papers.arxiv_2407_14764.dualLattice Λ) = latticeSpan Λ := by
  obtain ⟨v, hv⟩ := hΛ.exists_isLatticeBasis; obtain ⟨w, hw, b⟩ := exists_biorthogonal_dual_basis hv
  exact (isLatticeBasis_dualLattice_of_biorthogonal hv hw b).2

/-- Biduality for Euclidean lattices: `(Λ*)* = Λ`. -/
theorem IsEuclideanLattice.dualLattice_dualLattice {Λ : AddSubgroup (E (Fin n))}
    (hΛ : IsEuclideanLattice Λ) :
    Papers.arxiv_2407_14764.dualLattice (Papers.arxiv_2407_14764.dualLattice Λ) = Λ := by
  obtain ⟨v, hv⟩ := hΛ.exists_isLatticeBasis; obtain ⟨w, hw, b⟩ := exists_biorthogonal_dual_basis hv
  obtain ⟨hw_b, hsp⟩ := isLatticeBasis_dualLattice_of_biorthogonal hv hw b
  obtain ⟨hvv, -⟩ := isLatticeBasis_dualLattice_of_biorthogonal hw_b
    (fun i ↦ by rw [hsp]; exact Submodule.subset_span (hv.apply_mem i)) fun i j ↦ by
      rw [real_inner_comm, b j i]; by_cases hij : i = j <;> simp [hij, eq_comm]
  ext x; rw [hvv.2, hv.2]

/-- The standard integer lattice `ℤⁿ ⊆ ℝⁿ` embedded via `intVecToEuclidean`. -/
noncomputable def stdLattice (n : ℕ) : AddSubgroup (E (Fin n)) := (intVecToEuclidean (n := n)).range
lemma stdLattice_def (n : ℕ) : stdLattice n = (intVecToEuclidean (n := n)).range := by rfl
@[simp, grind =] lemma mem_stdLattice_iff {x : E (Fin n)} :
    x ∈ stdLattice n ↔ ∃ z : Fin n → ℤ, intVecToEuclidean z = x := by rfl

/-- The standard coordinate vectors form a lattice basis of `stdLattice n`. -/
theorem isLatticeBasis_stdLattice (n : ℕ) :
    IsLatticeBasis (stdLattice n) (fun i : Fin n ↦ intVecToEuclidean (Pi.single i 1)) :=
  ⟨Fintype.linearIndependent_iff.mpr fun _ hc j ↦ by
      simpa [Pi.single_apply] using congrArg (fun v : E (Fin n) ↦ v j) hc,
    fun _ ↦ ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz ▸ by ext j; simp [Pi.single_apply]⟩,
      fun ⟨m, hm⟩ ↦ ⟨m, hm ▸ by ext j; simp [Pi.single_apply]⟩⟩⟩

/-- The standard integer lattice `ℤⁿ` is a Euclidean lattice in `ℝⁿ`. -/
theorem isEuclideanLattice_stdLattice (n : ℕ) : IsEuclideanLattice (stdLattice n) :=
  (isLatticeBasis_stdLattice n).isEuclideanLattice

/-- The standard lattice `ℤⁿ` is self-dual: `(ℤⁿ)* = ℤⁿ`. -/
theorem dualLattice_stdLattice (n : ℕ) : dualLattice (stdLattice n) = stdLattice n := by
  have hv := isLatticeBasis_stdLattice n
  obtain ⟨hd, -⟩ := isLatticeBasis_dualLattice_of_biorthogonal hv
    (fun i ↦ Submodule.subset_span (hv.apply_mem i)) fun i j ↦ by
      rw [inner_intVecToEuclidean]; simp [dotProduct, Pi.single_apply, eq_comm]
  ext x; rw [hd.2, hv.2]

/-- The even-sum planar sublattice `{(x, y) ∈ ℤ² | 2 ∣ x + y}` in `ℝ²`. -/
noncomputable def ex21Lattice : AddSubgroup (E (Fin 2)) where
  carrier := {v | ∃ z : Fin 2 → ℤ, intVecToEuclidean z = v ∧ 2 ∣ z 0 + z 1}
  zero_mem' := ⟨0, by simp, by simp⟩
  add_mem' := by rintro _ _ ⟨zu, rfl, hu⟩ ⟨zv, rfl, hv⟩; exact ⟨zu + zv, map_add _ zu zv,
    (show (zu + zv) 0 + (zu + zv) 1 = (zu 0 + zu 1) + (zv 0 + zv 1) by simp; ring) ▸ dvd_add hu hv⟩
  neg_mem' := by rintro _ ⟨zu, rfl, hu⟩; exact ⟨-zu, map_neg _ zu,
    (show (-zu) 0 + (-zu) 1 = -(zu 0 + zu 1) by simp; ring) ▸ hu.neg_right⟩
lemma ex21Lattice_def : (ex21Lattice : Set (E (Fin 2))) =
    {v | ∃ z : Fin 2 → ℤ, intVecToEuclidean z = v ∧ 2 ∣ z 0 + z 1} := by rfl
@[simp, grind =] lemma mem_ex21Lattice_iff {v : E (Fin 2)} :
    v ∈ ex21Lattice ↔ ∃ z : Fin 2 → ℤ, intVecToEuclidean z = v ∧ 2 ∣ z 0 + z 1 := by rfl

/-- The half-integral planar lattice `{(a, b) ∈ (ℤ/2)² | a + b ∈ ℤ}` dual to `ex21Lattice`. -/
noncomputable def ex21DualLattice : AddSubgroup (E (Fin 2)) where
  carrier := {v | (∃ p : ℤ, v 0 = (p : ℝ) / 2) ∧ (∃ q : ℤ, v 1 = (q : ℝ) / 2) ∧
    ∃ r : ℤ, v 0 + v 1 = (r : ℝ)}
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := fun ⟨⟨pu, hpu⟩, ⟨qu, hqu⟩, ⟨ru, _⟩⟩ ⟨⟨pv, hpv⟩, ⟨qv, hqv⟩, ⟨rv, _⟩⟩ ↦
    ⟨⟨pu + pv, by simp [hpu, hpv, add_div]⟩, ⟨qu + qv, by simp [hqu, hqv, add_div]⟩,
      ⟨ru + rv, by simp; linarith⟩⟩
  neg_mem' := fun ⟨⟨pu, hpu⟩, ⟨qu, hqu⟩, ⟨ru, _⟩⟩ ↦
    ⟨⟨-pu, by simp [hpu, neg_div]⟩, ⟨-qu, by simp [hqu, neg_div]⟩, ⟨-ru, by simp; linarith⟩⟩
lemma ex21DualLattice_def : (ex21DualLattice : Set (E (Fin 2))) =
    {v | (∃ p : ℤ, v 0 = (p : ℝ) / 2) ∧ (∃ q : ℤ, v 1 = (q : ℝ) / 2) ∧
      ∃ r : ℤ, v 0 + v 1 = (r : ℝ)} := by rfl
@[simp, grind =] lemma mem_ex21DualLattice_iff {v : E (Fin 2)} :
    v ∈ ex21DualLattice ↔ (∃ p : ℤ, v 0 = (p : ℝ) / 2) ∧
      (∃ q : ℤ, v 1 = (q : ℝ) / 2) ∧ ∃ r : ℤ, v 0 + v 1 = (r : ℝ) := by rfl

/-- The vectors `(2, 0)` and `(1, -1)` form a lattice basis of `ex21Lattice`. -/
theorem isLatticeBasis_ex21Lattice :
    IsLatticeBasis ex21Lattice ![intVecToEuclidean ![2, 0], intVecToEuclidean ![1, -1]] := by
  refine ⟨Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_, fun v ↦ ⟨?_, ?_⟩⟩
  · have h0 := congrArg (fun x : E (Fin 2) ↦ x 0) hc
    have h1 := congrArg (fun x : E (Fin 2) ↦ x 1) hc
    simp [Fin.sum_univ_two] at h0 h1; fin_cases i
    · change c 0 = 0; linarith
    · change c 1 = 0; linarith
  · rintro ⟨z, rfl, k, hk⟩; have hkR : (z 0 : ℝ) + (z 1 : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk
    refine ⟨![k, -z 1], ?_⟩; ext i; fin_cases i
    · simp [Fin.sum_univ_two]; linarith
    · simp [Fin.sum_univ_two]
  · rintro ⟨m, rfl⟩; refine ⟨![2 * m 0 + m 1, -m 1], ?_, ⟨m 0, by simp⟩⟩; ext i; fin_cases i
    · simp [Fin.sum_univ_two]; ring
    · simp [Fin.sum_univ_two]

/-- `ex21Lattice` is a Euclidean lattice in `ℝ²`. -/
theorem isEuclideanLattice_ex21Lattice : IsEuclideanLattice ex21Lattice :=
  isLatticeBasis_ex21Lattice.isEuclideanLattice

/-- The real linear span of `ex21Lattice` is the entire plane `ℝ²`. -/
theorem latticeSpan_ex21Lattice : latticeSpan ex21Lattice = ⊤ := top_unique fun x _ ↦ by
  rw [show x = ((x 0 + x 1) / 2) • intVecToEuclidean ![2, 0] +
      (-x 1) • intVecToEuclidean ![1, -1] by ext i; fin_cases i <;> simp]
  exact add_mem
    (Submodule.smul_mem _ _ (Submodule.subset_span (isLatticeBasis_ex21Lattice.apply_mem 0)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (isLatticeBasis_ex21Lattice.apply_mem 1)))

/-- The dual lattice of `ex21Lattice` is `ex21DualLattice = {(a, b) ∈ (ℤ/2)² | a + b ∈ ℤ}`. -/
theorem dualLattice_ex21Lattice : dualLattice ex21Lattice = ex21DualLattice := by
  let w : Fin 2 → E (Fin 2) := ![realVecToEuclidean ![1 / 2, 1 / 2], realVecToEuclidean ![0, -1]]
  obtain ⟨hw_b, -⟩ := isLatticeBasis_dualLattice_of_biorthogonal (w := w)
    isLatticeBasis_ex21Lattice (fun _ ↦ by rw [latticeSpan_ex21Lattice]; trivial) fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [w, PiLp.inner_apply, Fin.sum_univ_two]
  ext v; rw [hw_b.2, mem_ex21DualLattice_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ hm ▸ ⟨⟨m 0, by simp [w, Fin.sum_univ_two]; ring⟩,
      ⟨m 0 - 2 * m 1, by simp [w, Fin.sum_univ_two]; ring⟩,
      ⟨m 0 - m 1, by simp [w, Fin.sum_univ_two]; ring⟩⟩,
    fun ⟨⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩⟩ ↦ ?_⟩
  have hpq : p + q = 2 * r := by exact_mod_cast (show (p : ℝ) + q = 2 * r by linarith)
  refine ⟨![p, p - r], ?_⟩; ext i; fin_cases i
  · simp [w, Fin.sum_univ_two, hp]; ring
  · have hqr : (q : ℝ) = (p : ℝ) - 2 * ((p - r : ℤ) : ℝ) := by
      exact_mod_cast (show q = p - 2 * (p - r) by omega)
    simp [w, Fin.sum_univ_two, hq, hqr]; ring

end Lattices

/-! ### 3. Affine Semigroups, Real Cones, Normalization, and Gordan's Lemma -/

section SemigroupsAndCones
variable {n k : ℕ}

/-- The difference group `Λ_Γ = AddSubgroup.closure Γ` generated by `Γ ⊆ ℝⁿ`. -/
def diffLattice (Γ : AddSubmonoid (E (Fin n))) : AddSubgroup (E (Fin n)) :=
  AddSubgroup.closure (Γ : Set (E (Fin n)))
lemma diffLattice_def (Γ : AddSubmonoid (E (Fin n))) :
    diffLattice Γ = AddSubgroup.closure (Γ : Set (E (Fin n))) := by rfl

/-- An element belongs to `diffLattice Γ` iff it is `x - y` for some `x, y ∈ Γ`. -/
@[simp, grind =] theorem mem_diffLattice_iff {Γ : AddSubmonoid (E (Fin n))} {z : E (Fin n)} :
    z ∈ diffLattice Γ ↔ ∃ x ∈ Γ, ∃ y ∈ Γ, z = x - y := by
  let H : AddSubgroup (E (Fin n)) :=
    { carrier := {z | ∃ x ∈ Γ, ∃ y ∈ Γ, z = x - y}
      zero_mem' := ⟨0, Γ.zero_mem, 0, Γ.zero_mem, (sub_zero 0).symm⟩
      add_mem' := fun ⟨x₁, hx₁, y₁, hy₁, h₁⟩ ⟨x₂, hx₂, y₂, hy₂, h₂⟩ ↦
        ⟨x₁ + x₂, Γ.add_mem hx₁ hx₂, y₁ + y₂, Γ.add_mem hy₁ hy₂, by rw [h₁, h₂]; abel⟩
      neg_mem' := fun ⟨x, hx, y, hy, h⟩ ↦ ⟨y, hy, x, hx, h ▸ neg_sub x y⟩ }
  exact SetLike.ext_iff.mp (le_antisymm
    ((AddSubgroup.closure_le H).mpr fun x hx ↦ ⟨x, hx, 0, Γ.zero_mem, (sub_zero x).symm⟩)
    fun _ ⟨x, hx, y, hy, h⟩ ↦ h ▸ sub_mem (AddSubgroup.subset_closure hx)
      (AddSubgroup.subset_closure hy)) z

/-- The linear span of `diffLattice Γ` equals the `ℝ`-span of `Γ`. -/
theorem latticeSpan_diffLattice (Γ : AddSubmonoid (E (Fin n))) :
    latticeSpan (diffLattice Γ) = Submodule.span ℝ (Γ : Set (E (Fin n))) :=
  le_antisymm (Submodule.span_le.mpr <|
    (AddSubgroup.closure_le (Submodule.span ℝ (Γ : Set (E (Fin n)))).toAddSubgroup).mpr
      Submodule.subset_span) (Submodule.span_mono AddSubgroup.subset_closure)

/-- The difference lattice of `AddSubmonoid.closure S` equals `AddSubgroup.closure S`. -/
theorem diffLattice_closure (S : Set (E (Fin n))) :
    diffLattice (AddSubmonoid.closure S) = AddSubgroup.closure S :=
  le_antisymm ((AddSubgroup.closure_le _).mpr (AddSubmonoid.closure_le.mpr
    AddSubgroup.subset_closure)) (AddSubgroup.closure_mono AddSubmonoid.subset_closure)

/-- `Γ ⊆ ℝⁿ` is an *affine semigroup* if it is finitely generated and `diffLattice Γ` is
discrete. -/
def IsAffineSemigroup (Γ : AddSubmonoid (E (Fin n))) : Prop :=
  Γ.FG ∧ IsEuclideanLattice (diffLattice Γ)
lemma isAffineSemigroup_def (Γ : AddSubmonoid (E (Fin n))) :
    IsAffineSemigroup Γ = (Γ.FG ∧ IsEuclideanLattice (diffLattice Γ)) := by rfl
@[grind =] lemma isAffineSemigroup_iff {Γ : AddSubmonoid (E (Fin n))} :
    IsAffineSemigroup Γ ↔ Γ.FG ∧ IsEuclideanLattice (diffLattice Γ) := by rfl

/-- Generator characterization of affine semigroups. -/
theorem isAffineSemigroup_iff_exists_generators {Γ : AddSubmonoid (E (Fin n))} :
    IsAffineSemigroup Γ ↔ ∃ (k : ℕ) (v : Fin k → E (Fin n)),
      Γ = AddSubmonoid.closure (Set.range v) ∧
        IsEuclideanLattice (AddSubgroup.closure (Set.range v)) := by
  refine ⟨fun ⟨hfg, hlat⟩ ↦ ?_, fun ⟨k, v, hΓ, hlat⟩ ↦ ?_⟩
  · obtain ⟨S, hS⟩ := AddSubmonoid.isAddFG_iff.mp hfg; let e := S.equivFin.symm
    have hr : Set.range (fun i ↦ (e i).1) = (S : Set (E (Fin n))) :=
      Set.ext fun x ↦ ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
    exact ⟨S.card, fun i ↦ (e i).1, by rw [hr, hS], by rwa [← diffLattice_closure, hr, hS]⟩
  · classical exact ⟨hΓ ▸ AddSubmonoid.isAddFG_iff.mpr ⟨Finset.univ.image v, by simp⟩,
      by rwa [hΓ, diffLattice_closure]⟩

/-- Every affine semigroup in `ℝⁿ` is an abstract `IsAffineAddMonoid`. -/
theorem IsAffineSemigroup.isAffineAddMonoid {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsAffineSemigroup Γ) : IsAffineAddMonoid Γ := by
  let _ : HasUniqueDiv (E (Fin n)) := .of_isTorsionFree ℝ _; exact hΓ.1.isAffineAddMonoid

/-- The pointed convex cone `K_Γ = cone(Γ)` of nonnegative real combinations of elements of `Γ`. -/
noncomputable def realCone (Γ : AddSubmonoid (E (Fin n))) : PointedCone ℝ (E (Fin n)) :=
  PointedCone.hull ℝ (Γ : Set (E (Fin n)))
lemma realCone_def (Γ : AddSubmonoid (E (Fin n))) :
    realCone Γ = PointedCone.hull ℝ (Γ : Set (E (Fin n))) := by rfl
@[simp, grind =] lemma mem_realCone_iff {Γ : AddSubmonoid (E (Fin n))} {x : E (Fin n)} :
    x ∈ realCone Γ ↔ x ∈ PointedCone.hull ℝ (Γ : Set (E (Fin n))) := by rfl

/-- The real cone of `AddSubmonoid.closure S` equals `PointedCone.hull ℝ S`. -/
theorem realCone_closure (S : Set (E (Fin n))) :
    realCone (AddSubmonoid.closure S) = PointedCone.hull ℝ S :=
  le_antisymm (Submodule.span_le.mpr (AddSubmonoid.closure_le.mpr PointedCone.subset_hull))
    (Submodule.span_mono AddSubmonoid.subset_closure)

/-- If `Γ` is finitely generated, then `realCone Γ` is a finitely generated pointed cone. -/
theorem fg_realCone_of_fg {Γ : AddSubmonoid (E (Fin n))} (hΓ : Γ.FG) : (realCone Γ).FG := by
  obtain ⟨S, hS⟩ := AddSubmonoid.isAddFG_iff.mp hΓ; rw [← hS, realCone_closure]; exact ⟨S, rfl⟩

/-- Nonnegative real combination characterization of `realCone` on `AddSubmonoid.closure`. -/
theorem mem_realCone_closure_range_iff (v : Fin k → E (Fin n)) {x : E (Fin n)} :
    x ∈ realCone (AddSubmonoid.closure (Set.range v)) ↔
      ∃ c : Fin k → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i := by
  rw [realCone_closure, PointedCone.hull, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨fun i ↦ (c i).1, fun i ↦ (c i).2, hc.symm⟩,
    fun ⟨c, hc, hx⟩ ↦ ⟨fun i ↦ ⟨c i, hc i⟩, hx.symm⟩⟩

/-- The real linear span of `realCone Γ` equals `latticeSpan (diffLattice Γ)`. -/
theorem span_realCone (Γ : AddSubmonoid (E (Fin n))) :
    Submodule.span ℝ (realCone Γ : Set (E (Fin n))) = latticeSpan (diffLattice Γ) := by
  rw [realCone_def, PointedCone.hull, Submodule.span_span_of_tower (Nonneg ℝ) ℝ,
    latticeSpan_diffLattice]

/-- The normalization `Γ̄ = Λ_Γ ∩ K_Γ` of an additive submonoid `Γ ⊆ ℝⁿ`. -/
noncomputable def semigroupNormalization (Γ : AddSubmonoid (E (Fin n))) :
    AddSubmonoid (E (Fin n)) := (diffLattice Γ).toAddSubmonoid ⊓ (realCone Γ).toAddSubmonoid
lemma semigroupNormalization_def (Γ : AddSubmonoid (E (Fin n))) :
    semigroupNormalization Γ = (diffLattice Γ).toAddSubmonoid ⊓ (realCone Γ).toAddSubmonoid :=
  by rfl
@[simp, grind =] lemma mem_semigroupNormalization_iff {Γ : AddSubmonoid (E (Fin n))}
    {x : E (Fin n)} : x ∈ semigroupNormalization Γ ↔ x ∈ diffLattice Γ ∧ x ∈ realCone Γ := by rfl

/-- Every semigroup is contained in its normalization `Λ_Γ ∩ K_Γ`. -/
theorem le_semigroupNormalization (Γ : AddSubmonoid (E (Fin n))) : Γ ≤ semigroupNormalization Γ :=
  fun _ hx ↦ ⟨AddSubgroup.subset_closure hx, PointedCone.subset_hull hx⟩

/-- Normalization preserves the difference lattice `Λ_{Γ̄} = Λ_Γ`. -/
@[simp] theorem diffLattice_semigroupNormalization (Γ : AddSubmonoid (E (Fin n))) :
    diffLattice (semigroupNormalization Γ) = diffLattice Γ :=
  le_antisymm ((AddSubgroup.closure_le _).mpr fun _ hx ↦ hx.1)
    (AddSubgroup.closure_mono (le_semigroupNormalization Γ))

/-- Normalization preserves the real cone `K_{Γ̄} = K_Γ`. -/
@[simp] theorem realCone_semigroupNormalization (Γ : AddSubmonoid (E (Fin n))) :
    realCone (semigroupNormalization Γ) = realCone Γ :=
  le_antisymm (Submodule.span_le.mpr fun _ hx ↦ hx.2)
    (Submodule.span_mono (le_semigroupNormalization Γ))

/-- Normalization is idempotent. -/
@[simp] theorem semigroupNormalization_idem (Γ : AddSubmonoid (E (Fin n))) :
    semigroupNormalization (semigroupNormalization Γ) = semigroupNormalization Γ := by ext x; simp

private lemma exists_finset_dual_hull_realCharacter_aux {L W : Type*} [AddCommGroup L]
    [AddCommGroup W] [Module ℝ W] {i : L →+ W} (hi : TauCeti.Toric.IsIntegralLattice i)
    (s : Finset L) : ∃ T : Finset (L →+ ℤ),
      PointedCone.dual (Module.Dual.eval ℝ W) (PointedCone.hull ℝ (i '' (s : Set L))) =
        PointedCone.hull ℝ (hi.realCharacter '' (T : Set (L →+ ℤ))) := by
  classical
  let _ := hi.free; let _ := hi.finite
  induction s using Finset.induction_on with
  | empty =>
    let b := Module.Free.chooseBasis ℤ L; let c := hi.isBaseChange.basis b
    refine ⟨(Finset.univ.image fun j ↦ (b.coord j).toAddMonoidHom) ∪
      (Finset.univ.image fun j ↦ -(b.coord j).toAddMonoidHom), ?_⟩
    rw [show PointedCone.dual (Module.Dual.eval ℝ W)
        (PointedCone.hull ℝ (i '' ((∅ : Finset L) : Set L))) = ⊤ by simp]
    refine (top_unique fun φ _ ↦ ?_).symm
    rw [show φ = ∑ j, φ (c j) • c.coord j by
      ext v; conv_lhs => rw [← c.sum_repr v]
      simp]
    refine Submodule.sum_mem _ fun j _ ↦ ?_; rcases le_or_gt 0 (φ (c j)) with hpos | hneg
    · rw [← hi.realCharacter_coord b j]
      exact PointedCone.smul_mem _ hpos (PointedCone.subset_hull ⟨_, Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))), rfl⟩)
    · rw [show φ (c j) • c.coord j = (-φ (c j)) • hi.realCharacter (-(b.coord j).toAddMonoidHom) by
        rw [map_neg, hi.realCharacter_coord b j, smul_neg, neg_smul, neg_neg]]
      exact PointedCone.smul_mem _ (neg_nonneg.mpr hneg.le) (PointedCone.subset_hull ⟨_,
        Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j))), rfl⟩)
  | @insert a s _ ih =>
    obtain ⟨T, hT⟩ := ih
    let T' : Finset (L →+ ℤ) := T.filter (fun m ↦ 0 ≤ m a) ∪ ((T ×ˢ T).filter
      (fun p ↦ 0 < p.1 a ∧ p.2 a < 0)).image (fun p ↦ (-p.2 a) • p.1 + (p.1 a) • p.2)
    refine ⟨T', ?_⟩; rw [PointedCone.dual_hull] at hT ⊢
    rw [Finset.coe_insert, Set.image_insert_eq, PointedCone.dual_insert, hT, inf_comm]
    let ev : Module.Dual ℝ W →ₗ[ℝ] ℝ := Module.Dual.eval ℝ W (i a)
    rw [show PointedCone.dual (Module.Dual.eval ℝ W) {i a} = PointedCone.dual
        (LinearMap.id : Module.Dual ℝ (Module.Dual ℝ W) →ₗ[ℝ] _) {ev} by ext φ; simp [ev],
      show (hi.realCharacter '' (T : Set (L →+ ℤ))) =
        ((T.image hi.realCharacter : Finset (Module.Dual ℝ W)) : Set _) by simp,
      ← Finset.hull_halfspaceGenerators]
    refine congrArg (PointedCone.hull ℝ) (Set.ext fun φ ↦ ?_)
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_halfspaceGenerators_iff,
      Finset.mem_image, T', Finset.mem_union, Finset.mem_filter, Finset.mem_product, Prod.exists]
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨m, hmT, rfl⟩, hma⟩ | ⟨_, ⟨m₁, hm₁, rfl⟩, _, ⟨m₂, hm₂, rfl⟩, h₁, h₂, rfl⟩)
      · exact ⟨m, Or.inl ⟨hmT, by exact_mod_cast (by simpa [ev] using hma : (0 : ℝ) ≤ m a)⟩, rfl⟩
      · refine ⟨(-m₂ a) • m₁ + (m₁ a) • m₂, Or.inr ⟨m₁, m₂, ⟨⟨hm₁, hm₂⟩,
          by exact_mod_cast (by simpa [ev] using h₁ : (0 : ℝ) < m₁ a),
          by exact_mod_cast (by simpa [ev] using h₂ : (m₂ a : ℝ) < 0)⟩, rfl⟩, ?_⟩
        simp [ev, LinearMap.boundaryCombination_def, Int.cast_smul_eq_zsmul]
    · rintro ⟨m, hm | ⟨m₁, m₂, ⟨⟨hm₁, hm₂⟩, h₁, h₂⟩, rfl⟩, rfl⟩
      · exact Or.inl ⟨⟨m, hm.1, rfl⟩, by simpa [ev] using (by exact_mod_cast hm.2 : (0 : ℝ) ≤ m a)⟩
      · refine Or.inr ⟨hi.realCharacter m₁, ⟨m₁, hm₁, rfl⟩, hi.realCharacter m₂, ⟨m₂, hm₂, rfl⟩,
          by simpa [ev] using (by exact_mod_cast h₁ : (0 : ℝ) < m₁ a),
          by simpa [ev] using (by exact_mod_cast h₂ : (m₂ a : ℝ) < 0), ?_⟩
        simp [ev, LinearMap.boundaryCombination_def, Int.cast_smul_eq_zsmul]

/-- The algebraic dual cone of any finitely generated lattice cone in `latticeSpan Λ` is generated
by finitely many integral characters of `subspaceLattice Λ`. -/
theorem IsEuclideanLattice.exists_finset_dual_hull_realCharacter {Λ : AddSubgroup (E (Fin n))}
    (hΛ : IsEuclideanLattice Λ) (s : Finset (subspaceLattice Λ)) :
    ∃ T : Finset (subspaceLattice Λ →+ ℤ),
      PointedCone.dual (Module.Dual.eval ℝ (latticeSpan Λ))
        (PointedCone.hull ℝ ((subspaceLattice Λ).subtype.toAddMonoidHom '' (s : Set _))) =
          PointedCone.hull ℝ
            (hΛ.isIntegralLattice_subspaceLattice.realCharacter '' (T : Set _)) :=
  exists_finset_dual_hull_realCharacter_aux hΛ.isIntegralLattice_subspaceLattice s

/-- Every finitely generated additive submonoid `Γ ⊆ ℝⁿ` has `realCone Γ` realized as the
pushforward of a finitely generated rational cone in `latticeSpan (diffLattice Γ)`. -/
theorem exists_subspaceCone {Γ : AddSubmonoid (E (Fin n))} (hΓ : Γ.FG) :
    ∃ s : Finset (subspaceLattice (diffLattice Γ)),
      PointedCone.map (latticeSpan (diffLattice Γ)).subtype
        (PointedCone.hull ℝ ((subspaceLattice (diffLattice Γ)).subtype.toAddMonoidHom ''
          (s : Set (subspaceLattice (diffLattice Γ))))) = realCone Γ := by
  classical
  obtain ⟨S, hS⟩ := AddSubmonoid.isAddFG_iff.mp hΓ
  have hSΛ : ∀ x ∈ S, x ∈ diffLattice Γ := fun x hx ↦
    AddSubgroup.subset_closure (hS ▸ AddSubmonoid.subset_closure hx)
  refine ⟨S.attach.image fun x ↦
    ⟨⟨x.1, Submodule.subset_span (hSΛ x.1 x.2)⟩, mem_subspaceLattice_iff.mpr (hSΛ x.1 x.2)⟩, ?_⟩
  conv_rhs => rw [← hS, realCone_closure]
  simp only [PointedCone.map, PointedCone.hull, Submodule.map_span]
  refine congrArg (Submodule.span (Nonneg ℝ)) (Set.ext fun x ↦ ⟨?_, fun hx ↦ ?_⟩)
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨y, -, hyv⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact show v.1.1 ∈ (S : Set (E (Fin n))) from
      congrArg (fun z : subspaceLattice (diffLattice Γ) ↦ z.1.1) hyv ▸ y.2
  · exact ⟨⟨x, Submodule.subset_span (hSΛ x hx)⟩, ⟨⟨⟨x, Submodule.subset_span (hSΛ x hx)⟩,
      mem_subspaceLattice_iff.mpr (hSΛ x hx)⟩, Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩), rfl⟩, rfl⟩

/-- **Gordan's lemma for affine semigroup normalization**: `semigroupNormalization Γ` is an affine
semigroup whenever `Γ` is. -/
theorem IsAffineSemigroup.semigroupNormalization {Γ : AddSubmonoid (E (Fin n))}
    (hΓ : IsAffineSemigroup Γ) :
    IsAffineSemigroup (Papers.arxiv_2407_14764.semigroupNormalization Γ) := by
  classical
  refine ⟨?_, by rw [diffLattice_semigroupNormalization]; exact hΓ.2⟩
  let W := latticeSpan (diffLattice Γ); let L := subspaceLattice (diffLattice Γ)
  have hi := hΓ.2.isIntegralLattice_subspaceLattice; let _ := hi.free; let _ := hi.finite
  let _ : AddMonoid.FG L := AddMonoid.fg_of_surjective
    (Module.Free.chooseBasis ℤ L).equivFun.symm.toAddMonoidHom
    (Module.Free.chooseBasis ℤ L).equivFun.symm.surjective
  obtain ⟨s, hmap_σW⟩ := exists_subspaceCone hΓ.1
  let σW : PointedCone ℝ W := PointedCone.hull ℝ (L.subtype.toAddMonoidHom '' (s : Set L))
  have hσW_fg : σW.FG := ⟨s.image L.subtype.toAddMonoidHom, by simp [σW]⟩
  obtain ⟨T, hT⟩ := hΓ.2.exists_finset_dual_hull_realCharacter s
  have hlat_eq : σW.latticePoints L.subtype.toAddMonoidHom =
      AddMonoidHom.nonnegSubmonoid (fun m : T ↦ (m.1 : L →+ ℤ)) := by
    ext v; rw [PointedCone.mem_latticePoints, AddMonoidHom.mem_nonnegSubmonoid_iff,
      ← hσW_fg.cone_dual_dual_flip_id,
      show PointedCone.dual (LinearMap.id : Module.Dual ℝ W →ₗ[ℝ] Module.Dual ℝ W).flip σW =
        PointedCone.dual (Module.Dual.eval ℝ W) σW from rfl, hT, PointedCone.dual_hull]
    refine ⟨fun hv m ↦ ?_, fun hv _ ⟨m, hmT, hmφ⟩ ↦ ?_⟩
    · have hR := hv (Set.mem_image_of_mem hi.realCharacter m.2)
      change (0 : ℝ) ≤ hi.realCharacter m.1 (L.subtype.toAddMonoidHom v) at hR
      rw [hi.realCharacter_apply] at hR; exact_mod_cast hR
    · subst hmφ; change (0 : ℝ) ≤ hi.realCharacter m (L.subtype.toAddMonoidHom v)
      rw [hi.realCharacter_apply]; exact_mod_cast hv ⟨m, hmT⟩
  let j : L →+ E (Fin n) := W.subtype.toAddMonoidHom.comp L.subtype.toAddMonoidHom
  have hmap_norm : (σW.latticePoints L.subtype.toAddMonoidHom).map j =
      Papers.arxiv_2407_14764.semigroupNormalization Γ := by
    ext x; simp only [AddSubmonoid.mem_map, PointedCone.mem_latticePoints,
      mem_semigroupNormalization_iff, ← hmap_σW, PointedCone.mem_map]
    refine ⟨fun ⟨v, hv, hx⟩ ↦ hx ▸ ⟨mem_subspaceLattice_iff.mp v.2, ⟨v.1, hv, rfl⟩⟩,
      fun ⟨hxΛ, ⟨w, hw, hx⟩⟩ ↦ ⟨⟨w, mem_subspaceLattice_iff.mpr ?_⟩, hw, hx⟩⟩
    rw [← hx] at hxΛ; exact hxΛ
  exact hmap_norm ▸ (hlat_eq ▸ AddMonoidHom.fg_nonnegSubmonoid _).map j

/-- An additive submonoid `Γ ⊆ ℝⁿ` is *normal* if `Γ = semigroupNormalization Γ`. -/
def IsNormalSemigroup (Γ : AddSubmonoid (E (Fin n))) : Prop := Γ = semigroupNormalization Γ
lemma isNormalSemigroup_def (Γ : AddSubmonoid (E (Fin n))) :
    IsNormalSemigroup Γ = (Γ = semigroupNormalization Γ) := by rfl
@[grind =] lemma isNormalSemigroup_iff {Γ : AddSubmonoid (E (Fin n))} :
    IsNormalSemigroup Γ ↔ Γ = semigroupNormalization Γ := by rfl

/-- The planar non-normal affine semigroup generated by `(1, 0)`, `(1, 1)`, and `(3/2, 3/2)`. -/
noncomputable def ex22Semigroup : AddSubmonoid (E (Fin 2)) := AddSubmonoid.closure
  {realVecToEuclidean ![1, 0], realVecToEuclidean ![1, 1], realVecToEuclidean ![3 / 2, 3 / 2]}
lemma ex22Semigroup_def : ex22Semigroup = AddSubmonoid.closure {realVecToEuclidean ![1, 0],
    realVecToEuclidean ![1, 1], realVecToEuclidean ![3 / 2, 3 / 2]} := by rfl
@[grind =] lemma mem_ex22Semigroup_iff {v : E (Fin 2)} :
    v ∈ ex22Semigroup ↔ v ∈ AddSubmonoid.closure {realVecToEuclidean ![1, 0],
      realVecToEuclidean ![1, 1], realVecToEuclidean ![3 / 2, 3 / 2]} := by rfl

/-- The difference lattice of `ex22Semigroup` equals `ex21DualLattice`. -/
theorem diffLattice_ex22Semigroup : diffLattice ex22Semigroup = ex21DualLattice := by
  rw [ex22Semigroup_def, diffLattice_closure]
  refine le_antisymm ((AddSubgroup.closure_le ex21DualLattice).mpr ?_) fun v hv ↦ ?_
  · rintro x (rfl | rfl | rfl)
    · exact ⟨⟨2, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩⟩
    · exact ⟨⟨2, by simp⟩, ⟨2, by simp⟩, ⟨2, by simp; norm_num⟩⟩
    · exact ⟨⟨3, by simp⟩, ⟨3, by simp⟩, ⟨3, by simp⟩⟩
  · obtain ⟨⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩⟩ := mem_ex21DualLattice_iff.mp hv
    have hpR : (p : ℝ) + (q : ℝ) = 2 * (r : ℝ) := by linarith
    let S : Set (E (Fin 2)) := {realVecToEuclidean ![1, 0], realVecToEuclidean ![1, 1],
      realVecToEuclidean ![3 / 2, 3 / 2]}
    have hv_eq : v = q • (realVecToEuclidean ![3 / 2, 3 / 2] - realVecToEuclidean ![1, 1]) +
        (r - q) • realVecToEuclidean ![1, 0] := by
      ext i; fin_cases i
      · simp [hp]; linarith
      · simp [hq]; ring
    exact hv_eq ▸ add_mem (zsmul_mem (sub_mem (AddSubgroup.subset_closure (k := S)
      (Or.inr (Or.inr rfl))) (AddSubgroup.subset_closure (Or.inr (Or.inl rfl)))) q)
      (zsmul_mem (AddSubgroup.subset_closure (Or.inl rfl)) (r - q))

/-- `ex22Semigroup` is an affine semigroup in `ℝ²`. -/
theorem isAffineSemigroup_ex22Semigroup : IsAffineSemigroup ex22Semigroup := by
  classical exact ⟨AddSubmonoid.isAddFG_iff.mpr ⟨{realVecToEuclidean ![1, 0],
    realVecToEuclidean ![1, 1], realVecToEuclidean ![3 / 2, 3 / 2]}, by simp [ex22Semigroup_def]⟩,
    diffLattice_ex22Semigroup.symm ▸ dualLattice_ex21Lattice ▸
      isEuclideanLattice_ex21Lattice.dualLattice⟩

/-- The real cone of `ex22Semigroup` is spanned by `(1, 0)` and `(1, 1)`. -/
theorem realCone_ex22Semigroup : realCone ex22Semigroup =
    PointedCone.hull ℝ {realVecToEuclidean ![1, 0], realVecToEuclidean ![1, 1]} := by
  rw [ex22Semigroup_def, realCone_closure]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro x (rfl | rfl | rfl)
    · exact PointedCone.subset_hull (Or.inl rfl)
    · exact PointedCone.subset_hull (Or.inr rfl)
    · rw [show realVecToEuclidean ![3 / 2, 3 / 2] = (3 / 2 : ℝ) • realVecToEuclidean ![1, 1] by
        ext i; fin_cases i <;> simp]
      exact PointedCone.smul_mem _ (by norm_num) (PointedCone.subset_hull (Or.inr rfl))
  · rintro x (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

/-- Every element of `ex22Semigroup` is either `0` or has first coordinate at least `1`. -/
theorem eq_zero_or_one_le_coord_zero_of_mem_ex22Semigroup {v : E (Fin 2)}
    (hv : v ∈ ex22Semigroup) : v = 0 ∨ 1 ≤ v 0 := by
  rw [ex22Semigroup_def] at hv
  refine AddSubmonoid.closure_induction (motive := fun x _ ↦ x = 0 ∨ 1 ≤ x 0)
    (fun x hx ↦ ?_) (Or.inl rfl) (fun a b _ _ ha hb ↦ ?_) hv
  · rcases hx with rfl | rfl | rfl
    · right; simp
    · right; simp
    · right; simp; norm_num
  · rcases ha with rfl | ha1
    · simpa using hb
    · rcases hb with rfl | hb1
      · simpa using Or.inr ha1
      · right; simp only [PiLp.add_apply]; linarith

/-- `(1/2, 1/2)` lies in `semigroupNormalization ex22Semigroup` but not in `ex22Semigroup`. -/
theorem half_half_mem_semigroupNormalization_ex22Semigroup_and_notMem :
    realVecToEuclidean ![1 / 2, 1 / 2] ∈ semigroupNormalization ex22Semigroup ∧
      realVecToEuclidean ![1 / 2, 1 / 2] ∉ ex22Semigroup := by
  refine ⟨mem_semigroupNormalization_iff.mpr ⟨?_, ?_⟩, fun hmem ↦ ?_⟩
  · rw [diffLattice_ex22Semigroup, mem_ex21DualLattice_iff]
    exact ⟨⟨1, by simp⟩, ⟨1, by simp⟩, ⟨1, by simp; norm_num⟩⟩
  · rw [realCone_ex22Semigroup, show realVecToEuclidean ![1 / 2, 1 / 2] =
        (1 / 2 : ℝ) • realVecToEuclidean ![1, 1] by ext i; fin_cases i <;> simp]
    exact PointedCone.smul_mem _ (by norm_num) (PointedCone.subset_hull (Or.inr rfl))
  · rcases eq_zero_or_one_le_coord_zero_of_mem_ex22Semigroup hmem with h0 | h1
    · have h := congrArg (fun x : E (Fin 2) ↦ x 0) h0; simp at h
    · simp at h1; linarith

/-- `ex22Semigroup` is not a normal affine semigroup. -/
theorem not_isNormalSemigroup_ex22Semigroup : ¬ IsNormalSemigroup ex22Semigroup := fun hN ↦
  half_half_mem_semigroupNormalization_ex22Semigroup_and_notMem.2
    (hN.symm ▸ half_half_mem_semigroupNormalization_ex22Semigroup_and_notMem.1)

end SemigroupsAndCones

end Papers.arxiv_2407_14764
