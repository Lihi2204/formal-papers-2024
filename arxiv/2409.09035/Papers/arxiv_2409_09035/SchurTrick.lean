module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oskar Kędzierski, "The Reverse Order Law and the Riccati Equation", arXiv:2409.09035 (v1),
https://arxiv.org/abs/2409.09035. Original paper copyright (c) 2024 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2409.09035/README.md. -/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2409_09035.Prelims

/-!
# The Schur Trick for the Algebraic Matrix Riccati Equation

Formalizes Section 4 (the Schur trick, `\label{lem:solutions}` and `\label{eq:schur}`) from
Oskar Kędzierski, *The Reverse Order Law and the Riccati Equation* (`arXiv:2409.09035v1`,
<https://arxiv.org/abs/2409.09035>):

1. **Companion block factorization**: `riccati_iff_riccatiCompanion_mul_fromRows` showing
   that `X * W * Wᴴ * W * X = Wᴴ` holds if and only if
   `W.riccatiCompanion * fromRows 1 X = fromRows 1 X * (W * Wᴴ * W * X)`.
2. **Riccati invariant subspaces and projections**: `riccatiGraphMap`,
   `IsRiccatiInvariantSubspace`, `isRiccatiInvariantSubspace_def`,
   `isRiccatiInvariantSubspace_iff`, projection equivalences
   `IsRiccatiInvariantSubspace.projInlEquiv`, kernel complementarity, and extracted
   graph matrix `IsRiccatiInvariantSubspace.toMatrix`.
3. **Bijection between Riccati solutions and invariant subspaces**:
   `riccatiEquivInvariantSubspace` with `@[simp]` evaluation and inverse lemmas.
4. **Explicit basis-matrix representation**: for any basis matrix `fromRows V₁ V₂` spanning a
   Riccati invariant subspace `V`, `isUnit_of_range_fromRows_eq` proves `IsUnit V₁`,
   `riccatiEquivInvariantSubspace_symm_eq_mul_inv` identifies the solution as
   `V₂ * V₁⁻¹`, and `mul_right_mul_inv_eq` proves `(V₂ * C) * (V₁ * C)⁻¹ = V₂ * V₁⁻¹`
   for any invertible change-of-basis matrix `C`.
5. **Concrete non-square witness**: `schur_trick_two_three_witness` verifying the Schur
   block equation, the equivalence, basis-matrix recovery, and change-of-basis invariance on a
   `2 × 3` complex matrix.

## Main declarations

- `riccati_iff_riccatiCompanion_mul_fromRows`.
- `riccatiGraphMap`, `riccatiGraphMap_apply`,
  `riccatiGraphMap_injective`, `funLeft_inl_comp_riccatiGraphMap`,
  `map_funLeft_inl_range_riccatiGraphMap`, `mem_range_riccatiGraphMap_iff`,
  `mulVecLin_fromRows_one`.
- `IsRiccatiInvariantSubspace`, `isRiccatiInvariantSubspace_def`,
  `isRiccatiInvariantSubspace_iff`,
  `IsRiccatiInvariantSubspace.finrank_eq`,
  `IsRiccatiInvariantSubspace.riccatiCompanion_mulVec_mem`,
  `IsRiccatiInvariantSubspace.map_funLeft_inl_eq_top`,
  `IsRiccatiInvariantSubspace.surjective_domRestrict_funLeft_inl`,
  `IsRiccatiInvariantSubspace.exists_mem_funLeft_inl_eq`,
  `IsRiccatiInvariantSubspace.bijective_domRestrict_funLeft_inl`,
  `IsRiccatiInvariantSubspace.projInlEquiv`,
  `IsRiccatiInvariantSubspace.projInlEquiv_apply`,
  `IsRiccatiInvariantSubspace.funLeft_inl_projInlEquiv_symm`,
  `IsRiccatiInvariantSubspace.projInlEquiv_symm_inl`,
  `IsRiccatiInvariantSubspace.eq_projInlEquiv_symm_of_mem`,
  `IsRiccatiInvariantSubspace.disjoint_ker_funLeft_inl`,
  `IsRiccatiInvariantSubspace.isCompl_ker_funLeft_inl`,
  `IsRiccatiInvariantSubspace.eq_zero_of_funLeft_inl_eq_zero`,
  `IsRiccatiInvariantSubspace.existsUnique_mem_funLeft_inl_eq`,
  `IsRiccatiInvariantSubspace.toMatrix`,
  `IsRiccatiInvariantSubspace.toMatrix_mulVec`,
  `IsRiccatiInvariantSubspace.riccatiGraphMap_toMatrix_apply`,
  `IsRiccatiInvariantSubspace.range_riccatiGraphMap_toMatrix`,
  `IsRiccatiInvariantSubspace.toMatrix_mulVec_inl`,
  `IsRiccatiInvariantSubspace.toMatrix_solves_riccati`,
  `isRiccatiInvariantSubspace_range_riccatiGraphMap_iff`,
  `isRiccatiInvariantSubspace_range_fromRows_one_iff`.
- `riccatiEquivInvariantSubspace`,
  `riccatiEquivInvariantSubspace_apply`,
  `riccatiEquivInvariantSubspace_apply_eq_range_fromRows`,
  `mem_riccatiEquivInvariantSubspace_iff`,
  `riccatiEquivInvariantSubspace_symm_apply`,
  `riccatiEquivInvariantSubspace_symm_apply_mulVec`,
  `riccatiEquivInvariantSubspace_symm_apply_mulVec_inl`,
  `riccatiEquivInvariantSubspace_symm_apply_mem`,
  `riccatiEquivInvariantSubspace_symm_mul_right`.
- `isUnit_of_range_fromRows_eq`,
  `riccatiEquivInvariantSubspace_symm_coe_eq_mul_inv`,
  `mul_inv_riccati_of_range_fromRows_eq`,
  `riccatiEquivInvariantSubspace_symm_eq_mul_inv`,
  `range_fromRows_one_mul_inv_eq`,
  `range_fromRows_mul_unit_eq`,
  `mul_right_mul_inv_eq`.
- `schur_trick_two_three_witness`.

## Source correspondence

- `schur.tex`:
  - `\label{eq:schur}` (`schur.tex:5-20`): `riccati_iff_riccatiCompanion_mul_fromRows`.
  - `\label{lem:solutions}` (`schur.tex:1-27`): `IsRiccatiInvariantSubspace`,
    `riccatiEquivInvariantSubspace`.
  - `schur.tex:30-47`: `isUnit_of_range_fromRows_eq`,
    `riccatiEquivInvariantSubspace_symm_eq_mul_inv`,
    `mul_inv_riccati_of_range_fromRows_eq`, `mul_right_mul_inv_eq`.
-/


@[expose] public section

open scoped ComplexOrder Matrix
open Matrix

namespace Papers.arxiv_2409_09035

private lemma ext_of_forall_mulVec_eq {R l p : Type*} [Semiring R] [Fintype p]
    {A B : Matrix l p R} (h : ∀ u : p → R, A *ᵥ u = B *ᵥ u) : A = B := by
  classical
  ext j i
  simpa only [Matrix.mulVec_single_one, col_apply] using congrFun (h (Pi.single i 1)) j

/-! ### 1. Riccati Equation as a Companion Block Factorization -/

section SchurEquation

variable {𝕜 m n : Type*} [Semiring 𝕜] [Star 𝕜] [Fintype m] [Fintype n]

/-- Algebraic Riccati companion factorization: `X` solves `X * W * Wᴴ * W * X = Wᴴ` if and
only if `(riccatiCompanion W) * fromRows 1 X = fromRows 1 X * (W * Wᴴ * W * X)`. -/
theorem riccati_iff_riccatiCompanion_mul_fromRows [DecidableEq m]
    (W : Matrix m n 𝕜) (X : Matrix n m 𝕜) :
    X * W * Wᴴ * W * X = Wᴴ ↔
      (riccatiCompanion W) * fromRows 1 X = fromRows 1 X * (W * Wᴴ * W * X) := by
  rw [riccatiCompanion_def, fromBlocks_mul_fromRows, fromRows_mul, Matrix.zero_mul,
    Matrix.zero_mul, zero_add, add_zero, Matrix.mul_one, Matrix.one_mul, fromRows_ext_iff]
  simp only [Matrix.mul_assoc, true_and]
  exact eq_comm

end SchurEquation

/-! ### 2. Graph Subspaces and Riccati Invariant Subspaces -/

section GraphMap

variable {𝕜 m n : Type*} [CommSemiring 𝕜] [Fintype m]

/-- The graph linear map `u ↦ Sum.elim u (X *ᵥ u)` from `m → 𝕜` into `m ⊕ n → 𝕜`
associated with `X : Matrix n m 𝕜`. -/
def riccatiGraphMap (X : Matrix n m 𝕜) : (m → 𝕜) →ₗ[𝕜] (m ⊕ n → 𝕜) where
  toFun u := Sum.elim u (X *ᵥ u)
  map_add' u v := by ext (i | j) <;> simp [mulVec_add]
  map_smul' c u := by ext (i | j) <;> simp [mulVec_smul]

/-- Evaluation of `Matrix.riccatiGraphMap`. -/
@[simp]
theorem riccatiGraphMap_apply (X : Matrix n m 𝕜) (u : m → 𝕜) :
    riccatiGraphMap X u = Sum.elim u (X *ᵥ u) := rfl

/-- `Matrix.riccatiGraphMap X` is injective. -/
theorem riccatiGraphMap_injective (X : Matrix n m 𝕜) :
    Function.Injective (riccatiGraphMap X) := by
  intro u₁ u₂ h
  ext i
  exact congrFun h (Sum.inl i)

/-- Composing `Matrix.riccatiGraphMap X` with the upper-block projection yields the identity. -/
@[simp]
theorem funLeft_inl_comp_riccatiGraphMap (X : Matrix n m 𝕜) :
    (LinearMap.funLeft 𝕜 𝕜 Sum.inl).comp (riccatiGraphMap X) = LinearMap.id := by
  ext u i; rfl

/-- The upper-block projection maps the range of `Matrix.riccatiGraphMap X` onto `⊤`. -/
@[simp]
theorem map_funLeft_inl_range_riccatiGraphMap (X : Matrix n m 𝕜) :
    Submodule.map (LinearMap.funLeft 𝕜 𝕜 Sum.inl) (LinearMap.range (riccatiGraphMap X)) = ⊤ := by
  rw [← LinearMap.range_comp, funLeft_inl_comp_riccatiGraphMap, LinearMap.range_id]

/-- Membership characterization for `LinearMap.range (Matrix.riccatiGraphMap X)`. -/
theorem mem_range_riccatiGraphMap_iff (X : Matrix n m 𝕜) (v : m ⊕ n → 𝕜) :
    v ∈ LinearMap.range (riccatiGraphMap X) ↔
      (fun j ↦ v (Sum.inr j)) = X *ᵥ (fun i ↦ v (Sum.inl i)) := by
  constructor
  · rintro ⟨u, rfl⟩
    ext j
    rfl
  · intro h
    refine ⟨fun i ↦ v (Sum.inl i), ?_⟩
    ext (i | j)
    · rfl
    · exact (congrFun h j).symm

/-- Identification of `(fromRows 1 X).mulVecLin` with `Matrix.riccatiGraphMap X`. -/
theorem mulVecLin_fromRows_one [DecidableEq m] (X : Matrix n m 𝕜) :
    (fromRows (1 : Matrix m m 𝕜) X).mulVecLin = riccatiGraphMap X := by
  refine LinearMap.ext fun u ↦ ?_
  ext (i | j) <;> simp

end GraphMap

section InvariantSubspace

section Basic

variable {𝕜 m n : Type*} [Semiring 𝕜] [Star 𝕜] [Fintype m] [Fintype n]

/-- A submodule `V` of `m ⊕ n → 𝕜` is a Riccati invariant subspace for `W : Matrix m n 𝕜` if it
has `𝕜`-dimension `Fintype.card m`, is invariant under `(riccatiCompanion W) *ᵥ ·`, and projects
surjectively onto `m → 𝕜` via `LinearMap.funLeft 𝕜 𝕜 Sum.inl`. -/
def IsRiccatiInvariantSubspace (W : Matrix m n 𝕜) (V : Submodule 𝕜 (m ⊕ n → 𝕜)) : Prop :=
  Module.finrank 𝕜 V = Fintype.card m ∧
    (∀ v ∈ V, (riccatiCompanion W) *ᵥ v ∈ V) ∧
    Submodule.map (LinearMap.funLeft 𝕜 𝕜 Sum.inl) V = ⊤

/-- Definitional expansion of `Matrix.IsRiccatiInvariantSubspace`. -/
theorem isRiccatiInvariantSubspace_def (W : Matrix m n 𝕜)
    (V : Submodule 𝕜 (m ⊕ n → 𝕜)) :
    IsRiccatiInvariantSubspace W V ↔
      Module.finrank 𝕜 V = Fintype.card m ∧
        (∀ v ∈ V, (riccatiCompanion W) *ᵥ v ∈ V) ∧
        Submodule.map (LinearMap.funLeft 𝕜 𝕜 Sum.inl) V = ⊤ := Iff.rfl

/-- Equivalence characterization of `Matrix.IsRiccatiInvariantSubspace`. -/
@[simp, grind =]
theorem isRiccatiInvariantSubspace_iff {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} :
    IsRiccatiInvariantSubspace W V ↔
      Module.finrank 𝕜 V = Fintype.card m ∧
        (∀ v ∈ V, (riccatiCompanion W) *ᵥ v ∈ V) ∧
        Submodule.map (LinearMap.funLeft 𝕜 𝕜 Sum.inl) V = ⊤ := Iff.rfl

/-- A Riccati invariant subspace for `W : Matrix m n 𝕜` has `𝕜`-dimension `Fintype.card m`. -/
theorem IsRiccatiInvariantSubspace.finrank_eq {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V) :
    Module.finrank 𝕜 V = Fintype.card m := hV.1

/-- A Riccati invariant subspace is invariant under `(riccatiCompanion W) *ᵥ ·`. -/
theorem IsRiccatiInvariantSubspace.riccatiCompanion_mulVec_mem {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V)
    {v : m ⊕ n → 𝕜} (hv : v ∈ V) : (riccatiCompanion W) *ᵥ v ∈ V := hV.2.1 v hv

/-- The upper-block projection `LinearMap.funLeft 𝕜 𝕜 Sum.inl` maps a Riccati invariant
subspace onto `⊤`. -/
theorem IsRiccatiInvariantSubspace.map_funLeft_inl_eq_top {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V) :
    Submodule.map (LinearMap.funLeft 𝕜 𝕜 Sum.inl) V = ⊤ := hV.2.2

/-- Restricting `LinearMap.funLeft 𝕜 𝕜 Sum.inl` to a Riccati invariant subspace `V` yields a
surjective map onto `m → 𝕜`. -/
theorem IsRiccatiInvariantSubspace.surjective_domRestrict_funLeft_inl {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V) :
    Function.Surjective ((LinearMap.funLeft 𝕜 𝕜 Sum.inl).domRestrict V) := by
  intro u
  have hu : u ∈ Submodule.map (LinearMap.funLeft 𝕜 𝕜 Sum.inl) V := by
    rw [hV.map_funLeft_inl_eq_top]; trivial
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
  exact ⟨⟨v, hv⟩, rfl⟩

/-- Every upper-block vector `u : m → 𝕜` lifts to a vector `v ∈ V` in a Riccati invariant
subspace `V`. -/
theorem IsRiccatiInvariantSubspace.exists_mem_funLeft_inl_eq {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V) (u : m → 𝕜) :
    ∃ v ∈ V, LinearMap.funLeft 𝕜 𝕜 Sum.inl v = u := by
  obtain ⟨⟨v, hv⟩, hv_eq⟩ := hV.surjective_domRestrict_funLeft_inl u
  exact ⟨v, hv, hv_eq⟩

end Basic

section FieldProps

variable {𝕜 m n : Type*} [Field 𝕜] [Star 𝕜] [Fintype m] [Fintype n]

/-- Restricting `LinearMap.funLeft 𝕜 𝕜 Sum.inl` to a Riccati invariant subspace `V` yields a
bijective linear map onto `m → 𝕜`. -/
theorem IsRiccatiInvariantSubspace.bijective_domRestrict_funLeft_inl {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V) :
    Function.Bijective ((LinearMap.funLeft 𝕜 𝕜 Sum.inl).domRestrict V) := by
  have hsurj := hV.surjective_domRestrict_funLeft_inl
  have hdim : Module.finrank 𝕜 V = Module.finrank 𝕜 (m → 𝕜) := by
    rw [hV.finrank_eq, Module.finrank_fintype_fun_eq_card]
  have hinj : Function.Injective ((LinearMap.funLeft 𝕜 𝕜 Sum.inl).domRestrict V) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsurj
  exact ⟨hinj, hsurj⟩

/-- Canonical linear equivalence `V ≃ₗ[𝕜] (m → 𝕜)` given by projecting a Riccati invariant
subspace `V` onto its upper block `m → 𝕜`. -/
noncomputable def IsRiccatiInvariantSubspace.projInlEquiv {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V) : V ≃ₗ[𝕜] (m → 𝕜) :=
  LinearEquiv.ofBijective ((LinearMap.funLeft 𝕜 𝕜 Sum.inl).domRestrict V)
    hV.bijective_domRestrict_funLeft_inl

/-- Evaluation of `Matrix.IsRiccatiInvariantSubspace.projInlEquiv`. -/
@[simp]
theorem IsRiccatiInvariantSubspace.projInlEquiv_apply {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V) (v : V) :
    hV.projInlEquiv v = LinearMap.funLeft 𝕜 𝕜 Sum.inl v.1 := rfl

/-- Projecting the inverse lift `(hV.projInlEquiv.symm u).1` onto the upper block recovers `u`. -/
@[simp]
theorem IsRiccatiInvariantSubspace.funLeft_inl_projInlEquiv_symm {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V) (u : m → 𝕜) :
    LinearMap.funLeft 𝕜 𝕜 Sum.inl (hV.projInlEquiv.symm u).1 = u :=
  hV.projInlEquiv.apply_symm_apply u

/-- Coordinate evaluation of `(hV.projInlEquiv.symm u).1` on `Sum.inl i`. -/
theorem IsRiccatiInvariantSubspace.projInlEquiv_symm_inl {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V) (u : m → 𝕜) (i : m) :
    (hV.projInlEquiv.symm u).1 (Sum.inl i) = u i :=
  congrFun (hV.funLeft_inl_projInlEquiv_symm u) i

/-- Every `v ∈ V` in a Riccati invariant subspace equals the canonical lift of its upper
block. -/
theorem IsRiccatiInvariantSubspace.eq_projInlEquiv_symm_of_mem {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V)
    {v : m ⊕ n → 𝕜} (hv : v ∈ V) :
    (hV.projInlEquiv.symm (LinearMap.funLeft 𝕜 𝕜 Sum.inl v)).1 = v :=
  congrArg Subtype.val (hV.projInlEquiv.symm_apply_apply ⟨v, hv⟩)

/-- A Riccati invariant subspace `V` is disjoint from the kernel of the upper-block projection
`LinearMap.funLeft 𝕜 𝕜 Sum.inl`. -/
theorem IsRiccatiInvariantSubspace.disjoint_ker_funLeft_inl {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V) :
    Disjoint V (LinearMap.ker (LinearMap.funLeft 𝕜 𝕜 Sum.inl)) := by
  rw [Submodule.disjoint_def]
  intro v hv hker
  have h1 : hV.projInlEquiv ⟨v, hv⟩ = 0 := LinearMap.mem_ker.mp hker
  have h2 : (⟨v, hv⟩ : V) = 0 := hV.projInlEquiv.injective (h1.trans (map_zero _).symm)
  exact congrArg Subtype.val h2

/-- A Riccati invariant subspace `V` is complementary to
`LinearMap.ker (LinearMap.funLeft 𝕜 𝕜 Sum.inl)`. -/
theorem IsRiccatiInvariantSubspace.isCompl_ker_funLeft_inl {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V) :
    IsCompl V (LinearMap.ker (LinearMap.funLeft 𝕜 𝕜 Sum.inl)) := by
  refine ⟨hV.disjoint_ker_funLeft_inl, ?_⟩
  rw [codisjoint_iff, eq_top_iff]
  intro w _
  obtain ⟨v, hv, hv_eq⟩ := hV.exists_mem_funLeft_inl_eq (LinearMap.funLeft 𝕜 𝕜 Sum.inl w)
  have hker : w - v ∈ LinearMap.ker (LinearMap.funLeft 𝕜 𝕜 Sum.inl) := by
    rw [LinearMap.mem_ker, map_sub, hv_eq, sub_self]
  rw [← add_sub_cancel v w]
  exact Submodule.add_mem_sup hv hker

/-- Any vector in a Riccati invariant subspace whose upper block vanishes is zero. -/
theorem IsRiccatiInvariantSubspace.eq_zero_of_funLeft_inl_eq_zero {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V)
    {v : m ⊕ n → 𝕜} (hv : v ∈ V) (h0 : (fun i ↦ v (Sum.inl i)) = 0) : v = 0 :=
  (Submodule.disjoint_def.mp hV.disjoint_ker_funLeft_inl) v hv (LinearMap.mem_ker.mpr h0)

/-- Each upper-block vector `u : m → 𝕜` lifts uniquely to a vector in a Riccati invariant
subspace `V`. -/
theorem IsRiccatiInvariantSubspace.existsUnique_mem_funLeft_inl_eq {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V) (u : m → 𝕜) :
    ∃! v, v ∈ V ∧ LinearMap.funLeft 𝕜 𝕜 Sum.inl v = u := by
  refine ⟨(hV.projInlEquiv.symm u).1, ⟨(hV.projInlEquiv.symm u).2,
    hV.funLeft_inl_projInlEquiv_symm u⟩, ?_⟩
  rintro v ⟨hv, rfl⟩
  exact (hV.eq_projInlEquiv_symm_of_mem hv).symm

/-- The matrix `X : Matrix n m 𝕜` whose graph `u ↦ Sum.elim u (X *ᵥ u)` equals the Riccati
invariant subspace `V`. -/
noncomputable def IsRiccatiInvariantSubspace.toMatrix {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V) : Matrix n m 𝕜 := by
  classical
  exact LinearMap.toMatrix'
    ((LinearMap.funLeft 𝕜 𝕜 Sum.inr).comp (V.subtype.comp hV.projInlEquiv.symm.toLinearMap))

/-- Action of `hV.toMatrix` on a vector `u : m → 𝕜`. -/
@[simp]
theorem IsRiccatiInvariantSubspace.toMatrix_mulVec {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V) (u : m → 𝕜) :
    hV.toMatrix *ᵥ u = fun j ↦ (hV.projInlEquiv.symm u).1 (Sum.inr j) := by
  classical
  change (LinearMap.toMatrix'
    ((LinearMap.funLeft 𝕜 𝕜 Sum.inr).comp
      (V.subtype.comp hV.projInlEquiv.symm.toLinearMap))) *ᵥ u = _
  rw [LinearMap.toMatrix'_mulVec]
  rfl

/-- `Matrix.riccatiGraphMap hV.toMatrix` agrees with `hV.projInlEquiv.symm`. -/
theorem IsRiccatiInvariantSubspace.riccatiGraphMap_toMatrix_apply {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V) (u : m → 𝕜) :
    riccatiGraphMap hV.toMatrix u = (hV.projInlEquiv.symm u).1 := by
  ext (i | j)
  · exact (hV.projInlEquiv_symm_inl u i).symm
  · exact congrFun (hV.toMatrix_mulVec u) j

/-- The range of `Matrix.riccatiGraphMap hV.toMatrix` equals `V`. -/
theorem IsRiccatiInvariantSubspace.range_riccatiGraphMap_toMatrix {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V) :
    LinearMap.range (riccatiGraphMap hV.toMatrix) = V := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    rw [hV.riccatiGraphMap_toMatrix_apply]
    exact (hV.projInlEquiv.symm u).2
  · intro hv
    refine ⟨LinearMap.funLeft 𝕜 𝕜 Sum.inl v, ?_⟩
    rw [hV.riccatiGraphMap_toMatrix_apply]
    exact hV.eq_projInlEquiv_symm_of_mem hv

/-- Every vector `v ∈ V` satisfies
`hV.toMatrix *ᵥ (fun i ↦ v (Sum.inl i)) = fun j ↦ v (Sum.inr j)`. -/
theorem IsRiccatiInvariantSubspace.toMatrix_mulVec_inl {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V)
    {v : m ⊕ n → 𝕜} (hv : v ∈ V) :
    hV.toMatrix *ᵥ (fun i ↦ v (Sum.inl i)) = fun j ↦ v (Sum.inr j) := by
  rw [hV.toMatrix_mulVec]
  ext j
  exact congrFun (hV.eq_projInlEquiv_symm_of_mem hv) (Sum.inr j)

/-- Characterization of when `LinearMap.range (Matrix.riccatiGraphMap X)` is a Riccati
invariant subspace for `W`. -/
theorem isRiccatiInvariantSubspace_range_riccatiGraphMap_iff
    (W : Matrix m n 𝕜) (X : Matrix n m 𝕜) :
    IsRiccatiInvariantSubspace W (LinearMap.range (riccatiGraphMap X)) ↔
      X * W * Wᴴ * W * X = Wᴴ := by
  classical
  rw [isRiccatiInvariantSubspace_iff, map_funLeft_inl_range_riccatiGraphMap,
    LinearMap.finrank_range_of_inj (riccatiGraphMap_injective X),
    Module.finrank_fintype_fun_eq_card]
  simp only [true_and, and_true]
  rw [riccati_iff_riccatiCompanion_mul_fromRows]
  constructor
  · intro hinv
    apply ext_of_forall_mulVec_eq
    intro u
    let v : m ⊕ n → 𝕜 := (fromRows (1 : Matrix m m 𝕜) X) *ᵥ u
    have hv_mem : v ∈ LinearMap.range (riccatiGraphMap X) := by
      dsimp only [v]
      rw [← mulVecLin_apply, mulVecLin_fromRows_one]
      exact LinearMap.mem_range_self _ u
    have hmul_mem := hinv _ hv_mem
    rw [mem_range_riccatiGraphMap_iff] at hmul_mem
    have hinl : (fun i ↦ ((riccatiCompanion W) *ᵥ v) (Sum.inl i)) =
        (W * Wᴴ * W * X) *ᵥ u := by
      rw [riccatiCompanion_mulVec]
      ext i
      simp [v, fromRows_mulVec, mulVec_mulVec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change (riccatiCompanion W) *ᵥ v = (fromRows (1 : Matrix m m 𝕜) X) *ᵥ ((W * Wᴴ * W * X) *ᵥ u)
    ext (i | j)
    · rw [fromRows_mulVec]
      simpa using congrFun hinl i
    · rw [fromRows_mulVec]
      simpa [hinl] using congrFun hmul_mem j
  · intro hschur v hv
    obtain ⟨u, rfl⟩ := hv
    have huv : riccatiGraphMap X u = (fromRows (1 : Matrix m m 𝕜) X) *ᵥ u := by
      rw [← mulVecLin_apply, mulVecLin_fromRows_one]
    rw [huv, Matrix.mulVec_mulVec, hschur, ← Matrix.mulVec_mulVec, ← mulVecLin_apply,
      mulVecLin_fromRows_one]
    exact LinearMap.mem_range_self _ ((W * Wᴴ * W * X) *ᵥ u)

/-- Characterization of when `LinearMap.range (fromRows 1 X).mulVecLin` is a Riccati invariant
subspace for `W`. -/
theorem isRiccatiInvariantSubspace_range_fromRows_one_iff [DecidableEq m]
    (W : Matrix m n 𝕜) (X : Matrix n m 𝕜) :
    IsRiccatiInvariantSubspace W (LinearMap.range (fromRows (1 : Matrix m m 𝕜) X).mulVecLin) ↔
      X * W * Wᴴ * W * X = Wᴴ := by
  rw [mulVecLin_fromRows_one, isRiccatiInvariantSubspace_range_riccatiGraphMap_iff]

/-- The matrix `hV.toMatrix` extracted from a Riccati invariant subspace solves the algebraic
Riccati equation `X * W * Wᴴ * W * X = Wᴴ`. -/
theorem IsRiccatiInvariantSubspace.toMatrix_solves_riccati {W : Matrix m n 𝕜}
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V) :
    hV.toMatrix * W * Wᴴ * W * hV.toMatrix = Wᴴ := by
  rw [← isRiccatiInvariantSubspace_range_riccatiGraphMap_iff, hV.range_riccatiGraphMap_toMatrix]
  exact hV

end FieldProps

end InvariantSubspace

/-! ### 3. Bijection Between Riccati Solutions and Invariant Subspaces -/

section RiccatiEquiv

variable {𝕜 m n : Type*} [Field 𝕜] [Star 𝕜] [Fintype m] [Fintype n]

/-- One-to-one correspondence between solutions `X : Matrix n m 𝕜` of the algebraic Riccati
equation `X * W * Wᴴ * W * X = Wᴴ` and Riccati invariant subspaces `V` of
`(riccatiCompanion W)`. -/
noncomputable def riccatiEquivInvariantSubspace (W : Matrix m n 𝕜) :
    {X : Matrix n m 𝕜 // X * W * Wᴴ * W * X = Wᴴ} ≃
      {V : Submodule 𝕜 (m ⊕ n → 𝕜) // IsRiccatiInvariantSubspace W V} where
  toFun X := ⟨LinearMap.range (riccatiGraphMap X.1),
    (isRiccatiInvariantSubspace_range_riccatiGraphMap_iff W X.1).mpr X.2⟩
  invFun V := ⟨V.2.toMatrix, V.2.toMatrix_solves_riccati⟩
  left_inv X := by
    apply Subtype.ext
    apply ext_of_forall_mulVec_eq
    intro u
    have hV : IsRiccatiInvariantSubspace W (LinearMap.range (riccatiGraphMap X.1)) :=
      (isRiccatiInvariantSubspace_range_riccatiGraphMap_iff W X.1).mpr X.2
    have hmem : riccatiGraphMap hV.toMatrix u ∈ LinearMap.range (riccatiGraphMap X.1) := by
      rw [hV.riccatiGraphMap_toMatrix_apply]
      exact (hV.projInlEquiv.symm u).2
    rw [mem_range_riccatiGraphMap_iff] at hmem
    exact hmem
  right_inv V := Subtype.ext V.2.range_riccatiGraphMap_toMatrix

/-- Forward evaluation of `Matrix.riccatiEquivInvariantSubspace`. -/
@[simp]
theorem riccatiEquivInvariantSubspace_apply (W : Matrix m n 𝕜)
    (X : {X : Matrix n m 𝕜 // X * W * Wᴴ * W * X = Wᴴ}) :
    (riccatiEquivInvariantSubspace W X : Submodule 𝕜 (m ⊕ n → 𝕜)) =
      LinearMap.range (riccatiGraphMap X.1) := rfl

/-- Forward evaluation of `Matrix.riccatiEquivInvariantSubspace` as the column space of
`fromRows 1 X`. -/
theorem riccatiEquivInvariantSubspace_apply_eq_range_fromRows [DecidableEq m] (W : Matrix m n 𝕜)
    (X : {X : Matrix n m 𝕜 // X * W * Wᴴ * W * X = Wᴴ}) :
    (riccatiEquivInvariantSubspace W X : Submodule 𝕜 (m ⊕ n → 𝕜)) =
      LinearMap.range (fromRows (1 : Matrix m m 𝕜) X.1).mulVecLin := by
  rw [riccatiEquivInvariantSubspace_apply, mulVecLin_fromRows_one]

/-- Membership characterization for `(riccatiEquivInvariantSubspace W X).1`. -/
theorem mem_riccatiEquivInvariantSubspace_iff (W : Matrix m n 𝕜)
    (X : {X : Matrix n m 𝕜 // X * W * Wᴴ * W * X = Wᴴ}) (v : m ⊕ n → 𝕜) :
    v ∈ (riccatiEquivInvariantSubspace W X : Submodule 𝕜 (m ⊕ n → 𝕜)) ↔
      (fun j ↦ v (Sum.inr j)) = X.1 *ᵥ (fun i ↦ v (Sum.inl i)) := by
  rw [riccatiEquivInvariantSubspace_apply, mem_range_riccatiGraphMap_iff]

/-- Inverse evaluation of `Matrix.riccatiEquivInvariantSubspace`. -/
@[simp]
theorem riccatiEquivInvariantSubspace_symm_apply (W : Matrix m n 𝕜)
    (V : {V : Submodule 𝕜 (m ⊕ n → 𝕜) // IsRiccatiInvariantSubspace W V}) :
    ((riccatiEquivInvariantSubspace W).symm V : Matrix n m 𝕜) = V.2.toMatrix := rfl

/-- Vector action characterization of `(riccatiEquivInvariantSubspace W).symm V`. -/
theorem riccatiEquivInvariantSubspace_symm_apply_mulVec (W : Matrix m n 𝕜)
    (V : {V : Submodule 𝕜 (m ⊕ n → 𝕜) // IsRiccatiInvariantSubspace W V}) (u : m → 𝕜) :
    ((riccatiEquivInvariantSubspace W).symm V : Matrix n m 𝕜) *ᵥ u =
      fun j ↦ (V.2.projInlEquiv.symm u).1 (Sum.inr j) := by
  simp

/-- Action of `(riccatiEquivInvariantSubspace W).symm V` on the upper block of any `v ∈ V`. -/
theorem riccatiEquivInvariantSubspace_symm_apply_mulVec_inl (W : Matrix m n 𝕜)
    (V : {V : Submodule 𝕜 (m ⊕ n → 𝕜) // IsRiccatiInvariantSubspace W V})
    {v : m ⊕ n → 𝕜} (hv : v ∈ V.1) :
    ((riccatiEquivInvariantSubspace W).symm V : Matrix n m 𝕜) *ᵥ (fun i ↦ v (Sum.inl i)) =
      fun j ↦ v (Sum.inr j) :=
  V.2.toMatrix_mulVec_inl hv

/-- Graph vectors `Sum.elim u (X *ᵥ u)` for `X = (riccatiEquivInvariantSubspace W).symm V`
lie in `V`. -/
theorem riccatiEquivInvariantSubspace_symm_apply_mem (W : Matrix m n 𝕜)
    (V : {V : Submodule 𝕜 (m ⊕ n → 𝕜) // IsRiccatiInvariantSubspace W V}) (u : m → 𝕜) :
    Sum.elim u (((riccatiEquivInvariantSubspace W).symm V : Matrix n m 𝕜) *ᵥ u) ∈ V.1 := by
  rw [riccatiEquivInvariantSubspace_symm_apply, ← riccatiGraphMap_apply,
    V.2.riccatiGraphMap_toMatrix_apply]
  exact (V.2.projInlEquiv.symm u).2

/-- Right-multiplication characterization: if the column space of `fromRows V₁ V₂` lies in `V`,
then `((riccatiEquivInvariantSubspace W).symm V).1 * V₁ = V₂`. -/
theorem riccatiEquivInvariantSubspace_symm_mul_right (W : Matrix m n 𝕜)
    (V : {V : Submodule 𝕜 (m ⊕ n → 𝕜) // IsRiccatiInvariantSubspace W V})
    {V₁ : Matrix m m 𝕜} {V₂ : Matrix n m 𝕜}
    (hsub : LinearMap.range (fromRows V₁ V₂).mulVecLin ≤ V.1) :
    ((riccatiEquivInvariantSubspace W).symm V : Matrix n m 𝕜) * V₁ = V₂ := by
  apply ext_of_forall_mulVec_eq
  intro u
  have hmem : (fromRows V₁ V₂) *ᵥ u ∈ V.1 := hsub (LinearMap.mem_range_self _ u)
  rw [← Matrix.mulVec_mulVec]
  simpa [fromRows_mulVec] using riccatiEquivInvariantSubspace_symm_apply_mulVec_inl W V hmem

end RiccatiEquiv

/-! ### 4. Explicit Basis-Matrix Recovery and Change-of-Basis Invariance -/

section BasisMatrix

section FieldBasis

variable {𝕜 m n : Type*} [Field 𝕜] [Star 𝕜] [Fintype m] [Fintype n] [DecidableEq m]

/-- If the columns of `fromRows V₁ V₂` span a Riccati invariant subspace `V` for `W`, then
the upper square block `V₁` is invertible. -/
theorem isUnit_of_range_fromRows_eq (W : Matrix m n 𝕜)
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V)
    {V₁ : Matrix m m 𝕜} {V₂ : Matrix n m 𝕜}
    (hV_eq : LinearMap.range (fromRows V₁ V₂).mulVecLin = V) :
    IsUnit V₁ := by
  rw [← mulVec_surjective_iff_isUnit, ← coe_mulVecLin, ← LinearMap.range_eq_top]
  have hcomp : (LinearMap.funLeft 𝕜 𝕜 Sum.inl).comp (fromRows V₁ V₂).mulVecLin =
      V₁.mulVecLin := by
    ext u i; rfl
  rw [← hcomp, LinearMap.range_comp, hV_eq, hV.map_funLeft_inl_eq_top]

/-- The Riccati solution corresponding to a Riccati invariant subspace `V` spanned by the
columns of `fromRows V₁ V₂` equals `V₂ * V₁⁻¹` (as a matrix). -/
theorem riccatiEquivInvariantSubspace_symm_coe_eq_mul_inv (W : Matrix m n 𝕜)
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V)
    {V₁ : Matrix m m 𝕜} {V₂ : Matrix n m 𝕜}
    (hV_eq : LinearMap.range (fromRows V₁ V₂).mulVecLin = V) :
    ((riccatiEquivInvariantSubspace W).symm ⟨V, hV⟩ : Matrix n m 𝕜) = V₂ * V₁⁻¹ := by
  have hunit : IsUnit V₁ := isUnit_of_range_fromRows_eq W hV hV_eq
  have hmul : ((riccatiEquivInvariantSubspace W).symm ⟨V, hV⟩ : Matrix n m 𝕜) * V₁ = V₂ :=
    riccatiEquivInvariantSubspace_symm_mul_right W ⟨V, hV⟩ hV_eq.le
  calc ((riccatiEquivInvariantSubspace W).symm ⟨V, hV⟩ : Matrix n m 𝕜)
      = ((riccatiEquivInvariantSubspace W).symm ⟨V, hV⟩ : Matrix n m 𝕜) * (V₁ * V₁⁻¹) := by
          rw [mul_nonsing_inv V₁ ((isUnit_iff_isUnit_det V₁).mp hunit), Matrix.mul_one]
    _ = V₂ * V₁⁻¹ := by rw [← Matrix.mul_assoc, hmul]

/-- If `fromRows V₁ V₂` spans a Riccati invariant subspace for `W`, then `V₂ * V₁⁻¹` solves
`X * W * Wᴴ * W * X = Wᴴ`. -/
theorem mul_inv_riccati_of_range_fromRows_eq (W : Matrix m n 𝕜)
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V)
    {V₁ : Matrix m m 𝕜} {V₂ : Matrix n m 𝕜}
    (hV_eq : LinearMap.range (fromRows V₁ V₂).mulVecLin = V) :
    (V₂ * V₁⁻¹) * W * Wᴴ * W * (V₂ * V₁⁻¹) = Wᴴ := by
  rw [← riccatiEquivInvariantSubspace_symm_coe_eq_mul_inv W hV hV_eq]
  exact ((riccatiEquivInvariantSubspace W).symm ⟨V, hV⟩).2

/-- Bundled recovery `(riccatiEquivInvariantSubspace W).symm ⟨V, hV⟩ = ⟨V₂ * V₁⁻¹, ...⟩` from a
spanning basis matrix `fromRows V₁ V₂`. -/
theorem riccatiEquivInvariantSubspace_symm_eq_mul_inv (W : Matrix m n 𝕜)
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V)
    {V₁ : Matrix m m 𝕜} {V₂ : Matrix n m 𝕜}
    (hV_eq : LinearMap.range (fromRows V₁ V₂).mulVecLin = V) :
    (riccatiEquivInvariantSubspace W).symm ⟨V, hV⟩ =
      ⟨V₂ * V₁⁻¹, mul_inv_riccati_of_range_fromRows_eq W hV hV_eq⟩ :=
  Subtype.ext (riccatiEquivInvariantSubspace_symm_coe_eq_mul_inv W hV hV_eq)

/-- The normalized basis matrix `fromRows 1 (V₂ * V₁⁻¹)` spans the same Riccati invariant
subspace `V` as `fromRows V₁ V₂`. -/
theorem range_fromRows_one_mul_inv_eq (W : Matrix m n 𝕜)
    {V : Submodule 𝕜 (m ⊕ n → 𝕜)} (hV : IsRiccatiInvariantSubspace W V)
    {V₁ : Matrix m m 𝕜} {V₂ : Matrix n m 𝕜}
    (hV_eq : LinearMap.range (fromRows V₁ V₂).mulVecLin = V) :
    LinearMap.range (fromRows (1 : Matrix m m 𝕜) (V₂ * V₁⁻¹)).mulVecLin = V := by
  rw [← riccatiEquivInvariantSubspace_symm_coe_eq_mul_inv W hV hV_eq,
    ← riccatiEquivInvariantSubspace_apply_eq_range_fromRows W
      ((riccatiEquivInvariantSubspace W).symm ⟨V, hV⟩)]
  exact congrArg Subtype.val ((riccatiEquivInvariantSubspace W).apply_symm_apply ⟨V, hV⟩)

end FieldBasis

section BasisChange

variable {𝕜 m n : Type*} [CommRing 𝕜] [Fintype m] [DecidableEq m]

/-- Right multiplication of a block basis matrix `fromRows V₁ V₂` by a unit `C : Matrix m m 𝕜`
preserves its column space. -/
theorem range_fromRows_mul_unit_eq (V₁ : Matrix m m 𝕜) (V₂ : Matrix n m 𝕜)
    {C : Matrix m m 𝕜} (hC : IsUnit C) :
    LinearMap.range (fromRows (V₁ * C) (V₂ * C)).mulVecLin =
      LinearMap.range (fromRows V₁ V₂).mulVecLin := by
  rw [← fromRows_mul V₁ V₂ C, mulVecLin_mul, LinearMap.range_comp]
  have hCtop : LinearMap.range C.mulVecLin = ⊤ := by
    rw [LinearMap.range_eq_top, coe_mulVecLin]
    exact mulVec_surjective_iff_isUnit.mpr hC
  rw [hCtop, Submodule.map_top]

/-- Independence of `V₂ * V₁⁻¹` under right multiplication by any unit `C : Matrix m m 𝕜`:
`(V₂ * C) * (V₁ * C)⁻¹ = V₂ * V₁⁻¹`. -/
theorem mul_right_mul_inv_eq (V₁ : Matrix m m 𝕜) (V₂ : Matrix n m 𝕜)
    {C : Matrix m m 𝕜} (hC : IsUnit C) :
    (V₂ * C) * (V₁ * C)⁻¹ = V₂ * V₁⁻¹ := by
  rw [Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc C C⁻¹ V₁⁻¹,
    mul_nonsing_inv C ((isUnit_iff_isUnit_det C).mp hC), Matrix.one_mul]

end BasisChange

end BasisMatrix

/-! ### 5. Concrete Non-Square Witness -/

section Witness

/-- Concrete `2 × 3` complex witness verifying `riccati_iff_riccatiCompanion_mul_fromRows`,
`riccatiEquivInvariantSubspace`, basis-matrix recovery `V₂ * V₁⁻¹`, and invariance under a
non-diagonal invertible change of basis `C`. -/
theorem schur_trick_two_three_witness :
    let W : Matrix (Fin 2) (Fin 3) ℂ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 * Complex.I else 0
    let X : Matrix (Fin 3) (Fin 2) ℂ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then (1 / 2 : ℂ) * Complex.I
        else if i = 2 ∧ j = 1 then 1 else 0
    let V₁ : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 1
        else if i = 0 ∧ j = 1 then 1
        else if i = 1 ∧ j = 0 then 1 else 2
    let V₂ : Matrix (Fin 3) (Fin 2) ℂ := X * V₁
    let C : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 2
        else if i = 0 ∧ j = 1 then Complex.I
        else if i = 1 ∧ j = 0 then 0 else 1
    ∃ (hric : X * W * Wᴴ * W * X = Wᴴ),
      let V : Submodule ℂ (Fin 2 ⊕ Fin 3 → ℂ) :=
        (riccatiEquivInvariantSubspace W ⟨X, hric⟩).1
      (riccatiCompanion W) * fromRows 1 X = fromRows 1 X * (W * Wᴴ * W * X) ∧
        IsRiccatiInvariantSubspace W V ∧
        LinearMap.range (fromRows V₁ V₂).mulVecLin = V ∧
        IsUnit V₁ ∧
        V₂ * V₁⁻¹ = X ∧
        ((riccatiEquivInvariantSubspace W).symm
          (riccatiEquivInvariantSubspace W ⟨X, hric⟩) : Matrix (Fin 3) (Fin 2) ℂ) =
          V₂ * V₁⁻¹ ∧
        IsUnit C ∧
        LinearMap.range (fromRows (V₁ * C) (V₂ * C)).mulVecLin = V ∧
        (V₂ * C) * (V₁ * C)⁻¹ = V₂ * V₁⁻¹ ∧
        X ≠ W.pinv := by
  intro W X V₁ V₂ C
  have hric : X * W * Wᴴ * W * X = Wᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, X, Matrix.mul_apply, conjTranspose_apply, Complex.ext_iff]
  refine ⟨hric, ?_⟩
  intro V
  have hschur : (riccatiCompanion W) * fromRows 1 X = fromRows 1 X * (W * Wᴴ * W * X) :=
    (riccati_iff_riccatiCompanion_mul_fromRows W X).mp hric
  have hV : IsRiccatiInvariantSubspace W V :=
    (riccatiEquivInvariantSubspace W ⟨X, hric⟩).2
  have hV₁_unit : IsUnit V₁ := by
    rw [isUnit_iff_isUnit_det, det_fin_two]
    norm_num [V₁]
  have hC_unit : IsUnit C := by
    rw [isUnit_iff_isUnit_det, det_fin_two]
    simp [C]
  have hrange : LinearMap.range (fromRows V₁ V₂).mulVecLin = V := by
    have hmul : fromRows V₁ V₂ = fromRows (1 : Matrix (Fin 2) (Fin 2) ℂ) X * V₁ := by
      rw [fromRows_mul, Matrix.one_mul]
    have hV₁_top : LinearMap.range V₁.mulVecLin = ⊤ := by
      rw [LinearMap.range_eq_top, coe_mulVecLin]
      exact mulVec_surjective_iff_isUnit.mpr hV₁_unit
    dsimp only [V]
    rw [riccatiEquivInvariantSubspace_apply_eq_range_fromRows, hmul, mulVecLin_mul,
      LinearMap.range_comp, hV₁_top, Submodule.map_top]
  have hV_inv : V₂ * V₁⁻¹ = X := by
    dsimp only [V₂]
    rw [Matrix.mul_assoc, mul_nonsing_inv V₁ ((isUnit_iff_isUnit_det V₁).mp hV₁_unit),
      Matrix.mul_one]
  have hsymm : ((riccatiEquivInvariantSubspace W).symm
      (riccatiEquivInvariantSubspace W ⟨X, hric⟩) : Matrix (Fin 3) (Fin 2) ℂ) = V₂ * V₁⁻¹ := by
    rw [Equiv.symm_apply_apply, hV_inv]
  have hrangeC : LinearMap.range (fromRows (V₁ * C) (V₂ * C)).mulVecLin = V := by
    rw [range_fromRows_mul_unit_eq V₁ V₂ hC_unit, hrange]
  have hC_inv : (V₂ * C) * (V₁ * C)⁻¹ = V₂ * V₁⁻¹ :=
    mul_right_mul_inv_eq V₁ V₂ hC_unit
  have hne_pinv : X ≠ W.pinv := by
    intro heq
    have h21_eq := congrArg (fun M : Matrix (Fin 3) (Fin 2) ℂ ↦ M 2 1) heq
    have hpinv_21 : W.pinv 2 1 = 0 := by
      have hP : IsMoorePenroseInverse W
          (Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then -(1 / 2 : ℂ) * Complex.I else 0) := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ext a b
        · fin_cases a <;> fin_cases b <;> simp [W, Matrix.mul_apply, Complex.ext_iff]
        · fin_cases a <;> fin_cases b <;> simp [W, Matrix.mul_apply, Complex.ext_iff]
        · fin_cases a <;> fin_cases b <;> simp [W, Matrix.mul_apply, conjTranspose_apply]
        · fin_cases a <;> fin_cases b <;> simp [W, Matrix.mul_apply, conjTranspose_apply]
      rw [← hP.eq_pinv]; simp
    simp [X, hpinv_21] at h21_eq
  exact ⟨hschur, hV, hrange, hV₁_unit, hV_inv, hsymm, hC_unit, hrangeC, hC_inv, hne_pinv⟩

end Witness


end Papers.arxiv_2409_09035
