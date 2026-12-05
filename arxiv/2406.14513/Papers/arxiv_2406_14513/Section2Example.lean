module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamín García, Alberto G.
   Raggi-Cárdenas, "On fibered Burnside rings, fiber change maps and cyclic fiber groups",
   arXiv:2406.14513, https://arxiv.org/abs/2406.14513v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14513.Section2Ring
public import TauCeti.Algebra.DirectSum.Internal
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RepresentationTheory.Basic

/-!
# Section 2 (Example 2.1): Monomial Representation Ring $D^{\mathbb{K}}(G)$

Formalization of Example 2.1 of Benjamín García and Alberto G. Raggi-Cárdenas, *On fibered
Burnside rings, fiber change maps and cyclic fiber groups* (`arXiv:2406.14513`, `\S 2`, lines
189–191): finite $G$-line bundles `GLineBundle`, their orbit-stabilizer Burnside class
`GLineBundle.toBurnside`, the monomial representation ring `MonomialRepRing`, and the canonical
ring isomorphism `monomialRepRingEquiv : MonomialRepRing K G ≃+* FiberedBurnsideRing G Kˣ`
($D^{\mathbb{K}}(G) \cong B^{\mathbb{K}^\times}(G)$).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise BigOperators TensorProduct DirectSum

universe u v w w₁ w₂ w₃

namespace Papers.arxiv_2406_14513

open RepresentationTheory

/-! ### 1. Finite $G$-Line Bundles and Equivariant Equivalence -/

/-- A finite $G$-line bundle: finite-dimensional $\mathbb{K}G$-module $M$ with a finite
$G$-invariant set $\mathcal{L}$ of $1$-dimensional subspaces decomposing $M = \bigoplus L$. -/
structure GLineBundle (K : Type u) (G : Type v) [Field K] [Group G] :
    Type (max u v (w + 1)) where
  /-- Underlying finite-dimensional $\mathbb{K}$-vector space $M$. -/
  carrier : Type w
  /-- Additive commutative group structure on `carrier`. -/
  [addCommGroup : AddCommGroup carrier]
  /-- $\mathbb{K}$-vector space structure on `carrier`. -/
  [module : Module K carrier]
  [finite : Module.Finite K carrier]
  /-- Linear action of $G$ on `carrier`. -/
  rep : Representation K G carrier
  /-- Finite $G$-invariant set $\mathcal{L}$ of $1$-dimensional subspaces of `carrier`. -/
  lines : Finset (Submodule K carrier)
  finrank_line : ∀ L ∈ lines, Module.finrank K L = 1
  closed_action : ∀ (g : G) {L : Submodule K carrier}, L ∈ lines → L.map (rep g) ∈ lines
  isInternal : DirectSum.IsInternal (fun L : ↥lines ↦ L.1)

attribute [scoped instance] GLineBundle.addCommGroup GLineBundle.module GLineBundle.finite

namespace GLineBundle
section Basic
variable {K : Type u} {G : Type v} [Field K] [Group G]

/-- The permutation action of $G$ on the finite set of lines $\mathcal{L}$. -/
instance instMulActionLines (X : GLineBundle.{u, v, w} K G) : MulAction G ↥X.lines where
  smul g L := ⟨L.1.map (X.rep g), X.closed_action g L.2⟩
  one_smul L := Subtype.ext (by
    change L.1.map (X.rep 1) = L.1; rw [map_one]; exact Submodule.map_id L.1)
  mul_smul g₁ g₂ L := Subtype.ext (by
    change L.1.map (X.rep (g₁ * g₂)) = (L.1.map (X.rep g₂)).map (X.rep g₁)
    rw [map_mul]; exact Submodule.map_comp (X.rep g₂) (X.rep g₁) L.1)

/-- Action formula on `↥X.lines`: `(g • L).1 = L.1.map (X.rep g)`. -/
@[simp, grind =] lemma smul_line_coe (X : GLineBundle.{u, v, w} K G) (g : G) (L : ↥X.lines) :
    ((g • L : ↥X.lines) : Submodule K X.carrier) = L.1.map (X.rep g) := rfl

private lemma submodule_map_symm_map {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) (M : Submodule K W) :
    (M.map e.symm.toLinearMap).map e.toLinearMap = M := by
  ext y; simp only [Submodule.mem_map]
  exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
    fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
private lemma submodule_map_map_symm {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) (L : Submodule K V) :
    (L.map e.toLinearMap).map e.symm.toLinearMap = L := submodule_map_symm_map e.symm L

/-- Equivariant isomorphism of finite $G$-line bundles matching their sets of lines. -/
def IsEquiv (X : GLineBundle.{u, v, w₁} K G) (Y : GLineBundle.{u, v, w₂} K G) : Prop :=
  ∃ e : X.carrier ≃ₗ[K] Y.carrier,
    (∀ (g : G) (v : X.carrier), e (X.rep g v) = Y.rep g (e v)) ∧
      ∀ L : Submodule K X.carrier, L ∈ X.lines ↔ L.map e.toLinearMap ∈ Y.lines
/-- Unfolding lemma for `GLineBundle.IsEquiv`. -/
lemma isEquiv_def (X : GLineBundle.{u, v, w₁} K G) (Y : GLineBundle.{u, v, w₂} K G) :
    X.IsEquiv Y = ∃ e : X.carrier ≃ₗ[K] Y.carrier,
      (∀ (g : G) (v : X.carrier), e (X.rep g v) = Y.rep g (e v)) ∧
        ∀ L : Submodule K X.carrier, L ∈ X.lines ↔ L.map e.toLinearMap ∈ Y.lines := rfl
/-- Equivariant equivalence of finite $G$-line bundles is reflexive. -/
lemma IsEquiv.refl (X : GLineBundle.{u, v, w} K G) : X.IsEquiv X :=
  ⟨LinearEquiv.refl K X.carrier, fun _ _ ↦ rfl, fun L ↦ by simp⟩
/-- Equivariant equivalence of finite $G$-line bundles is symmetric. -/
lemma IsEquiv.symm {X : GLineBundle.{u, v, w₁} K G} {Y : GLineBundle.{u, v, w₂} K G}
    (h : X.IsEquiv Y) : Y.IsEquiv X := by
  obtain ⟨e, he_rep, he_lines⟩ := h
  exact ⟨e.symm, fun g w ↦ e.injective (by rw [e.apply_symm_apply, he_rep, e.apply_symm_apply]),
    fun M ↦ by rw [he_lines, submodule_map_symm_map]⟩
/-- Equivariant equivalence of finite $G$-line bundles is transitive. -/
lemma IsEquiv.trans {X : GLineBundle.{u, v, w₁} K G} {Y : GLineBundle.{u, v, w₂} K G}
    {Z : GLineBundle.{u, v, w₃} K G} (h₁ : X.IsEquiv Y) (h₂ : Y.IsEquiv Z) : X.IsEquiv Z := by
  obtain ⟨e₁, hrep₁, hlines₁⟩ := h₁; obtain ⟨e₂, hrep₂, hlines₂⟩ := h₂
  exact ⟨e₁.trans e₂, fun g v ↦ by simp [hrep₁, hrep₂], fun L ↦ by
    rw [hlines₁, hlines₂]; exact Iff.of_eq (congrArg (· ∈ Z.lines)
      (Submodule.map_comp e₁.toLinearMap e₂.toLinearMap L).symm)⟩
end Basic

/-! ### 2. One-Dimensional Line Generators and Orbit-Stabilizer Subcharacters -/

section OrbitStabilizer
variable {K : Type u} {G : Type v} [Field K] [Group G]

private lemma span_singleton_eq_top_of_finrank_one {V : Type*} [AddCommGroup V] [Module K V]
    [Module.Finite K V] (hdim : Module.finrank K V = 1) {v : V} (hv : v ≠ 0) :
    Submodule.span K ({v} : Set V) = ⊤ :=
  Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv).trans hdim.symm)
lemma exists_nonzero_in_line (X : GLineBundle.{u, v, w} K G) (L : ↥X.lines) : ∃ v : L.1, v ≠ 0 :=
  let _ : Nontrivial L.1 := Module.finrank_pos_iff.mp (X.finrank_line L.1 L.2 ▸ Nat.one_pos)
  exists_ne (0 : L.1)

/-- A chosen nonzero generator $v_L \in L \setminus \{0\}$ of a line $L \in \mathcal{L}$. -/
noncomputable def lineGen {X : GLineBundle.{u, v, w} K G} (L : ↥X.lines) : L.1 :=
  Classical.choose (exists_nonzero_in_line X L)

/-- The chosen generator `lineGen L` is nonzero. -/
lemma lineGen_ne_zero {X : GLineBundle.{u, v, w} K G} (L : ↥X.lines) : lineGen L ≠ 0 :=
  Classical.choose_spec (exists_nonzero_in_line X L)

/-- Every vector in $L \in \mathcal{L}$ is a scalar multiple of `lineGen L`. -/
lemma exists_smul_lineGen {X : GLineBundle.{u, v, w} K G} (L : ↥X.lines) (v : L.1) :
    ∃ c : K, c • lineGen L = v :=
  Submodule.mem_span_singleton.mp ((span_singleton_eq_top_of_finrank_one
    (X.finrank_line L.1 L.2) (lineGen_ne_zero L)).symm ▸ Submodule.mem_top)

/-- Unit-indexed basis of a $1$-dimensional line $L \in \mathcal{L}$ given by `lineGen L`. -/
noncomputable def lineUnitBasis {X : GLineBundle.{u, v, w} K G} (L : ↥X.lines) :
    Module.Basis Unit K L.1 :=
  Module.Basis.mk (v := fun _ : Unit ↦ lineGen L)
    (linearIndependent_unique_iff.mpr (lineGen_ne_zero L))
    (by rw [Set.range_unique]; exact (span_singleton_eq_top_of_finrank_one
          (X.finrank_line L.1 L.2) (lineGen_ne_zero L)).ge)

/-- Collected $\mathbb{K}$-basis of $X.\mathrm{carrier}$ indexed by `↥X.lines`. -/
noncomputable def basis (X : GLineBundle.{u, v, w} K G) : Module.Basis ↥X.lines K X.carrier :=
  (X.isInternal.collectedBasis (fun L : ↥X.lines ↦ lineUnitBasis L)).reindex
    ((Equiv.sigmaEquivProd ↥X.lines Unit).trans (Equiv.prodPUnit ↥X.lines))

/-- Evaluating `X.basis L` yields `(lineGen L).1`. -/
@[simp] lemma basis_apply (X : GLineBundle.{u, v, w} K G) (L : ↥X.lines) :
    X.basis L = (lineGen L).1 := by simp [basis, lineUnitBasis]; rfl

/-- The stabilizer subgroup $G_L = \{g \in G \mid \rho(g)(L) = L\} \le G$ of a line $L$. -/
def lineSubgroup {X : GLineBundle.{u, v, w} K G} (L : ↥X.lines) : Subgroup G :=
  MulAction.stabilizer G L

/-- Unfolding lemma for `GLineBundle.lineSubgroup`. -/
lemma lineSubgroup_def {X : GLineBundle.{u, v, w} K G} (L : ↥X.lines) :
    lineSubgroup L = MulAction.stabilizer G L := rfl

/-- Membership characterization for `GLineBundle.lineSubgroup`. -/
@[simp, grind =]
lemma mem_lineSubgroup_iff {X : GLineBundle.{u, v, w} K G} {L : ↥X.lines} {g : G} :
    g ∈ lineSubgroup L ↔ L.1.map (X.rep g) = L.1 := by
  simp [lineSubgroup, MulAction.mem_stabilizer_iff, Subtype.ext_iff]

lemma exists_lineScalar {X : GLineBundle.{u, v, w} K G} (L : ↥X.lines) (h : lineSubgroup L) :
    ∃ c : K, X.rep h.1 (lineGen L).1 = c • (lineGen L).1 := by
  have hm : X.rep h.1 (lineGen L).1 ∈ L.1 := by
    have h1 := Submodule.mem_map_of_mem (f := X.rep h.1) (lineGen L).2
    rwa [mem_lineSubgroup_iff.mp h.2] at h1
  obtain ⟨c, hc⟩ := exists_smul_lineGen L ⟨X.rep h.1 (lineGen L).1, hm⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- The scalar eigenvalue $\lambda_L(h) \in \mathbb{K}$ for $h \in G_L$. -/
noncomputable def lineScalar {X : GLineBundle.{u, v, w} K G} (L : ↥X.lines)
    (h : lineSubgroup L) : K := Classical.choose (exists_lineScalar L h)

lemma lineScalar_gen {X : GLineBundle.{u, v, w} K G} (L : ↥X.lines) (h : lineSubgroup L) :
    X.rep h.1 (lineGen L).1 = lineScalar L h • (lineGen L).1 :=
  Classical.choose_spec (exists_lineScalar L h)
lemma lineScalar_apply {X : GLineBundle.{u, v, w} K G} (L : ↥X.lines)
    (h : lineSubgroup L) (v : L.1) : X.rep h.1 v.1 = lineScalar L h • v.1 := by
  obtain ⟨a, rfl⟩ := exists_smul_lineGen L v
  change X.rep h.1 (a • (lineGen L).1) = lineScalar L h • (a • (lineGen L).1)
  rw [map_smul, lineScalar_gen, smul_comm]
lemma lineScalar_unique {X : GLineBundle.{u, v, w} K G} (L : ↥X.lines) (h : lineSubgroup L)
    {v : L.1} (hv : v ≠ 0) {c : K} (hc : X.rep h.1 v.1 = c • v.1) : lineScalar L h = c :=
  smul_left_injective K (Subtype.coe_ne_coe.mpr hv) ((lineScalar_apply L h v).symm.trans hc)
lemma lineScalar_isUnit {X : GLineBundle.{u, v, w} K G} (L : ↥X.lines) (h : lineSubgroup L) :
    IsUnit (lineScalar L h) := by
  refine IsUnit.of_mul_eq_one (lineScalar L h⁻¹) ?_
  have hm : lineScalar L (h * h⁻¹) = lineScalar L h * lineScalar L h⁻¹ := by
    refine lineScalar_unique L (h * h⁻¹) (lineGen_ne_zero L) ?_
    change X.rep (h.1 * h⁻¹.1) (lineGen L).1 = _
    rw [map_mul, mul_apply_eq_comp, lineScalar_gen L h⁻¹, map_smul, lineScalar_gen L h,
      smul_comm, mul_smul]
  rw [← hm, mul_inv_cancel]; exact lineScalar_unique L 1 (lineGen_ne_zero L) (by simp)

/-- Eigencharacter $\phi_L : G_L \to^* \mathbb{K}^\times$ on a stabilized line $L$. -/
noncomputable def lineHom {X : GLineBundle.{u, v, w} K G} (L : ↥X.lines) :
    lineSubgroup L →* Kˣ where
  toFun h := (lineScalar_isUnit L h).unit
  map_one' := Units.ext (lineScalar_unique L 1 (lineGen_ne_zero L) (by simp))
  map_mul' h₁ h₂ := Units.ext (lineScalar_unique L (h₁ * h₂) (lineGen_ne_zero L) (by
    change X.rep (h₁.1 * h₂.1) (lineGen L).1 = _
    rw [map_mul, mul_apply_eq_comp, lineScalar_gen L h₂, map_smul, lineScalar_gen L h₁,
      smul_comm, Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec, mul_smul]))

/-- Eigenvalue characterization: $\rho(h)(v) = \phi_L(h) \cdot v$ for $h \in G_L, v \in L$. -/
lemma lineHom_spec {X : GLineBundle.{u, v, w} K G} (L : ↥X.lines)
    (h : lineSubgroup L) (v : L.1) : X.rep h.1 v.1 = (lineHom L h : K) • v.1 :=
  lineScalar_apply L h v

/-- Uniqueness of the eigencharacter value $\phi_L(h)$ on any nonzero vector $v \in L$. -/
lemma lineHom_unique {X : GLineBundle.{u, v, w} K G} (L : ↥X.lines) (h : lineSubgroup L)
    {v : L.1} (hv : v ≠ 0) {c : Kˣ} (hc : X.rep h.1 v.1 = (c : K) • v.1) : lineHom L h = c :=
  Units.ext (lineScalar_unique L h hv hc)

/-- The subcharacter $(G_L, \phi_L) \in \mathcal{M}_G^{\mathbb{K}^\times}$ of a line $L$. -/
noncomputable def lineSubcharacter {X : GLineBundle.{u, v, w} K G} (L : ↥X.lines) :
    Subcharacter G Kˣ := ⟨lineSubgroup L, lineHom L⟩

/-- Unfolding lemma for `GLineBundle.lineSubcharacter`. -/
lemma lineSubcharacter_def {X : GLineBundle.{u, v, w} K G} (L : ↥X.lines) :
    lineSubcharacter L = ⟨lineSubgroup L, lineHom L⟩ := rfl

private lemma map_lineGen_ne_zero {X : GLineBundle.{u, v, w} K G} {V : Type*} [AddCommGroup V]
    [Module K V] (f : X.carrier →ₗ[K] V) (hf : Function.Injective f) (L : ↥X.lines) :
    (⟨f (lineGen L).1, Submodule.mem_map_of_mem (lineGen L).2⟩ : L.1.map f) ≠ 0 :=
  fun h0 ↦ lineGen_ne_zero L (Subtype.ext (hf ((congrArg Subtype.val h0).trans (map_zero f).symm)))

/-- Acting by $g \in G$ conjugates `lineSubcharacter L` by $g$. -/
lemma lineSubcharacter_smul {X : GLineBundle.{u, v, w} K G} (g : G) (L : ↥X.lines) :
    lineSubcharacter (g • L) = g • lineSubcharacter L := by
  have hsub : lineSubgroup (g • L) = MulAut.conj g • lineSubgroup L := by
    rw [lineSubgroup_def, lineSubgroup_def, MulAction.stabilizer_smul_eq]
  refine Subcharacter.ext hsub fun x hx1 hx2 ↦ ?_
  have hx' : g⁻¹ * x * g ∈ lineSubgroup L := by
    rw [Subcharacter.smul_subgroup, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx2
    have hsymm : (MulEquiv.symm (MulAut.conj g)) x = g⁻¹ * x * g :=
      (MulAut.conj g).injective (by simp [MulAut.conj_apply, mul_assoc])
    rwa [MulAut.smul_def, MulAut.inv_def, hsymm] at hx2
  rw [Subcharacter.smul_hom_apply]
  refine lineHom_unique (g • L) ⟨x, hx1⟩
    (map_lineGen_ne_zero (X.rep g) (Representation.apply_bijective X.rep g).injective L) ?_
  change X.rep x (X.rep g (lineGen L).1) =
    (lineHom L ⟨g⁻¹ * x * g, hx'⟩ : K) • X.rep g (lineGen L).1
  rw [← mul_apply_eq_comp, ← map_mul, show x * g = g * (g⁻¹ * x * g) by group, map_mul,
    mul_apply_eq_comp, lineHom_spec L ⟨_, hx'⟩ (lineGen L), map_smul]

/-- Subcharacter orbit $[G_O, \phi_O]_G \in G \backslash \mathcal{M}_G^{\mathbb{K}^\times}$. -/
noncomputable def orbitSubcharacter {X : GLineBundle.{u, v, w} K G}
    (O : MulAction.orbitRel.Quotient G ↥X.lines) : SubcharacterOrbit G Kˣ :=
  Quotient.lift (s := MulAction.orbitRel G ↥X.lines)
    (fun L : ↥X.lines ↦ SubcharacterOrbit.mk (lineSubcharacter L))
    (fun _ _ ⟨g, hg⟩ ↦ by rw [← hg, lineSubcharacter_smul, SubcharacterOrbit.conj_smul_mk]) O

/-- Evaluating `GLineBundle.orbitSubcharacter` on the orbit of $L \in \mathcal{L}$. -/
@[simp, grind =]
lemma orbitSubcharacter_mk {X : GLineBundle.{u, v, w} K G} (L : ↥X.lines) :
    orbitSubcharacter (Quotient.mk (MulAction.orbitRel G ↥X.lines) L) =
      SubcharacterOrbit.mk (lineSubcharacter L) := rfl

/-- Canonical `Fintype` instance on the finite set of $G$-orbits $G \backslash \mathcal{L}$. -/
@[instance_reducible]
noncomputable def orbitFintype (X : GLineBundle.{u, v, w} K G) :
    Fintype (MulAction.orbitRel.Quotient G ↥X.lines) := by
  classical
  let _ := Quotient.finite (MulAction.orbitRel G ↥X.lines); exact Fintype.ofFinite _

/-- Burnside class $[X] = \sum_{O} [G_O, \phi_O]_G \in B^{\mathbb{K}^\times}(G)$. -/
noncomputable def toBurnside (X : GLineBundle.{u, v, w} K G) : FiberedBurnsideRing G Kˣ :=
  let _ := orbitFintype X
  ∑ O : MulAction.orbitRel.Quotient G ↥X.lines, FiberedBurnsideAlgebra.basis (orbitSubcharacter O)

/-- Unfolding lemma for `GLineBundle.toBurnside`. -/
lemma toBurnside_def (X : GLineBundle.{u, v, w} K G) :
    X.toBurnside = let _ := orbitFintype X
      ∑ O : MulAction.orbitRel.Quotient G ↥X.lines,
        FiberedBurnsideAlgebra.basis (orbitSubcharacter O) := rfl

private noncomputable def orbitQuotientCongr {α β : Type*} [MulAction G α] [MulAction G β]
    (e : α ≃ β) (he : ∀ (g : G) (a : α), e (g • a) = g • e a) :
    MulAction.orbitRel.Quotient G α ≃ MulAction.orbitRel.Quotient G β where
  toFun := Quotient.map' e fun _ _ ⟨g, hg⟩ ↦
    ⟨g, by change g • e _ = e _; rw [← he]; exact congrArg e hg⟩
  invFun := Quotient.map' e.symm fun _ _ ⟨g, hg⟩ ↦
    ⟨g, by
      change g • e.symm _ = e.symm _; apply e.injective
      rw [he, e.apply_symm_apply, e.apply_symm_apply]; exact hg⟩
  left_inv q := Quotient.inductionOn q fun a ↦ congrArg (Quotient.mk _) (e.symm_apply_apply a)
  right_inv q := Quotient.inductionOn q fun b ↦ congrArg (Quotient.mk _) (e.apply_symm_apply b)
/-- Equivariantly isomorphic finite $G$-line bundles have equal Burnside classes. -/
theorem toBurnside_congr {X : GLineBundle.{u, v, w₁} K G} {Y : GLineBundle.{u, v, w₂} K G}
    (h : X.IsEquiv Y) : X.toBurnside = Y.toBurnside := by
  obtain ⟨e, he_rep, he_lines⟩ := h
  let eL : ↥X.lines ≃ ↥Y.lines :=
    { toFun := fun L ↦ ⟨L.1.map e.toLinearMap, (he_lines L.1).mp L.2⟩
      invFun := fun M ↦ ⟨M.1.map e.symm.toLinearMap,
        by rw [he_lines, submodule_map_symm_map]; exact M.2⟩
      left_inv := fun L ↦ Subtype.ext (submodule_map_map_symm e L.1)
      right_inv := fun M ↦ Subtype.ext (submodule_map_symm_map e M.1) }
  have heL_smul : ∀ (g : G) (L : ↥X.lines), eL (g • L) = g • eL L := fun g L ↦ by
    apply Subtype.ext; ext y; simp only [eL, smul_line_coe, Submodule.mem_map]
    exact ⟨by rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨e v, ⟨v, hv, rfl⟩, (he_rep g v).symm⟩,
      by rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨X.rep g v, ⟨v, hv, rfl⟩, he_rep g v⟩⟩
  have hsub_eq : ∀ L : ↥X.lines, lineSubcharacter (eL L) = lineSubcharacter L := fun L ↦ by
    have hstab : lineSubgroup (eL L) = lineSubgroup L := by
      ext g; rw [lineSubgroup_def, lineSubgroup_def, MulAction.mem_stabilizer_iff,
        MulAction.mem_stabilizer_iff, ← heL_smul, eL.apply_eq_iff_eq]
    refine Subcharacter.ext hstab fun x hx1 hx2 ↦ lineHom_unique _ ⟨x, hx1⟩
      (map_lineGen_ne_zero e.toLinearMap e.injective L) ?_
    change Y.rep x (e (lineGen L).1) = (lineHom L ⟨x, hx2⟩ : K) • e (lineGen L).1
    rw [← he_rep, lineHom_spec L ⟨x, hx2⟩ (lineGen L), map_smul]
  let _ := orbitFintype X; let _ := orbitFintype Y
  let qe := orbitQuotientCongr eL heL_smul
  rw [toBurnside_def, toBurnside_def]
  refine Fintype.sum_equiv qe
    (fun O ↦ FiberedBurnsideAlgebra.basis (R := ℤ) (A := Kˣ) (orbitSubcharacter O))
    (fun O ↦ FiberedBurnsideAlgebra.basis (R := ℤ) (A := Kˣ) (orbitSubcharacter O))
    fun O ↦ Quotient.inductionOn O fun L ↦ ?_
  change _ = FiberedBurnsideAlgebra.basis (R := ℤ) (A := Kˣ)
    (orbitSubcharacter (Quotient.mk _ (eL L)))
  rw [orbitSubcharacter_mk, orbitSubcharacter_mk, hsub_eq]

end OrbitStabilizer

/-! ### 3. Constructors and Functoriality of `GLineBundle.toBurnside` -/

section Constructors

variable {K : Type u} {G : Type v} [Field K] [Group G]

/-- Any $\mathbb{K}$-basis induces an internal direct sum decomposition into coordinate lines. -/
lemma isInternal_span_basis {ι M : Type*} [DecidableEq ι] [AddCommGroup M] [Module K M]
    (b : Module.Basis ι K M) :
    DirectSum.IsInternal (fun i : ι ↦ Submodule.span K ({b i} : Set M)) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    b.linearIndependent.iSupIndep_span_singleton ?_
  rw [Submodule.iSup_span, show (⋃ i : ι, ({b i} : Set M)) = Set.range b by ext x; simp [eq_comm],
    b.span_eq]

private lemma span_singleton_map {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (v : V) :
    (Submodule.span K ({v} : Set V)).map f = Submodule.span K ({f v} : Set W) := by
  rw [Submodule.map_span, Set.image_singleton]

private lemma line_eq_span_lineGen {X : GLineBundle.{u, v, w} K G} (L : ↥X.lines) :
    Submodule.span K ({(lineGen L).1} : Set X.carrier) = L.1 := by
  have h1 := span_singleton_eq_top_of_finrank_one (X.finrank_line L.1 L.2) (lineGen_ne_zero L)
  have h2 : Submodule.span K ({(lineGen L).1} : Set X.carrier) =
      (Submodule.span K ({lineGen L} : Set L.1)).map L.1.subtype := by rw [span_singleton_map]; rfl
  rw [h2, h1, Submodule.map_subtype_top]

variable (K G) in
/-- The zero-dimensional finite $G$-line bundle with empty line set $\mathcal{L} = \emptyset$. -/
def empty : GLineBundle.{u, v, w} K G where
  carrier := PUnit.{w + 1}; rep := 1; lines := ∅
  finrank_line _ h := absurd h (Finset.notMem_empty _)
  closed_action _ _ h := absurd h (Finset.notMem_empty _)
  isInternal := by
    convert (isInternal_span_basis (Module.Basis.empty (R := K) (M := PUnit.{w + 1}))).comp_equiv
      (Equiv.equivOfIsEmpty ↥(∅ : Finset (Submodule K PUnit.{w + 1})) PEmpty.{1}) using 1
    funext L; exact absurd L.2 (Finset.notMem_empty _)

/-- The Burnside class of the empty $G$-line bundle is $0$. -/
@[simp, grind =] theorem toBurnside_empty : (empty.{u, v, w} K G).toBurnside = 0 := by
  let _ := orbitFintype (empty.{u, v, w} K G)
  have _ : IsEmpty (MulAction.orbitRel.Quotient G ↥(empty.{u, v, w} K G).lines) :=
    ⟨fun q ↦ Quotient.inductionOn q fun L ↦ Finset.notMem_empty L.1 L.2⟩
  exact (toBurnside_def _).trans (Fintype.sum_empty _)

variable (K G) in
/-- Trivial $1$-dimensional $G$-line bundle $\mathbb{K}$ with $\mathcal{L} = \{\top\}$. -/
def unit : GLineBundle.{u, v, u} K G where
  carrier := K; rep := 1; lines := {⊤}
  finrank_line L hL := by rw [Finset.mem_singleton.mp hL, finrank_top, Module.finrank_self]
  closed_action g L hL := by
    rw [Finset.mem_singleton.mp hL, Finset.mem_singleton]; exact Submodule.map_id ⊤
  isInternal := by
    let b := Module.Basis.singleton Unit K
    let e : ↥({⊤} : Finset (Submodule K K)) ≃ Unit :=
      ⟨fun _ ↦ (), fun _ ↦ ⟨⊤, Finset.mem_singleton_self ⊤⟩,
        fun ⟨_, hL⟩ ↦ Subtype.ext (Finset.mem_singleton.mp hL).symm, fun () ↦ rfl⟩
    convert (isInternal_span_basis b).comp_equiv e using 1
    funext L; exact (Finset.mem_singleton.mp L.2).trans (by simp [b])

/-- The Burnside class of the trivial $1$-dimensional $G$-line bundle is $1 = [G, 1]_G$. -/
@[simp, grind =] theorem toBurnside_unit : (unit K G).toBurnside = 1 := by
  let L₀ : ↥(unit K G).lines := ⟨(⊤ : Submodule K K), Finset.mem_singleton_self _⟩
  let q₀ : MulAction.orbitRel.Quotient G ↥(unit K G).lines := Quotient.mk _ L₀
  have _ : Unique (MulAction.orbitRel.Quotient G ↥(unit K G).lines) := ⟨⟨q₀⟩, fun q ↦
    Quotient.inductionOn q fun L ↦
      congrArg (Quotient.mk _) (Subtype.ext (Finset.mem_singleton.mp L.2))⟩
  let _ := orbitFintype (unit K G)
  rw [toBurnside_def, Fintype.sum_unique, Subsingleton.elim default q₀,
    orbitSubcharacter_mk, FiberedBurnsideAlgebra.one_def]
  refine congrArg (fun p' ↦ FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk p'))
    (Subcharacter.ext (p := lineSubcharacter L₀) (q := ⟨⊤, 1⟩) ?_ fun x hx1 _ ↦ ?_)
  · ext g; rw [lineSubcharacter_def, mem_lineSubgroup_iff]
    change (⊤ : Submodule K K).map LinearMap.id = ⊤ ↔ g ∈ (⊤ : Subgroup G); simp
  · refine lineHom_unique L₀ ⟨x, hx1⟩ (lineGen_ne_zero L₀) ?_
    change (lineGen L₀).1 = (1 : K) • (lineGen L₀).1; rw [one_smul]

private lemma sum_lines_disjoint {X : GLineBundle.{u, v, w₁} K G}
    {Y : GLineBundle.{u, v, w₂} K G} (L : ↥X.lines) (M : ↥Y.lines) :
    L.1.map (LinearMap.inl K X.carrier Y.carrier) ≠
      M.1.map (LinearMap.inr K X.carrier Y.carrier) := fun heq ↦ by
  obtain ⟨_, _, hy⟩ := Submodule.mem_map.mp
    (heq ▸ Submodule.mem_map_of_mem (f := LinearMap.inl K X.carrier Y.carrier) (lineGen L).2)
  exact lineGen_ne_zero L (Subtype.ext (Prod.mk.inj hy).1.symm)

/-- Embedded fiber lines $\{L \times 0 \mid L \in \mathcal{L}_X\} \cup \{0 \times M\}$. -/
noncomputable def sumLines (X : GLineBundle.{u, v, w₁} K G) (Y : GLineBundle.{u, v, w₂} K G) :
    Finset (Submodule K (X.carrier × Y.carrier)) := by
  classical
  exact X.lines.image (Submodule.map (LinearMap.inl K X.carrier Y.carrier)) ∪
    Y.lines.image (Submodule.map (LinearMap.inr K X.carrier Y.carrier))

private noncomputable def sumLinesEquivAux (X : GLineBundle.{u, v, w₁} K G)
    (Y : GLineBundle.{u, v, w₂} K G) : ↥X.lines ⊕ ↥Y.lines ≃ ↥(sumLines X Y) := by
  classical
  exact Equiv.ofBijective
    (Sum.elim
      (fun L ↦ ⟨L.1.map (LinearMap.inl K X.carrier Y.carrier),
        Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨L.1, L.2, rfl⟩))⟩)
      (fun M ↦ ⟨M.1.map (LinearMap.inr K X.carrier Y.carrier),
        Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨M.1, M.2, rfl⟩))⟩))
    ⟨by rintro (L₁ | M₁) (L₂ | M₂) h
        · exact congrArg Sum.inl (Subtype.ext
            (Submodule.map_injective_of_injective LinearMap.inl_injective (congrArg Subtype.val h)))
        · exact absurd (congrArg Subtype.val h) (sum_lines_disjoint L₁ M₂)
        · exact absurd (congrArg Subtype.val h).symm (sum_lines_disjoint L₂ M₁)
        · exact congrArg Sum.inr (Subtype.ext (Submodule.map_injective_of_injective
            LinearMap.inr_injective (congrArg Subtype.val h))),
     by rintro ⟨N, hN⟩; rcases Finset.mem_union.mp hN with hL | hM
        · obtain ⟨L, hL', rfl⟩ := Finset.mem_image.mp hL; exact ⟨Sum.inl ⟨L, hL'⟩, rfl⟩
        · obtain ⟨M, hM', rfl⟩ := Finset.mem_image.mp hM; exact ⟨Sum.inr ⟨M, hM'⟩, rfl⟩⟩

/-- Direct sum $X \oplus Y$ of two finite $G$-line bundles on $X \times Y$. -/
noncomputable def sum (X : GLineBundle.{u, v, w₁} K G) (Y : GLineBundle.{u, v, w₂} K G) :
    GLineBundle.{u, v, max w₁ w₂} K G where
  carrier := X.carrier × Y.carrier
  rep := { toFun := fun g ↦ (X.rep g).prodMap (Y.rep g),
           map_one' := by ext <;> simp, map_mul' := fun _ _ ↦ by ext <;> simp }
  lines := sumLines X Y
  finrank_line N hN := by
    rcases Finset.mem_union.mp hN with hL | hM
    · obtain ⟨L, hL', rfl⟩ := Finset.mem_image.mp hL
      exact (Submodule.equivMapOfInjective _ LinearMap.inl_injective L).finrank_eq.symm.trans
        (X.finrank_line L hL')
    · obtain ⟨M, hM', rfl⟩ := Finset.mem_image.mp hM
      exact (Submodule.equivMapOfInjective _ LinearMap.inr_injective M).finrank_eq.symm.trans
        (Y.finrank_line M hM')
  closed_action g N hN := by
    refine Finset.mem_union.mpr ?_; rcases Finset.mem_union.mp hN with hL | hM
    · obtain ⟨L, hL', rfl⟩ := Finset.mem_image.mp hL
      exact Or.inl (Finset.mem_image.mpr ⟨L.map (X.rep g), X.closed_action g hL',
        by rw [← Submodule.map_comp, ← Submodule.map_comp]; congr 1; ext x <;> simp⟩)
    · obtain ⟨M, hM', rfl⟩ := Finset.mem_image.mp hM
      exact Or.inr (Finset.mem_image.mpr ⟨M.map (Y.rep g), Y.closed_action g hM',
        by rw [← Submodule.map_comp, ← Submodule.map_comp]; congr 1; ext x <;> simp⟩)
  isInternal := by
    classical
    let b := X.basis.prod Y.basis; let e := sumLinesEquivAux X Y
    convert (isInternal_span_basis b).comp_equiv e.symm using 1
    funext s; dsimp only [Function.comp_apply]
    have heq : (e (e.symm s)).1 = s.1 := congrArg Subtype.val (e.apply_symm_apply s)
    rcases hs : e.symm s with L | M
    · rw [show b (Sum.inl L) = LinearMap.inl K X.carrier Y.carrier (X.basis L) by simp [b],
        basis_apply, ← span_singleton_map, line_eq_span_lineGen L, ← heq, hs]; rfl
    · rw [show b (Sum.inr M) = LinearMap.inr K X.carrier Y.carrier (Y.basis M) by simp [b],
        basis_apply, ← span_singleton_map, line_eq_span_lineGen M, ← heq, hs]; rfl

/-- The Burnside class of a direct sum $X \oplus Y$ is $[X] + [Y]$. -/
@[simp, grind =]
theorem toBurnside_sum (X : GLineBundle.{u, v, w₁} K G) (Y : GLineBundle.{u, v, w₂} K G) :
    (X.sum Y).toBurnside = X.toBurnside + Y.toBurnside := by
  classical
  let eL : ↥X.lines ⊕ ↥Y.lines ≃ ↥(X.sum Y).lines := sumLinesEquivAux X Y
  have heL_smul : ∀ (g : G) (s : ↥X.lines ⊕ ↥Y.lines), eL (g • s) = g • eL s := by
    rintro g (L | M) <;> apply Subtype.ext <;>
      [change (L.1.map (X.rep g)).map (LinearMap.inl K X.carrier Y.carrier) =
        (L.1.map (LinearMap.inl K X.carrier Y.carrier)).map ((X.rep g).prodMap (Y.rep g));
       change (M.1.map (Y.rep g)).map (LinearMap.inr K X.carrier Y.carrier) =
        (M.1.map (LinearMap.inr K X.carrier Y.carrier)).map ((X.rep g).prodMap (Y.rep g))] <;>
      (rw [← Submodule.map_comp, ← Submodule.map_comp]; congr 1; ext x <;> simp)
  have hsub_eq : ∀ s : ↥X.lines ⊕ ↥Y.lines,
      lineSubcharacter (eL s) = Sum.elim lineSubcharacter lineSubcharacter s := by
    have hstab : ∀ s, lineSubgroup (eL s) = MulAction.stabilizer G s := fun s ↦ by
      ext g; rw [lineSubgroup_def, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
        ← heL_smul, eL.apply_eq_iff_eq]
    rintro (L | M)
    · refine Subcharacter.ext ((hstab (Sum.inl L)).trans (Subgroup.ext fun g ↦ by
          rw [MulAction.mem_stabilizer_iff, Sum.smul_inl, Sum.inl.injEq, Sum.elim_inl]
          exact MulAction.mem_stabilizer_iff.symm))
        fun x hx1 hx2 ↦ lineHom_unique _ ⟨x, hx1⟩
          (map_lineGen_ne_zero _ LinearMap.inl_injective L)
          (Prod.ext (lineHom_spec L ⟨x, hx2⟩ (lineGen L))
            (by change Y.rep x 0 = (lineHom L ⟨x, hx2⟩ : K) • (0 : Y.carrier); simp))
    · refine Subcharacter.ext ((hstab (Sum.inr M)).trans (Subgroup.ext fun g ↦ by
          rw [MulAction.mem_stabilizer_iff, Sum.smul_inr, Sum.inr.injEq, Sum.elim_inr]
          exact MulAction.mem_stabilizer_iff.symm))
        fun x hx1 hx2 ↦ lineHom_unique _ ⟨x, hx1⟩
          (map_lineGen_ne_zero _ LinearMap.inr_injective M)
          (Prod.ext (by change X.rep x 0 = (lineHom M ⟨x, hx2⟩ : K) • (0 : X.carrier); simp)
            (lineHom_spec M ⟨x, hx2⟩ (lineGen M)))
  let _ := orbitFintype X; let _ := orbitFintype Y; let _ := orbitFintype (X.sum Y)
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G (↥X.lines ⊕ ↥Y.lines))
  let qe := orbitQuotientCongr eL heL_smul
  let qs : MulAction.orbitRel.Quotient G ↥X.lines ⊕ MulAction.orbitRel.Quotient G ↥Y.lines ≃
      MulAction.orbitRel.Quotient G (↥X.lines ⊕ ↥Y.lines) :=
    { toFun := Sum.elim
        (Quotient.map' Sum.inl fun _ _ ⟨g, hg⟩ ↦ ⟨g, congrArg Sum.inl hg⟩)
        (Quotient.map' Sum.inr fun _ _ ⟨g, hg⟩ ↦ ⟨g, congrArg Sum.inr hg⟩)
      invFun := Quotient.lift (s := MulAction.orbitRel G (↥X.lines ⊕ ↥Y.lines))
        (Sum.elim (fun L ↦ Sum.inl (Quotient.mk _ L)) (fun M ↦ Sum.inr (Quotient.mk _ M)))
        fun a b ⟨g, hg⟩ ↦ by
          rcases a with L | M <;> rcases b with L' | M' <;> cases hg
          · exact congrArg Sum.inl (Quotient.sound ⟨g, rfl⟩)
          · exact congrArg Sum.inr (Quotient.sound ⟨g, rfl⟩)
      left_inv := by rintro (q | q) <;> induction q using Quotient.inductionOn <;> rfl
      right_inv := fun q ↦ by
        induction q using Quotient.inductionOn with | h s => rcases s with L | M <;> rfl }
  rw [toBurnside_def, toBurnside_def, toBurnside_def, ← Fintype.sum_equiv (qs.trans qe)
      (fun s ↦ FiberedBurnsideAlgebra.basis (orbitSubcharacter ((qs.trans qe) s)))
      (fun q ↦ FiberedBurnsideAlgebra.basis (orbitSubcharacter q)) (fun _ ↦ rfl),
    Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun q _ ↦ Quotient.inductionOn q fun x ↦ ?_
  · have hqL : (qs.trans qe) (Sum.inl (Quotient.mk _ x)) = Quotient.mk _ (eL (Sum.inl x)) := by
      dsimp [qs, qe, orbitQuotientCongr]
    rw [hqL, orbitSubcharacter_mk, orbitSubcharacter_mk, hsub_eq (Sum.inl x), Sum.elim_inl]
  · have hqM : (qs.trans qe) (Sum.inr (Quotient.mk _ x)) = Quotient.mk _ (eL (Sum.inr x)) := by
      dsimp [qs, qe, orbitQuotientCongr]
    rw [hqM, orbitSubcharacter_mk, orbitSubcharacter_mk, hsub_eq (Sum.inr x), Sum.elim_inr]

private lemma map₂_tensorProduct_eq_span {X : GLineBundle.{u, v, w₁} K G}
    {Y : GLineBundle.{u, v, w₂} K G} (L : ↥X.lines) (M : ↥Y.lines) :
    Submodule.map₂ (TensorProduct.mk K X.carrier Y.carrier) L.1 M.1 =
      Submodule.span K ({(X.basis.tensorProduct Y.basis) (L, M)} :
        Set (X.carrier ⊗[K] Y.carrier)) := by
  apply le_antisymm
  · rw [Submodule.map₂_le]; intro x hx y hy
    obtain ⟨a, ha⟩ := exists_smul_lineGen L ⟨x, hx⟩
    obtain ⟨c, hc⟩ := exists_smul_lineGen M ⟨y, hy⟩
    have hxa : x = a • (lineGen L).1 := (congrArg Subtype.val ha).symm
    have hyc : y = c • (lineGen M).1 := (congrArg Subtype.val hc).symm
    rw [hxa, hyc, TensorProduct.mk_apply,
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_smul]
    exact Submodule.smul_mem _ (a * c)
      (Submodule.subset_span (by simp [Module.Basis.tensorProduct_apply]))
  · rw [Submodule.span_singleton_le_iff_mem, Module.Basis.tensorProduct_apply,
      basis_apply, basis_apply]
    exact Submodule.apply_mem_map₂ (TensorProduct.mk K X.carrier Y.carrier)
      (lineGen L).2 (lineGen M).2

private lemma map₂_tensorProduct_injective {X : GLineBundle.{u, v, w₁} K G}
    {Y : GLineBundle.{u, v, w₂} K G} :
    Function.Injective (fun LM : ↥X.lines × ↥Y.lines ↦
      Submodule.map₂ (TensorProduct.mk K X.carrier Y.carrier) LM.1.1 LM.2.1) := by
  intro LM₁ LM₂ heq; dsimp only at heq; let b := X.basis.tensorProduct Y.basis
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (by
    rw [← map₂_tensorProduct_eq_span, ← heq, map₂_tensorProduct_eq_span]
    exact Submodule.subset_span (Set.mem_singleton _) :
      b LM₁ ∈ Submodule.span K ({b LM₂} : Set (X.carrier ⊗[K] Y.carrier)))
  by_contra hne; have h1 := congrArg (fun z ↦ b.repr z LM₁) hc
  rw [b.repr_self, Finsupp.single_eq_same, map_smul, b.repr_self, Finsupp.smul_apply,
    Finsupp.single_eq_of_ne hne, smul_zero] at h1
  exact zero_ne_one h1

private lemma map_lineGen_coeff_ne_zero {Z : GLineBundle.{u, v, w} K G} (g : G) (L : ↥Z.lines)
    {c : K} (hcv : c • (lineGen ⟨L.1.map (Z.rep g), Z.closed_action g L.2⟩).1 =
      Z.rep g (lineGen L).1) : c ≠ 0 :=
  fun hc0 ↦ lineGen_ne_zero L (Subtype.ext ((Representation.apply_bijective Z.rep g).injective
    ((by simpa [hc0] using hcv : (0 : Z.carrier) = _).symm.trans (map_zero _).symm)))

private lemma map₂_tensorProduct_map (X : GLineBundle.{u, v, w₁} K G)
    (Y : GLineBundle.{u, v, w₂} K G) (g : G) (L : ↥X.lines) (M : ↥Y.lines) :
    (Submodule.map₂ (TensorProduct.mk K X.carrier Y.carrier) L.1 M.1).map
        (TensorProduct.map (X.rep g) (Y.rep g)) =
      Submodule.map₂ (TensorProduct.mk K X.carrier Y.carrier)
        (L.1.map (X.rep g)) (M.1.map (Y.rep g)) := by
  have h1 := X.closed_action g L.2; have h2 := Y.closed_action g M.2
  rw [map₂_tensorProduct_eq_span L M,
    map₂_tensorProduct_eq_span ⟨L.1.map (X.rep g), h1⟩ ⟨M.1.map (Y.rep g), h2⟩,
    span_singleton_map]
  obtain ⟨a, ha⟩ := exists_smul_lineGen ⟨L.1.map (X.rep g), h1⟩
    ⟨X.rep g (lineGen L).1, Submodule.mem_map_of_mem (lineGen L).2⟩
  obtain ⟨c, hc⟩ := exists_smul_lineGen ⟨M.1.map (Y.rep g), h2⟩
    ⟨Y.rep g (lineGen M).1, Submodule.mem_map_of_mem (lineGen M).2⟩
  have ha_val := congrArg Subtype.val ha; have hc_val := congrArg Subtype.val hc
  have ha_eq : X.rep g (lineGen L).1 = a • (lineGen ⟨L.1.map (X.rep g), h1⟩).1 := ha_val.symm
  have hc_eq : Y.rep g (lineGen M).1 = c • (lineGen ⟨M.1.map (Y.rep g), h2⟩).1 := hc_val.symm
  have ha_ne : a ≠ 0 := map_lineGen_coeff_ne_zero g L ha_val
  have hc_ne : c ≠ 0 := map_lineGen_coeff_ne_zero g M hc_val
  apply le_antisymm <;> rw [Submodule.span_singleton_le_iff_mem]
  · simp only [Module.Basis.tensorProduct_apply, basis_apply, TensorProduct.map_tmul]
    rw [ha_eq, hc_eq, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
      TensorProduct.tmul_smul, smul_smul]
    exact Submodule.smul_mem _ (a * c) (Submodule.subset_span (Set.mem_singleton _))
  · simp only [Module.Basis.tensorProduct_apply, basis_apply, TensorProduct.map_tmul]
    rw [show (lineGen ⟨L.1.map (X.rep g), h1⟩).1 = a⁻¹ • X.rep g (lineGen L).1 by
          rw [ha_eq, smul_smul, inv_mul_cancel₀ ha_ne, one_smul],
        show (lineGen ⟨M.1.map (Y.rep g), h2⟩).1 = c⁻¹ • Y.rep g (lineGen M).1 by
          rw [hc_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul],
        TensorProduct.smul_tmul, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_smul]
    exact Submodule.smul_mem _ (a⁻¹ * c⁻¹) (Submodule.subset_span (Set.mem_singleton _))

/-- Tensor-product lines $\{L \otimes M\}$ for $L \in \mathcal{L}_X$ and $M \in \mathcal{L}_Y$. -/
noncomputable def tensorLines (X : GLineBundle.{u, v, w₁} K G) (Y : GLineBundle.{u, v, w₂} K G) :
    Finset (Submodule K (X.carrier ⊗[K] Y.carrier)) := by
  classical
  exact (X.lines ×ˢ Y.lines).image
    (fun LM ↦ Submodule.map₂ (TensorProduct.mk K X.carrier Y.carrier) LM.1 LM.2)

private noncomputable def tensorLinesEquivAux (X : GLineBundle.{u, v, w₁} K G)
    (Y : GLineBundle.{u, v, w₂} K G) : ↥X.lines × ↥Y.lines ≃ ↥(tensorLines X Y) := by
  classical
  exact Equiv.ofBijective
    (fun LM ↦ ⟨Submodule.map₂ (TensorProduct.mk K X.carrier Y.carrier) LM.1.1 LM.2.1,
      Finset.mem_image.mpr ⟨(LM.1.1, LM.2.1), Finset.mem_product.mpr ⟨LM.1.2, LM.2.2⟩, rfl⟩⟩)
    ⟨fun _ _ h ↦ map₂_tensorProduct_injective (congrArg Subtype.val h),
     by rintro ⟨N, hN⟩; obtain ⟨⟨L, M⟩, hLM, rfl⟩ := Finset.mem_image.mp hN
        obtain ⟨hL, hM⟩ := Finset.mem_product.mp hLM; exact ⟨(⟨L, hL⟩, ⟨M, hM⟩), rfl⟩⟩

/-- Tensor product $X \otimes Y$ of two finite $G$-line bundles on $X \otimes_{\mathbb{K}} Y$. -/
noncomputable def tensorProd (X : GLineBundle.{u, v, w₁} K G) (Y : GLineBundle.{u, v, w₂} K G) :
    GLineBundle.{u, v, max w₁ w₂} K G where
  carrier := X.carrier ⊗[K] Y.carrier
  finite := Module.Finite.of_basis (X.basis.tensorProduct Y.basis)
  rep := Representation.tprod X.rep Y.rep; lines := tensorLines X Y
  finrank_line N hN := by
    obtain ⟨⟨L, M⟩, hLM, rfl⟩ := Finset.mem_image.mp hN
    obtain ⟨hL, hM⟩ := Finset.mem_product.mp hLM
    rw [map₂_tensorProduct_eq_span ⟨L, hL⟩ ⟨M, hM⟩]
    exact finrank_span_singleton ((X.basis.tensorProduct Y.basis).ne_zero _)
  closed_action g N hN := by
    obtain ⟨⟨L, M⟩, hLM, rfl⟩ := Finset.mem_image.mp hN
    obtain ⟨hL, hM⟩ := Finset.mem_product.mp hLM
    refine Finset.mem_image.mpr ⟨(L.map (X.rep g), M.map (Y.rep g)),
      Finset.mem_product.mpr ⟨X.closed_action g hL, Y.closed_action g hM⟩,
      (map₂_tensorProduct_map X Y g ⟨L, hL⟩ ⟨M, hM⟩).symm⟩
  isInternal := by
    classical
    let e := tensorLinesEquivAux X Y
    convert (isInternal_span_basis (X.basis.tensorProduct Y.basis)).comp_equiv e.symm using 1
    funext N; rw [← congrArg Subtype.val (e.apply_symm_apply N)]
    exact map₂_tensorProduct_eq_span (e.symm N).1 (e.symm N).2

private noncomputable def tensorLinesEquiv (X : GLineBundle.{u, v, w₁} K G)
    (Y : GLineBundle.{u, v, w₂} K G) : ↥X.lines × ↥Y.lines ≃ ↥(X.tensorProd Y).lines :=
  tensorLinesEquivAux X Y

private lemma tensorLinesEquiv_smul (X : GLineBundle.{u, v, w₁} K G)
    (Y : GLineBundle.{u, v, w₂} K G) (g : G) (LM : ↥X.lines × ↥Y.lines) :
    tensorLinesEquiv X Y (g • LM) = g • tensorLinesEquiv X Y LM :=
  Subtype.ext (map₂_tensorProduct_map X Y g LM.1 LM.2).symm

private lemma lineSubcharacter_tensorLinesEquiv (X : GLineBundle.{u, v, w₁} K G)
    (Y : GLineBundle.{u, v, w₂} K G) (L : ↥X.lines) (M : ↥Y.lines) :
    lineSubcharacter (tensorLinesEquiv X Y (L, M)) =
      ⟨lineSubgroup L ⊓ lineSubgroup M, (lineHom L).comp (Subgroup.inclusion inf_le_left) *
        (lineHom M).comp (Subgroup.inclusion inf_le_right)⟩ := by
  have hstab : lineSubgroup (tensorLinesEquiv X Y (L, M)) = lineSubgroup L ⊓ lineSubgroup M := by
    ext g; rw [lineSubgroup_def, MulAction.mem_stabilizer_iff, ← tensorLinesEquiv_smul,
      (tensorLinesEquiv X Y).apply_eq_iff_eq, Prod.smul_mk, Prod.mk.injEq, Subgroup.mem_inf,
      lineSubgroup_def, lineSubgroup_def, MulAction.mem_stabilizer_iff,
      MulAction.mem_stabilizer_iff]
  refine Subcharacter.ext hstab fun x hx1 hx2 ↦ ?_
  have hvw0 : (⟨(lineGen L).1 ⊗ₜ[K] (lineGen M).1,
      Submodule.apply_mem_map₂ (TensorProduct.mk K X.carrier Y.carrier)
        (lineGen L).2 (lineGen M).2⟩ : (tensorLinesEquiv X Y (L, M)).1) ≠ 0 :=
    fun h0 ↦ (X.basis.tensorProduct Y.basis).ne_zero (L, M) (by
      rw [Module.Basis.tensorProduct_apply, basis_apply, basis_apply]
      exact congrArg Subtype.val h0)
  refine lineHom_unique (tensorLinesEquiv X Y (L, M)) ⟨x, hx1⟩ hvw0 ?_
  change TensorProduct.map (X.rep x) (Y.rep x) ((lineGen L).1 ⊗ₜ[K] (lineGen M).1) =
    ((lineHom L ⟨x, hx2.1⟩ : K) * (lineHom M ⟨x, hx2.2⟩ : K)) • ((lineGen L).1 ⊗ₜ[K] (lineGen M).1)
  rw [TensorProduct.map_tmul, lineHom_spec L ⟨x, hx2.1⟩ (lineGen L),
    lineHom_spec M ⟨x, hx2.2⟩ (lineGen M), TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    TensorProduct.tmul_smul, smul_smul]

private noncomputable def orbitProdProj {α β : Type*} [MulAction G α] [MulAction G β] :
    MulAction.orbitRel.Quotient G (α × β) →
      MulAction.orbitRel.Quotient G α × MulAction.orbitRel.Quotient G β :=
  Quotient.lift (fun ab : α × β ↦ (Quotient.mk _ ab.1, Quotient.mk _ ab.2)) fun _ _ hr ↦ by
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp hr
    exact Prod.ext (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, (Prod.mk.inj hg).1⟩))
      (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, (Prod.mk.inj hg).2⟩))

private lemma orbitRel_exists {α : Type*} [MulAction G α] {a b : α}
    (h : (Quotient.mk (MulAction.orbitRel G α) a) = Quotient.mk _ b) : ∃ g : G, g • b = a :=
  MulAction.orbitRel_apply.mp (Quotient.exact h)

private noncomputable def doubleCosetOrbitEquiv {α β : Type*} [MulAction G α] [MulAction G β]
    (a₀ : α) (b₀ : β) :
    DoubleCoset.Quotient (MulAction.stabilizer G a₀ : Set G) (MulAction.stabilizer G b₀) ≃
      {q : MulAction.orbitRel.Quotient G (α × β) //
        orbitProdProj q = (Quotient.mk _ a₀, Quotient.mk _ b₀)} := by
  classical
  let P (ab : α × β) : Prop :=
    orbitProdProj (Quotient.mk (MulAction.orbitRel G (α × β)) ab) =
      (Quotient.mk (MulAction.orbitRel G α) a₀, Quotient.mk (MulAction.orbitRel G β) b₀)
  let mkDC := DoubleCoset.mk (MulAction.stabilizer G a₀) (MulAction.stabilizer G b₀)
  let gL {ab : α × β} (h : P ab) : G := Classical.choose (orbitRel_exists (Prod.mk.inj h).1)
  let gR {ab : α × β} (h : P ab) : G := Classical.choose (orbitRel_exists (Prod.mk.inj h).2)
  have hgL {ab : α × β} (h : P ab) : gL h • a₀ = ab.1 :=
    Classical.choose_spec (orbitRel_exists (Prod.mk.inj h).1)
  have hgR {ab : α × β} (h : P ab) : gR h • b₀ = ab.2 :=
    Classical.choose_spec (orbitRel_exists (Prod.mk.inj h).2)
  exact
    { toFun := fun d ↦
        ⟨Quotient.liftOn' d (fun g : G ↦ Quotient.mk _ (a₀, g • b₀)) fun g₁ g₂ hr ↦ by
            obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := DoubleCoset.rel_iff.mp hr
            refine Quotient.sound (MulAction.orbitRel_apply.mpr ⟨h₁⁻¹, ?_⟩)
            change h₁⁻¹ • (a₀, (h₁ * g₁ * h₂) • b₀) = (a₀, g₁ • b₀)
            rw [Prod.smul_mk, MulAction.mem_stabilizer_iff.mp (Subgroup.inv_mem _ hh₁),
              ← mul_smul, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, mul_smul,
              MulAction.mem_stabilizer_iff.mp hh₂],
         by induction d using Quotient.inductionOn' with | h g =>
            exact Prod.ext rfl (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩))⟩
      invFun := fun ⟨q, _⟩ ↦ Quotient.liftOn' q
        (fun ab : α × β ↦ if h : P ab then mkDC ((gL h)⁻¹ * gR h) else mkDC 1) fun ab₁ ab₂ hr ↦ by
          obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp hr
          have hproj : P ab₁ ↔ P ab₂ := iff_of_eq (congrArg (· = _) (Prod.ext
            (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, (Prod.mk.inj hg).1⟩))
            (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, (Prod.mk.inj hg).2⟩))))
          split_ifs with h1 h12 h12
          · rw [DoubleCoset.eq]
            refine ⟨((gL h1)⁻¹ * (g * gL h12))⁻¹, Subgroup.inv_mem _ (by
                rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, mul_smul, hgL h12,
                  hgL h1]; exact (Prod.mk.inj hg).1),
              ((g * gR h12)⁻¹ * gR h1)⁻¹, Subgroup.inv_mem _ (by
                rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, mul_smul, hgR h12,
                  hgR h1]; exact (Prod.mk.inj hg).2.symm), by group⟩
          · exact absurd (hproj.mp h1) h12
          · exact absurd (hproj.mpr h12) h1
          · rfl
      left_inv := fun d ↦ by
        induction d using Quotient.inductionOn' with | h g =>
        dsimp only [Quotient.liftOn'_mk, mkDC]; split_ifs with hok
        · rw [DoubleCoset.eq]; refine ⟨gL hok, hgL hok, (gR hok)⁻¹ * g, ?_, by group⟩
          rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]; exact (hgR hok).symm
        · exact absurd (show P (a₀, g • b₀) from
            Prod.ext rfl (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩))) hok
      right_inv := fun ⟨q, hq⟩ ↦ by
        apply Subtype.ext; induction q using Quotient.inductionOn with | h ab =>
        dsimp only [Quotient.liftOn'_mk, mkDC]; split_ifs with hq'
        · exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨(gL hq')⁻¹, Prod.ext
            (inv_smul_eq_iff.mpr (hgL hq').symm)
            (by change _ • ab.2 = ((_ * _) • b₀); rw [mul_smul, hgR hq'])⟩)
        · exact absurd hq hq' }

/-- The Burnside class of a tensor product $X \otimes Y$ is $[X] \cdot [Y]$. -/
@[simp, grind =]
theorem toBurnside_tensorProd [Finite G] (X : GLineBundle.{u, v, w₁} K G)
    (Y : GLineBundle.{u, v, w₂} K G) :
    (X.tensorProd Y).toBurnside = X.toBurnside * Y.toBurnside := by
  classical
  let eL := tensorLinesEquiv X Y
  let _ := orbitFintype X; let _ := orbitFintype Y; let _ := orbitFintype (X.tensorProd Y)
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G (↥X.lines × ↥Y.lines))
  let qe := orbitQuotientCongr eL (tensorLinesEquiv_smul X Y)
  rw [toBurnside_def, toBurnside_def, toBurnside_def, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_equiv qe (fun q ↦ FiberedBurnsideAlgebra.basis (orbitSubcharacter (qe q)))
      (fun q ↦ FiberedBurnsideAlgebra.basis (orbitSubcharacter q)) (fun _ ↦ rfl),
    ← Fintype.sum_fiberwise orbitProdProj, ← Fintype.sum_prod_type']
  refine Finset.sum_congr rfl fun ⟨O₁, O₂⟩ _ ↦ ?_
  induction O₁ using Quotient.inductionOn with | h L₁ =>
  induction O₂ using Quotient.inductionOn with | h L₂ =>
  rw [orbitSubcharacter_mk, orbitSubcharacter_mk, FiberedBurnsideAlgebra.basis_mul_basis]
  let p₁ := lineSubcharacter L₁; let p₂ := lineSubcharacter L₂
  let _ := Fintype.ofFinite
    (DoubleCoset.Quotient (MulAction.stabilizer G L₁ : Set G) (MulAction.stabilizer G L₂))
  change _ = FiberedBurnsideAlgebra.pairBasisMul p₁ p₂
  rw [FiberedBurnsideAlgebra.pairBasisMul_def]; dsimp only
  let eDC := doubleCosetOrbitEquiv (G := G) (a₀ := L₁) (b₀ := L₂)
  refine (Fintype.sum_equiv eDC (fun d ↦ FiberedBurnsideAlgebra.basis (R := ℤ) (A := Kˣ)
      (FiberedBurnsideAlgebra.doubleCosetTerm p₁ p₂ d))
    (fun q ↦ FiberedBurnsideAlgebra.basis (R := ℤ) (A := Kˣ) (orbitSubcharacter (qe q.1)))
    fun d ↦ ?_).symm
  induction d using Quotient.inductionOn' with | h g =>
  have heq_orb : qe (eDC (Quotient.mk'' g)).1 =
      Quotient.mk _ (tensorLinesEquiv X Y (L₁, g • L₂)) := by
    dsimp only [eDC, doubleCosetOrbitEquiv]; rfl
  rw [heq_orb, orbitSubcharacter_mk]
  refine (congrArg (FiberedBurnsideAlgebra.basis (R := ℤ) (A := Kˣ))
    (FiberedBurnsideAlgebra.doubleCosetTerm_mk p₁ p₂ g)).trans ?_
  rw [lineSubcharacter_tensorLinesEquiv]
  exact congrArg (fun p' : Subcharacter G Kˣ ↦ FiberedBurnsideAlgebra.basis (R := ℤ) (A := Kˣ)
    (SubcharacterOrbit.mk ⟨p₁.subgroup ⊓ p'.subgroup, p₁.hom.comp (Subgroup.inclusion inf_le_left) *
      p'.hom.comp (Subgroup.inclusion inf_le_right)⟩)) (lineSubcharacter_smul g L₂).symm

/-- Cocycle $h(g, q) = ((g \cdot q).\mathrm{out})^{-1} g q.\mathrm{out} \in H$ for induction. -/
noncomputable def subcharCocycle (p : Subcharacter G Kˣ) (g : G) (q : G ⧸ p.subgroup) :
    p.subgroup :=
  ⟨((g • q).out)⁻¹ * g * q.out, by
    have h1 : (QuotientGroup.mk (g • q).out : G ⧸ p.subgroup) = g • q := Quotient.out_eq (g • q)
    have h2 : (QuotientGroup.mk (g * q.out) : G ⧸ p.subgroup) = g • q :=
      congrArg (fun x : G ⧸ p.subgroup ↦ g • x) (Quotient.out_eq q)
    simpa [mul_assoc] using QuotientGroup.eq.mp (h1.trans h2.symm)⟩

private lemma subcharCocycle_one (p : Subcharacter G Kˣ) (q : G ⧸ p.subgroup) :
    subcharCocycle p 1 q = 1 := Subtype.ext (by simp [subcharCocycle])

private lemma subcharCocycle_mul (p : Subcharacter G Kˣ) (g₁ g₂ : G) (q : G ⧸ p.subgroup) :
    subcharCocycle p (g₁ * g₂) q = subcharCocycle p g₁ (g₂ • q) * subcharCocycle p g₂ q := by
  apply Subtype.ext; dsimp only [subcharCocycle]; rw [mul_smul]; simp only [Subgroup.coe_mul]; group

/-- Linear action of $g \in G$ on $(G \⧸ H) \to_0 \mathbb{K}$ induced from $p = (H, \varphi)$. -/
noncomputable def ofSubcharacterLin (p : Subcharacter G Kˣ) (g : G) :
    ((G ⧸ p.subgroup) →₀ K) →ₗ[K] ((G ⧸ p.subgroup) →₀ K) :=
  Finsupp.lsum K fun q : G ⧸ p.subgroup ↦
    (p.hom (subcharCocycle p g q) : K) • (Finsupp.lsingle (g • q) : K →ₗ[K] _)

private lemma ofSubcharacterLin_single (p : Subcharacter G Kˣ) (g : G)
    (q : G ⧸ p.subgroup) (c : K) : ofSubcharacterLin p g (Finsupp.single q c) =
      (p.hom (subcharCocycle p g q) : K) • Finsupp.single (g • q) c := by
  unfold ofSubcharacterLin; rw [Finsupp.lsum_single, LinearMap.smul_apply, Finsupp.lsingle_apply]

/-- Induced $G$-representation on $(G \⧸ H) \to_0 \mathbb{K}$ attached to $p = (H, \varphi)$. -/
noncomputable def ofSubcharacterRep (p : Subcharacter G Kˣ) :
    Representation K G ((G ⧸ p.subgroup) →₀ K) where
  toFun := ofSubcharacterLin p
  map_one' := Finsupp.lhom_ext' fun q ↦ LinearMap.ext fun c ↦ by
    dsimp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [ofSubcharacterLin_single, subcharCocycle_one, map_one, Units.val_one, one_smul, one_smul]
    rfl
  map_mul' g₁ g₂ := Finsupp.lhom_ext' fun q ↦ LinearMap.ext fun c ↦ by
    dsimp only [LinearMap.comp_apply, Module.End.mul_eq_comp, Finsupp.lsingle_apply]
    rw [ofSubcharacterLin_single, ofSubcharacterLin_single, map_smul, ofSubcharacterLin_single,
      subcharCocycle_mul, map_mul, Units.val_mul, mul_smul, smul_smul, mul_comm, mul_smul,
      mul_smul]

private lemma ofSubcharacterRep_apply_single (p : Subcharacter G Kˣ) (g : G) (q : G ⧸ p.subgroup) :
    ofSubcharacterRep p g (Finsupp.single q (1 : K)) =
      (p.hom (subcharCocycle p g q) : K) • Finsupp.single (g • q) (1 : K) :=
  ofSubcharacterLin_single p g q 1

/-- Coordinate line $\mathbb{K} \cdot e_q \le ((G \⧸ H) \to_0 \mathbb{K})$ for $q \in G \⧸ H$. -/
noncomputable def ofSubcharacterLine (p : Subcharacter G Kˣ) (q : G ⧸ p.subgroup) :
    Submodule K ((G ⧸ p.subgroup) →₀ K) :=
  Submodule.span K ({Finsupp.single q (1 : K)} : Set ((G ⧸ p.subgroup) →₀ K))

private lemma ofSubcharacterLine_injective (p : Subcharacter G Kˣ) :
    Function.Injective (ofSubcharacterLine p) := by
  intro q₁ q₂ heq
  have hmem : Finsupp.single q₁ (1 : K) ∈ ofSubcharacterLine p q₂ := by
    rw [← heq]; exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  by_contra hne
  have h1 := congrArg (fun f : (G ⧸ p.subgroup) →₀ K ↦ f q₁) hc
  rw [Finsupp.smul_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, smul_zero] at h1
  exact zero_ne_one h1

private lemma ofSubcharacterLine_map (p : Subcharacter G Kˣ) (g : G) (q : G ⧸ p.subgroup) :
    (ofSubcharacterLine p q).map (ofSubcharacterRep p g) = ofSubcharacterLine p (g • q) := by
  rw [ofSubcharacterLine, ofSubcharacterLine, span_singleton_map, ofSubcharacterRep_apply_single]
  apply le_antisymm <;> rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  · exact ⟨(p.hom (subcharCocycle p g q) : K), rfl⟩
  · exact ⟨(p.hom (subcharCocycle p g q) : K)⁻¹,
      by rw [smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]⟩

/-- Induced monomial bundle $\mathrm{Ind}_H^G(\mathbb{K}_\varphi)$ for $p = (H, \varphi)$. -/
noncomputable def ofSubcharacter [Finite G] (p : Subcharacter G Kˣ) :
    GLineBundle.{u, v, max u v} K G where
  carrier := (G ⧸ p.subgroup) →₀ K; rep := ofSubcharacterRep p
  finite := let _ := Fintype.ofFinite (G ⧸ p.subgroup); Module.Finite.finsupp
  lines := let _ := Fintype.ofFinite (G ⧸ p.subgroup); Finset.univ.image (ofSubcharacterLine p)
  finrank_line L hL := by
    let _ := Fintype.ofFinite (G ⧸ p.subgroup); obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hL
    exact finrank_span_singleton (Finsupp.single_ne_zero.mpr one_ne_zero)
  closed_action g L hL := by
    let _ := Fintype.ofFinite (G ⧸ p.subgroup); obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hL
    exact Finset.mem_image.mpr ⟨g • q, Finset.mem_univ _, (ofSubcharacterLine_map p g q).symm⟩
  isInternal := by
    classical
    let _ := Fintype.ofFinite (G ⧸ p.subgroup)
    let e : (G ⧸ p.subgroup) ≃ ↥(Finset.univ.image (ofSubcharacterLine p)) :=
      Equiv.ofBijective
        (fun q ↦ ⟨ofSubcharacterLine p q, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩⟩)
        ⟨fun _ _ h ↦ ofSubcharacterLine_injective p (congrArg Subtype.val h),
         by rintro ⟨L, hL⟩; obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hL; exact ⟨q, rfl⟩⟩
    let b0 := Finsupp.basisSingleOne (ι := G ⧸ p.subgroup) (R := K)
    convert (isInternal_span_basis b0).comp_equiv e.symm using 1
    funext L; rw [Function.comp_apply, congrFun Finsupp.coe_basisSingleOne (e.symm L)]
    exact (congrArg Subtype.val (e.apply_symm_apply L)).symm

/-- The Burnside class of $\mathrm{Ind}_H^G(\mathbb{K}_\varphi)$ is $[H, \varphi]_G$. -/
@[simp, grind =]
theorem toBurnside_ofSubcharacter [Finite G] (p : Subcharacter G Kˣ) :
    (ofSubcharacter p).toBurnside = FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk p) := by
  classical
  let _ := Fintype.ofFinite (G ⧸ p.subgroup)
  let q₀ : G ⧸ p.subgroup := QuotientGroup.mk 1
  let L₀ : ↥(ofSubcharacter p).lines :=
    ⟨ofSubcharacterLine p q₀, Finset.mem_image.mpr ⟨q₀, Finset.mem_univ _, rfl⟩⟩
  let O₀ : MulAction.orbitRel.Quotient G ↥(ofSubcharacter p).lines := Quotient.mk _ L₀
  have huniq : Unique (MulAction.orbitRel.Quotient G ↥(ofSubcharacter p).lines) :=
    ⟨⟨O₀⟩, fun O ↦ Quotient.inductionOn O fun L ↦ by
      obtain ⟨q, _, hLq⟩ := Finset.mem_image.mp L.2
      induction q using QuotientGroup.induction_on with | H g =>
      refine Quotient.sound ⟨g, Subtype.ext ?_⟩
      change (ofSubcharacterLine p q₀).map (ofSubcharacterRep p g) = L.1
      rw [ofSubcharacterLine_map p g q₀, ← hLq, show g • q₀ = QuotientGroup.mk g from
        show (QuotientGroup.mk (g * 1) : G ⧸ p.subgroup) = QuotientGroup.mk g by rw [mul_one]]⟩
  let _ := orbitFintype (ofSubcharacter p)
  rw [toBurnside_def, Fintype.sum_unique, Subsingleton.elim default O₀, orbitSubcharacter_mk]
  have hstab : lineSubgroup L₀ = p.subgroup := by
    ext g; rw [mem_lineSubgroup_iff]
    change (ofSubcharacterLine p q₀).map (ofSubcharacterRep p g) = ofSubcharacterLine p q₀ ↔ _
    rw [ofSubcharacterLine_map p g q₀, (ofSubcharacterLine_injective p).eq_iff]
    change (QuotientGroup.mk (g * 1) : G ⧸ p.subgroup) = QuotientGroup.mk 1 ↔ g ∈ p.subgroup
    rw [mul_one, QuotientGroup.eq]; simp
  refine congrArg (fun p' ↦ FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk p'))
    (Subcharacter.ext (p := lineSubcharacter L₀) (q := p) hstab fun x hx1 hx2 ↦ ?_)
  have hv0 : (⟨Finsupp.single q₀ (1 : K),
      Submodule.subset_span (Set.mem_singleton _)⟩ : ofSubcharacterLine p q₀) ≠ 0 :=
    fun h0 ↦ Finsupp.single_ne_zero.mpr one_ne_zero (congrArg Subtype.val h0)
  refine lineHom_unique L₀ ⟨x, hx1⟩ hv0 ?_
  change ofSubcharacterRep p x (Finsupp.single q₀ (1 : K)) =
    (p.hom ⟨x, hx2⟩ : K) • Finsupp.single q₀ (1 : K)
  have hxq : x • q₀ = q₀ := by
    change (QuotientGroup.mk (x * 1) : G ⧸ p.subgroup) = QuotientGroup.mk 1
    rw [mul_one, QuotientGroup.eq]; simpa using hx2
  have hq₀_mem : q₀.out ∈ p.subgroup := by simpa using QuotientGroup.eq.mp (Quotient.out_eq q₀)
  have hcoc : subcharCocycle p x q₀ = ⟨q₀.out, hq₀_mem⟩⁻¹ * ⟨x, hx2⟩ * ⟨q₀.out, hq₀_mem⟩ := by
    apply Subtype.ext; dsimp only [subcharCocycle]; rw [hxq]; rfl
  rw [ofSubcharacterRep_apply_single, hcoc, hxq, map_mul, map_mul, map_inv, inv_mul_cancel_comm]

end Constructors

/-! ### 4. Orbit-Stabilizer Classification and Canonical Reification -/

section Classification

variable {K : Type u} {G : Type v} [Field K] [Group G]

private lemma hex_unit_rep
    {Z : GLineBundle.{u, v, w₃} K G} (L : ↥Z.lines) {L₀ : ↥Z.lines} {g : G}
    (hgL' : g • L₀ = L) : ∃ u : Kˣ, (u : K) • (lineGen L).1 = Z.rep g (lineGen L₀).1 := by
  have hmem : Z.rep g (lineGen L₀).1 ∈ L.1 := by
    have h1 := Submodule.mem_map_of_mem (f := Z.rep g) (lineGen L₀).2
    rwa [← smul_line_coe, hgL'] at h1
  obtain ⟨c, hc⟩ := exists_smul_lineGen L ⟨Z.rep g (lineGen L₀).1, hmem⟩
  have hcv := congrArg Subtype.val hc
  refine ⟨Units.mk0 c fun hc0 ↦ lineGen_ne_zero L₀ (Subtype.ext
    ((Representation.apply_bijective Z.rep g).injective
      ((by simpa [hc0] using hcv : (0 : Z.carrier) = _).symm.trans (map_zero _).symm))), hcv⟩

private lemma rep_step
    {Z : GLineBundle.{u, v, w₃} K G} {bZ : Module.Basis ↥Z.lines K Z.carrier}
    {L₁ L₂ L₀ : ↥Z.lines} {g g₁ g₂ k : G}
    (hb₁ : bZ L₁ = Z.rep g₁ (lineGen L₀).1) (hb₂ : bZ L₂ = Z.rep g₂ (lineGen L₀).1)
    (hg12 : g * g₁ = g₂ * k) (hk₀ : k ∈ lineSubgroup L₀) :
    Z.rep g (bZ L₁) = (lineHom L₀ ⟨k, hk₀⟩ : K) • bZ L₂ := by
  rw [hb₁, hb₂, ← mul_apply_eq_comp, ← map_mul, hg12, map_mul, mul_apply_eq_comp,
    lineHom_spec L₀ ⟨k, hk₀⟩, map_smul]

/-- Two finite $G$-line bundles are equivariantly isomorphic iff they have equal Burnside class. -/
theorem isEquiv_iff_toBurnside_eq [Finite G] (X : GLineBundle.{u, v, w₁} K G)
    (Y : GLineBundle.{u, v, w₂} K G) : X.IsEquiv Y ↔ X.toBurnside = Y.toBurnside := by
  refine ⟨toBurnside_congr, fun hburn ↦ ?_⟩
  classical
  let _ := orbitFintype X; let _ := orbitFintype Y
  have hcard : ∀ o : SubcharacterOrbit G Kˣ,
      Fintype.card {O : MulAction.orbitRel.Quotient G ↥X.lines // orbitSubcharacter O = o} =
        Fintype.card {O : MulAction.orbitRel.Quotient G ↥Y.lines // orbitSubcharacter O = o} := by
    intro o; let evalO : FiberedBurnsideRing G Kˣ →+ ℤ :=
      { toFun := fun f ↦ f.coeff o, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hc := congrArg evalO hburn
    rw [toBurnside_def, toBurnside_def] at hc; dsimp only at hc
    rw [map_sum, map_sum] at hc; dsimp only [evalO, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hc
    have hcoeffX : (let _ := orbitFintype X
        ∑ O : MulAction.orbitRel.Quotient G ↥X.lines,
          (FiberedBurnsideAlgebra.basis (orbitSubcharacter O)).coeff o) =
        (Fintype.card
          {O : MulAction.orbitRel.Quotient G ↥X.lines // orbitSubcharacter O = o} : ℤ) := by
      let _ := orbitFintype X
      refine (Finset.sum_congr rfl fun O _ ↦ FiberedBurnsideAlgebra.coeff_basis _ _).trans ?_
      rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs <;> rfl
    have hcoeffY : (let _ := orbitFintype Y
        ∑ O : MulAction.orbitRel.Quotient G ↥Y.lines,
          (FiberedBurnsideAlgebra.basis (orbitSubcharacter O)).coeff o) =
        (Fintype.card
          {O : MulAction.orbitRel.Quotient G ↥Y.lines // orbitSubcharacter O = o} : ℤ) := by
      let _ := orbitFintype Y
      refine (Finset.sum_congr rfl fun O _ ↦ FiberedBurnsideAlgebra.coeff_basis _ _).trans ?_
      rw [Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; split_ifs <;> rfl
    exact Nat.cast_inj.mp (hcoeffX.symm.trans (hc.trans hcoeffY))
  let eFib := fun o ↦ Fintype.equivOfCardEq (hcard o)
  let σ : MulAction.orbitRel.Quotient G ↥X.lines ≃ MulAction.orbitRel.Quotient G ↥Y.lines :=
    (Equiv.sigmaFiberEquiv orbitSubcharacter).symm.trans
      ((Equiv.sigmaCongrRight eFib).trans (Equiv.sigmaFiberEquiv orbitSubcharacter))
  have hσ_sub : ∀ O, orbitSubcharacter (σ O) = orbitSubcharacter O := fun O ↦
    ((Equiv.sigmaCongrRight eFib) ((Equiv.sigmaFiberEquiv orbitSubcharacter).symm O)).2.2
  have hex_rep : ∀ O : MulAction.orbitRel.Quotient G ↥X.lines,
      ∃ g : G, lineSubcharacter (g • (σ O).out) = lineSubcharacter O.out := fun O ↦ by
    obtain ⟨g, hg⟩ := SubcharacterOrbit.mk_eq_mk_iff.mp
      ((orbitSubcharacter_mk _).symm.trans ((congrArg orbitSubcharacter (Quotient.out_eq _)).trans
        ((hσ_sub O).trans ((congrArg orbitSubcharacter (Quotient.out_eq O).symm).trans
          (orbitSubcharacter_mk _)))))
    exact ⟨g, (lineSubcharacter_smul g (σ O).out).trans hg⟩
  let M₁ (O) : ↥Y.lines := Classical.choose (hex_rep O) • (σ O).out
  have hM₁_sub : ∀ O, lineSubcharacter (M₁ O) = lineSubcharacter O.out :=
    fun O ↦ Classical.choose_spec (hex_rep O)
  have hM₁_mk : ∀ O, Quotient.mk (MulAction.orbitRel G ↥Y.lines) (M₁ O) = σ O := fun O ↦
    (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨Classical.choose (hex_rep O), rfl⟩)).trans
      (Quotient.out_eq (σ O))
  let OX (L : ↥X.lines) : MulAction.orbitRel.Quotient G ↥X.lines := Quotient.mk _ L
  have hex_gX : ∀ L : ↥X.lines, ∃ g : G, g • (OX L).out = L :=
    fun L ↦ MulAction.orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (OX L)).symm)
  let gX (L : ↥X.lines) : G := Classical.choose (hex_gX L)
  have hgX : ∀ L : ↥X.lines, gX L • (OX L).out = L := fun L ↦ Classical.choose_spec (hex_gX L)
  have hstab_eq : ∀ {L₁ L₂ : ↥X.lines} {g : G}, g • L₁ = L₂ →
      (g * gX L₁)⁻¹ * gX L₂ ∈ lineSubgroup (OX L₁).out := fun {L₁ L₂ g} hgL ↦ by
    have hO : OX L₂ = OX L₁ := Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, hgL⟩)
    rw [lineSubgroup_def, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    have h1 : gX L₂ • (OX L₁).out = L₂ := by rw [← hO]; exact hgX L₂
    have h2 : (g * gX L₁) • (OX L₁).out = L₂ := by rw [mul_smul, hgX L₁, hgL]
    exact h1.trans h2.symm
  let αFun (L : ↥X.lines) : ↥Y.lines := gX L • M₁ (OX L)
  have hα_smul : ∀ (g : G) (L : ↥X.lines), αFun (g • L) = g • αFun L := fun g L ↦ by
    have hO : OX (g • L) = OX L := Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)
    have hstabM : (g * gX L)⁻¹ * gX (g • L) ∈ lineSubgroup (M₁ (OX L)) := by
      change (g * gX L)⁻¹ * gX (g • L) ∈ (lineSubcharacter (M₁ (OX L))).subgroup
      rw [hM₁_sub (OX L)]; exact hstab_eq rfl
    change gX (g • L) • M₁ (OX (g • L)) = g • (gX L • M₁ (OX L))
    rw [hO, show gX (g • L) = (g * gX L) * ((g * gX L)⁻¹ * gX (g • L)) by group,
      mul_smul, MulAction.mem_stabilizer_iff.mp hstabM, mul_smul]
  let α : ↥X.lines ≃ ↥Y.lines := Equiv.ofBijective αFun
    ⟨fun L₁ L₂ h ↦ by
      have hO : OX L₁ = OX L₂ := σ.injective (by
        rw [← hM₁_mk, ← hM₁_mk]
        exact (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨gX L₁, rfl⟩)).symm.trans
          ((congrArg (Quotient.mk _) h).trans
            (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨gX L₂, rfl⟩))))
      have hstab : (gX L₂)⁻¹ * gX L₁ ∈ lineSubgroup (OX L₁).out := by
        change (gX L₂)⁻¹ * gX L₁ ∈ (lineSubcharacter (OX L₁).out).subgroup
        rw [← hM₁_sub (OX L₁)]; change (gX L₂)⁻¹ * gX L₁ ∈ lineSubgroup (M₁ (OX L₁))
        rw [lineSubgroup_def, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
        exact h.trans (by dsimp only [αFun]; rw [hO])
      rw [← hgX L₁, ← hgX L₂, ← hO, show gX L₁ = gX L₂ * ((gX L₂)⁻¹ * gX L₁) by group,
        mul_smul, MulAction.mem_stabilizer_iff.mp hstab],
     fun M ↦ by
      let O := σ.symm (Quotient.mk _ M)
      obtain ⟨h, hh⟩ := MulAction.orbitRel_apply.mp
        (Quotient.exact ((hM₁_mk O).trans (σ.apply_symm_apply _)))
      have hh' : h • M = M₁ O := hh
      have hO : OX O.out = O := Quotient.out_eq O
      have hgO : gX O.out ∈ lineSubgroup (M₁ O) := by
        change gX O.out ∈ (lineSubcharacter (M₁ O)).subgroup; rw [hM₁_sub O]
        change gX O.out ∈ lineSubgroup O.out
        rw [lineSubgroup_def, MulAction.mem_stabilizer_iff]; simpa [hO] using hgX O.out
      refine ⟨h⁻¹ • O.out, (hα_smul h⁻¹ O.out).trans ?_⟩
      change h⁻¹ • (gX O.out • M₁ (OX O.out)) = M
      rw [hO, MulAction.mem_stabilizer_iff.mp hgO, ← hh', inv_smul_smul]⟩
  let uX (L : ↥X.lines) : Kˣ := Classical.choose (hex_unit_rep L (hgX L))
  let uY (M : ↥Y.lines) : Kˣ := Classical.choose (hex_unit_rep M (α.apply_symm_apply M))
  let bX := X.basis.unitsSMul uX; let bY := Y.basis.unitsSMul uY
  have hbX : ∀ L, bX L = X.rep (gX L) (lineGen (OX L).out).1 := fun L ↦ by
    dsimp only [bX, uX]; rw [Module.Basis.unitsSMul_apply, Units.smul_def, basis_apply]
    exact Classical.choose_spec (hex_unit_rep L (hgX L))
  have hbY : ∀ L, bY (α L) = Y.rep (gX L) (lineGen (M₁ (OX L))).1 := fun L ↦ by
    dsimp only [bY, uY]; rw [Module.Basis.unitsSMul_apply, Units.smul_def, basis_apply,
      Classical.choose_spec (hex_unit_rep (α L) (α.apply_symm_apply (α L))), α.symm_apply_apply]
  let e : X.carrier ≃ₗ[K] Y.carrier := bX.equiv bY α
  refine ⟨e, fun g v ↦ LinearMap.congr_fun
    (bX.ext (f₁ := e.toLinearMap.comp (X.rep g)) (f₂ := (Y.rep g).comp e.toLinearMap)
      fun L ↦ ?_) v, fun L' ↦ ?_⟩
  · have hO : OX (g • L) = OX L := Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)
    let k : G := (gX (g • L))⁻¹ * (g * gX L)
    have hk_sub : k ∈ lineSubgroup (OX L).out := by
      convert Subgroup.inv_mem _ (hstab_eq (L₁ := L) (L₂ := g • L) (g := g) rfl) using 1
      dsimp only [k]; group
    have hk_subM : k ∈ lineSubgroup (M₁ (OX L)) := by
      change k ∈ (lineSubcharacter (M₁ (OX L))).subgroup; rw [hM₁_sub (OX L)]; exact hk_sub
    have hhom_eq : (lineHom (M₁ (OX L)) ⟨k, hk_subM⟩ : K) =
        (lineHom (OX L).out ⟨k, hk_sub⟩ : K) :=
      congrArg Units.val ((Subcharacter.eq_iff.mp (hM₁_sub (OX L))).2 k hk_subM hk_sub)
    have hk_eq : g * gX L = gX (g • L) * k := by simp [k]
    have hbX_gL : bX (g • L) = X.rep (gX (g • L)) (lineGen (OX L).out).1 := by
      rw [← hO]; exact hbX (g • L)
    have hbY_gL : bY (α (g • L)) = Y.rep (gX (g • L)) (lineGen (M₁ (OX L))).1 := by
      rw [← hO]; exact hbY (g • L)
    change e (X.rep g (bX L)) = Y.rep g (e (bX L))
    rw [bX.equiv_apply, rep_step (hbX L) hbX_gL hk_eq hk_sub, map_smul,
      bX.equiv_apply, rep_step (hbY L) hbY_gL hk_eq hk_subM, hhom_eq]
  · have hline_img : ∀ L : ↥X.lines, L.1.map e.toLinearMap = (α L).1 := fun L ↦ by
      rw [← line_eq_span_lineGen L, ← line_eq_span_lineGen (α L), span_singleton_map]
      have h1 : (uX L : K) • e (lineGen L).1 = (uY (α L) : K) • (lineGen (α L)).1 := by
        rw [← map_smul, show (uX L : K) • (lineGen L).1 = bX L by
          dsimp only [bX]; rw [Module.Basis.unitsSMul_apply, Units.smul_def, basis_apply],
          bX.equiv_apply]; dsimp only [bY]
        rw [Module.Basis.unitsSMul_apply, Units.smul_def, basis_apply]
      have heL : e (lineGen L).1 = (((uX L)⁻¹ * uY (α L) : Kˣ) : K) • (lineGen (α L)).1 := by
        have h2 := congrArg (((uX L)⁻¹ : K) • ·) h1
        rw [smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul, smul_smul,
          ← Units.val_inv_eq_inv_val, ← Units.val_mul] at h2
        exact h2
      change Submodule.span K ({e (lineGen L).1} : Set Y.carrier) = _; rw [heL]
      apply le_antisymm <;> rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      · exact ⟨_, rfl⟩
      · exact ⟨((((uX L)⁻¹ * uY (α L) : Kˣ)⁻¹ : Kˣ) : K),
          by rw [smul_smul, Units.inv_mul, one_smul]⟩
    refine ⟨fun hL ↦ ?_, fun hM ↦ ?_⟩
    · rw [hline_img ⟨L', hL⟩]; exact (α ⟨L', hL⟩).2
    · let M : ↥Y.lines := ⟨L'.map e.toLinearMap, hM⟩
      rw [← Submodule.map_injective_of_injective e.injective
        ((hline_img (α.symm M)).trans (congrArg Subtype.val (α.apply_symm_apply M)))]
      exact (α.symm M).2

/-- Universe-canonical model of a finite $G$-line bundle in `GLineBundle.{u, v, max u v} K G`. -/
noncomputable def canonical [Finite G] (X : GLineBundle.{u, v, w} K G) :
    GLineBundle.{u, v, max u v} K G :=
  let _ := orbitFintype X
  (Finset.univ.toList.map fun O : MulAction.orbitRel.Quotient G ↥X.lines ↦
    ofSubcharacter (orbitSubcharacter O).out).foldr sum (empty K G)

/-- Every finite $G$-line bundle is equivariantly isomorphic to its canonical model. -/
lemma isEquiv_canonical [Finite G] (X : GLineBundle.{u, v, w} K G) : X.IsEquiv X.canonical := by
  refine (isEquiv_iff_toBurnside_eq X X.canonical).mpr ?_
  let _ := orbitFintype X
  have hfold : ∀ l : List (MulAction.orbitRel.Quotient G ↥X.lines),
      ((l.map fun O ↦ ofSubcharacter (orbitSubcharacter O).out).foldr sum (empty K G)).toBurnside =
        (l.map fun O ↦ FiberedBurnsideAlgebra.basis (orbitSubcharacter O)).sum := by
    intro l; induction l with | nil => simp | cons O tl ih =>
      simp only [List.map_cons, List.foldr_cons, toBurnside_sum, toBurnside_ofSubcharacter,
        List.sum_cons, ih, SubcharacterOrbit.mk_out]
  unfold canonical; rw [hfold, toBurnside_def]; dsimp only
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl

end Classification
end GLineBundle

/-! ### 5. Monomial Representation Ring $D^{\mathbb{K}}(G) \cong B^{\mathbb{K}^\times}(G)$ -/

section MonomialRepRing
variable {K : Type u} {G : Type v} [Field K] [Group G]

variable (K G) in
/-- Setoid of equivariant equivalence on universe-canonical finite $G$-line bundles. -/
def monomialRepSetoid :
    Setoid (GLineBundle.{u, v, max u v} K G) :=
  ⟨GLineBundle.IsEquiv,
    ⟨GLineBundle.IsEquiv.refl, GLineBundle.IsEquiv.symm, GLineBundle.IsEquiv.trans⟩⟩

variable (K G) in
/-- Commutative monoid of equivariant isomorphism classes of finite $G$-line bundles. -/
abbrev MonomialRepMonoid :=
  Quotient (monomialRepSetoid K G)

instance : Zero (MonomialRepMonoid K G) := ⟨Quotient.mk _ (GLineBundle.empty K G)⟩

noncomputable instance [Finite G] : Add (MonomialRepMonoid K G) :=
  ⟨Quotient.lift₂ (fun X Y ↦ Quotient.mk _ (X.sum Y)) fun _ _ _ _ hX hY ↦
    Quotient.sound ((GLineBundle.isEquiv_iff_toBurnside_eq _ _).mpr (by
      rw [GLineBundle.toBurnside_sum, GLineBundle.toBurnside_sum,
        GLineBundle.toBurnside_congr hX, GLineBundle.toBurnside_congr hY]))⟩

noncomputable instance [Finite G] : AddCommMonoid (MonomialRepMonoid K G) :=
  have hmk {a b : GLineBundle.{u, v, max u v} K G} (h : a.toBurnside = b.toBurnside) :
      (Quotient.mk (monomialRepSetoid K G) a) = Quotient.mk _ b :=
    Quotient.sound ((GLineBundle.isEquiv_iff_toBurnside_eq _ _).mpr h)
  { nsmul := nsmulRec, nsmul_zero := fun _ ↦ rfl, nsmul_succ := fun _ _ ↦ rfl
    add_assoc := fun a b c ↦ Quotient.inductionOn₃ a b c fun _ _ _ ↦ hmk (by simp [add_assoc])
    zero_add := fun a ↦ Quotient.inductionOn a fun _ ↦ hmk (by simp)
    add_zero := fun a ↦ Quotient.inductionOn a fun _ ↦ hmk (by simp)
    add_comm := fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ hmk (by simp [add_comm]) }

variable (K G) in
/-- Monomial representation ring $D^{\mathbb{K}}(G)$ (Grothendieck ring of $G$-line bundles). -/
abbrev MonomialRepRing [Finite G] :=
  Algebra.GrothendieckAddGroup (MonomialRepMonoid K G)

/-- The class $[X] \in D^{\mathbb{K}}(G)$ of a finite $G$-line bundle $X$. -/
noncomputable def MonomialRepRing.ofBundle [Finite G] (X : GLineBundle.{u, v, w} K G) :
    MonomialRepRing K G := Algebra.GrothendieckAddGroup.of (Quotient.mk _ X.canonical)

variable (K G) in
/-- Canonical additive monoid homomorphism from `MonomialRepMonoid K G` to
$B^{\mathbb{K}^\times}(G)$. -/
noncomputable def monomialRepToMon [Finite G] :
    MonomialRepMonoid K G →+ FiberedBurnsideRing G Kˣ where
  toFun := Quotient.lift GLineBundle.toBurnside fun _ _ h ↦ GLineBundle.toBurnside_congr h
  map_zero' := GLineBundle.toBurnside_empty
  map_add' a b := Quotient.inductionOn₂ a b GLineBundle.toBurnside_sum

variable (K G) in
/-- Canonical additive group homomorphism from $D^{\mathbb{K}}(G)$ to $B^{\mathbb{K}^\times}(G)$. -/
noncomputable def monomialRepToGrp [Finite G] :
    MonomialRepRing K G →+ FiberedBurnsideRing G Kˣ :=
  Algebra.GrothendieckAddGroup.lift (monomialRepToMon K G)

lemma monomialRepToGrp_of [Finite G] (m : MonomialRepMonoid K G) :
    monomialRepToGrp K G (Algebra.GrothendieckAddGroup.of m) = monomialRepToMon K G m :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply _) m

variable (K G) in
/-- Additive equivalence $D^{\mathbb{K}}(G) \simeq+ B^{\mathbb{K}^\times}(G)$. -/
noncomputable def monomialRepAddEquiv [Finite G] :
    MonomialRepRing K G ≃+ FiberedBurnsideRing G Kˣ := by
  have hto_inj : Function.Injective (monomialRepToGrp K G) := by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨p, ⟨q, hq⟩, rfl⟩ := (AddLocalization.addMonoidOf ⊤).mk'_surjective x
    have hlift : monomialRepToGrp K G ((AddLocalization.addMonoidOf ⊤).mk' p ⟨q, hq⟩) =
        monomialRepToMon K G p - monomialRepToMon K G q := by
      unfold monomialRepToGrp Algebra.GrothendieckAddGroup.lift
      dsimp only [AddEquiv.coe_mk, Equiv.coe_fn_mk]
      rw [(AddLocalization.addMonoidOf ⊤).lift_mk', sub_eq_add_neg]; simp; rfl
    rw [hlift, sub_eq_zero] at hx
    obtain ⟨X, rfl⟩ := Quotient.exists_rep p
    obtain ⟨Y, rfl⟩ := Quotient.exists_rep q
    have hq_eq : (⟨Quotient.mk (monomialRepSetoid K G) Y, hq⟩ :
        (⊤ : AddSubmonoid (MonomialRepMonoid K G))) = ⟨Quotient.mk _ X, trivial⟩ :=
      Subtype.ext (Quotient.sound ((GLineBundle.isEquiv_iff_toBurnside_eq X Y).mpr hx)).symm
    rw [hq_eq]; exact (AddLocalization.addMonoidOf ⊤).mk'_self' _
  let t (o : SubcharacterOrbit G Kˣ) : MonomialRepRing K G :=
    MonomialRepRing.ofBundle (GLineBundle.ofSubcharacter
      (Quotient.out (s := Subcharacter.subcharacterSetoid G Kˣ) o))
  let fromGrp : FiberedBurnsideRing G Kˣ →+ MonomialRepRing K G :=
    { toFun := fun a ↦ ∑ o ∈ a.support, a.coeff o • t o, map_zero' := by simp
      map_add' := fun a b ↦ by
        classical
        have hsub : ∀ (c : FiberedBurnsideRing G Kˣ) (S : Finset (SubcharacterOrbit G Kˣ)),
            c.support ⊆ S → ∑ o ∈ S, c.coeff o • t o = ∑ o ∈ c.support, c.coeff o • t o :=
          fun c S hS ↦ (Finset.sum_subset hS fun o _ hn ↦ by
            rw [not_not.mp (mt FiberedBurnsideAlgebra.mem_support_iff.mpr hn), zero_smul]).symm
        rw [(hsub (a + b) (a.support ∪ b.support) fun o ho ↦ by
              simp only [FiberedBurnsideAlgebra.mem_support_iff, FiberedBurnsideAlgebra.coeff_add,
                Finset.mem_union] at ho ⊢
              contrapose! ho; simp [ho.1, ho.2]).symm,
          (hsub a (a.support ∪ b.support) Finset.subset_union_left).symm,
          (hsub b (a.support ∪ b.support) Finset.subset_union_right).symm,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun o _ ↦ by rw [FiberedBurnsideAlgebra.coeff_add, add_smul] }
  have hright : ∀ a : FiberedBurnsideRing G Kˣ, monomialRepToGrp K G (fromGrp a) = a := fun a ↦ by
    change monomialRepToGrp K G (∑ o ∈ a.support, a.coeff o • t o) = a; rw [map_sum]
    refine (Finset.sum_congr rfl fun o _ ↦ ?_).trans
      (FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a)
    dsimp only [t]; rw [map_zsmul]; unfold MonomialRepRing.ofBundle; rw [monomialRepToGrp_of]
    congr 1; change GLineBundle.toBurnside (GLineBundle.ofSubcharacter _).canonical = _
    rw [← GLineBundle.toBurnside_congr (GLineBundle.isEquiv_canonical _),
      GLineBundle.toBurnside_ofSubcharacter]
    exact congrArg FiberedBurnsideAlgebra.basis
      (Quotient.out_eq (s := Subcharacter.subcharacterSetoid G Kˣ) o)
  exact { toEquiv := { toFun := monomialRepToGrp K G, invFun := fromGrp,
                       left_inv := fun x ↦ hto_inj (hright (monomialRepToGrp K G x)),
                       right_inv := hright }, map_add' := (monomialRepToGrp K G).map_add }

lemma monomialRepAddEquiv_ofBundle [Finite G] (X : GLineBundle.{u, v, w} K G) :
    monomialRepAddEquiv K G (MonomialRepRing.ofBundle X) = X.toBurnside := by
  change monomialRepToGrp K G (Algebra.GrothendieckAddGroup.of _) = X.toBurnside
  rw [monomialRepToGrp_of]
  exact (GLineBundle.toBurnside_congr (GLineBundle.isEquiv_canonical X)).symm
/-- Multiplication on $D^{\mathbb{K}}(G)$ transported along `monomialRepAddEquiv`. -/
noncomputable def monomialRepMul [Finite G] (x y : MonomialRepRing K G) : MonomialRepRing K G :=
  (monomialRepAddEquiv K G).symm (monomialRepAddEquiv K G x * monomialRepAddEquiv K G y)
lemma monomialRepAddEquiv_mul [Finite G] (x y : MonomialRepRing K G) :
    monomialRepAddEquiv K G (monomialRepMul x y) =
      monomialRepAddEquiv K G x * monomialRepAddEquiv K G y :=
  (monomialRepAddEquiv K G).apply_symm_apply _
noncomputable instance [Finite G] : CommRing (MonomialRepRing K G) :=
  have hinj := (monomialRepAddEquiv K G).injective
  have hmul := monomialRepAddEquiv_mul (K := K) (G := G)
  have hone : monomialRepAddEquiv K G (MonomialRepRing.ofBundle (GLineBundle.unit K G)) = 1 :=
    (monomialRepAddEquiv_ofBundle _).trans GLineBundle.toBurnside_unit
  { one := MonomialRepRing.ofBundle (GLineBundle.unit K G), mul := monomialRepMul
    mul_assoc := fun x y z ↦ hinj (by
      dsimp [HMul.hMul, Mul.mul]; rw [hmul, hmul, hmul, hmul, mul_assoc])
    one_mul := fun x ↦ hinj (by
      dsimp [HMul.hMul, Mul.mul, OfNat.ofNat, One.one]; rw [hmul, hone, one_mul])
    mul_one := fun x ↦ hinj (by
      dsimp [HMul.hMul, Mul.mul, OfNat.ofNat, One.one]; rw [hmul, hone, mul_one])
    zero_mul := fun x ↦ hinj (by dsimp [HMul.hMul, Mul.mul]; rw [hmul, map_zero, zero_mul])
    mul_zero := fun x ↦ hinj (by dsimp [HMul.hMul, Mul.mul]; rw [hmul, map_zero, mul_zero])
    left_distrib := fun x y z ↦ hinj (by
      change monomialRepAddEquiv K G (monomialRepMul x (y + z)) =
        monomialRepAddEquiv K G (monomialRepMul x y + monomialRepMul x z)
      rw [hmul, map_add, map_add, hmul, hmul, left_distrib])
    right_distrib := fun x y z ↦ hinj (by
      change monomialRepAddEquiv K G (monomialRepMul (x + y) z) =
        monomialRepAddEquiv K G (monomialRepMul x z + monomialRepMul y z)
      rw [hmul, map_add, map_add, hmul, hmul, right_distrib])
    mul_comm := fun x y ↦ hinj (by dsimp [HMul.hMul, Mul.mul]; rw [hmul, hmul, mul_comm]) }

variable (K G) in
/-- Ring isomorphism $D^{\mathbb{K}}(G) \simeq+* B^{\mathbb{K}^\times}(G)$ (Example 2.1). -/
noncomputable def monomialRepRingEquiv [Finite G] :
    MonomialRepRing K G ≃+* FiberedBurnsideRing G Kˣ where
  toEquiv := (monomialRepAddEquiv K G).toEquiv
  map_mul' := monomialRepAddEquiv_mul
  map_add' := (monomialRepAddEquiv K G).map_add
/-- `MonomialRepRing.ofBundle` maps `empty` to `0`. -/
@[simp] theorem MonomialRepRing.ofBundle_empty [Finite G] :
    MonomialRepRing.ofBundle (GLineBundle.empty.{u, v, w} K G) = 0 :=
  (monomialRepRingEquiv K G).injective
    (by rw [map_zero]; exact (monomialRepAddEquiv_ofBundle _).trans GLineBundle.toBurnside_empty)
/-- `MonomialRepRing.ofBundle` maps `unit` to `1`. -/
@[simp] theorem MonomialRepRing.ofBundle_unit [Finite G] :
    MonomialRepRing.ofBundle (GLineBundle.unit K G) = 1 := rfl
/-- `MonomialRepRing.ofBundle` sends direct sums to `+`. -/
@[simp] theorem MonomialRepRing.ofBundle_sum [Finite G] (X : GLineBundle.{u, v, w₁} K G)
    (Y : GLineBundle.{u, v, w₂} K G) :
    MonomialRepRing.ofBundle (X.sum Y) = MonomialRepRing.ofBundle X + MonomialRepRing.ofBundle Y :=
  (monomialRepRingEquiv K G).injective (by
    rw [map_add]; exact (monomialRepAddEquiv_ofBundle _).trans
      ((GLineBundle.toBurnside_sum X Y).trans (congrArg₂ (· + ·)
        (monomialRepAddEquiv_ofBundle X).symm (monomialRepAddEquiv_ofBundle Y).symm)))
/-- `MonomialRepRing.ofBundle` sends tensor products to `*`. -/
@[simp] theorem MonomialRepRing.ofBundle_tensorProd [Finite G] (X : GLineBundle.{u, v, w₁} K G)
    (Y : GLineBundle.{u, v, w₂} K G) :
    MonomialRepRing.ofBundle (X.tensorProd Y) =
      MonomialRepRing.ofBundle X * MonomialRepRing.ofBundle Y :=
  (monomialRepRingEquiv K G).injective (by
    rw [map_mul]; exact (monomialRepAddEquiv_ofBundle _).trans
      ((GLineBundle.toBurnside_tensorProd X Y).trans (congrArg₂ (· * ·)
        (monomialRepAddEquiv_ofBundle X).symm (monomialRepAddEquiv_ofBundle Y).symm)))
end MonomialRepRing

/-! ### 6. Non-Vacuity Witness on $S_3$ over $\mathbb{Q}$ -/

section NonVacuity
/-- The sign subcharacter $(S_3, \mathrm{sgn}) \in \mathcal{M}_{S_3}^{\mathbb{Q}^\times}$. -/
def s3SignSubcharacter : Subcharacter (Equiv.Perm (Fin 3)) ℚˣ :=
  ⟨⊤, ((Units.map (Int.castRingHom ℚ).toMonoidHom).comp Equiv.Perm.sign).comp (Subgroup.subtype ⊤)⟩
/-- The $1$-dimensional sign $G$-line bundle on $S_3$ over $\mathbb{Q}$. -/
noncomputable def s3SignBundle : GLineBundle.{0, 0, 0} ℚ (Equiv.Perm (Fin 3)) :=
  GLineBundle.ofSubcharacter s3SignSubcharacter

/-- The sign $S_3$-line bundle is not equivariantly isomorphic to the trivial $S_3$-line bundle. -/
theorem s3SignBundle_not_isEquiv_unit :
    ¬ s3SignBundle.IsEquiv (GLineBundle.unit ℚ (Equiv.Perm (Fin 3))) := by
  classical
  intro h
  have hb := congrArg (fun f : FiberedBurnsideRing (Equiv.Perm (Fin 3)) ℚˣ ↦
    f.coeff (SubcharacterOrbit.mk s3SignSubcharacter)) (GLineBundle.toBurnside_congr h)
  simp only [s3SignBundle, GLineBundle.toBurnside_ofSubcharacter, GLineBundle.toBurnside_unit,
    FiberedBurnsideAlgebra.one_def, FiberedBurnsideAlgebra.coeff_basis, ↓reduceIte] at hb
  by_cases heq : SubcharacterOrbit.mk (⟨⊤, 1⟩ : Subcharacter (Equiv.Perm (Fin 3)) ℚˣ) =
      SubcharacterOrbit.mk s3SignSubcharacter
  · obtain ⟨_, hg⟩ := SubcharacterOrbit.mk_eq_mk_iff.mp heq
    have hswap := congrArg (fun p : Subcharacter (Equiv.Perm (Fin 3)) ℚˣ ↦
      if hm : Equiv.swap 0 1 ∈ p.subgroup then (p.hom ⟨Equiv.swap 0 1, hm⟩ : ℚ) else 0) hg
    simp only [s3SignSubcharacter, Subcharacter.smul_subgroup,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_top, ↓reduceDIte] at hswap
    rw [Subcharacter.smul_hom_apply] at hswap
    change (1 : ℚ) = ((Equiv.Perm.sign (Equiv.swap 0 1) : ℤ) : ℚ) at hswap
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)] at hswap
    norm_num at hswap
  · simp [heq] at hb
end NonVacuity
end Papers.arxiv_2406_14513
