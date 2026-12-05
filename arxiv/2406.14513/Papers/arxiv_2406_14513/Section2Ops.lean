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

public import Papers.arxiv_2406_14513.Section2Biset

/-!
# Section 2 (Part 3): Induction, Restriction, and Frobenius Reciprocity

This module formalizes induction, restriction, and Frobenius reciprocity on $A$-fibered Burnside
algebras from Section 2 of Benjamín García and Alberto G. Raggi-Cárdenas, *On fibered Burnside
rings, fiber change maps and cyclic fiber groups* (`arXiv:2406.14513`, lines 195–196 and 213–225):

1. **Induction (`indAlgMap`)**: $\mathrm{ind}^G_H : B_R^A(H) \to_R B_R^A(G)$ for $H \le G$,
   sending $[K, \varphi]_H \mapsto [K, \varphi]_G$, realized via `indBisetSubgroup H`.
2. **Restriction (`resAlgHom`)**: $\mathrm{res}^G_H : B_R^A(G) \to_{R\text{-alg}} B_R^A(H)$ for
   $H \le G$, sending $[L, \psi]_G \mapsto \sum_{g \in [H \backslash G / L]}
   [H \cap {}^g L, {}^g \psi|_{H \cap {}^g L}]_H$, proved to be a unital $R$-algebra homomorphism
   via the ghost mark homomorphism (`markAlgHom_injective` over $\mathbb{Z}$ and base-change to
   $R$) and realized via `resBisetSubgroup H`.
3. **Frobenius reciprocity**: `indAlgMap_mul_left`
   ($\mathrm{ind}^G_H(x \cdot \mathrm{res}^G_H(y)) = \mathrm{ind}^G_H(x) \cdot y$),
   `indAlgMap_mul_right`
   ($\mathrm{ind}^G_H(\mathrm{res}^G_H(x) \cdot y) = x \cdot \mathrm{ind}^G_H(y)$), and
   `indAlgMap_resAlgHom_eq_mul` ($\mathrm{ind}^G_H(\mathrm{res}^G_H(y)) = [H, 1]_G \cdot y$).

Inflation, deflation, group isomorphism, and subgroup conjugation operations are formalized in
`Papers.arxiv_2406_14513.Section2InflDef`.
-/

@[expose] public section

open scoped Pointwise BigOperators

universe u u₁ u₂ v

namespace Papers.arxiv_2406_14513

open RepresentationTheory

section LinearExtensionHelper

/-- Group isomorphism $K \simeq^* f(K)$ induced by an injective homomorphism $f : H \to^* G$. -/
noncomputable def subgroupMapEquiv {H G : Type*} [Group H] [Group G] (f : H →* G)
    (hf : Function.Injective f) (K : Subgroup H) : K ≃* K.map f where
  toFun x := ⟨f x.1, Subgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩; left_inv x :=
    Subtype.ext (hf (Classical.choose_spec (Subgroup.mem_map.mpr ⟨x.1, x.2, rfl⟩)).2)
  right_inv y := Subtype.ext (Classical.choose_spec y.2).2
  map_mul' _ _ := Subtype.ext (f.map_mul _ _)

lemma subgroupMapEquiv_symm_apply {H G : Type*} [Group H] [Group G] (f : H →* G)
    (hf : Function.Injective f) (K : Subgroup H) {x : H} (hx : x ∈ K) (hfx : f x ∈ K.map f) :
    (subgroupMapEquiv f hf K).symm ⟨f x, hfx⟩ = ⟨x, hx⟩ :=
  (subgroupMapEquiv f hf K).injective (Subtype.ext (Classical.choose_spec hfx).2)

/-- Conjugation isomorphism $H \simeq^* {}^g H$ for $H \le G$ and $g \in G$. -/
def conjSubgroupMulEquiv {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    H ≃* (MulAut.conj g • H : Subgroup G) where
  toFun h := ⟨g * (h : G) * g⁻¹,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by simp [mul_assoc])⟩
  invFun h := ⟨g⁻¹ * (h : G) * g, Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp h.2⟩
  left_inv h := Subtype.ext (by group); right_inv h := Subtype.ext (by group)
  map_mul' _ _ := Subtype.ext (by simp [mul_assoc])

@[simp]
lemma conjSubgroupMulEquiv_coe_apply {G : Type*} [Group G] (H : Subgroup G) (g : G) (h : H) :
    ((conjSubgroupMulEquiv H g h : ↥(MulAut.conj g • H : Subgroup G)) : G) =
      g * (h : G) * g⁻¹ := rfl

@[simp]
lemma conjSubgroupMulEquiv_symm_coe_apply {G : Type*} [Group G] (H : Subgroup G) (g : G)
    (h : ↥(MulAut.conj g • H : Subgroup G)) :
    (((conjSubgroupMulEquiv H g).symm h : H) : G) = g⁻¹ * (h : G) * g := rfl

/-- Lifts a $G$-conjugation-invariant function on `Subcharacter G A` to `SubcharacterOrbit G A`. -/
noncomputable def orbitLift {G A α : Type*} [Group G] [CommGroup A] (f : Subcharacter G A → α)
    (hf : ∀ p q : Subcharacter G A, Subcharacter.subcharacterSetoid G A p q → f p = f q)
    (o : SubcharacterOrbit G A) : α :=
  Quotient.lift f (fun _ _ h ↦ hf _ _ h) o

lemma orbitLift_mk {G A α : Type*} [Group G] [CommGroup A] (f : Subcharacter G A → α)
    (hf : ∀ p q : Subcharacter G A, Subcharacter.subcharacterSetoid G A p q → f p = f q)
    (p : Subcharacter G A) : orbitLift f hf (SubcharacterOrbit.mk p) = f p := rfl

/-- $R$-linear map $B_R^A(G) \to_R B_R^A(H)$ induced by a $G$-conjugation-invariant map on
subcharacters. -/
noncomputable def basisLinearMap {R G H A : Type*} [CommRing R] [Group G] [Group H]
    [CommGroup A] (f : Subcharacter G A → FiberedBurnsideAlgebra R H A)
    (hf : ∀ p q : Subcharacter G A, Subcharacter.subcharacterSetoid G A p q → f p = f q) :
    FiberedBurnsideAlgebra R G A →ₗ[R] FiberedBurnsideAlgebra R H A where
  toFun a := a.toFinsupp.sum fun o r ↦ r • orbitLift f hf o; map_add' a b := by
    rw [FiberedBurnsideAlgebra.toFinsupp_add]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_smul R _) fun _ _ _ ↦ add_smul _ _ _
  map_smul' r a := by
    rw [FiberedBurnsideAlgebra.toFinsupp_smul, RingHom.id_apply,
      Finsupp.sum_smul_index (h := fun o (c : R) ↦ c • orbitLift f hf o) (fun _ ↦ zero_smul R _),
      Finsupp.smul_sum]
    exact Finsupp.sum_congr fun _ _ ↦ mul_smul _ _ _

lemma basisLinearMap_basis {R G H A : Type*} [CommRing R] [Group G] [Group H]
    [CommGroup A] (f : Subcharacter G A → FiberedBurnsideAlgebra R H A)
    (hf : ∀ p q : Subcharacter G A, Subcharacter.subcharacterSetoid G A p q → f p = f q)
    (p : Subcharacter G A) :
    basisLinearMap f hf (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk p)) = f p := by
  simp [basisLinearMap, FiberedBurnsideAlgebra.toFinsupp_basis, Finsupp.sum_single_index,
    orbitLift_mk]

/-- $R$-linear map $B_R^A(G) \to_R B_R^A(H)$ sending each basis orbit $[p]_G$ to $[F(p)]_H$. -/
noncomputable def subcharBasisMap {R G H A : Type*} [CommRing R] [Group G] [Group H]
    [CommGroup A] (F : Subcharacter G A → Subcharacter H A) (hF : ∀ p q : Subcharacter G A,
      Subcharacter.subcharacterSetoid G A p q → Subcharacter.subcharacterSetoid H A (F p) (F q)) :
    FiberedBurnsideAlgebra R G A →ₗ[R] FiberedBurnsideAlgebra R H A :=
  basisLinearMap (fun p ↦ FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk (F p)))
    (fun _ _ h ↦ congrArg FiberedBurnsideAlgebra.basis (Quotient.sound (hF _ _ h)))

lemma subcharBasisMap_basis {R G H A : Type*} [CommRing R] [Group G] [Group H]
    [CommGroup A] (F : Subcharacter G A → Subcharacter H A) (hF : ∀ p q : Subcharacter G A,
      Subcharacter.subcharacterSetoid G A p q → Subcharacter.subcharacterSetoid H A (F p) (F q))
    (p : Subcharacter G A) :
    subcharBasisMap (R := R) F hF (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk p)) =
      FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk (F p)) :=
  basisLinearMap_basis _ _ p

lemma subcharBasisMap_one {R G H A : Type*} [CommRing R] [Group G]
    [Group H] [CommGroup A] (F : Subcharacter G A → Subcharacter H A)
    (hF : ∀ p q : Subcharacter G A,
      Subcharacter.subcharacterSetoid G A p q → Subcharacter.subcharacterSetoid H A (F p) (F q))
    (hone : F ⟨⊤, 1⟩ = ⟨⊤, 1⟩) : subcharBasisMap (R := R) F hF 1 = 1 := by
  rw [FiberedBurnsideAlgebra.one_def, FiberedBurnsideAlgebra.one_def, subcharBasisMap_basis, hone]

lemma subcharBasisMap_mul_of_equiv {R G H A : Type*} [CommRing R] [Group G] [Finite G]
    [Group H] [Finite H] [CommGroup A] (F : Subcharacter G A → Subcharacter H A)
    (hF : ∀ p q : Subcharacter G A,
      Subcharacter.subcharacterSetoid G A p q → Subcharacter.subcharacterSetoid H A (F p) (F q))
    (hpair : ∀ p₁ p₂ : Subcharacter G A, ∃ e :
      DoubleCoset.Quotient (p₁.subgroup : Set G) (p₂.subgroup : Set G) ≃
      DoubleCoset.Quotient ((F p₁).subgroup : Set H) ((F p₂).subgroup : Set H),
      ∀ d, subcharBasisMap (R := R) F hF
        (FiberedBurnsideAlgebra.basis (FiberedBurnsideAlgebra.doubleCosetTerm p₁ p₂ d)) =
        FiberedBurnsideAlgebra.basis (R := R)
          (FiberedBurnsideAlgebra.doubleCosetTerm (F p₁) (F p₂) (e d)))
    (a b : FiberedBurnsideAlgebra R G A) :
    subcharBasisMap F hF (a * b) = subcharBasisMap F hF a * subcharBasisMap F hF b := by
  classical
  have hlhs : subcharBasisMap (R := R) F hF (a * b) =
      ∑ o₁ ∈ a.support, ∑ o₂ ∈ b.support,
        (a.coeff o₁ * b.coeff o₂) •
          subcharBasisMap F hF
            (FiberedBurnsideAlgebra.basis o₁ * FiberedBurnsideAlgebra.basis o₂) := by
    conv_lhs =>
      rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a,
        ← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis b, Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← mul_smul, map_sum, map_smul]
  have hrhs : subcharBasisMap (R := R) F hF a * subcharBasisMap (R := R) F hF b =
      ∑ o₁ ∈ a.support, ∑ o₂ ∈ b.support,
        (a.coeff o₁ * b.coeff o₂) •
          (subcharBasisMap F hF (FiberedBurnsideAlgebra.basis o₁) *
            subcharBasisMap F hF (FiberedBurnsideAlgebra.basis o₂)) := by
    conv_lhs =>
      rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a,
        ← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis b, map_sum, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_smul, smul_mul_assoc, mul_smul_comm, ← mul_smul]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun o₁ _ ↦ Finset.sum_congr rfl fun o₂ _ ↦ ?_
  congr 1
  induction o₁ using SubcharacterOrbit.ind with | h p₁ =>
  induction o₂ using SubcharacterOrbit.ind with | h p₂ =>
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (p₁.subgroup : Set G) (p₂.subgroup : Set G))
  let _ := Fintype.ofFinite
    (DoubleCoset.Quotient ((F p₁).subgroup : Set H) ((F p₂).subgroup : Set H))
  obtain ⟨e, he⟩ := hpair p₁ p₂
  simp only [subcharBasisMap_basis, FiberedBurnsideAlgebra.basis_mul_basis,
    FiberedBurnsideAlgebra.basisMul_mk, map_sum]
  refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  have hx := he x
  rw [FiberedBurnsideAlgebra.doubleCosetTerm_apply,
    FiberedBurnsideAlgebra.doubleCosetTerm_apply, subcharBasisMap_basis] at hx
  exact hx

lemma eq_transitiveBisetAlgMap_of_unit {R G H A : Type*} [CommRing R] [Group G] [Finite G]
    [Group H] [Finite H] [CommGroup A] (L : FiberedBurnsideAlgebra R G A →ₗ[R]
      FiberedBurnsideAlgebra R H A) (E : Subgroup (H × G)) (hsurj : ∀ g : G, g ∈ rightProj E)
    (hbasis : ∀ p : Subcharacter G A, L (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk p)) =
        transitiveBisetDoubleCosetTerm R E p (DoubleCoset.mk (rightProj E) p.subgroup 1)) :
    ∀ x : FiberedBurnsideAlgebra R G A, L x = transitiveBisetAlgMap R E x := by
  classical
  intro x; rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_; induction o using SubcharacterOrbit.ind with | h p =>
  simp_rw [map_smul]; congr 1; rw [hbasis p, transitiveBisetAlgMap_basis]
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G))
  let e : Unit ≃ DoubleCoset.Quotient (rightProj E : Set G) (p.subgroup : Set G) :=
    { toFun := fun _ ↦ DoubleCoset.mk (rightProj E) p.subgroup 1
      invFun := fun _ ↦ (), left_inv := fun _ ↦ rfl
      right_inv := fun d ↦ Quotient.inductionOn' d fun g ↦
        DoubleCoset.eq.mpr ⟨g, hsurj g, 1, p.subgroup.one_mem, by group⟩ }
  rw [← Fintype.sum_equiv e
    (fun _ ↦ transitiveBisetDoubleCosetTerm R E p (DoubleCoset.mk (rightProj E) p.subgroup 1))
    (transitiveBisetDoubleCosetTerm R E p) (fun _ ↦ rfl), Fintype.sum_unique]
end LinearExtensionHelper

/-! ### 1. Induction $\mathrm{ind}^G_H : B_R^A(H) \to_R B_R^A(G)$ -/

section InductionOp
variable {G : Type u} {A : Type v} [Group G] [CommGroup A]

/-- View an $A$-subcharacter $(K, \varphi)$ of $H \le G$ as an $A$-subcharacter of $G$. -/
noncomputable def indSubcharacter (H : Subgroup G) (p : Subcharacter H A) : Subcharacter G A where
  subgroup := p.subgroup.map H.subtype
  hom := p.hom.comp (subgroupMapEquiv H.subtype H.subtype_injective p.subgroup).symm.toMonoidHom

lemma indSubcharacter_def (H : Subgroup G) (p : Subcharacter H A) :
    indSubcharacter H p =
      ⟨p.subgroup.map H.subtype,
        p.hom.comp (subgroupMapEquiv H.subtype H.subtype_injective p.subgroup).symm.toMonoidHom⟩ :=
  rfl

@[simp]
lemma indSubcharacter_subgroup (H : Subgroup G) (p : Subcharacter H A) :
    (indSubcharacter H p).subgroup = p.subgroup.map H.subtype := rfl

@[simp]
lemma indSubcharacter_hom (H : Subgroup G) (p : Subcharacter H A) :
    (indSubcharacter H p).hom =
      p.hom.comp (subgroupMapEquiv H.subtype H.subtype_injective p.subgroup).symm.toMonoidHom :=
  rfl

lemma indSubcharacter_conj (H : Subgroup G) (h : H) (p : Subcharacter H A) :
    indSubcharacter H (h • p) = (h : G) • indSubcharacter H p := by
  apply Subcharacter.ext
  · ext g; simp only [indSubcharacter, Subgroup.mem_map, Subgroup.coe_subtype,
      Subcharacter.smul_subgroup, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]; refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨h⁻¹ * x * h, by simpa [MulAut.smul_def, mul_assoc] using hx, by simp [mul_assoc]⟩
    · rintro ⟨x, hx, hgx⟩; exact ⟨h * x * h⁻¹, by simpa [MulAut.smul_def, mul_assoc] using hx,
        by simpa [mul_assoc] using congr_arg (fun z ↦ (h : G) * z * (h : G)⁻¹) hgx⟩
  · intro g hg₁ hg₂; have hg₁' : g ∈ (h • p).subgroup.map H.subtype := hg₁
    rcases (Subgroup.mem_map).mp hg₁' with ⟨x, hx, rfl⟩
    have hgx : (h : G)⁻¹ * (x : G) * (h : G) ∈ p.subgroup.map H.subtype :=
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hg₂
    have hx' : h⁻¹ * x * h ∈ p.subgroup := by
      rcases (Subgroup.mem_map).mp hgx with ⟨y, hy, hyx⟩
      have hy_eq : y = h⁻¹ * x * h := H.subtype_injective hyx; rwa [hy_eq] at hy
    have hgx' : H.subtype (h⁻¹ * x * h) ∈ p.subgroup.map H.subtype := by
      simpa [mul_assoc] using hgx
    have heq₁ := subgroupMapEquiv_symm_apply H.subtype H.subtype_injective (h • p).subgroup hx hg₁
    have heq₂ := subgroupMapEquiv_symm_apply H.subtype H.subtype_injective p.subgroup hx' hgx'
    change (h • p).hom ((subgroupMapEquiv H.subtype H.subtype_injective (h • p).subgroup).symm
      ⟨H.subtype x, hg₁⟩) = ((h : G) • indSubcharacter H p).hom ⟨H.subtype x, hg₂⟩
    rw [heq₁, Subcharacter.smul_hom_apply, Subcharacter.smul_hom_apply]
    change p.hom ⟨h⁻¹ * x * h, hx'⟩ =
      p.hom ((subgroupMapEquiv H.subtype H.subtype_injective p.subgroup).symm
        ⟨H.subtype (h⁻¹ * x * h), hgx'⟩); rw [heq₂]

/-- The $R$-linear induction map $\mathrm{ind}^G_H : B_R^A(H) \to_R B_R^A(G)$ sending
$[K, \varphi]_H \mapsto [K, \varphi]_G$. -/
noncomputable def indAlgMap (R : Type*) [CommRing R] (H : Subgroup G) :
    FiberedBurnsideAlgebra R H A →ₗ[R] FiberedBurnsideAlgebra R G A :=
  subcharBasisMap (indSubcharacter H) fun _ _ h ↦ by
    rcases MulAction.orbitRel_apply.mp h with ⟨c, rfl⟩
    exact MulAction.orbitRel_apply.mpr ⟨(c : G), (indSubcharacter_conj H c _).symm⟩

/-- Evaluating `indAlgMap` on a basis element $[K, \varphi]_H$. -/
@[simp]
theorem indAlgMap_basis (R : Type*) [CommRing R] (H : Subgroup G) (p : Subcharacter H A) :
    indAlgMap R H (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk p)) =
      FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk (indSubcharacter H p)) :=
  subcharBasisMap_basis _ _ p

/-- $\mathrm{ind}^G_H([H, 1]_H) = [H, 1]_G$. -/
@[simp]
theorem indAlgMap_one (R : Type*) [CommRing R] (H : Subgroup G) :
    indAlgMap R H 1 = FiberedBurnsideAlgebra.basis
      (SubcharacterOrbit.mk ({ subgroup := H, hom := 1 } : Subcharacter G A)) := by
  conv_lhs => rw [FiberedBurnsideAlgebra.one_def, indAlgMap_basis]
  congr 2
  refine Subcharacter.ext (by
    ext g; simp only [indSubcharacter, Subgroup.mem_map, Subgroup.coe_subtype]
    exact ⟨fun ⟨x, _, hxg⟩ ↦ hxg ▸ x.2, fun hg ↦ ⟨⟨g, hg⟩, Subgroup.mem_top _, rfl⟩⟩)
    fun _ _ _ ↦ rfl

/-- The canonical subgroup $\{(h, h) \mid h \in H\} \le G \times H$ realizing
$\mathrm{ind}^G_H$ as a transitive biset operation. -/
def indBisetSubgroup (H : Subgroup G) : Subgroup (G × H) :=
  Subgroup.map (H.subtype.prod (MonoidHom.id H)) ⊤

/-- Induction $\mathrm{ind}^G_H$ agrees with `transitiveBisetAlgMap R (indBisetSubgroup H)`. -/
theorem indAlgMap_eq_transitiveBisetAlgMap (R : Type*) [CommRing R] (H : Subgroup G)
    [Finite H] [Finite G] (x : FiberedBurnsideAlgebra R H A) :
    indAlgMap R H x = transitiveBisetAlgMap R (indBisetSubgroup H) x := by
  refine eq_transitiveBisetAlgMap_of_unit (A := A) (indAlgMap R H) (indBisetSubgroup H)
    (fun h ↦ (mem_rightProj_iff _ h).mpr ⟨(h : G), ⟨h, Subgroup.mem_top h, rfl⟩⟩) (fun p ↦ ?_) x
  rw [indAlgMap_basis, transitiveBisetDoubleCosetTerm_mk]
  have hker : mackeyKerCond (indBisetSubgroup H) p 1 := by
    intro k hk; have hk' : (k : H) ∈ rightKernel (indBisetSubgroup H) := by
      simpa [MulAut.smul_def, mul_assoc] using
        Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hk.1
    rcases (mem_rightKernel_iff _ (k : H)).mp hk' with ⟨h', _, hhh⟩; rw [Prod.mk.injEq] at hhh
    dsimp only [MonoidHom.prod_apply, MonoidHom.id_apply, Subgroup.coe_subtype] at hhh
    have hh1 : h' = 1 := Subtype.ext hhh.1; subst hh1
    have : k = 1 := Subtype.ext hhh.2.symm; simp [this]
  simp only [eq_true hker, ↓reduceDIte]; congr 2; apply Subcharacter.ext
  · ext g; change g ∈ p.subgroup.map H.subtype ↔ g ∈ mackeySubgroup (indBisetSubgroup H) p 1
    rw [Subgroup.mem_map, mem_mackeySubgroup_iff]
    refine ⟨fun ⟨h, hhK, hhg⟩ ↦ ⟨h, ⟨h, Subgroup.mem_top h, Prod.ext hhg rfl⟩,
      by simpa using hhK⟩, ?_⟩; rintro ⟨h, ⟨h', _, hhg⟩, hhK⟩; rw [Prod.mk.injEq] at hhg
    dsimp only [MonoidHom.prod_apply, MonoidHom.id_apply, Subgroup.coe_subtype] at hhg
    obtain ⟨rfl, rfl⟩ := hhg; exact ⟨h', by simpa using hhK, rfl⟩
  · intro g hg₁ hg₂; have hg₁' : g ∈ p.subgroup.map H.subtype := hg₁
    rcases (Subgroup.mem_map).mp hg₁' with ⟨h, hhK, rfl⟩; have hmackey :=
      mackeyHom_apply_of_mem hker hg₂ ⟨h, Subgroup.mem_top h, rfl⟩ (by simpa using hhK)
    have heq := subgroupMapEquiv_symm_apply H.subtype H.subtype_injective p.subgroup hhK hg₁
    exact (congrArg p.hom heq).trans ((congrArg p.hom (Subtype.ext (by simp))).trans hmackey.symm)

end InductionOp

/-! ### 2. Restriction $\mathrm{res}^G_H : B_R^A(G) \to_{R\text{-alg}} B_R^A(H)$ -/

section RestrictionOp

variable {G : Type u} {A : Type v} [Group G] [CommGroup A]

/-- Canonical inclusion $K \cap H \hookrightarrow K$ viewed as a homomorphism from
`K.subgroupOf H` to `K`. -/
def subgroupOfIncl (H K : Subgroup G) : K.subgroupOf H →* K where
  toFun x := ⟨(x.1 : G), x.2⟩; map_one' := rfl; map_mul' _ _ := rfl

/-- Restrict an $A$-subcharacter $q = (L, \psi)$ of $G$ to $H \le G$, yielding
$(H \cap L, \psi|_{H \cap L})$. -/
def resSubcharacter (H : Subgroup G) (q : Subcharacter G A) : Subcharacter H A where
  subgroup := q.subgroup.subgroupOf H; hom := q.hom.comp (subgroupOfIncl H q.subgroup)

lemma resSubcharacter_conj (H : Subgroup G) (h : H) (q : Subcharacter G A) :
    resSubcharacter H ((h : G) • q) = h • resSubcharacter H q := by
  apply Subcharacter.ext
  · ext x; simp only [resSubcharacter, Subgroup.mem_subgroupOf, Subcharacter.smul_subgroup,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.coe_inv,
      MulAut.conj_symm_apply, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
  · intro x hx₁ hx₂
    change ((h : G) • q).hom ⟨(x : G), hx₁⟩ = q.hom ⟨(h : G)⁻¹ * (x : G) * (h : G), _⟩
    rw [Subcharacter.smul_hom_apply]

/-- Double-coset summand $[H \cap {}^g L, {}^g \psi|_{H \cap {}^g L}]_H$ in $\mathrm{res}^G_H$. -/
noncomputable def resDoubleCosetTerm (R : Type*) [CommRing R] (H : Subgroup G)
    (q : Subcharacter G A) :
    DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G) → FiberedBurnsideAlgebra R H A :=
  Quotient.lift
    (fun g : G ↦ FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk (resSubcharacter H (g • q))))
    (fun g₁ g₂ hrel ↦ by
      obtain ⟨h₀, hh₀, l, hl, rfl⟩ := DoubleCoset.rel_iff.mp hrel
      have h12 : (h₀ * g₁ * l) • q = h₀ • (g₁ • q) := by
        rw [mul_smul, mul_smul, Subcharacter.subgroup_le_stabilizer q hl]
      rw [h12, resSubcharacter_conj H ⟨h₀, hh₀⟩ (g₁ • q),
        ← SubcharacterOrbit.conj_smul_mk ⟨h₀, hh₀⟩])

@[simp]
lemma resDoubleCosetTerm_mk (R : Type*) [CommRing R] (H : Subgroup G)
    (q : Subcharacter G A) (g : G) : resDoubleCosetTerm R H q (DoubleCoset.mk H q.subgroup g) =
      FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk (resSubcharacter H (g • q))) := rfl

/-- Representative-level formula for $\mathrm{res}^G_H([L, \psi]_G)$. -/
noncomputable def resPair [Finite G] (R : Type*) [CommRing R] (H : Subgroup G)
    (q : Subcharacter G A) : FiberedBurnsideAlgebra R H A :=
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G))
  ∑ d : DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G), resDoubleCosetTerm R H q d

lemma resPair_congr [Finite G] (R : Type*) [CommRing R] (H : Subgroup G)
    {p q : Subcharacter G A} (h : Subcharacter.subcharacterSetoid G A p q) :
    resPair R H p = resPair R H q := by
  classical
  rcases MulAction.orbitRel_apply.mp h with ⟨c, rfl⟩
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G))
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (H : Set G) ((c • q).subgroup : Set G))
  let e : DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G) ≃
      DoubleCoset.Quotient (H : Set G) ((c • q).subgroup : Set G) :=
    Quotient.congr (Equiv.mulRight c⁻¹) fun g₁ g₂ ↦ by
      rw [DoubleCoset.rel_iff, DoubleCoset.rel_iff]
      refine ⟨fun ⟨u, hu, k, hk, hg⟩ ↦ ⟨u, hu, c * k * c⁻¹,
          Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by simpa [mul_assoc] using hk), ?_⟩,
        fun ⟨u, hu, k, hk, hg⟩ ↦ ⟨u, hu, c⁻¹ * k * c,
          by simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hk, ?_⟩⟩
      · dsimp only [Equiv.coe_mulRight]; rw [hg]; group
      · dsimp only [Equiv.coe_mulRight] at hg; simpa [mul_assoc] using congr_arg (· * c) hg
  refine (Fintype.sum_equiv e (resDoubleCosetTerm R H q)
    (resDoubleCosetTerm R H (c • q)) fun d ↦ ?_).symm
  induction d using Quotient.inductionOn' with | h g =>
  change resDoubleCosetTerm R H q (DoubleCoset.mk H q.subgroup g) =
    resDoubleCosetTerm R H (c • q) (DoubleCoset.mk H (c • q).subgroup (g * c⁻¹))
  rw [resDoubleCosetTerm_mk, resDoubleCosetTerm_mk]; congr 2; rw [mul_smul, inv_smul_smul]

/-- The $R$-linear restriction map $\mathrm{res}^G_H : B_R^A(G) \to_R B_R^A(H)$ sending
$[L, \psi]_G \mapsto \sum_{g \in [H \backslash G / L]}
[H \cap {}^g L, {}^g \psi|_{H \cap {}^g L}]_H$. -/
noncomputable def resLinearMap [Finite G] (R : Type*) [CommRing R] (H : Subgroup G) :
    FiberedBurnsideAlgebra R G A →ₗ[R] FiberedBurnsideAlgebra R H A :=
  basisLinearMap (resPair R H) fun _ _ h ↦ resPair_congr R H h

@[simp]
theorem resLinearMap_basis (R : Type*) [CommRing R] [Finite G] (H : Subgroup G)
    (q : Subcharacter G A) :
    resLinearMap R H (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q)) =
      let _ := Fintype.ofFinite (DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G))
      ∑ d : DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G), resDoubleCosetTerm R H q d :=
  basisLinearMap_basis _ _ q

/-- The canonical subgroup $\{(h, h) \mid h \in H\} \le H \times G$ realizing
$\mathrm{res}^G_H$ as a transitive biset operation. -/
def resBisetSubgroup (H : Subgroup G) : Subgroup (H × G) :=
  Subgroup.map ((MonoidHom.id H).prod H.subtype) ⊤

/-- Restriction $\mathrm{res}^G_H$ agrees with `transitiveBisetAlgMap R (resBisetSubgroup H)`. -/
theorem resLinearMap_eq_transitiveBisetAlgMap (R : Type*) [CommRing R] (H : Subgroup G)
    [Finite H] [Finite G] (x : FiberedBurnsideAlgebra R G A) :
    resLinearMap R H x = transitiveBisetAlgMap R (resBisetSubgroup H) x := by
  classical
  rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_; induction o using SubcharacterOrbit.ind with | h q =>
  simp_rw [map_smul]; congr 1; rw [resLinearMap_basis, transitiveBisetAlgMap_basis]
  have hproj : rightProj (resBisetSubgroup H) = H := by
    ext g; rw [mem_rightProj_iff]
    refine ⟨?_, fun hg ↦ ⟨⟨g, hg⟩, ⟨⟨g, hg⟩, Subgroup.mem_top _, rfl⟩⟩⟩
    rintro ⟨h, ⟨h', _, hhg⟩⟩; rw [Prod.mk.injEq] at hhg; rw [← hhg.2]; exact h'.2
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G))
  let _ := Fintype.ofFinite
    (DoubleCoset.Quotient (rightProj (resBisetSubgroup H) : Set G) (q.subgroup : Set G))
  let e : DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G) ≃
      DoubleCoset.Quotient (rightProj (resBisetSubgroup H) : Set G) (q.subgroup : Set G) :=
    Quotient.congr (Equiv.refl G) fun g₁ g₂ ↦ by rw [hproj]; rfl
  refine Fintype.sum_equiv e (resDoubleCosetTerm R H q)
    (transitiveBisetDoubleCosetTerm R (resBisetSubgroup H) q) fun d ↦ ?_
  induction d using Quotient.inductionOn' with | h g =>
  change resDoubleCosetTerm R H q (DoubleCoset.mk H q.subgroup g) =
    transitiveBisetDoubleCosetTerm R (resBisetSubgroup H) q
      (DoubleCoset.mk (rightProj (resBisetSubgroup H)) q.subgroup g)
  rw [resDoubleCosetTerm_mk, transitiveBisetDoubleCosetTerm_mk]
  have hker : mackeyKerCond (resBisetSubgroup H) q g := by
    intro k hk; have hk' : g * (k : G) * g⁻¹ ∈ rightKernel (resBisetSubgroup H) := by
      simpa [MulAut.smul_def, mul_assoc] using
        Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hk.1
    rcases (mem_rightKernel_iff _ _).mp hk' with ⟨h', _, h1k⟩; rw [Prod.mk.injEq] at h1k
    dsimp only [MonoidHom.prod_apply, MonoidHom.id_apply, Subgroup.coe_subtype] at h1k
    have hh1 : h' = 1 := h1k.1; subst hh1; have hk1 : (k : G) = 1 := by
      simpa [mul_assoc] using congr_arg (fun z ↦ g⁻¹ * z * g) h1k.2.symm
    have : k = 1 := Subtype.ext hk1; simp [this]
  simp only [eq_true hker, ↓reduceDIte]; congr 2; apply Subcharacter.ext
  · ext h; change h ∈ (resSubcharacter H (g • q)).subgroup ↔
      h ∈ mackeySubgroup (resBisetSubgroup H) q g; rw [mem_mackeySubgroup_iff]
    have hiff : h ∈ (resSubcharacter H (g • q)).subgroup ↔ g⁻¹ * (h : G) * g ∈ q.subgroup := by
      simp [resSubcharacter, Subgroup.mem_subgroupOf, Subcharacter.smul_subgroup,
        Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, mul_assoc]
    rw [hiff]
    refine ⟨fun hhK ↦ ⟨(h : G), ⟨h, Subgroup.mem_top h, rfl⟩, hhK⟩, ?_⟩
    rintro ⟨y, ⟨h', _, hy⟩, hyK⟩; rw [Prod.mk.injEq] at hy
    dsimp only [MonoidHom.prod_apply, MonoidHom.id_apply, Subgroup.coe_subtype] at hy
    obtain ⟨rfl, rfl⟩ := hy; exact hyK
  · intro h hh₁ hh₂; have hh₁' : g⁻¹ * (h : G) * g ∈ q.subgroup := by
      simpa [resSubcharacter, Subgroup.mem_subgroupOf, Subcharacter.smul_subgroup,
        Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, mul_assoc] using hh₁
    have hmackey := mackeyHom_apply_of_mem hker hh₂ ⟨h, Subgroup.mem_top h, rfl⟩ hh₁'
    exact hmackey.symm

/-- Canonical group isomorphism $\mathrm{Hom}(K.\mathrm{map}\,H.\mathrm{subtype}, A) \simeq^*
\mathrm{Hom}(K, A)$ induced by restricting along $K \simeq^* K.\mathrm{map}\,H.\mathrm{subtype}$. -/
noncomputable def resGhostPrecompEquiv (H : Subgroup G) (K : Subgroup H) :
    ((K.map H.subtype) →* A) ≃* (K →* A) where
  toFun ψ := ψ.comp (subgroupMapEquiv H.subtype H.subtype_injective K).toMonoidHom
  invFun φ := φ.comp (subgroupMapEquiv H.subtype H.subtype_injective K).symm.toMonoidHom
  left_inv ψ := by
    ext x; dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    exact congrArg ψ ((subgroupMapEquiv H.subtype H.subtype_injective K).apply_symm_apply x)
  right_inv φ := by
    ext x; dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    exact congrArg φ ((subgroupMapEquiv H.subtype H.subtype_injective K).symm_apply_apply x)
  map_mul' _ _ := by ext x; rfl

/-- The ghost-ring restriction $R$-algebra homomorphism
$\widetilde{B_R^A}(G) \to_{R\text{-alg}} \widetilde{B_R^A}(H)$ sending
$f \mapsto (K \mapsto f(K)|_K)$. -/
noncomputable def resGhostAlgHom (R : Type*) [CommRing R] (H : Subgroup G) :
    GhostRing R G A →ₐ[R] GhostRing R H A where
  toFun f := ⟨fun K ↦ MonoidAlgebra.mapDomain (resGhostPrecompEquiv H K) (f.1 (K.map H.subtype)),
    fun h K ↦ by
      ext φ; let p : Subcharacter H A := ⟨MulAut.conj h • K, φ⟩; let q : Subcharacter H A := ⟨K,
        { toFun := fun x ↦ φ ⟨h * (x : H) * h⁻¹,
            Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by simp [mul_assoc])⟩,
          map_one' := by convert map_one φ; ext; simp, map_mul' := fun _ _ ↦ by
            rw [← map_mul]; exact congrArg φ (Subtype.ext (by simp [mul_assoc])) }⟩
      have hpq : p = h • q := by
        apply Subcharacter.ext
        · rfl
        · intro x _ _
          dsimp only [p, q, Subcharacter.smul_hom_apply, MonoidHom.coe_mk, OneHom.coe_mk]
          exact congrArg φ (Subtype.ext (by group))
      have hL : (MonoidAlgebra.mapDomain (resGhostPrecompEquiv H (MulAut.conj h • K))
          (f.1 ((MulAut.conj h • K).map H.subtype))).coeff φ =
          ghostCoeff f (indSubcharacter H p) := by
        change (MonoidAlgebra.mapDomain (resGhostPrecompEquiv H p.subgroup)
          (f.1 (indSubcharacter H p).subgroup)).coeff p.hom = _
        rw [← (resGhostPrecompEquiv H p.subgroup).apply_symm_apply p.hom]
        exact Finsupp.mapDomain_apply_of_injective (resGhostPrecompEquiv H p.subgroup).injective _ _
      have hR : (MonoidAlgebra.mapDomain (Subcharacter.conjHom h)
          (MonoidAlgebra.mapDomain (resGhostPrecompEquiv H K) (f.1 (K.map H.subtype)))).coeff φ =
          ghostCoeff f (indSubcharacter H q) := by
        have hconj_eq : φ = Subcharacter.conjHom h q.hom := by
          ext ⟨x, _⟩; dsimp only [q, Subcharacter.conjHom_apply, MonoidHom.coe_mk, OneHom.coe_mk]
          exact congrArg φ (Subtype.ext (by group))
        have hinj : Function.Injective (Subcharacter.conjHom (A := A) (H := K) h) := by
          intro ψ₁ ψ₂ hψ
          ext x
          obtain ⟨y, hy⟩ := x
          have hy' : h * y * h⁻¹ ∈ MulAut.conj h • K :=
            Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr (by
              change (MulAut.conj h)⁻¹ • (h * y * h⁻¹) ∈ K
              simpa [MulAut.smul_def, mul_assoc] using hy)
          have h1 := DFunLike.congr_fun hψ ⟨h * y * h⁻¹, hy'⟩
          dsimp only [Subcharacter.conjHom_apply] at h1
          exact (congrArg ψ₁ (Subtype.ext (by group))).symm.trans
            (h1.trans (congrArg ψ₂ (Subtype.ext (by group))))
        rw [hconj_eq]
        have hmap : (MonoidAlgebra.mapDomain (Subcharacter.conjHom h)
            (MonoidAlgebra.mapDomain (resGhostPrecompEquiv H K)
              (f.1 (K.map H.subtype)))).coeff (Subcharacter.conjHom h q.hom) =
            (MonoidAlgebra.mapDomain (resGhostPrecompEquiv H K)
              (f.1 (K.map H.subtype))).coeff q.hom :=
          Finsupp.mapDomain_apply_of_injective hinj _ _
        rw [hmap]
        change (MonoidAlgebra.mapDomain (resGhostPrecompEquiv H q.subgroup)
          (f.1 (indSubcharacter H q).subgroup)).coeff q.hom = _
        rw [← (resGhostPrecompEquiv H q.subgroup).apply_symm_apply q.hom]
        exact Finsupp.mapDomain_apply_of_injective (resGhostPrecompEquiv H q.subgroup).injective _ _
      exact hL.trans ((congrArg (ghostCoeff f)
        ((congrArg (indSubcharacter H) hpq).trans (indSubcharacter_conj H h q))).trans
        ((ghostCoeff_conj f (h : G) (indSubcharacter H q)).trans hR.symm))⟩; map_one' := by
    apply GhostRing.ext_coeff; intro p; rw [ghostCoeff_def, ghostCoeff_def]
    change (MonoidAlgebra.mapDomain (resGhostPrecompEquiv H p.subgroup) 1).coeff p.hom =
      (1 : MonoidAlgebra R (p.subgroup →* A)).coeff p.hom; rw [MonoidAlgebra.mapDomain_one]
  map_mul' f₁ f₂ := by
    apply GhostRing.ext_coeff; intro (p : Subcharacter H A)
    let m := MonoidAlgebra.mapDomainAlgHom R R
      (resGhostPrecompEquiv (G := G) (A := A) H p.subgroup).toMonoidHom
    change (m (f₁.1 _ * f₂.1 _)).coeff p.hom = (m (f₁.1 _) * m (f₂.1 _)).coeff p.hom
    rw [map_mul]
  map_zero' := by
    apply GhostRing.ext_coeff; intro p; rw [ghostCoeff_def, ghostCoeff_zero]
    change (MonoidAlgebra.mapDomain (resGhostPrecompEquiv H p.subgroup) 0).coeff p.hom = 0
    rw [MonoidAlgebra.mapDomain_zero]; rfl
  map_add' f₁ f₂ := by
    apply GhostRing.ext_coeff; intro p; rw [ghostCoeff_def, ghostCoeff_add, ghostCoeff_def,
      ghostCoeff_def]
    change (MonoidAlgebra.mapDomain (resGhostPrecompEquiv H p.subgroup)
        (f₁.1 _ + f₂.1 _)).coeff p.hom =
      (MonoidAlgebra.mapDomain (resGhostPrecompEquiv H p.subgroup) (f₁.1 _)).coeff p.hom +
        (MonoidAlgebra.mapDomain (resGhostPrecompEquiv H p.subgroup) (f₂.1 _)).coeff p.hom
    rw [MonoidAlgebra.mapDomain_add]; rfl
  commutes' r := by
    apply GhostRing.ext_coeff; intro p; rw [ghostCoeff_def, ghostCoeff_def]
    change (MonoidAlgebra.mapDomain (resGhostPrecompEquiv H p.subgroup)
        (MonoidAlgebra.single 1 r)).coeff p.hom = (MonoidAlgebra.single 1 r).coeff p.hom
    rw [MonoidAlgebra.mapDomain_single, map_one]

lemma ghostCoeff_resGhostAlgHom (R : Type*) [CommRing R] (H : Subgroup G)
    (f : GhostRing R G A) (p : Subcharacter H A) :
    ghostCoeff (resGhostAlgHom R H f) p = ghostCoeff f (indSubcharacter H p) := by
  have hinj := (resGhostPrecompEquiv (G := G) (A := A) H p.subgroup).injective
  let e := resGhostPrecompEquiv (G := G) (A := A) H p.subgroup
  change (Finsupp.mapDomain e (f.1 (p.subgroup.map H.subtype)).coeff) p.hom =
    (f.1 (p.subgroup.map H.subtype)).coeff (e.symm p.hom)
  conv_lhs => rw [← e.apply_symm_apply p.hom]
  exact Finsupp.mapDomain_apply_of_injective hinj
    (f.1 (p.subgroup.map H.subtype)).coeff (e.symm p.hom)

lemma ghostCoeff_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (g : ι → GhostRing R G A) (p : Subcharacter G A) :
    ghostCoeff (∑ i ∈ s, g i) p = ∑ i ∈ s, ghostCoeff (g i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ghostCoeff_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, ghostCoeff_add, ih]

/-- Bijection of mark multiplicities underlying
$\rho_H \circ \mathrm{res}^G_H = \widetilde{\mathrm{res}}^G_H \circ \rho_G$. -/
private noncomputable def resMarkCosetEquiv {G' A' : Type*} [Group G'] [CommGroup A']
    (H : Subgroup G') (q : Subcharacter G' A') (p : Subcharacter H A') :
    (Σ d : DoubleCoset.Quotient (H : Set G') (q.subgroup : Set G'),
      {c' : H ⧸ (resSubcharacter H (d.out • q)).subgroup //
        ∃ y : H, QuotientGroup.mk y = c' ∧
          ∃ h : p.subgroup ≤ MulAut.conj y • (resSubcharacter H (d.out • q)).subgroup,
            (Subcharacter.conjHom y (resSubcharacter H (d.out • q)).hom).comp
              (Subgroup.inclusion h) = p.hom}) ≃
      {c : G' ⧸ q.subgroup // ∃ g : G', QuotientGroup.mk g = c ∧
        ∃ h : (indSubcharacter H p).subgroup ≤ MulAut.conj g • q.subgroup,
          (Subcharacter.conjHom g q.hom).comp (Subgroup.inclusion h) =
            (indSubcharacter H p).hom} :=
  let toFun : (Σ d : DoubleCoset.Quotient (H : Set G') (q.subgroup : Set G'),
      {c' : H ⧸ (resSubcharacter H (d.out • q)).subgroup //
        ∃ y : H, QuotientGroup.mk y = c' ∧
          ∃ h : p.subgroup ≤ MulAut.conj y • (resSubcharacter H (d.out • q)).subgroup,
            (Subcharacter.conjHom y (resSubcharacter H (d.out • q)).hom).comp
              (Subgroup.inclusion h) = p.hom}) →
      {c : G' ⧸ q.subgroup // ∃ g : G', QuotientGroup.mk g = c ∧
        ∃ h : (indSubcharacter H p).subgroup ≤ MulAut.conj g • q.subgroup,
          (Subcharacter.conjHom g q.hom).comp (Subgroup.inclusion h) =
            (indSubcharacter H p).hom} := fun ⟨d, ⟨c', hc'⟩⟩ ↦
    let y := Classical.choose hc'; have hy := Classical.choose_spec hc'
    ⟨QuotientGroup.mk ((y : G') * d.out), ⟨(y : G') * d.out, rfl, by
      obtain ⟨hle, hhom⟩ := hy.2; have hleG : (indSubcharacter H p).subgroup ≤
          MulAut.conj ((y : G') * d.out) • q.subgroup := by
        rintro g ⟨k, hk, rfl⟩
        have hyk : (y⁻¹ * k * y : H) ∈ (resSubcharacter H (d.out • q)).subgroup := by
          have h1 := hle hk
          rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at h1
          exact h1
        rw [resSubcharacter, Subgroup.mem_subgroupOf, Subcharacter.smul_subgroup,
          Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hyk
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
        simpa [MulAut.smul_def, mul_assoc] using hyk
      refine ⟨hleG, ?_⟩; ext ⟨g, hg⟩
      have hg' : g ∈ p.subgroup.map H.subtype := hg
      rcases (Subgroup.mem_map).mp hg' with ⟨k, hk, rfl⟩
      have h1 := DFunLike.congr_fun hhom ⟨k, hk⟩
      have heq := subgroupMapEquiv_symm_apply H.subtype H.subtype_injective p.subgroup hk hg
      change (Subcharacter.conjHom ((y : G') * d.out) q.hom) ⟨H.subtype k, hleG hg⟩ =
        p.hom ((subgroupMapEquiv H.subtype H.subtype_injective p.subgroup).symm
          ⟨H.subtype k, hg⟩)
      rw [heq]
      change q.hom ⟨((y : G') * d.out)⁻¹ * (k : G') * ((y : G') * d.out), _⟩ = p.hom ⟨k, hk⟩
      rw [← h1]
      refine congrArg q.hom (Subtype.ext ?_)
      change ((y : G') * d.out)⁻¹ * (k : G') * ((y : G') * d.out) =
        d.out⁻¹ * ((y⁻¹ * k * y : H) : G') * d.out
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group⟩⟩
  let invFun : {c : G' ⧸ q.subgroup // ∃ g : G', QuotientGroup.mk g = c ∧
        ∃ h : (indSubcharacter H p).subgroup ≤ MulAut.conj g • q.subgroup,
          (Subcharacter.conjHom g q.hom).comp (Subgroup.inclusion h) =
            (indSubcharacter H p).hom} →
      (Σ d : DoubleCoset.Quotient (H : Set G') (q.subgroup : Set G'),
        {c' : H ⧸ (resSubcharacter H (d.out • q)).subgroup //
          ∃ y : H, QuotientGroup.mk y = c' ∧
            ∃ h : p.subgroup ≤ MulAut.conj y • (resSubcharacter H (d.out • q)).subgroup,
              (Subcharacter.conjHom y (resSubcharacter H (d.out • q)).hom).comp
                (Subgroup.inclusion h) = p.hom}) := fun ⟨c, hc⟩ ↦
    let g := Classical.choose hc; have hg := Classical.choose_spec hc
    let d := DoubleCoset.mk H q.subgroup g
    have hout := DoubleCoset.rel_iff.mp (Quotient.exact (DoubleCoset.out_eq' d)).symm
    let h₀ := Classical.choose hout; have hh₀ := Classical.choose_spec hout
    let l := Classical.choose hh₀.2; have hl := Classical.choose_spec hh₀.2
    let y : H := ⟨h₀⁻¹, H.inv_mem hh₀.1⟩
    ⟨d, ⟨QuotientGroup.mk y, ⟨y, rfl, by
      obtain ⟨hleG, hhomG⟩ := hg.2
      have hgy : (y : G') * d.out = g * l := by
        have hd_eq : d.out = h₀ * g * l := hl.2
        change h₀⁻¹ * d.out = g * l
        rw [hd_eq]; group
      have hy_eq (k : H) : (y : G')⁻¹ * (k : G') * (y : G') =
          d.out * (l⁻¹ * g⁻¹ * (k : G') * g * l) * d.out⁻¹ := by
        have heq : (y : G') = g * l * d.out⁻¹ := eq_mul_inv_of_mul_eq hgy
        rw [heq]; group
      have hleH : p.subgroup ≤ MulAut.conj y • (resSubcharacter H (d.out • q)).subgroup := by
        intro k hk; have hkG : (k : G') ∈ MulAut.conj g • q.subgroup := hleG ⟨k, hk, rfl⟩
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hkG ⊢
        change ((y⁻¹ * k * y : H) : G') ∈ MulAut.conj d.out • q.subgroup
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
        have hconj : d.out⁻¹ * ((y⁻¹ * k * y : H) : G') * d.out =
            l⁻¹ * (g⁻¹ * (k : G') * g) * l :=
          (congrArg (fun z ↦ d.out⁻¹ * z * d.out) (hy_eq k)).trans (by group)
        change (MulAut.conj d.out)⁻¹ ((y⁻¹ * k * y : H) : G') ∈ q.subgroup
        simp only [MulAut.coe_inv, MulAut.conj_symm_apply, hconj]
        exact q.subgroup.mul_mem (q.subgroup.mul_mem (q.subgroup.inv_mem hl.1) hkG) hl.1
      refine ⟨hleH, ?_⟩; ext ⟨k, hk⟩
      have hkG : (k : G') ∈ (indSubcharacter H p).subgroup := ⟨k, hk, rfl⟩
      have h1 := DFunLike.congr_fun hhomG ⟨(k : G'), hkG⟩
      have heq := subgroupMapEquiv_symm_apply H.subtype H.subtype_injective p.subgroup hk hkG
      change ((Subcharacter.conjHom g q.hom).comp (Subgroup.inclusion hleG)) ⟨(k : G'), hkG⟩ =
        p.hom ((subgroupMapEquiv H.subtype H.subtype_injective p.subgroup).symm
          ⟨H.subtype k, hkG⟩) at h1
      rw [heq] at h1
      simp only [MonoidHom.comp_apply, Subgroup.coe_inclusion, Subcharacter.conjHom_apply,
        resSubcharacter, subgroupOfIncl] at h1 ⊢
      have hk_q : g⁻¹ * (k : G') * g ∈ q.subgroup :=
        Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp (hleG hkG)
      have hmem_l : l⁻¹ * (g⁻¹ * (k : G') * g) * l ∈ q.subgroup :=
        q.subgroup.mul_mem (q.subgroup.mul_mem (q.subgroup.inv_mem hl.1) hk_q) hl.1
      have hconj_l : l⁻¹ * (g⁻¹ * (k : G') * g) * l ∈ MulAut.conj l⁻¹ • q.subgroup := by
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
        have hconj_eq' : (MulAut.conj l⁻¹)⁻¹ • (l⁻¹ * (g⁻¹ * (k : G') * g) * l) =
            g⁻¹ * (k : G') * g := by
          change l⁻¹⁻¹ * (l⁻¹ * (g⁻¹ * (k : G') * g) * l) * l⁻¹ = g⁻¹ * (k : G') * g
          group
        rwa [hconj_eq']
      have htriv := Subcharacter.conjHom_triv_apply (q.subgroup.inv_mem hl.1) q.hom
        (l⁻¹ * (g⁻¹ * (k : G') * g) * l) hconj_l hmem_l
      simp only [Subcharacter.conjHom_apply, inv_inv] at htriv
      have hconj_eq : l * (l⁻¹ * (g⁻¹ * (k : G') * g) * l) * l⁻¹ = g⁻¹ * (k : G') * g := by
        group
      refine (congrArg q.hom (Subtype.ext ?_)).trans (htriv.symm.trans ?_)
      · change d.out⁻¹ * ((y : G')⁻¹ * (k : G') * (y : G')) * d.out =
          l⁻¹ * (g⁻¹ * (k : G') * g) * l
        rw [hy_eq k]; group
      · exact (congrArg q.hom (Subtype.ext hconj_eq)).trans h1⟩⟩⟩
  { toFun := toFun
    invFun := invFun
    left_inv := fun ⟨d, ⟨c', hc'⟩⟩ ↦ by
      let y := Classical.choose hc'; have hy := Classical.choose_spec hc'
      set res := toFun ⟨d, ⟨c', hc'⟩⟩
      let g := Classical.choose res.2
      have hcg : QuotientGroup.mk g = res.1 := (Classical.choose_spec res.2).1
      have hres1 : res.1 = QuotientGroup.mk ((y : G') * d.out) := rfl
      have hq_g : ((y : G') * d.out)⁻¹ * g ∈ q.subgroup :=
        QuotientGroup.eq.mp (hcg.trans hres1).symm
      let d₁ := DoubleCoset.mk H q.subgroup g
      have hd_eq : d₁ = d := by
        conv_rhs => rw [← DoubleCoset.out_eq' d]
        refine DoubleCoset.eq.mpr ⟨(y : G')⁻¹, H.inv_mem y.2,
          (((y : G') * d.out)⁻¹ * g)⁻¹, q.subgroup.inv_mem hq_g, ?_⟩
        group
      have hout := DoubleCoset.rel_iff.mp (Quotient.exact (DoubleCoset.out_eq' d₁)).symm
      let h₀ := Classical.choose hout; have hh₀ := Classical.choose_spec hout
      let l := Classical.choose hh₀.2; have hl := Classical.choose_spec hh₀.2
      have hrel2' : d.out = h₀ * g * l := (congrArg Quotient.out hd_eq).symm.trans hl.2
      have hc'_eq : QuotientGroup.mk (⟨h₀⁻¹, H.inv_mem hh₀.1⟩ : H) = c' := by
        rw [← hy.1, QuotientGroup.eq]
        change (⟨h₀⁻¹, H.inv_mem hh₀.1⟩ : H)⁻¹ * y ∈ (resSubcharacter H (d.out • q)).subgroup
        rw [resSubcharacter, Subgroup.mem_subgroupOf, Subcharacter.smul_subgroup,
          Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
        have hmul_sub : (⟨h₀⁻¹, H.inv_mem hh₀.1⟩ : H)⁻¹ * y =
            ⟨h₀ * (y : G'), H.mul_mem hh₀.1 y.2⟩ := Subtype.ext (by simp)
        rw [hmul_sub]
        change d.out⁻¹ * (h₀ * (y : G')) * d.out ∈ q.subgroup
        have heq2 : d.out⁻¹ * (h₀ * (y : G')) * d.out =
            l⁻¹ * (g⁻¹ * ((y : G') * d.out)) := by
          calc d.out⁻¹ * (h₀ * (y : G')) * d.out
              = d.out⁻¹ * h₀ * ((y : G') * d.out) := by group
            _ = (h₀ * g * l)⁻¹ * h₀ * ((y : G') * d.out) := by rw [← hrel2']
            _ = l⁻¹ * (g⁻¹ * ((y : G') * d.out)) := by group
        rw [heq2]
        have hq_g' : g⁻¹ * ((y : G') * d.out) ∈ q.subgroup := by
          simpa using q.subgroup.inv_mem hq_g
        exact q.subgroup.mul_mem (q.subgroup.inv_mem hl.1) hq_g'
      have hcast : ∀ (x₁ x₂ : DoubleCoset.Quotient (H : Set G') (q.subgroup : Set G'))
          (h : x₁ = x₂)
          (z : {c' : H ⧸ (resSubcharacter H (x₁.out • q)).subgroup //
            ∃ y : H, QuotientGroup.mk y = c' ∧
              ∃ h : p.subgroup ≤ MulAut.conj y • (resSubcharacter H (x₁.out • q)).subgroup,
                (Subcharacter.conjHom y (resSubcharacter H (x₁.out • q)).hom).comp
                  (Subgroup.inclusion h) = p.hom})
          (w : {c' : H ⧸ (resSubcharacter H (x₂.out • q)).subgroup //
            ∃ y : H, QuotientGroup.mk y = c' ∧
              ∃ h : p.subgroup ≤ MulAut.conj y • (resSubcharacter H (x₂.out • q)).subgroup,
                (Subcharacter.conjHom y (resSubcharacter H (x₂.out • q)).hom).comp
                  (Subgroup.inclusion h) = p.hom}),
          (HEq (z.1 : H ⧸ (resSubcharacter H (x₁.out • q)).subgroup)
            (w.1 : H ⧸ (resSubcharacter H (x₂.out • q)).subgroup)) → HEq z w := by
        rintro x₁ _ rfl ⟨z₁, hz₁⟩ ⟨w₁, hw₁⟩ hzw
        have hzw' : z₁ = w₁ := eq_of_heq hzw
        subst hzw'; rfl
      have hqcast : ∀ (x₁ x₂ : DoubleCoset.Quotient (H : Set G') (q.subgroup : Set G'))
          (h : x₁ = x₂) (u : H),
          HEq (QuotientGroup.mk u : H ⧸ (resSubcharacter H (x₁.out • q)).subgroup)
            (QuotientGroup.mk u : H ⧸ (resSubcharacter H (x₂.out • q)).subgroup) := by
        rintro x₁ _ rfl u; rfl
      refine Sigma.ext (by exact hd_eq) (hcast d₁ d hd_eq _ _
        ((hqcast d₁ d hd_eq ⟨h₀⁻¹, H.inv_mem hh₀.1⟩).trans (heq_of_eq hc'_eq)))
    right_inv := fun ⟨c, hc⟩ ↦ by
      apply Subtype.ext
      set res := invFun ⟨c, hc⟩
      let d := res.1
      let y' := Classical.choose res.2.2
      have hy' := Classical.choose_spec res.2.2
      set g := Classical.choose hc
      have hcg : (QuotientGroup.mk g : G' ⧸ q.subgroup) = c := (Classical.choose_spec hc).1
      change (toFun res).1 = c
      rw [← hcg]
      have hout := DoubleCoset.rel_iff.mp (Quotient.exact (DoubleCoset.out_eq'
        (DoubleCoset.mk H q.subgroup g))).symm
      let h₀ := Classical.choose hout; have hh₀ := Classical.choose_spec hout
      let l := Classical.choose hh₀.2; have hl := Classical.choose_spec hh₀.2
      let y₀ : H := ⟨h₀⁻¹, H.inv_mem hh₀.1⟩
      have hc'_def : (res.2.1 : H ⧸ (resSubcharacter H (d.out • q)).subgroup) =
          QuotientGroup.mk y₀ := rfl
      have hq_eq : (QuotientGroup.mk y' : H ⧸ (resSubcharacter H (d.out • q)).subgroup) =
          QuotientGroup.mk y₀ := hy'.1.trans hc'_def
      have hmem_res : y₀⁻¹ * y' ∈ (resSubcharacter H (d.out • q)).subgroup :=
        QuotientGroup.eq.mp hq_eq.symm
      rw [resSubcharacter, Subgroup.mem_subgroupOf, Subcharacter.smul_subgroup,
        Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hmem_res
      have hmem_q : d.out⁻¹ * (h₀ * (y' : G')) * d.out ∈ q.subgroup := by
        simpa [y₀, MulAut.smul_def, mul_assoc] using hmem_res
      have hmem_g : g⁻¹ * ((y' : G') * d.out) ∈ q.subgroup := by
        have hd_eq : d.out = h₀ * g * l := hl.2
        have heq_g : g⁻¹ * ((y' : G') * d.out) =
            l * (d.out⁻¹ * (h₀ * (y' : G')) * d.out) := by
          calc g⁻¹ * ((y' : G') * d.out)
              = (l * (h₀ * g * l)⁻¹ * h₀) * ((y' : G') * d.out) := by group
            _ = (l * d.out⁻¹ * h₀) * ((y' : G') * d.out) := by rw [← hd_eq]
            _ = l * (d.out⁻¹ * (h₀ * (y' : G')) * d.out) := by group
        rw [heq_g]
        exact q.subgroup.mul_mem hl.1 hmem_q
      change QuotientGroup.mk (((y' : H) : G') * d.out) = QuotientGroup.mk g
      exact (QuotientGroup.eq.mpr hmem_g).symm }

/-- Compatibility of the mark homomorphism with restriction:
$\rho_H(\mathrm{res}^G_H(x)) = \widetilde{\mathrm{res}}^G_H(\rho_G(x))$. -/
theorem markLinearMap_resLinearMap (R : Type*) [CommRing R] (H : Subgroup G)
    [Finite H] [Finite G] (x : FiberedBurnsideAlgebra R G A) :
    markLinearMap R H A (resLinearMap R H x) = resGhostAlgHom R H (markLinearMap R G A x) := by
  classical
  rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis x, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  induction o using SubcharacterOrbit.ind with | h q =>
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G))
  simp_rw [map_smul]; congr 1; apply GhostRing.ext_coeff; intro p
  rw [ghostCoeff_resGhostAlgHom, markLinearMap_basis, resLinearMap_basis, map_sum, ghostCoeff_sum]
  change (∑ d : DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G),
      ghostCoeff (markLinearMap R H A (resDoubleCosetTerm R H q d)) p) =
    (pairMark (R := R) q (indSubcharacter H p).subgroup).coeff (indSubcharacter H p).hom
  have hsum_d : (∑ d : DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G),
      ghostCoeff (markLinearMap R H A (resDoubleCosetTerm R H q d)) p) =
      ∑ d : DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G),
        (markMultiplicity p (resSubcharacter H (d.out • q)) : R) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hd_out : resDoubleCosetTerm R H q d =
        FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk (resSubcharacter H (d.out • q))) := by
      conv_lhs => rw [← DoubleCoset.out_eq' d, resDoubleCosetTerm_mk]
    rw [hd_out, markLinearMap_basis]
    change (pairMark (R := R) (resSubcharacter H (d.out • q)) p.subgroup).coeff p.hom = _
    exact coeff_pairMark (R := R) (resSubcharacter H (d.out • q)) p
  rw [hsum_d, coeff_pairMark (R := R), ← Nat.cast_sum]
  refine congrArg Nat.cast ?_
  change ∑ d : DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G),
    Nat.card {c' : H ⧸ (resSubcharacter H (d.out • q)).subgroup //
      ∃ y : H, QuotientGroup.mk y = c' ∧
        ∃ h : p.subgroup ≤ MulAut.conj y • (resSubcharacter H (d.out • q)).subgroup,
          (Subcharacter.conjHom y (resSubcharacter H (d.out • q)).hom).comp (Subgroup.inclusion h) =
            p.hom} =
    Nat.card {c : G ⧸ q.subgroup // ∃ g : G, QuotientGroup.mk g = c ∧
      ∃ h : (indSubcharacter H p).subgroup ≤ MulAut.conj g • q.subgroup,
        (Subcharacter.conjHom g q.hom).comp (Subgroup.inclusion h) = (indSubcharacter H p).hom}
  rw [← Nat.card_sigma]
  exact Nat.card_congr (resMarkCosetEquiv H q p)

/-- $\mathrm{res}^G_H(1) = 1$ in $B_R^A(H)$. -/
theorem resLinearMap_one (R : Type*) [CommRing R] (H : Subgroup G) [Finite H] [Finite G] :
    resLinearMap R H (1 : FiberedBurnsideAlgebra R G A) = 1 := by
  classical
  have hint : resLinearMap ℤ H (1 : FiberedBurnsideAlgebra ℤ G A) = 1 := by
    apply markAlgHom_injective (R := ℤ) (G := H) (A := A)
    change markLinearMap ℤ H A (resLinearMap ℤ H (1 : FiberedBurnsideAlgebra ℤ G A)) =
      markLinearMap ℤ H A 1
    rw [markLinearMap_resLinearMap, markLinearMap_one, map_one, markLinearMap_one]
  conv_lhs at hint => rw [FiberedBurnsideAlgebra.one_def]
  conv_rhs at hint => rw [FiberedBurnsideAlgebra.one_def]
  conv_lhs => rw [FiberedBurnsideAlgebra.one_def]
  conv_rhs => rw [FiberedBurnsideAlgebra.one_def]
  apply FiberedBurnsideAlgebra.ext_coeff; intro (o : SubcharacterOrbit H A)
  have h1 :
      (resLinearMap R H (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk ⟨⊤, 1⟩))).coeff o =
        ((resLinearMap ℤ H (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk ⟨⊤, 1⟩))).coeff o :
          R) := by
    rw [resLinearMap_basis, resLinearMap_basis, FiberedBurnsideAlgebra.coeff_sum,
      FiberedBurnsideAlgebra.coeff_sum]
    push_cast; refine Finset.sum_congr rfl fun d _ ↦ Quotient.inductionOn' d fun g ↦ by
      rw [resDoubleCosetTerm_mk, resDoubleCosetTerm_mk, FiberedBurnsideAlgebra.coeff_basis,
        FiberedBurnsideAlgebra.coeff_basis]; split_ifs <;> simp
  have hZ := congrArg (fun z ↦ (z.coeff o : R)) hint
  rw [FiberedBurnsideAlgebra.coeff_basis (R := ℤ)] at hZ
  have hZ' : ((resLinearMap ℤ H
        (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk ⟨⊤, 1⟩))).coeff o : R) =
      (FiberedBurnsideAlgebra.basis (R := R) (SubcharacterOrbit.mk ⟨⊤, 1⟩)).coeff o := by
    rw [FiberedBurnsideAlgebra.coeff_basis (R := R)]; split_ifs at hZ ⊢ <;> simp_all
  exact h1.trans hZ'

lemma resLinearMap_basis_coeff (R : Type*) [CommRing R] [Finite G] (H : Subgroup G)
    (q : Subcharacter G A) (o : SubcharacterOrbit H A) :
    (resLinearMap R H (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q))).coeff o =
    ((resLinearMap ℤ H (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q))).coeff o : R) := by
  classical
  rw [resLinearMap_basis, resLinearMap_basis, FiberedBurnsideAlgebra.coeff_sum,
    FiberedBurnsideAlgebra.coeff_sum]
  push_cast; refine Finset.sum_congr rfl fun d _ ↦ Quotient.inductionOn' d fun h ↦ by
    change (resDoubleCosetTerm R H _ (DoubleCoset.mk H _ h)).coeff o =
      ((resDoubleCosetTerm ℤ H _ (DoubleCoset.mk H _ h)).coeff o : R)
    rw [resDoubleCosetTerm_mk, resDoubleCosetTerm_mk, FiberedBurnsideAlgebra.coeff_basis,
      FiberedBurnsideAlgebra.coeff_basis]; split_ifs <;> simp

lemma resDoubleCosetTerm_mul_coeff (R : Type*) [CommRing R] (H : Subgroup G) [Finite H]
    (q₁ q₂ : Subcharacter G A) (g₁ g₂ : G) (o : SubcharacterOrbit H A) :
    (resDoubleCosetTerm R H q₁ (DoubleCoset.mk H q₁.subgroup g₁) *
      resDoubleCosetTerm R H q₂ (DoubleCoset.mk H q₂.subgroup g₂)).coeff o =
    ((resDoubleCosetTerm ℤ H q₁ (DoubleCoset.mk H q₁.subgroup g₁) *
      resDoubleCosetTerm ℤ H q₂ (DoubleCoset.mk H q₂.subgroup g₂)).coeff o : R) := by
  classical
  rw [resDoubleCosetTerm_mk, resDoubleCosetTerm_mk, resDoubleCosetTerm_mk, resDoubleCosetTerm_mk,
    FiberedBurnsideAlgebra.basis_mul_basis, FiberedBurnsideAlgebra.basisMul_mk,
    FiberedBurnsideAlgebra.basis_mul_basis, FiberedBurnsideAlgebra.basisMul_mk,
    FiberedBurnsideAlgebra.coeff_sum, FiberedBurnsideAlgebra.coeff_sum]
  push_cast; refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [FiberedBurnsideAlgebra.coeff_basis]; split_ifs <;> simp

/-- $\mathrm{res}^G_H$ preserves multiplication in $B_R^A(G)$. -/
theorem resLinearMap_mul (R : Type*) [CommRing R] (H : Subgroup G) [Finite H] [Finite G]
    (x y : FiberedBurnsideAlgebra R G A) :
    resLinearMap R H (x * y) = resLinearMap R H x * resLinearMap R H y := by
  classical
  have hint : ∀ o₁ o₂ : SubcharacterOrbit G A,
      resLinearMap ℤ H (FiberedBurnsideAlgebra.basisMul o₁ o₂) =
        resLinearMap ℤ H (FiberedBurnsideAlgebra.basis o₁) *
          resLinearMap ℤ H (FiberedBurnsideAlgebra.basis o₂) := by
    intro o₁ o₂; apply markAlgHom_injective; rw [map_mul]
    change markLinearMap ℤ H A (resLinearMap ℤ H (FiberedBurnsideAlgebra.basisMul o₁ o₂)) =
      markLinearMap ℤ H A (resLinearMap ℤ H (FiberedBurnsideAlgebra.basis o₁)) *
        markLinearMap ℤ H A (resLinearMap ℤ H (FiberedBurnsideAlgebra.basis o₂))
    rw [markLinearMap_resLinearMap, markLinearMap_resLinearMap, markLinearMap_resLinearMap,
      ← map_mul (resGhostAlgHom ℤ H)]
    congr 1; rw [← FiberedBurnsideAlgebra.basis_mul_basis o₁ o₂]; exact markLinearMap_mul _ _
  have hxy : x * y = ∑ o₁ ∈ x.support, ∑ o₂ ∈ y.support,
      (x.coeff o₁ * y.coeff o₂) • FiberedBurnsideAlgebra.basisMul o₁ o₂ := rfl
  rw [hxy, map_sum]; simp_rw [map_sum, map_smul]; have hbasis : ∀ o₁ o₂ : SubcharacterOrbit G A,
      resLinearMap R H (FiberedBurnsideAlgebra.basisMul o₁ o₂) =
        resLinearMap R H (FiberedBurnsideAlgebra.basis o₁) *
          resLinearMap R H (FiberedBurnsideAlgebra.basis o₂) := by
    intro o₁ o₂; apply FiberedBurnsideAlgebra.ext_coeff; intro o
    have hZ := congrArg (fun z ↦ z.coeff o) (hint o₁ o₂)
    induction o₁ using SubcharacterOrbit.ind with | h q₁ =>
    induction o₂ using SubcharacterOrbit.ind with | h q₂ =>
    have hleft : (resLinearMap R H (FiberedBurnsideAlgebra.basisMul
        (SubcharacterOrbit.mk q₁) (SubcharacterOrbit.mk q₂))).coeff o =
        ((resLinearMap ℤ H (FiberedBurnsideAlgebra.basisMul
          (SubcharacterOrbit.mk q₁) (SubcharacterOrbit.mk q₂))).coeff o : R) := by
      rw [FiberedBurnsideAlgebra.basisMul_mk, FiberedBurnsideAlgebra.basisMul_mk,
        map_sum, map_sum, FiberedBurnsideAlgebra.coeff_sum, FiberedBurnsideAlgebra.coeff_sum]
      push_cast; refine Finset.sum_congr rfl fun d _ ↦ by
        induction d using Quotient.inductionOn' with | h g =>
        exact resLinearMap_basis_coeff R H _ o
    have hright : (resLinearMap R H (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q₁)) *
        resLinearMap R H (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q₂))).coeff o =
        ((resLinearMap ℤ H (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q₁)) *
          resLinearMap ℤ H (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q₂))).coeff o :
            R) := by
      rw [resLinearMap_basis, resLinearMap_basis, resLinearMap_basis, resLinearMap_basis,
        Finset.sum_mul, Finset.sum_mul, FiberedBurnsideAlgebra.coeff_sum,
        FiberedBurnsideAlgebra.coeff_sum]; push_cast; refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, FiberedBurnsideAlgebra.coeff_sum,
        FiberedBurnsideAlgebra.coeff_sum]; push_cast; refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
      induction d₁ using Quotient.inductionOn' with | h g₁ =>
      induction d₂ using Quotient.inductionOn' with | h g₂ =>
      exact resDoubleCosetTerm_mul_coeff R H q₁ q₂ g₁ g₂ o
    rw [hleft, hright, hZ]
  simp_rw [hbasis]
  conv_rhs =>
    rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis x,
      ← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis y, map_sum, map_sum]
  simp_rw [map_smul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o₁ _ ↦ Finset.sum_congr rfl fun o₂ _ ↦ ?_
  rw [smul_mul_assoc, mul_smul_comm, ← mul_smul]

/-- The restriction $R$-algebra homomorphism
$\mathrm{res}^G_H : B_R^A(G) \to_{R\text{-alg}} B_R^A(H)$ for $H \le G$. -/
noncomputable def resAlgHom (R : Type*) [CommRing R] (H : Subgroup G) [Finite H] [Finite G] :
    FiberedBurnsideAlgebra R G A →ₐ[R] FiberedBurnsideAlgebra R H A :=
  AlgHom.ofLinearMap (resLinearMap R H) (resLinearMap_one R H) (resLinearMap_mul R H)

@[simp]
theorem resAlgHom_basis (R : Type*) [CommRing R] (H : Subgroup G) [Finite H] [Finite G]
    (q : Subcharacter G A) :
    resAlgHom R H (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q)) =
      let _ := Fintype.ofFinite (DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G))
      ∑ d : DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G), resDoubleCosetTerm R H q d :=
  resLinearMap_basis R H q

theorem resAlgHom_toLinearMap_eq_transitiveBisetAlgMap (R : Type*) [CommRing R]
    (H : Subgroup G) [Finite H] [Finite G] :
    (resAlgHom (A := A) R H).toLinearMap =
      transitiveBisetAlgMap (A := A) R (resBisetSubgroup H) :=
  LinearMap.ext (resLinearMap_eq_transitiveBisetAlgMap R H)

end RestrictionOp

/-! ### 3. Frobenius Reciprocity and $\mathrm{ind}^G_H \circ \mathrm{res}^G_H$ -/

section FrobeniusReciprocity

variable {G : Type u} {A : Type v} [Group G] [Finite G] [CommGroup A]

private def interConjSubcharacter {H : Type*} [Group H] (p₁ : Subcharacter H A) (g : H)
    (p₂ : Subcharacter H A) : Subcharacter H A :=
  ⟨p₁.subgroup ⊓ (MulAut.conj g • p₂.subgroup),
    p₁.hom.comp (Subgroup.inclusion inf_le_left) *
      (Subcharacter.conjHom g p₂.hom).comp (Subgroup.inclusion inf_le_right)⟩

/-- Double-coset bijection for Frobenius reciprocity:
$(d_1 \in H \backslash G / L) \times (d_2 \in K \backslash H / (H \cap {}^{d_1} L)) \simeq
(d \in K \backslash G / L)$. -/
private noncomputable def frobeniusDoubleCosetEquiv {G' A' : Type*} [Group G'] [CommGroup A']
    (H : Subgroup G') (p : Subcharacter H A') (q : Subcharacter G' A') :
    (Σ d₁ : DoubleCoset.Quotient (H : Set G') (q.subgroup : Set G'),
      DoubleCoset.Quotient (p.subgroup : Set H)
        ((resSubcharacter H (d₁.out • q)).subgroup : Set H)) ≃
      DoubleCoset.Quotient ((indSubcharacter H p).subgroup : Set G') (q.subgroup : Set G') where
  toFun := fun ⟨d₁, d₂⟩ ↦
    DoubleCoset.mk (indSubcharacter H p).subgroup q.subgroup ((d₂.out : G') * d₁.out)
  invFun := fun d ↦
    let d₁ := DoubleCoset.mk H q.subgroup d.out
    have hout := DoubleCoset.rel_iff.mp (Quotient.exact (DoubleCoset.out_eq' d₁)).symm
    let h₀ := Classical.choose hout; have hh₀ := Classical.choose_spec hout
    ⟨d₁, DoubleCoset.mk p.subgroup (resSubcharacter H (d₁.out • q)).subgroup
      ⟨h₀⁻¹, H.inv_mem hh₀.1⟩⟩
  left_inv := fun ⟨d₁, d₂⟩ ↦ by
    let d := DoubleCoset.mk (indSubcharacter H p).subgroup q.subgroup ((d₂.out : G') * d₁.out)
    have hout := DoubleCoset.rel_iff.mp (Quotient.exact (DoubleCoset.out_eq' d)).symm
    let k₀ := Classical.choose hout; have hk₀ := Classical.choose_spec hout
    let l₀ := Classical.choose hk₀.2; have hl₀ := Classical.choose_spec hk₀.2
    rcases (Subgroup.mem_map).mp (show k₀ ∈ p.subgroup.map H.subtype from hk₀.1) with
      ⟨kH, hkH, hkeq⟩
    have hd1 : DoubleCoset.mk H q.subgroup d.out = d₁ := by
      conv_rhs => rw [← DoubleCoset.out_eq' d₁]
      refine DoubleCoset.eq.mpr ⟨(k₀ * (d₂.out : G'))⁻¹,
        H.inv_mem (H.mul_mem (hkeq ▸ kH.2) d₂.out.2), l₀⁻¹, q.subgroup.inv_mem hl₀.1, ?_⟩
      have hd_eq : d.out = k₀ * ((d₂.out : G') * d₁.out) * l₀ := hl₀.2
      rw [hd_eq]; group
    let d₁' := DoubleCoset.mk H q.subgroup d.out
    have hout1 := DoubleCoset.rel_iff.mp (Quotient.exact (DoubleCoset.out_eq' d₁')).symm
    let h₀ := Classical.choose hout1; have hh₀ := Classical.choose_spec hout1
    let l₁ := Classical.choose hh₀.2; have hl₁ := Classical.choose_spec hh₀.2
    have hrel_all : d₁.out = h₀ * (k₀ * ((d₂.out : G') * d₁.out) * l₀) * l₁ := by
      have h1 : d₁.out = d₁'.out := (congrArg Quotient.out hd1).symm
      have h2 : d₁'.out = h₀ * d.out * l₁ := hl₁.2
      have h3 : d.out = k₀ * ((d₂.out : G') * d₁.out) * l₀ := hl₀.2
      exact h1.trans (h2.trans (by rw [h3]))
    have h_in_H : d₁.out * (l₀ * l₁)⁻¹ * d₁.out⁻¹ ∈ H := by
      have hconj : d₁.out * (l₀ * l₁)⁻¹ * d₁.out⁻¹ =
          h₀ * (kH : G') * (d₂.out : G') := by
        calc d₁.out * (l₀ * l₁)⁻¹ * d₁.out⁻¹
            = (h₀ * (k₀ * ((d₂.out : G') * d₁.out) * l₀) * l₁) * (l₀ * l₁)⁻¹ * d₁.out⁻¹ := by
              rw [← hrel_all]
          _ = h₀ * k₀ * (d₂.out : G') := by group
          _ = h₀ * (kH : G') * (d₂.out : G') := by rw [← hkeq]; rfl
      rw [hconj]
      exact H.mul_mem (H.mul_mem hh₀.1 kH.2) d₂.out.2
    have h2_eq :
        DoubleCoset.mk p.subgroup (resSubcharacter H (d₁.out • q)).subgroup
          ⟨h₀⁻¹, H.inv_mem hh₀.1⟩ = d₂ := by
      conv_rhs => rw [← DoubleCoset.out_eq' d₂]
      refine DoubleCoset.eq.mpr ⟨kH⁻¹, p.subgroup.inv_mem hkH,
        ⟨d₁.out * (l₀ * l₁)⁻¹ * d₁.out⁻¹, h_in_H⟩, ?_, ?_⟩
      · change d₁.out * (l₀ * l₁)⁻¹ * d₁.out⁻¹ ∈ MulAut.conj d₁.out • q.subgroup
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
        have hmem_inv : (l₀ * l₁)⁻¹ ∈ q.subgroup :=
          q.subgroup.inv_mem (q.subgroup.mul_mem hl₀.1 hl₁.1)
        simpa [MulAut.smul_def, mul_assoc] using hmem_inv
      · apply Subtype.ext
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
        change (d₂.out : G') = (kH : G')⁻¹ * h₀⁻¹ * (d₁.out * (l₀ * l₁)⁻¹ * d₁.out⁻¹)
        calc (d₂.out : G')
            = (kH : G')⁻¹ * h₀⁻¹ *
                (h₀ * ((kH : G') * ((d₂.out : G') * d₁.out) * l₀) * l₁) *
                (l₀ * l₁)⁻¹ * d₁.out⁻¹ := by
              group
          _ = (kH : G')⁻¹ * h₀⁻¹ *
                (h₀ * (k₀ * ((d₂.out : G') * d₁.out) * l₀) * l₁) *
                (l₀ * l₁)⁻¹ * d₁.out⁻¹ := by
              rw [← hkeq]; rfl
          _ = (kH : G')⁻¹ * h₀⁻¹ * d₁.out * (l₀ * l₁)⁻¹ * d₁.out⁻¹ := by
              rw [← hrel_all]
          _ = (kH : G')⁻¹ * h₀⁻¹ * (d₁.out * (l₀ * l₁)⁻¹ * d₁.out⁻¹) := by
              group
    refine Sigma.ext hd1 ?_
    have hcast : ∀ (x₁ x₂ : DoubleCoset.Quotient (H : Set G') (q.subgroup : Set G'))
        (h : x₁ = x₂) (z : H),
        HEq (DoubleCoset.mk p.subgroup (resSubcharacter H (x₁.out • q)).subgroup z)
          (DoubleCoset.mk p.subgroup (resSubcharacter H (x₂.out • q)).subgroup z) := by
      rintro x₁ _ rfl z; rfl
    exact (hcast d₁' d₁ hd1 ⟨h₀⁻¹, H.inv_mem hh₀.1⟩).trans (heq_of_eq h2_eq)
  right_inv := fun d ↦ by
    let d₁ := DoubleCoset.mk H q.subgroup d.out
    have hout := DoubleCoset.rel_iff.mp (Quotient.exact (DoubleCoset.out_eq' d₁)).symm
    let h₀ := Classical.choose hout; have hh₀ := Classical.choose_spec hout
    let l := Classical.choose hh₀.2; have hl := Classical.choose_spec hh₀.2
    let d₂ := DoubleCoset.mk p.subgroup (resSubcharacter H (d₁.out • q)).subgroup
      ⟨h₀⁻¹, H.inv_mem hh₀.1⟩
    have hout2 := DoubleCoset.rel_iff.mp (Quotient.exact (DoubleCoset.out_eq' d₂)).symm
    let k₂ := Classical.choose hout2; have hk₂ := Classical.choose_spec hout2
    let u₂ := Classical.choose hk₂.2; have hu₂ := Classical.choose_spec hk₂.2
    conv_rhs => rw [← DoubleCoset.out_eq' d]
    change DoubleCoset.mk (indSubcharacter H p).subgroup q.subgroup
        ((d₂.out : G') * d₁.out) =
      DoubleCoset.mk (indSubcharacter H p).subgroup q.subgroup d.out
    refine DoubleCoset.eq.mpr ⟨(k₂ : G')⁻¹, ⟨k₂⁻¹, p.subgroup.inv_mem hk₂.1, rfl⟩,
      (d₁.out⁻¹ * (u₂ : G')⁻¹ * d₁.out) * l⁻¹, q.subgroup.mul_mem
        (by
          rw [← Subgroup.coe_inv]
          exact Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp
            ((resSubcharacter H (d₁.out • q)).subgroup.inv_mem hu₂.1))
        (q.subgroup.inv_mem hl.1), ?_⟩
    have hy_out : ((d₂.out : H) : G') = (k₂ : G') * h₀⁻¹ * (u₂ : G') :=
      congr_arg Subtype.val hu₂.2
    have hd1_out : d₁.out = h₀ * d.out * l := hl.2
    have hmul : (k₂ : G')⁻¹ * ((d₂.out : G') * d₁.out) *
        ((d₁.out⁻¹ * (u₂ : G')⁻¹ * d₁.out) * l⁻¹) = d.out := by
      rw [hy_out]
      calc (k₂ : G')⁻¹ * (((k₂ : G') * h₀⁻¹ * (u₂ : G')) * d₁.out) *
            ((d₁.out⁻¹ * (u₂ : G')⁻¹ * d₁.out) * l⁻¹)
          = h₀⁻¹ * d₁.out * l⁻¹ := by group
        _ = h₀⁻¹ * (h₀ * d.out * l) * l⁻¹ := by rw [hd1_out]
        _ = d.out := by group
    exact hmul.symm

/-- Left Frobenius reciprocity:
$\mathrm{ind}^G_H(x \cdot \mathrm{res}^G_H(y)) = \mathrm{ind}^G_H(x) \cdot y$. -/
theorem indAlgMap_mul_left (R : Type*) [CommRing R] (H : Subgroup G) [Finite H]
    (x : FiberedBurnsideAlgebra R H A) (y : FiberedBurnsideAlgebra R G A) :
    indAlgMap R H (x * resAlgHom R H y) = indAlgMap R H x * y := by
  classical
  have hlhs : indAlgMap (A := A) R H (x * resAlgHom R H y) =
      ∑ o₁ ∈ x.support, ∑ o₂ ∈ y.support,
        (x.coeff o₁ * y.coeff o₂) •
          indAlgMap R H (FiberedBurnsideAlgebra.basis o₁ *
            resAlgHom R H (FiberedBurnsideAlgebra.basis o₂)) := by
    conv_lhs =>
      rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis x,
        ← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis y, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun o₁ _ ↦ ?_
    rw [map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun o₂ _ ↦ ?_
    rw [smul_mul_assoc, map_smul, map_smul, mul_smul_comm, map_smul, ← mul_smul]
  have hrhs : indAlgMap (A := A) R H x * y =
      ∑ o₁ ∈ x.support, ∑ o₂ ∈ y.support,
        (x.coeff o₁ * y.coeff o₂) •
          (indAlgMap R H (FiberedBurnsideAlgebra.basis o₁) *
            FiberedBurnsideAlgebra.basis o₂) := by
    conv_lhs =>
      rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis x,
        ← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis y, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_smul, smul_mul_assoc, mul_smul_comm, ← mul_smul]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun o₁ _ ↦ Finset.sum_congr rfl fun o₂ _ ↦ ?_
  congr 1
  induction o₁ using SubcharacterOrbit.ind with | h p =>
  induction o₂ using SubcharacterOrbit.ind with | h q =>
  rw [resAlgHom_basis, Finset.mul_sum, map_sum, indAlgMap_basis,
    FiberedBurnsideAlgebra.basis_mul_basis, FiberedBurnsideAlgebra.basisMul_mk]
  let _ := Fintype.ofFinite (DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G))
  let _ := Fintype.ofFinite
    (DoubleCoset.Quotient ((indSubcharacter H p).subgroup : Set G) (q.subgroup : Set G))
  let _ := fun d₁ : DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G) ↦
    Fintype.ofFinite (DoubleCoset.Quotient (p.subgroup : Set H)
      ((resSubcharacter H (d₁.out • q)).subgroup : Set H))
  have hstep : ∀ d₁ : DoubleCoset.Quotient (H : Set G) (q.subgroup : Set G),
      indAlgMap R H (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk p) *
        resDoubleCosetTerm R H q d₁) =
      ∑ d₂ : DoubleCoset.Quotient (p.subgroup : Set H)
          ((resSubcharacter H (d₁.out • q)).subgroup : Set H),
        FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk
          (indSubcharacter H
            (interConjSubcharacter p d₂.out (resSubcharacter H (d₁.out • q))))) := by
    intro d₁
    have hd1_eq : resDoubleCosetTerm R H q d₁ =
        FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk (resSubcharacter H (d₁.out • q))) := by
      conv_lhs => rw [← DoubleCoset.out_eq' d₁, resDoubleCosetTerm_mk]
    rw [hd1_eq, FiberedBurnsideAlgebra.basis_mul_basis, FiberedBurnsideAlgebra.basisMul_mk,
      map_sum]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    exact indAlgMap_basis R H (interConjSubcharacter p d₂.out (resSubcharacter H (d₁.out • q)))
  simp_rw [hstep]
  rw [← Fintype.sum_sigma']
  let e := frobeniusDoubleCosetEquiv H p q
  refine Fintype.sum_equiv e _ _ fun ⟨d₁, d₂⟩ ↦ ?_
  have hd_eq : e ⟨d₁, d₂⟩ = DoubleCoset.mk (indSubcharacter H p).subgroup q.subgroup
      ((d₂.out : G) * d₁.out) := rfl
  have hdouble :
      FiberedBurnsideAlgebra.doubleCosetTerm (indSubcharacter H p) q
          (e ⟨d₁, d₂⟩) =
        SubcharacterOrbit.mk
          ⟨(indSubcharacter H p).subgroup ⊓
              MulAut.conj ((d₂.out : G) * d₁.out) • q.subgroup,
            (indSubcharacter H p).hom.comp (Subgroup.inclusion inf_le_left) *
              (Subcharacter.conjHom ((d₂.out : G) * d₁.out) q.hom).comp
                (Subgroup.inclusion inf_le_right)⟩ := by
    rw [hd_eq, FiberedBurnsideAlgebra.doubleCosetTerm_mk]
  have hrhs_orb :
      SubcharacterOrbit.mk
          { subgroup := (indSubcharacter H p).subgroup ⊓ MulAut.conj (e ⟨d₁, d₂⟩).out • q.subgroup,
            hom :=
              (indSubcharacter H p).hom.comp (Subgroup.inclusion inf_le_left) *
                (Subcharacter.conjHom (e ⟨d₁, d₂⟩).out q.hom).comp
                  (Subgroup.inclusion inf_le_right) } =
        FiberedBurnsideAlgebra.doubleCosetTerm (indSubcharacter H p) q (e ⟨d₁, d₂⟩) :=
    (FiberedBurnsideAlgebra.doubleCosetTerm_apply (indSubcharacter H p) q (e ⟨d₁, d₂⟩)).symm
  rw [hrhs_orb, hdouble]
  congr 2; apply Subcharacter.ext
  · ext g; simp only [indSubcharacter, interConjSubcharacter, Subgroup.mem_map, Subgroup.mem_inf,
      Subgroup.coe_subtype, Subcharacter.smul_subgroup,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.coe_inv,
      MulAut.conj_symm_apply, resSubcharacter, Subgroup.mem_subgroupOf]; refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨hxK, hxL⟩, rfl⟩; exact ⟨⟨x, hxK, rfl⟩, by simpa [mul_assoc] using hxL⟩
    · rintro ⟨⟨x, hxK, rfl⟩, hxL⟩; exact ⟨x, ⟨hxK, by simpa [mul_assoc] using hxL⟩, rfl⟩
  · intro g hg₁ hg₂
    have hg₁' : g ∈
        (interConjSubcharacter p d₂.out (resSubcharacter H (d₁.out • q))).subgroup.map H.subtype :=
      hg₁
    rcases (Subgroup.mem_map).mp hg₁' with ⟨x, ⟨hxK, hxL⟩, rfl⟩
    have heq1 := subgroupMapEquiv_symm_apply H.subtype H.subtype_injective
      (interConjSubcharacter p d₂.out (resSubcharacter H (d₁.out • q))).subgroup ⟨hxK, hxL⟩ hg₁
    have heq2 := subgroupMapEquiv_symm_apply H.subtype H.subtype_injective p.subgroup hxK hg₂.1
    change ((interConjSubcharacter p d₂.out (resSubcharacter H (d₁.out • q))).hom
        ((subgroupMapEquiv H.subtype H.subtype_injective
          (interConjSubcharacter p d₂.out (resSubcharacter H (d₁.out • q))).subgroup).symm
          ⟨H.subtype x, hg₁⟩)) =
      (indSubcharacter H p).hom ⟨H.subtype x, hg₂.1⟩ *
        (Subcharacter.conjHom ((d₂.out : G) * d₁.out) q.hom) ⟨H.subtype x, hg₂.2⟩
    rw [heq1]
    change p.hom ⟨x, hxK⟩ * (Subcharacter.conjHom d₂.out (resSubcharacter H (d₁.out • q)).hom)
        ⟨x, hxL⟩ =
      p.hom ((subgroupMapEquiv H.subtype H.subtype_injective p.subgroup).symm
        ⟨H.subtype x, hg₂.1⟩) *
        (Subcharacter.conjHom ((d₂.out : G) * d₁.out) q.hom) ⟨H.subtype x, hg₂.2⟩
    rw [heq2]
    congr 1
    simp only [Subcharacter.conjHom_apply, resSubcharacter, subgroupOfIncl]
    exact congrArg q.hom (Subtype.ext (by simp [mul_assoc]))

/-- Right Frobenius reciprocity:
$\mathrm{ind}^G_H(\mathrm{res}^G_H(x) \cdot y) = x \cdot \mathrm{ind}^G_H(y)$. -/
theorem indAlgMap_mul_right (R : Type*) [CommRing R] (H : Subgroup G) [Finite H]
    (x : FiberedBurnsideAlgebra R G A) (y : FiberedBurnsideAlgebra R H A) :
    indAlgMap R H (resAlgHom R H x * y) = x * indAlgMap R H y := by
  rw [mul_comm, indAlgMap_mul_left, mul_comm]

/-- $\mathrm{ind}^G_H(\mathrm{res}^G_H(y)) = [H, 1]_G \cdot y$. -/
theorem indAlgMap_resAlgHom_eq_mul (R : Type*) [CommRing R] (H : Subgroup G) [Finite H]
    (y : FiberedBurnsideAlgebra R G A) : indAlgMap R H (resAlgHom R H y) =
      FiberedBurnsideAlgebra.basis
        (SubcharacterOrbit.mk ({ subgroup := H, hom := 1 } : Subcharacter G A)) * y := by
  have h := indAlgMap_mul_left R H (1 : FiberedBurnsideAlgebra R H A) y
  rwa [one_mul, indAlgMap_one (A := A)] at h
end FrobeniusReciprocity

end Papers.arxiv_2406_14513
