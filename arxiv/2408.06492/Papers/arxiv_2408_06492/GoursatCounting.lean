module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A random walk on the category
   of finite abelian $p$-groups", arXiv:2408.06492v1, https://arxiv.org/abs/2408.06492v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumberField.CohenLenstra.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Goursat Cartesian-Square Counting and the Curious Formula Reduction

Goursat's lemma, Cartesian-square subgroup counting, and the Curious Formula reduction from
Section 3.8.1 of Nikita Lvov, *A Random Walk on the Category of Finite Abelian $p$-groups*
(`arXiv:2408.06492v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_06492.IsBiSurjectiveHom`, `biSurjectiveHomEquiv`, `natCard_biSurjectiveHom`.
* `Papers.arxiv_2408_06492.IsBiSurjectiveSubgroup`, `IsBiSurjectiveInjHom`,
  `natCard_biSurjectiveHom_eq_sum_subgroup`, `natCard_biSurjectiveHom_eq_tsum_subgroup`,
  `hasSum_biSurjectiveInjHom_div_aut`, `hasSum_biSurjectiveHom_rep`.
* `Papers.arxiv_2408_06492.goursatQuotient`, `goursatFstHom`, `goursatSndHom`,
  `mem_iff_goursatFstHom_eq_goursatSndHom`, `fiberProdSubgroup`,
  `fiberProdSubgroup_eq_iff_existsUnique`.
* `Papers.arxiv_2408_06492.hasSum_biSurjectiveSubgroup_card`,
  `tsum_biSurjectiveSubgroup_card`, `hasSum_curiousFormula`, `curiousFormula_tsum_eq`.

## Source correspondence

Corresponds to `arXiv:2408.06492v1`, Section 3.8.1: `\label{thm:curioussum:mainbody}`, and
`\label{eqn:bottomofcartesian}`.
-/

public section

namespace Papers.arxiv_2408_06492

open PaperLib
open scoped Topology

section GoursatCounting

universe u

/-- An additive homomorphism $\varphi : G \to F_1 \times F_2$ is bi-surjective
($\mathrm{Hom}'(G, F_1 \times F_2)$) if its compositions with both coordinate projections are
surjective. -/
def IsBiSurjectiveHom {G F₁ F₂ : Type*} [AddCommGroup G] [AddCommGroup F₁] [AddCommGroup F₂]
    (φ : G →+ F₁ × F₂) : Prop :=
  Function.Surjective ((AddMonoidHom.fst F₁ F₂).comp φ) ∧
    Function.Surjective ((AddMonoidHom.snd F₁ F₂).comp φ)

lemma isBiSurjectiveHom_def {G F₁ F₂ : Type*} [AddCommGroup G] [AddCommGroup F₁]
    [AddCommGroup F₂] (φ : G →+ F₁ × F₂) :
    IsBiSurjectiveHom φ =
      (Function.Surjective ((AddMonoidHom.fst F₁ F₂).comp φ) ∧
        Function.Surjective ((AddMonoidHom.snd F₁ F₂).comp φ)) := by rfl

@[simp, grind =]
lemma isBiSurjectiveHom_iff {G F₁ F₂ : Type*} [AddCommGroup G] [AddCommGroup F₁]
    [AddCommGroup F₂] (φ : G →+ F₁ × F₂) :
    IsBiSurjectiveHom φ ↔
      Function.Surjective ((AddMonoidHom.fst F₁ F₂).comp φ) ∧
        Function.Surjective ((AddMonoidHom.snd F₁ F₂).comp φ) := by rfl

/-- Canonical bijection between bi-surjective homomorphisms $G \to F_1 \times F_2$ and pairs of
surjective homomorphisms $(G \twoheadrightarrow F_1) \times (G \twoheadrightarrow F_2)$. -/
def biSurjectiveHomEquiv (G F₁ F₂ : Type*) [AddCommGroup G] [AddCommGroup F₁]
    [AddCommGroup F₂] :
    {φ : G →+ F₁ × F₂ // IsBiSurjectiveHom φ} ≃
      {f₁ : G →+ F₁ // Function.Surjective f₁} ×
        {f₂ : G →+ F₂ // Function.Surjective f₂} where
  toFun φ := (⟨(AddMonoidHom.fst F₁ F₂).comp φ.1, φ.2.1⟩,
    ⟨(AddMonoidHom.snd F₁ F₂).comp φ.1, φ.2.2⟩)
  invFun p := ⟨p.1.1.prod p.2.1, ⟨p.1.2, p.2.2⟩⟩
  left_inv _ := Subtype.ext <| AddMonoidHom.ext fun _ ↦ Prod.ext rfl rfl
  right_inv _ := Prod.ext (Subtype.ext <| AddMonoidHom.ext fun _ ↦ rfl)
    (Subtype.ext <| AddMonoidHom.ext fun _ ↦ rfl)

/-- The cardinality of $\mathrm{Hom}'(G, F_1 \times F_2)$ equals
$|\mathrm{Sur}(G, F_1)| \cdot |\mathrm{Sur}(G, F_2)|$. -/
theorem natCard_biSurjectiveHom {G F₁ F₂ : Type*} [AddCommGroup G] [AddCommGroup F₁]
    [AddCommGroup F₂] :
    Nat.card {φ : G →+ F₁ × F₂ // IsBiSurjectiveHom φ} =
      Nat.card {f₁ : G →+ F₁ // Function.Surjective f₁} *
        Nat.card {f₂ : G →+ F₂ // Function.Surjective f₂} := by
  rw [Nat.card_congr (biSurjectiveHomEquiv G F₁ F₂), Nat.card_prod]

/-- A subgroup $K \le F_1 \times F_2$ is bi-surjective if both coordinate projections restrict
surjectively to $K$. -/
def IsBiSurjectiveSubgroup {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂]
    (K : AddSubgroup (F₁ × F₂)) : Prop :=
  Function.Surjective ((AddMonoidHom.fst F₁ F₂).comp K.subtype) ∧
    Function.Surjective ((AddMonoidHom.snd F₁ F₂).comp K.subtype)

lemma isBiSurjectiveSubgroup_def {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂]
    (K : AddSubgroup (F₁ × F₂)) :
    IsBiSurjectiveSubgroup K =
      (Function.Surjective ((AddMonoidHom.fst F₁ F₂).comp K.subtype) ∧
        Function.Surjective ((AddMonoidHom.snd F₁ F₂).comp K.subtype)) := by rfl

@[simp, grind =]
lemma isBiSurjectiveSubgroup_iff {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂]
    (K : AddSubgroup (F₁ × F₂)) :
    IsBiSurjectiveSubgroup K ↔
      Function.Surjective ((AddMonoidHom.fst F₁ F₂).comp K.subtype) ∧
        Function.Surjective ((AddMonoidHom.snd F₁ F₂).comp K.subtype) := by rfl

/-- A homomorphism $\varphi : G \to F_1 \times F_2$ is bi-surjective if and only if its range
subgroup $\varphi(G) \le F_1 \times F_2$ is bi-surjective. -/
theorem isBiSurjectiveHom_iff_range {G F₁ F₂ : Type*} [AddCommGroup G] [AddCommGroup F₁]
    [AddCommGroup F₂] (φ : G →+ F₁ × F₂) :
    IsBiSurjectiveHom φ ↔ IsBiSurjectiveSubgroup φ.range := by
  have hfst : ⇑((AddMonoidHom.fst F₁ F₂).comp φ) =
      ⇑((AddMonoidHom.fst F₁ F₂).comp φ.range.subtype) ∘ ⇑φ.rangeRestrict := rfl
  have hsnd : ⇑((AddMonoidHom.snd F₁ F₂).comp φ) =
      ⇑((AddMonoidHom.snd F₁ F₂).comp φ.range.subtype) ∘ ⇑φ.rangeRestrict := rfl
  simp only [isBiSurjectiveHom_iff, isBiSurjectiveSubgroup_iff, hfst, hsnd,
    φ.rangeRestrict_surjective.of_comp_iff]

/-- An additive homomorphism $\iota : A \to F_1 \times F_2$ is an injective bi-surjective
homomorphism ($\mathrm{Inj}'(A, F_1 \times F_2)$) if $\iota$ is injective and bi-surjective. -/
def IsBiSurjectiveInjHom {A F₁ F₂ : Type*} [AddCommGroup A] [AddCommGroup F₁] [AddCommGroup F₂]
    (ι : A →+ F₁ × F₂) : Prop :=
  Function.Injective ι ∧ IsBiSurjectiveHom ι

lemma isBiSurjectiveInjHom_def {A F₁ F₂ : Type*} [AddCommGroup A] [AddCommGroup F₁]
    [AddCommGroup F₂] (ι : A →+ F₁ × F₂) :
    IsBiSurjectiveInjHom ι = (Function.Injective ι ∧ IsBiSurjectiveHom ι) := by rfl

@[simp, grind =]
lemma isBiSurjectiveInjHom_iff {A F₁ F₂ : Type*} [AddCommGroup A] [AddCommGroup F₁]
    [AddCommGroup F₂] (ι : A →+ F₁ × F₂) :
    IsBiSurjectiveInjHom ι ↔ Function.Injective ι ∧ IsBiSurjectiveHom ι := by rfl

private lemma sigma_surjHom_ext {G F₁ F₂ : Type*} [AddCommGroup G] [AddCommGroup F₁]
    [AddCommGroup F₂]
    {K₁ K₂ : {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K}}
    {ψ₁ : {ψ : G →+ K₁.1 // Function.Surjective ψ}}
    {ψ₂ : {ψ : G →+ K₂.1 // Function.Surjective ψ}}
    (hK : K₁ = K₂) (hψ : ∀ g : G, (ψ₁.1 g : F₁ × F₂) = (ψ₂.1 g : F₁ × F₂)) :
    (⟨K₁, ψ₁⟩ : Σ K : {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K},
      {ψ : G →+ K.1 // Function.Surjective ψ}) = ⟨K₂, ψ₂⟩ := by
  subst hK
  exact congr_arg (Sigma.mk K₁) (Subtype.ext <| AddMonoidHom.ext fun g ↦ Subtype.ext (hψ g))

/-- Image factorization equivalence decomposing $\mathrm{Hom}'(G, F_1 \times F_2)$ over
bi-surjective subgroups $K \le F_1 \times F_2$ and surjections $G \twoheadrightarrow K$. -/
def biSurjectiveHomSigmaEquiv (G F₁ F₂ : Type*) [AddCommGroup G] [AddCommGroup F₁]
    [AddCommGroup F₂] :
    {φ : G →+ F₁ × F₂ // IsBiSurjectiveHom φ} ≃
      Σ K : {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K},
        {ψ : G →+ K.1 // Function.Surjective ψ} where
  toFun φ := ⟨⟨φ.1.range, (isBiSurjectiveHom_iff_range φ.1).mp φ.2⟩,
    ⟨φ.1.rangeRestrict, φ.1.rangeRestrict_surjective⟩⟩
  invFun p := ⟨p.1.1.subtype.comp p.2.1, ⟨p.1.2.1.comp p.2.2, p.1.2.2.comp p.2.2⟩⟩
  left_inv _ := Subtype.ext <| AddMonoidHom.ext fun _ ↦ rfl
  right_inv := by
    rintro ⟨⟨K, hK⟩, ⟨ψ, hψ⟩⟩
    have hrange : (K.subtype.comp ψ).range = K := by
      ext x
      simp only [AddMonoidHom.mem_range, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype]
      exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ (ψ g).2, fun hx ↦ by
        obtain ⟨g, hg⟩ := hψ ⟨x, hx⟩
        exact ⟨g, congr_arg Subtype.val hg⟩⟩
    exact sigma_surjHom_ext (Subtype.ext hrange) fun _ ↦ rfl

/-- Image factorization identity decomposing $|\mathrm{Hom}'(G, F_1 \times F_2)|$ as the sum over
bi-surjective subgroups $K \le F_1 \times F_2$ of $|\mathrm{Sur}(G, K)|$. -/
theorem natCard_biSurjectiveHom_eq_sum_subgroup {G F₁ F₂ : Type*} [AddCommGroup G]
    [AddCommGroup F₁] [AddCommGroup F₂] [Finite G] [Finite F₁] [Finite F₂]
    (s : Finset {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K})
    (hs : ∀ K, K ∈ s) :
    Nat.card {φ : G →+ F₁ × F₂ // IsBiSurjectiveHom φ} =
      ∑ K ∈ s, Nat.card {ψ : G →+ K.1 // Function.Surjective ψ} := by
  classical
  have : Finite {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K} :=
    Subtype.finite
  let _ := Fintype.ofFinite {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K}
  have huniv : s = Finset.univ := Finset.eq_univ_iff_forall.mpr hs
  subst huniv
  have : ∀ K : {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K},
      Finite {ψ : G →+ K.1 // Function.Surjective ψ} := fun K ↦ by
    have : Finite (G →+ K.1) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    infer_instance
  rw [Nat.card_congr (biSurjectiveHomSigmaEquiv G F₁ F₂), Nat.card_sigma]

private lemma finite_biSurjectiveSubgroup (F₁ F₂ : Type*) [AddCommGroup F₁] [AddCommGroup F₂]
    [Finite F₁] [Finite F₂] : Finite {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K} := by
  have : Finite (AddSubgroup (F₁ × F₂)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  infer_instance

/-- Fintype-free `tsum` form of image factorization for $|\mathrm{Hom}'(G, F_1 \times F_2)|$. -/
theorem natCard_biSurjectiveHom_eq_tsum_subgroup {G F₁ F₂ : Type*} [AddCommGroup G]
    [AddCommGroup F₁] [AddCommGroup F₂] [Finite G] [Finite F₁] [Finite F₂] :
    Nat.card {φ : G →+ F₁ × F₂ // IsBiSurjectiveHom φ} =
      ∑' K : {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K},
        Nat.card {ψ : G →+ K.1 // Function.Surjective ψ} := by
  classical
  have := finite_biSurjectiveSubgroup F₁ F₂
  let _ := Fintype.ofFinite {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K}
  rw [tsum_fintype, natCard_biSurjectiveHom_eq_sum_subgroup Finset.univ Finset.mem_univ]

private lemma isAddPGroup_prod {p : ℕ} {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂]
    (hF₁ : IsAddPGroup p F₁) (hF₂ : IsAddPGroup p F₂) : IsAddPGroup p (F₁ × F₂) := by
  rintro ⟨x₁, x₂⟩
  obtain ⟨k₁, hk₁⟩ := hF₁ x₁
  obtain ⟨k₂, hk₂⟩ := hF₂ x₂
  refine ⟨k₁ + k₂, Prod.ext ?_ ?_⟩
  · change p ^ (k₁ + k₂) • x₁ = 0
    rw [add_comm, pow_add, mul_nsmul', hk₁, nsmul_zero]
  · change p ^ (k₁ + k₂) • x₂ = 0
    rw [pow_add, mul_nsmul', hk₂, nsmul_zero]

private lemma existsUnique_rep_of_isAddPGroup {p : ℕ} {X : Type*} {Rep : X → Type u}
    [∀ x, AddCommGroup (Rep x)] (hRep : AddCommGroup.IsFiniteAbelianPGroupReps p Rep)
    (A : Type*) [AddCommGroup A] [Finite A] (hA : IsAddPGroup p A) :
    ∃! x : X, Nonempty (Rep x ≃+ A) := by
  obtain ⟨n, ⟨eFin⟩⟩ := Finite.exists_equiv_fin A
  let B : Type u := ULift.{u} {k : ℕ // k < n}
  let eSub : {k : ℕ // k < n} ≃ Fin n :=
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eqv : B ≃ A := Equiv.ulift.trans (eSub.trans eFin.symm)
  let _ : AddCommGroup B := eqv.addCommGroup
  have : Finite B := Finite.of_equiv A eqv.symm
  let addEqv : B ≃+ A :=
    { eqv with
      map_add' := fun _ _ ↦ eqv.apply_symm_apply (eqv _ + eqv _) }
  obtain ⟨x, ⟨ex⟩⟩ := hRep.surjective B (hA.of_injective addEqv.toAddMonoidHom addEqv.injective)
  exact ⟨x, ⟨ex.trans addEqv⟩, fun _ ⟨ey⟩ ↦ hRep.injective ⟨ey.trans (ex.trans addEqv).symm⟩⟩

private lemma natCard_surj_congr_right {G A B : Type*} [AddCommGroup G] [AddCommGroup A]
    [AddCommGroup B] (e : A ≃+ B) :
    Nat.card {ψ : G →+ A // Function.Surjective ψ} =
      Nat.card {ψ : G →+ B // Function.Surjective ψ} :=
  Nat.card_congr
    { toFun := fun ⟨ψ, hψ⟩ ↦ ⟨e.toAddMonoidHom.comp ψ, e.surjective.comp hψ⟩
      invFun := fun ⟨ψ, hψ⟩ ↦ ⟨e.symm.toAddMonoidHom.comp ψ, e.symm.surjective.comp hψ⟩
      left_inv := fun ⟨ψ, _⟩ ↦ Subtype.ext <| AddMonoidHom.ext fun g ↦ e.symm_apply_apply (ψ g)
      right_inv := fun ⟨ψ, _⟩ ↦ Subtype.ext <| AddMonoidHom.ext fun g ↦ e.apply_symm_apply (ψ g) }

private noncomputable def biSurjectiveInjHomEquivProd (A F₁ F₂ : Type*) [AddCommGroup A]
    [AddCommGroup F₁] [AddCommGroup F₂] :
    {ι : A →+ F₁ × F₂ // IsBiSurjectiveInjHom ι} ≃
      {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K ∧ Nonempty (A ≃+ K)} × (A ≃+ A) :=
  let baseEquiv : ∀ K : {K : AddSubgroup (F₁ × F₂) //
      IsBiSurjectiveSubgroup K ∧ Nonempty (A ≃+ K)}, A ≃+ K.1 := fun K ↦ Classical.choice K.2.2
  have hbase_congr : ∀ {K₁ K₂ : {K : AddSubgroup (F₁ × F₂) //
      IsBiSurjectiveSubgroup K ∧ Nonempty (A ≃+ K)}} (hK : K₁ = K₂) (x : F₁ × F₂)
      (hx₁ : x ∈ K₁.1) (hx₂ : x ∈ K₂.1),
        (baseEquiv K₁).symm ⟨x, hx₁⟩ = (baseEquiv K₂).symm ⟨x, hx₂⟩ := by
    intro K₁ K₂ hK _ _ _
    cases hK
    rfl
  { toFun := fun ⟨ι, hinj, hbi⟩ ↦
      let eRange : A ≃+ ι.range := AddEquiv.ofBijective ι.rangeRestrict
        ⟨fun _ _ hab ↦ hinj (congr_arg Subtype.val hab), ι.rangeRestrict_surjective⟩
      let Ksub : {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K ∧ Nonempty (A ≃+ K)} :=
        ⟨ι.range, (isBiSurjectiveHom_iff_range ι).mp hbi, ⟨eRange⟩⟩
      (Ksub, eRange.trans (baseEquiv Ksub).symm)
    invFun := fun ⟨K, α⟩ ↦
      let e : A ≃+ K.1 := α.trans (baseEquiv K)
      ⟨K.1.subtype.comp e.toAddMonoidHom, ⟨K.1.subtype_injective.comp e.injective,
        ⟨K.2.1.1.comp e.surjective, K.2.1.2.comp e.surjective⟩⟩⟩
    left_inv := fun ⟨ι, hinj, hbi⟩ ↦ by
      let eRange : A ≃+ ι.range := AddEquiv.ofBijective ι.rangeRestrict
        ⟨fun _ _ hab ↦ hinj (congr_arg Subtype.val hab), ι.rangeRestrict_surjective⟩
      let Ksub : {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K ∧ Nonempty (A ≃+ K)} :=
        ⟨ι.range, (isBiSurjectiveHom_iff_range ι).mp hbi, ⟨eRange⟩⟩
      refine Subtype.ext (AddMonoidHom.ext fun a ↦ ?_)
      exact congr_arg Subtype.val (AddEquiv.apply_symm_apply (baseEquiv Ksub) (eRange a))
    right_inv := fun ⟨K₀, α⟩ ↦ by
      let e : A ≃+ K₀.1 := α.trans (baseEquiv K₀)
      let ι : A →+ F₁ × F₂ := K₀.1.subtype.comp e.toAddMonoidHom
      have hinj : Function.Injective ι := K₀.1.subtype_injective.comp e.injective
      have hbi : IsBiSurjectiveHom ι := ⟨K₀.2.1.1.comp e.surjective, K₀.2.1.2.comp e.surjective⟩
      have hrange : ι.range = K₀.1 := by
        ext x
        simp only [ι, AddMonoidHom.mem_range, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
          AddEquiv.coe_toAddMonoidHom]
        exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ (e a).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
      let eRange : A ≃+ ι.range := AddEquiv.ofBijective ι.rangeRestrict
        ⟨fun _ _ hab ↦ hinj (congr_arg (Subtype.val : ι.range → F₁ × F₂) hab),
          ι.rangeRestrict_surjective⟩
      let Ksub : {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K ∧ Nonempty (A ≃+ K)} :=
        ⟨ι.range, (isBiSurjectiveHom_iff_range ι).mp hbi, ⟨eRange⟩⟩
      have hKeq : Ksub = K₀ := Subtype.ext hrange
      refine Prod.ext hKeq ?_
      ext a
      exact (hbase_congr hKeq (e a : F₁ × F₂) ⟨a, rfl⟩ (e a).2).trans
        (AddEquiv.symm_apply_apply (baseEquiv K₀) (α a)) }

private theorem natCard_biSurjectiveInjHom_eq_mul_aut {A F₁ F₂ : Type*} [AddCommGroup A]
    [AddCommGroup F₁] [AddCommGroup F₂] :
    Nat.card {ι : A →+ F₁ × F₂ // IsBiSurjectiveInjHom ι} =
      Nat.card {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K ∧ Nonempty (A ≃+ K)} *
        Nat.card (A ≃+ A) := by
  rw [Nat.card_congr (biSurjectiveInjHomEquivProd A F₁ F₂), Nat.card_prod]

private theorem hasSum_fiber_partition {X α : Type*} [Finite α] (idx : α → X) (w : X → ℝ) :
    HasSum (fun x : X ↦ (Nat.card {a : α // idx a = x} : ℝ) * w x) (∑' a : α, w (idx a)) := by
  classical
  let _ := Fintype.ofFinite α
  let S : Finset X := Finset.univ.image idx
  have hzero : ∀ x ∉ S, (Nat.card {a : α // idx a = x} : ℝ) * w x = 0 := fun x hx ↦ by
    have : IsEmpty {a : α // idx a = x} := ⟨fun ⟨a, ha⟩ ↦
      hx (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)⟩
    simp
  rw [tsum_fintype]
  have hsum : ∑ x ∈ S, (Nat.card {a : α // idx a = x} : ℝ) * w x = ∑ a : α, w (idx a) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := S)
      (fun a _ ↦ Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hconst : ∑ a ∈ Finset.univ.filter (fun a ↦ idx a = x), w (idx a) =
        ∑ _a ∈ Finset.univ.filter (fun a ↦ idx a = x), w x :=
      Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have heqv : {a : α // a ∈ Finset.univ.filter (fun a ↦ idx a = x)} ≃ {a : α // idx a = x} :=
      { toFun := fun ⟨a, ha⟩ ↦ ⟨a, (Finset.mem_filter.mp ha).2⟩
        invFun := fun ⟨a, ha⟩ ↦ ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [← hsum]
  exact hasSum_sum_of_ne_finset_zero hzero

private theorem hasSum_unique_predicate {X α : Type*} [Finite α] {P : X → α → Prop}
    (hP : ∀ a : α, ∃! x : X, P x a) (w : X → ℝ) :
    HasSum (fun x : X ↦ (Nat.card {a : α // P x a} : ℝ) * w x)
      (∑' a : α, w (hP a).choose) := by
  have hpart := hasSum_fiber_partition (fun a ↦ (hP a).choose) w
  refine hpart.congr_fun fun x ↦ ?_
  congr 2
  exact Nat.card_congr
    { toFun := fun ⟨a, hPa⟩ ↦ ⟨a, ((hP a).choose_spec.2 x hPa).symm⟩
      invFun := fun ⟨a, hax⟩ ↦ ⟨a, hax ▸ (hP a).choose_spec.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma existsUnique_rep_biSurjectiveSubgroup {p : ℕ} {X : Type*} {Rep : X → Type u}
    [∀ x, AddCommGroup (Rep x)] (hRep : AddCommGroup.IsFiniteAbelianPGroupReps p Rep)
    {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂] [Finite F₁] [Finite F₂]
    (hF₁ : IsAddPGroup p F₁) (hF₂ : IsAddPGroup p F₂)
    (K : {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K}) :
    ∃! x : X, Nonempty (Rep x ≃+ K.1) :=
  existsUnique_rep_of_isAddPGroup hRep K.1
    ((isAddPGroup_prod hF₁ hF₂).of_injective K.1.subtype K.1.subtype_injective)

private lemma natCard_biSurjectiveSubgroup_subtype_eq {F₁ F₂ : Type*} [AddCommGroup F₁]
    [AddCommGroup F₂] (P : AddSubgroup (F₁ × F₂) → Prop) :
    Nat.card {K : {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K} // P K.1} =
      Nat.card {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K ∧ P K} :=
  Nat.card_congr ⟨fun ⟨⟨K, hK⟩, hx⟩ ↦ ⟨K, hK, hx⟩, fun ⟨K, hK, hx⟩ ↦ ⟨⟨K, hK⟩, hx⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma addAut_natCard_cast_ne_zero {p : ℕ} {X : Type*} {Rep : X → Type u}
    [∀ x, AddCommGroup (Rep x)] (hRep : AddCommGroup.IsFiniteAbelianPGroupReps p Rep) (x : X) :
    (Nat.card (Rep x ≃+ Rep x) : ℝ) ≠ 0 := by
  have : Finite (Rep x) := hRep.finite x
  exact Nat.cast_ne_zero.mpr (AddCommGroup.natCard_addAut_pos (Rep x)).ne'

/-- Counting bi-surjective subgroups via injective bi-surjective homomorphisms modulo automorphisms
over a complete representative system of finite abelian $p$-groups (Equation (54)). -/
theorem hasSum_biSurjectiveInjHom_div_aut {p : ℕ} {X : Type*} {Rep : X → Type u}
    [∀ x, AddCommGroup (Rep x)] (hRep : AddCommGroup.IsFiniteAbelianPGroupReps p Rep)
    {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂] [Finite F₁] [Finite F₂]
    (hF₁ : IsAddPGroup p F₁) (hF₂ : IsAddPGroup p F₂) :
    HasSum (fun x : X ↦ (Nat.card {ι : Rep x →+ F₁ × F₂ // IsBiSurjectiveInjHom ι} : ℝ) /
        (Nat.card (Rep x ≃+ Rep x) : ℝ))
      (Nat.card {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K} : ℝ) := by
  classical
  have := finite_biSurjectiveSubgroup F₁ F₂
  let _ := Fintype.ofFinite {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K}
  have hpart := hasSum_unique_predicate
    (existsUnique_rep_biSurjectiveSubgroup hRep hF₁ hF₂) (fun _ ↦ (1 : ℝ))
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_one,
    ← Nat.card_eq_fintype_card] at hpart
  refine hpart.congr_fun fun x ↦ ?_
  rw [mul_one, natCard_biSurjectiveSubgroup_subtype_eq (fun H ↦ Nonempty (Rep x ≃+ ↥H)),
    natCard_biSurjectiveInjHom_eq_mul_aut, Nat.cast_mul,
    mul_div_cancel_right₀ _ (addAut_natCard_cast_ne_zero hRep x)]

/-- Representative-indexed image factorization decomposing $|\mathrm{Hom}'(G, F_1 \times F_2)|$
over a complete representative system of finite abelian $p$-groups. -/
theorem hasSum_biSurjectiveHom_rep {p : ℕ} {X : Type*} {Rep : X → Type u}
    [∀ x, AddCommGroup (Rep x)] (hRep : AddCommGroup.IsFiniteAbelianPGroupReps p Rep)
    {G F₁ F₂ : Type*} [AddCommGroup G] [AddCommGroup F₁] [AddCommGroup F₂]
    [Finite G] [Finite F₁] [Finite F₂] (hF₁ : IsAddPGroup p F₁) (hF₂ : IsAddPGroup p F₂) :
    HasSum (fun x : X ↦ ((Nat.card {ψ : G →+ Rep x // Function.Surjective ψ} : ℝ) *
        (Nat.card {ι : Rep x →+ F₁ × F₂ // IsBiSurjectiveInjHom ι} : ℝ)) /
          (Nat.card (Rep x ≃+ Rep x) : ℝ))
      (Nat.card {φ : G →+ F₁ × F₂ // IsBiSurjectiveHom φ} : ℝ) := by
  classical
  have := finite_biSurjectiveSubgroup F₁ F₂
  let _ := Fintype.ofFinite {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K}
  let hex := existsUnique_rep_biSurjectiveSubgroup hRep hF₁ hF₂
  have hpart := hasSum_unique_predicate hex
    (fun x ↦ (Nat.card {ψ : G →+ Rep x // Function.Surjective ψ} : ℝ))
  have hrhs : (∑' K : {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K},
      (Nat.card {ψ : G →+ Rep (hex K).choose // Function.Surjective ψ} : ℝ)) =
        (Nat.card {φ : G →+ F₁ × F₂ // IsBiSurjectiveHom φ} : ℝ) := by
    rw [tsum_fintype, natCard_biSurjectiveHom_eq_sum_subgroup Finset.univ Finset.mem_univ,
      Nat.cast_sum]
    exact Finset.sum_congr rfl fun K _ ↦ by
      obtain ⟨e⟩ := (hex K).choose_spec.1; rw [natCard_surj_congr_right e]
  rw [hrhs] at hpart
  refine hpart.congr_fun fun x ↦ ?_
  have haut_ne := addAut_natCard_cast_ne_zero hRep x
  rw [natCard_biSurjectiveSubgroup_subtype_eq (fun H ↦ Nonempty (Rep x ≃+ ↥H)),
    natCard_biSurjectiveInjHom_eq_mul_aut, Nat.cast_mul]
  field_simp [haut_ne]

/-- The Goursat kernel sum $\ker(\pi_1|_K) \sqcup \ker(\pi_2|_K) \le K$ inside a subgroup
$K \le F_1 \times F_2$. -/
def goursatKerSum {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂]
    (K : AddSubgroup (F₁ × F₂)) : AddSubgroup K :=
  ((AddMonoidHom.fst F₁ F₂).comp K.subtype).ker ⊔
    ((AddMonoidHom.snd F₁ F₂).comp K.subtype).ker

lemma goursatKerSum_def {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂]
    (K : AddSubgroup (F₁ × F₂)) :
    goursatKerSum K =
      ((AddMonoidHom.fst F₁ F₂).comp K.subtype).ker ⊔
        ((AddMonoidHom.snd F₁ F₂).comp K.subtype).ker := by rfl

/-- The Goursat quotient group $G' = K / (\ker(\pi_1|_K) \sqcup \ker(\pi_2|_K))$ associated to a
subgroup $K \le F_1 \times F_2$. -/
abbrev goursatQuotient {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂]
    (K : AddSubgroup (F₁ × F₂)) : Type _ :=
  K ⧸ goursatKerSum K

/-- First canonical surjection $q_1 : F_1 \twoheadrightarrow K / (\ker(\pi_1|_K) \sqcup
\ker(\pi_2|_K))$ induced by a bi-surjective subgroup $K \le F_1 \times F_2$. -/
noncomputable def goursatFstHom {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂]
    {K : AddSubgroup (F₁ × F₂)} (hK : IsBiSurjectiveSubgroup K) :
    F₁ →+ goursatQuotient K :=
  (QuotientAddGroup.lift ((AddMonoidHom.fst F₁ F₂).comp K.subtype).ker
    (QuotientAddGroup.mk' (goursatKerSum K))
    (fun _ hx ↦ (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_sup_left hx))).comp
    (QuotientAddGroup.quotientKerEquivOfSurjective
      ((AddMonoidHom.fst F₁ F₂).comp K.subtype) hK.1).symm.toAddMonoidHom

/-- Second canonical surjection $q_2 : F_2 \twoheadrightarrow K / (\ker(\pi_1|_K) \sqcup
\ker(\pi_2|_K))$ induced by a bi-surjective subgroup $K \le F_1 \times F_2$. -/
noncomputable def goursatSndHom {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂]
    {K : AddSubgroup (F₁ × F₂)} (hK : IsBiSurjectiveSubgroup K) :
    F₂ →+ goursatQuotient K :=
  (QuotientAddGroup.lift ((AddMonoidHom.snd F₁ F₂).comp K.subtype).ker
    (QuotientAddGroup.mk' (goursatKerSum K))
    (fun _ hx ↦ (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_sup_right hx))).comp
    (QuotientAddGroup.quotientKerEquivOfSurjective
      ((AddMonoidHom.snd F₁ F₂).comp K.subtype) hK.2).symm.toAddMonoidHom

theorem goursatFstHom_apply_of_mem {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂]
    {K : AddSubgroup (F₁ × F₂)} (hK : IsBiSurjectiveSubgroup K) {x₁ : F₁} {x₂ : F₂}
    (hx : (x₁, x₂) ∈ K) :
    goursatFstHom hK x₁ = QuotientAddGroup.mk ⟨(x₁, x₂), hx⟩ := by
  let π₁ := (AddMonoidHom.fst F₁ F₂).comp K.subtype
  have hmk : (QuotientAddGroup.quotientKerEquivOfSurjective π₁ hK.1)
      (QuotientAddGroup.mk ⟨(x₁, x₂), hx⟩) = x₁ := rfl
  have hsymm : (QuotientAddGroup.quotientKerEquivOfSurjective π₁ hK.1).symm x₁ =
      QuotientAddGroup.mk ⟨(x₁, x₂), hx⟩ :=
    (AddEquiv.symm_apply_eq _).mpr hmk.symm
  dsimp only [goursatFstHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [hsymm]
  rfl

theorem goursatSndHom_apply_of_mem {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂]
    {K : AddSubgroup (F₁ × F₂)} (hK : IsBiSurjectiveSubgroup K) {x₁ : F₁} {x₂ : F₂}
    (hx : (x₁, x₂) ∈ K) :
    goursatSndHom hK x₂ = QuotientAddGroup.mk ⟨(x₁, x₂), hx⟩ := by
  let π₂ := (AddMonoidHom.snd F₁ F₂).comp K.subtype
  have hmk : (QuotientAddGroup.quotientKerEquivOfSurjective π₂ hK.2)
      (QuotientAddGroup.mk ⟨(x₁, x₂), hx⟩) = x₂ := rfl
  have hsymm : (QuotientAddGroup.quotientKerEquivOfSurjective π₂ hK.2).symm x₂ =
      QuotientAddGroup.mk ⟨(x₁, x₂), hx⟩ :=
    (AddEquiv.symm_apply_eq _).mpr hmk.symm
  dsimp only [goursatSndHom, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [hsymm]
  rfl

/-- The Goursat first-factor homomorphism $q_1 : F_1 \to \mathrm{goursatQuotient}(K)$ is
surjective. -/
theorem goursatFstHom_surjective {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂]
    {K : AddSubgroup (F₁ × F₂)} (hK : IsBiSurjectiveSubgroup K) :
    Function.Surjective (goursatFstHom hK) := by
  intro z
  obtain ⟨⟨⟨x₁, x₂⟩, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
  exact ⟨x₁, goursatFstHom_apply_of_mem hK hx⟩

/-- The Goursat second-factor homomorphism $q_2 : F_2 \to \mathrm{goursatQuotient}(K)$ is
surjective. -/
theorem goursatSndHom_surjective {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂]
    {K : AddSubgroup (F₁ × F₂)} (hK : IsBiSurjectiveSubgroup K) :
    Function.Surjective (goursatSndHom hK) := by
  intro z
  obtain ⟨⟨⟨x₁, x₂⟩, hx⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
  exact ⟨x₂, goursatSndHom_apply_of_mem hK hx⟩

/-- **Goursat Cartesian-square theorem**: for every bi-surjective subgroup $K \le F_1 \times F_2$,
$(x_1, x_2) \in K$ if and only if $q_1(x_1) = q_2(x_2)$ in $\mathrm{goursatQuotient}(K)$. -/
theorem mem_iff_goursatFstHom_eq_goursatSndHom {F₁ F₂ : Type*} [AddCommGroup F₁]
    [AddCommGroup F₂] {K : AddSubgroup (F₁ × F₂)} (hK : IsBiSurjectiveSubgroup K)
    {x₁ : F₁} {x₂ : F₂} :
    (x₁, x₂) ∈ K ↔ goursatFstHom hK x₁ = goursatSndHom hK x₂ := by
  refine ⟨fun hx ↦ by rw [goursatFstHom_apply_of_mem hK hx, goursatSndHom_apply_of_mem hK hx],
    fun heq ↦ ?_⟩
  obtain ⟨⟨⟨x₁', y₂⟩, hk₁⟩, hx₁'⟩ := hK.1 x₁
  rcases (show x₁' = x₁ from hx₁') with rfl
  obtain ⟨⟨⟨z₁, x₂'⟩, hk₂⟩, hx₂'⟩ := hK.2 x₂
  rcases (show x₂' = x₂ from hx₂') with rfl
  rw [goursatFstHom_apply_of_mem hK hk₁, goursatSndHom_apply_of_mem hK hk₂,
    QuotientAddGroup.eq, neg_add_eq_sub] at heq
  obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.mp heq
  have ha₁ : a.1.1 = 0 := ha
  have hb₂ : b.1.2 = 0 := hb
  have hsub : (⟨(x₁', y₂), hk₁⟩ : K) + a = (⟨(z₁, x₂'), hk₂⟩ : K) - b := by
    apply eq_sub_of_add_eq
    rw [add_assoc, hab, add_sub_cancel]
  have hfst : ((⟨(x₁', y₂), hk₁⟩ : K) + a).1.1 = x₁' := by
    change x₁' + a.1.1 = x₁'
    rw [ha₁, add_zero]
  have hsnd : ((⟨(x₁', y₂), hk₁⟩ : K) + a).1.2 = x₂' := by
    rw [hsub]
    change x₂' - b.1.2 = x₂'
    rw [hb₂, sub_zero]
  have hpair : ((⟨(x₁', y₂), hk₁⟩ : K) + a).1 = (x₁', x₂') := Prod.ext hfst hsnd
  exact hpair ▸ ((⟨(x₁', y₂), hk₁⟩ : K) + a).2

/-- The fiber-product (pullback) subgroup $\{(x_1, x_2) \in F_1 \times F_2 \mid q_1(x_1) =
q_2(x_2)\}$ of two homomorphisms $q_1 : F_1 \to Q$ and $q_2 : F_2 \to Q$. -/
def fiberProdSubgroup {F₁ F₂ Q : Type*} [AddCommGroup F₁] [AddCommGroup F₂] [AddCommGroup Q]
    (q₁ : F₁ →+ Q) (q₂ : F₂ →+ Q) : AddSubgroup (F₁ × F₂) where
  carrier := {p : F₁ × F₂ | q₁ p.1 = q₂ p.2}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change q₁ (a.1 + b.1) = q₂ (a.2 + b.2)
    rw [map_add, map_add, ha, hb]
  neg_mem' {a} ha := by
    change q₁ (-a.1) = q₂ (-a.2)
    rw [map_neg, map_neg, ha]

lemma fiberProdSubgroup_def {F₁ F₂ Q : Type*} [AddCommGroup F₁] [AddCommGroup F₂]
    [AddCommGroup Q] (q₁ : F₁ →+ Q) (q₂ : F₂ →+ Q) :
    (fiberProdSubgroup q₁ q₂ : Set (F₁ × F₂)) = {p : F₁ × F₂ | q₁ p.1 = q₂ p.2} := by rfl

@[simp, grind =]
lemma mem_fiberProdSubgroup {F₁ F₂ Q : Type*} [AddCommGroup F₁] [AddCommGroup F₂]
    [AddCommGroup Q] {q₁ : F₁ →+ Q} {q₂ : F₂ →+ Q} {p : F₁ × F₂} :
    p ∈ fiberProdSubgroup q₁ q₂ ↔ q₁ p.1 = q₂ p.2 := by rfl

/-- Every bi-surjective subgroup $K \le F_1 \times F_2$ equals the fiber-product subgroup of its
Goursat quotient projections. -/
@[simp]
theorem fiberProdSubgroup_goursat {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂]
    {K : AddSubgroup (F₁ × F₂)} (hK : IsBiSurjectiveSubgroup K) :
    fiberProdSubgroup (goursatFstHom hK) (goursatSndHom hK) = K := by
  ext ⟨x₁, x₂⟩
  exact (mem_iff_goursatFstHom_eq_goursatSndHom hK).symm

/-- For surjective homomorphisms $q_1 : F_1 \twoheadrightarrow Q$ and
$q_2 : F_2 \twoheadrightarrow Q$, the fiber-product subgroup `fiberProdSubgroup q₁ q₂` is
bi-surjective. -/
theorem isBiSurjectiveSubgroup_fiberProdSubgroup {F₁ F₂ Q : Type*} [AddCommGroup F₁]
    [AddCommGroup F₂] [AddCommGroup Q] {q₁ : F₁ →+ Q} {q₂ : F₂ →+ Q}
    (hq₁ : Function.Surjective q₁) (hq₂ : Function.Surjective q₂) :
    IsBiSurjectiveSubgroup (fiberProdSubgroup q₁ q₂) := by
  refine ⟨fun x₁ ↦ ?_, fun x₂ ↦ ?_⟩
  · obtain ⟨x₂, hx₂⟩ := hq₂ (q₁ x₁)
    exact ⟨⟨(x₁, x₂), hx₂.symm⟩, rfl⟩
  · obtain ⟨x₁, hx₁⟩ := hq₁ (q₂ x₂)
    exact ⟨⟨(x₁, x₂), hx₁⟩, rfl⟩

/-- Two pairs of surjective homomorphisms $(q_1, q_2)$ onto $Q$ and $(q_1', q_2')$ onto $Q'$ cut
out the same fiber-product subgroup of $F_1 \times F_2$ if and only if there exists a unique
additive isomorphism $\alpha : Q \simeq_+ Q'$ intertwining both pairs. -/
theorem fiberProdSubgroup_eq_iff_existsUnique {F₁ F₂ Q Q' : Type*} [AddCommGroup F₁]
    [AddCommGroup F₂] [AddCommGroup Q] [AddCommGroup Q'] {q₁ : F₁ →+ Q} {q₂ : F₂ →+ Q}
    {q₁' : F₁ →+ Q'} {q₂' : F₂ →+ Q'} (hq₁ : Function.Surjective q₁)
    (hq₁' : Function.Surjective q₁') :
    fiberProdSubgroup q₁ q₂ = fiberProdSubgroup q₁' q₂' ↔
      ∃! α : Q ≃+ Q', α.toAddMonoidHom.comp q₁ = q₁' ∧ α.toAddMonoidHom.comp q₂ = q₂' := by
  refine ⟨fun hEq ↦ ?_, fun ⟨α, ⟨h₁, h₂⟩, _⟩ ↦ ?_⟩
  · have hker : q₁.ker = q₁'.ker := by
      ext x₁
      have hmem : (x₁, (0 : F₂)) ∈ fiberProdSubgroup q₁ q₂ ↔
          (x₁, (0 : F₂)) ∈ fiberProdSubgroup q₁' q₂' := by rw [hEq]
      simpa [mem_fiberProdSubgroup, AddMonoidHom.mem_ker] using hmem
    let α : Q ≃+ Q' :=
      (QuotientAddGroup.quotientKerEquivOfSurjective q₁ hq₁).symm.trans
        ((QuotientAddGroup.quotientAddEquivOfEq hker).trans
          (QuotientAddGroup.quotientKerEquivOfSurjective q₁' hq₁'))
    have hα₁ : ∀ x₁ : F₁, α (q₁ x₁) = q₁' x₁ := fun x₁ ↦ by
      have hsymm : (QuotientAddGroup.quotientKerEquivOfSurjective q₁ hq₁).symm (q₁ x₁) =
          QuotientAddGroup.mk x₁ := (AddEquiv.symm_apply_eq _).mpr rfl
      change (QuotientAddGroup.quotientKerEquivOfSurjective q₁' hq₁')
        ((QuotientAddGroup.quotientAddEquivOfEq hker)
          ((QuotientAddGroup.quotientKerEquivOfSurjective q₁ hq₁).symm (q₁ x₁))) = q₁' x₁
      rw [hsymm]; rfl
    have hα₂ : ∀ x₂ : F₂, α (q₂ x₂) = q₂' x₂ := fun x₂ ↦ by
      obtain ⟨x₁, hx₁⟩ := hq₁ (q₂ x₂)
      have hmem' : (x₁, x₂) ∈ fiberProdSubgroup q₁' q₂' := hEq ▸ hx₁
      rw [← hx₁, hα₁ x₁, mem_fiberProdSubgroup.mp hmem']
    refine ⟨α, ⟨AddMonoidHom.ext hα₁, AddMonoidHom.ext hα₂⟩, fun β ⟨hβ₁, _⟩ ↦ ?_⟩
    ext z
    obtain ⟨x₁, rfl⟩ := hq₁ z
    exact (DFunLike.congr_fun hβ₁ x₁).trans (hα₁ x₁).symm
  · ext ⟨x₁, x₂⟩
    simp only [mem_fiberProdSubgroup, ← h₁, ← h₂, AddMonoidHom.comp_apply,
      AddEquiv.coe_toAddMonoidHom, α.injective.eq_iff]

/-- Existential form of `fiberProdSubgroup_eq_iff_existsUnique`. -/
theorem fiberProdSubgroup_eq_iff {F₁ F₂ Q Q' : Type*} [AddCommGroup F₁] [AddCommGroup F₂]
    [AddCommGroup Q] [AddCommGroup Q'] {q₁ : F₁ →+ Q} {q₂ : F₂ →+ Q}
    {q₁' : F₁ →+ Q'} {q₂' : F₂ →+ Q'} (hq₁ : Function.Surjective q₁)
    (hq₁' : Function.Surjective q₁') :
    fiberProdSubgroup q₁ q₂ = fiberProdSubgroup q₁' q₂' ↔
      ∃ α : Q ≃+ Q', α.toAddMonoidHom.comp q₁ = q₁' ∧ α.toAddMonoidHom.comp q₂ = q₂' := by
  rw [fiberProdSubgroup_eq_iff_existsUnique hq₁ hq₁']
  exact ⟨fun ⟨α, hα, _⟩ ↦ ⟨α, hα⟩, fun ⟨α, hα⟩ ↦ ⟨α, hα, fun β hβ ↦ by
    ext z
    obtain ⟨x₁, rfl⟩ := hq₁ z
    exact (DFunLike.congr_fun hβ.1 x₁).trans (DFunLike.congr_fun hα.1 x₁).symm⟩⟩

private noncomputable def surjPairEquivGoursatFiber (F₁ F₂ R : Type*) [AddCommGroup F₁]
    [AddCommGroup F₂] [AddCommGroup R] :
    ({q₁ : F₁ →+ R // Function.Surjective q₁} × {q₂ : F₂ →+ R // Function.Surjective q₂}) ≃
      {K : AddSubgroup (F₁ × F₂) //
        IsBiSurjectiveSubgroup K ∧ Nonempty (R ≃+ goursatQuotient K)} × (R ≃+ R) :=
  let GSub := {K : AddSubgroup (F₁ × F₂) //
    IsBiSurjectiveSubgroup K ∧ Nonempty (R ≃+ goursatQuotient K)}
  let baseIso : ∀ K : GSub, goursatQuotient K.1 ≃+ R := fun K ↦ (Classical.choice K.2.2).symm
  let basePair : GSub →
      {q₁ : F₁ →+ R // Function.Surjective q₁} × {q₂ : F₂ →+ R // Function.Surjective q₂} :=
    fun K ↦ (⟨(baseIso K).toAddMonoidHom.comp (goursatFstHom K.2.1),
        (baseIso K).surjective.comp (goursatFstHom_surjective K.2.1)⟩,
      ⟨(baseIso K).toAddMonoidHom.comp (goursatSndHom K.2.1),
        (baseIso K).surjective.comp (goursatSndHom_surjective K.2.1)⟩)
  have hbase_eq : ∀ K : GSub, fiberProdSubgroup (basePair K).1.1 (basePair K).2.1 = K.1 :=
    fun K ↦ (((fiberProdSubgroup_eq_iff (goursatFstHom_surjective K.2.1) (basePair K).1.2).mpr
      ⟨baseIso K, rfl, rfl⟩).symm.trans (fiberProdSubgroup_goursat K.2.1))
  let mkSub : ({q₁ : F₁ →+ R // Function.Surjective q₁} ×
      {q₂ : F₂ →+ R // Function.Surjective q₂}) → GSub := fun p ↦
    let hK₀ := isBiSurjectiveSubgroup_fiberProdSubgroup p.1.2 p.2.2
    ⟨fiberProdSubgroup p.1.1 p.2.1, hK₀,
      let ⟨α, _⟩ := (fiberProdSubgroup_eq_iff p.1.2 (goursatFstHom_surjective hK₀)).mp
        (fiberProdSubgroup_goursat hK₀).symm
      ⟨α⟩⟩
  { toFun := fun p ↦
      (mkSub p, ((fiberProdSubgroup_eq_iff_existsUnique (basePair (mkSub p)).1.2 p.1.2).mp
        (hbase_eq (mkSub p))).choose)
    invFun := fun ⟨K, α⟩ ↦
      (⟨α.toAddMonoidHom.comp (basePair K).1.1, α.surjective.comp (basePair K).1.2⟩,
        ⟨α.toAddMonoidHom.comp (basePair K).2.1, α.surjective.comp (basePair K).2.2⟩)
    left_inv := fun p ↦ by
      have hspec := ((fiberProdSubgroup_eq_iff_existsUnique (basePair (mkSub p)).1.2 p.1.2).mp
        (hbase_eq (mkSub p))).choose_spec.1
      exact Prod.ext (Subtype.ext hspec.1) (Subtype.ext hspec.2)
    right_inv := fun ⟨Ksub, α⟩ ↦ by
      let p' : {q₁ : F₁ →+ R // Function.Surjective q₁} ×
          {q₂ : F₂ →+ R // Function.Surjective q₂} :=
        (⟨α.toAddMonoidHom.comp (basePair Ksub).1.1, α.surjective.comp (basePair Ksub).1.2⟩,
          ⟨α.toAddMonoidHom.comp (basePair Ksub).2.1, α.surjective.comp (basePair Ksub).2.2⟩)
      have hKeq : mkSub p' = Ksub := Subtype.ext <|
        ((fiberProdSubgroup_eq_iff (basePair Ksub).1.2 p'.1.2).mpr ⟨α, rfl, rfl⟩).symm.trans
          (hbase_eq Ksub)
      let β : R ≃+ R := ((fiberProdSubgroup_eq_iff_existsUnique (basePair (mkSub p')).1.2
        p'.1.2).mp (hbase_eq (mkSub p'))).choose
      have hβ : ∀ x₁ : F₁, β ((basePair (mkSub p')).1.1 x₁) = p'.1.1 x₁ := fun x₁ ↦
        DFunLike.congr_fun ((fiberProdSubgroup_eq_iff_existsUnique (basePair (mkSub p')).1.2
          p'.1.2).mp (hbase_eq (mkSub p'))).choose_spec.1.1 x₁
      have hbase_congr : (basePair (mkSub p')).1.1 = (basePair Ksub).1.1 :=
        congr_arg (·.1.1) (congr_arg basePair hKeq)
      refine Prod.ext hKeq ?_
      ext z
      obtain ⟨x₁, rfl⟩ := (basePair Ksub).1.2 z
      have hβx := hβ x₁
      rw [hbase_congr] at hβx
      exact hβx }

/-- **Cartesian-square subgroup counting formula**: for finite abelian groups $F_1, F_2$ with
$F_1$ a $p$-group and any complete representative system `Rep : X → Type u` of finite abelian
$p$-groups, the number of bi-surjective subgroups of $F_1 \times F_2$ equals
$\sum_{x \in X} |\mathrm{Sur}(F_1, \mathrm{Rep}(x))| \cdot |\mathrm{Sur}(F_2, \mathrm{Rep}(x))| /
|\mathrm{Aut}(\mathrm{Rep}(x))|$. -/
theorem hasSum_biSurjectiveSubgroup_card {p : ℕ} {X : Type*} {Rep : X → Type u}
    [∀ x, AddCommGroup (Rep x)] (hRep : AddCommGroup.IsFiniteAbelianPGroupReps p Rep)
    {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂] [Finite F₁] [Finite F₂]
    (hF₁ : IsAddPGroup p F₁) :
    HasSum (fun x : X ↦ (Nat.card {q₁ : F₁ →+ Rep x // Function.Surjective q₁} *
        Nat.card {q₂ : F₂ →+ Rep x // Function.Surjective q₂} : ℝ) /
          (Nat.card (Rep x ≃+ Rep x) : ℝ))
      (Nat.card {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K} : ℝ) := by
  classical
  have := finite_biSurjectiveSubgroup F₁ F₂
  let _ := Fintype.ofFinite {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K}
  have hex : ∀ K : {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K},
      ∃! x : X, Nonempty (Rep x ≃+ goursatQuotient K.1) := fun K ↦
    existsUnique_rep_of_isAddPGroup hRep (goursatQuotient K.1)
      (hF₁.of_surjective (goursatFstHom K.2) (goursatFstHom_surjective K.2))
  have hpart := hasSum_unique_predicate hex (fun _ ↦ (1 : ℝ))
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_one,
    ← Nat.card_eq_fintype_card] at hpart
  refine hpart.congr_fun fun x ↦ ?_
  have hpair_card : Nat.card {q₁ : F₁ →+ Rep x // Function.Surjective q₁} *
      Nat.card {q₂ : F₂ →+ Rep x // Function.Surjective q₂} =
        Nat.card {K : AddSubgroup (F₁ × F₂) //
          IsBiSurjectiveSubgroup K ∧ Nonempty (Rep x ≃+ goursatQuotient K)} *
            Nat.card (Rep x ≃+ Rep x) := by
    rw [← Nat.card_prod, Nat.card_congr (surjPairEquivGoursatFiber F₁ F₂ (Rep x)), Nat.card_prod]
  rw [mul_one, natCard_biSurjectiveSubgroup_subtype_eq
      (fun H ↦ Nonempty (Rep x ≃+ goursatQuotient H)), ← Nat.cast_mul, hpair_card, Nat.cast_mul,
    mul_div_cancel_right₀ _ (addAut_natCard_cast_ne_zero hRep x)]

/-- `tsum` form of `hasSum_biSurjectiveSubgroup_card`. -/
theorem tsum_biSurjectiveSubgroup_card {p : ℕ} {X : Type*} {Rep : X → Type u}
    [∀ x, AddCommGroup (Rep x)] (hRep : AddCommGroup.IsFiniteAbelianPGroupReps p Rep)
    {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂] [Finite F₁] [Finite F₂]
    (hF₁ : IsAddPGroup p F₁) :
    (∑' x : X, (Nat.card {q₁ : F₁ →+ Rep x // Function.Surjective q₁} *
        Nat.card {q₂ : F₂ →+ Rep x // Function.Surjective q₂} : ℝ) /
          (Nat.card (Rep x ≃+ Rep x) : ℝ)) =
      (Nat.card {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K} : ℝ) :=
  (hasSum_biSurjectiveSubgroup_card hRep hF₁).tsum_eq

/-- **Curious Formula reduction**: if `mu : X → ℝ` has unit surjection-moments
$\sum_{g \in X} \mu(g) |\mathrm{Sur}(\mathrm{Rep}(g), \mathrm{Rep}(x))| = 1$ for every $x \in X$,
then $\sum_{g \in X} \mu(g) |\mathrm{Sur}(\mathrm{Rep}(g), F_1)| \cdot
|\mathrm{Sur}(\mathrm{Rep}(g), F_2)|$ converges to the number of bi-surjective subgroups of
$F_1 \times F_2$, hence to $\sum_{x \in X} |\mathrm{Sur}(F_1, \mathrm{Rep}(x))| \cdot
|\mathrm{Sur}(F_2, \mathrm{Rep}(x))| / |\mathrm{Aut}(\mathrm{Rep}(x))|$. -/
theorem hasSum_curiousFormula {p : ℕ} {X : Type*} {Rep : X → Type u}
    [∀ x, AddCommGroup (Rep x)] (hRep : AddCommGroup.IsFiniteAbelianPGroupReps p Rep)
    {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂] [Finite F₁] [Finite F₂]
    (hF₁ : IsAddPGroup p F₁) (hF₂ : IsAddPGroup p F₂) {mu : X → ℝ}
    (hmu : ∀ x : X,
      HasSum (fun g : X ↦ mu g * (Nat.card {φ : Rep g →+ Rep x // Function.Surjective φ} : ℝ)) 1) :
    HasSum (fun g : X ↦ mu g * (Nat.card {φ : Rep g →+ F₁ // Function.Surjective φ} : ℝ) *
        (Nat.card {φ : Rep g →+ F₂ // Function.Surjective φ} : ℝ))
      (∑' x : X, (Nat.card {q₁ : F₁ →+ Rep x // Function.Surjective q₁} *
        Nat.card {q₂ : F₂ →+ Rep x // Function.Surjective q₂} : ℝ) /
          (Nat.card (Rep x ≃+ Rep x) : ℝ)) := by
  classical
  have := finite_biSurjectiveSubgroup F₁ F₂
  let _ := Fintype.ofFinite {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K}
  let hex := existsUnique_rep_biSurjectiveSubgroup hRep hF₁ hF₂
  have hterm : ∀ K : {K : AddSubgroup (F₁ × F₂) // IsBiSurjectiveSubgroup K},
      HasSum (fun g : X ↦ mu g * (Nat.card {ψ : Rep g →+ K.1 // Function.Surjective ψ} : ℝ)) 1 :=
    fun K ↦ by
      obtain ⟨e⟩ := (hex K).choose_spec.1
      exact (hmu (hex K).choose).congr_fun fun g ↦ by rw [natCard_surj_congr_right e]
  have hsumK := hasSum_sum (s := Finset.univ) fun K _ ↦ hterm K
  rw [Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card,
    ← tsum_biSurjectiveSubgroup_card hRep hF₁] at hsumK
  refine hsumK.congr_fun fun g ↦ ?_
  have : Finite (Rep g) := hRep.finite g
  rw [← Finset.mul_sum, ← Nat.cast_sum,
    ← natCard_biSurjectiveHom_eq_sum_subgroup Finset.univ Finset.mem_univ,
    natCard_biSurjectiveHom, Nat.cast_mul, mul_assoc]

/-- `tsum` equality form of the Curious Formula reduction. -/
theorem curiousFormula_tsum_eq {p : ℕ} {X : Type*} {Rep : X → Type u}
    [∀ x, AddCommGroup (Rep x)] (hRep : AddCommGroup.IsFiniteAbelianPGroupReps p Rep)
    {F₁ F₂ : Type*} [AddCommGroup F₁] [AddCommGroup F₂] [Finite F₁] [Finite F₂]
    (hF₁ : IsAddPGroup p F₁) (hF₂ : IsAddPGroup p F₂) {mu : X → ℝ}
    (hmu : ∀ x : X,
      HasSum (fun g : X ↦ mu g * (Nat.card {φ : Rep g →+ Rep x // Function.Surjective φ} : ℝ)) 1) :
    (∑' g : X, mu g * (Nat.card {φ : Rep g →+ F₁ // Function.Surjective φ} : ℝ) *
        (Nat.card {φ : Rep g →+ F₂ // Function.Surjective φ} : ℝ)) =
      ∑' x : X, (Nat.card {q₁ : F₁ →+ Rep x // Function.Surjective q₁} *
        Nat.card {q₂ : F₂ →+ Rep x // Function.Surjective q₂} : ℝ) /
          (Nat.card (Rep x ≃+ Rep x) : ℝ) :=
  (hasSum_curiousFormula hRep hF₁ hF₂ hmu).tsum_eq

end GoursatCounting

end Papers.arxiv_2408_06492
