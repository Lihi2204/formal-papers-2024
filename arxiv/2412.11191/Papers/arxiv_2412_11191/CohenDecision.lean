module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Piotr Koszmider,
   "Products of C*-algebras that do not embed into the Calkin algebra", arXiv:2412.11191,
   https://arxiv.org/abs/2412.11191, DOI: https://doi.org/10.4064/fm250516-22-9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11191.CohenForcingModel
public import PaperLib.SetTheory.IteratedProperForcing.ForcingProps
public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ModelDeltaSystem
public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ForcingPreservation

/-!
# Name Supports, Symmetric Forcing Symmetry, and Small-Domain Decisions

This module completes the Cohen-forcing preliminaries from Section 2.5 ("The Cohen model") of
Damian Głodkowski and Piotr Koszmider, *Products of C*-algebras that do not embed into the Calkin
algebra* (`arXiv:2412.11191`), under standard Lean axioms:

1. **Hereditary name supports (`HasSupport`)**: well-founded name support predicate, invariance of
   `permLiftName` under permutations fixing the support pointwise, and countable supports of nice
   names (`niceSubName`).
2. **Finite swaps in `M`**: `swapFinEquiv` and its internal bijection representation
   `modelOmegaTwoPerm_swapFinEquiv : ModelOmegaTwoPerm M`.
3. **Symmetric Permutation Lemma (`forces_iff_of_isSymmetricCond`)**: if $p \in \mathbb{P}$ is
   $(\sigma, S_1, S_2)$-symmetric
   where $\sigma = \sigma^{-1}$, $\sigma[S_1] = S_2$, and $S_1, S_2$ are internally countable in
   $M$, then for any formula $\varphi$ with ground-model parameters and names supported in $S_1$,
   $p \Vdash^* \varphi(\check{v}, \dot{x}) \iff
   p \Vdash^* \varphi(\check{v}, \sigma^{\dot{\mathbb{P}}}(\dot{x}))$.
4. **Small-domain decision lemmas (`exists_decide_ground_small_dom` `\label{small-domain}`,
   `exists_decide_natFun_small_dom` `\label{remarkkkkkkk}`)**: deciding ground-model values or
   values of forced functions $\mathbb{N} \to \mathbb{N}$ via extensions $q \le p$ with
   $\mathrm{dom}(q) \setminus \mathrm{dom}(p) \subseteq \mathrm{supp}(\dot{x})$.
-/

public section

open Set FirstOrder Language ZFClass

namespace Papers.arxiv_2412_11191

/-! ### 1. Hereditary Name Supports and Permutation Invariance -/

section NameSupports

universe u

private def hasSupportStep {M : ZFClass.{u}} (S : Set (OmegaTwoIdx M))
    (x : ZFSet.{u}) (ih : ∀ y, ZFSet.rank y < ZFSet.rank x → Prop) : Prop :=
  ∀ y p, ZFSet.pair y p ∈ x →
    (∃ q : CohenCond (OmegaTwoIdx M), p = q.toZFSet ∧ (q.dom : Set (OmegaTwoIdx M)) ⊆ S) ∧
    ∃ hlt : ZFSet.rank y < ZFSet.rank x, ih y hlt

/-- Hereditary name support: `HasSupport S x` asserts that every condition `p` hereditarily
appearing in `x` belongs to `cohenPSet M` with `dom(p) ⊆ S`. -/
def HasSupport {M : ZFClass.{u}} (S : Set (OmegaTwoIdx M)) : ZFSet.{u} → Prop :=
  WellFounded.fix (InvImage.wf ZFSet.rank wellFounded_lt) (hasSupportStep S)

theorem hasSupport_iff {M : ZFClass.{u}} {S : Set (OmegaTwoIdx M)} {x : ZFSet.{u}} :
    HasSupport S x ↔
      ∀ y p, ZFSet.pair y p ∈ x →
        (∃ q : CohenCond (OmegaTwoIdx M), p = q.toZFSet ∧ (q.dom : Set (OmegaTwoIdx M)) ⊆ S) ∧
        HasSupport S y := by
  have hfix : HasSupport S x = hasSupportStep S x (fun y _ ↦ HasSupport S y) :=
    WellFounded.fix_eq (InvImage.wf ZFSet.rank wellFounded_lt) (hasSupportStep S) x
  rw [hfix, hasSupportStep]
  refine forall₂_congr fun y p ↦ imp_congr_right fun hmem ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨ZFSet.rank_lt_of_pair_mem hmem, h⟩⟩

theorem hasSupport_mono {M : ZFClass.{u}} {S₁ S₂ : Set (OmegaTwoIdx M)} (hsub : S₁ ⊆ S₂)
    {x : ZFSet.{u}} (hx : HasSupport S₁ x) : HasSupport S₂ x := by
  induction x using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h x ih =>
    rw [hasSupport_iff] at hx ⊢
    intro y p hmem
    obtain ⟨⟨q, hqEq, hqS⟩, hy⟩ := hx y p hmem
    exact ⟨⟨q, hqEq, hqS.trans hsub⟩, ih y (ZFSet.rank_lt_of_pair_mem hmem) hy⟩

theorem hasSupport_checkName {M : ZFClass.{u}} (S : Set (OmegaTwoIdx M)) (z : ZFSet.{u}) :
    HasSupport S (ZFSet.checkName ∅ z) := by
  induction z using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h z ih =>
    rw [hasSupport_iff]
    intro y p hmem
    obtain ⟨w, hwz, hEq⟩ := ZFSet.pfa_mem_check_iff.mp hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    refine ⟨⟨CohenCond.empty, CohenCond.toZFSet_empty.symm, fun α hα ↦ ?_⟩,
      ih w (ZFSet.rank_lt_of_mem hwz)⟩
    obtain ⟨_, h0⟩ := CohenCond.mem_dom_iff.mp hα
    exact (Finset.notMem_empty _ h0).elim

theorem permLiftCond_eq_of_fix_dom {I : Type u} {σ : Equiv.Perm I} {q : CohenCond I}
    (hfix : ∀ α ∈ q.dom, σ α = α) :
    CohenCond.permLiftCond σ q = q := by
  ext ⟨α, b⟩
  rw [CohenCond.mem_permLiftCond_graph]
  constructor
  · intro hmem
    have hdom : σ.symm α ∈ q.dom := CohenCond.mem_dom_iff.mpr ⟨b, hmem⟩
    have hEq : σ.symm α = α := by
      rw [← hfix (σ.symm α) hdom, Equiv.apply_symm_apply]
    rwa [hEq] at hmem
  · intro hmem
    have hdom : α ∈ q.dom := CohenCond.mem_dom_iff.mpr ⟨b, hmem⟩
    have hEq : σ.symm α = α := σ.injective (by simp [hfix α hdom])
    change (σ.symm α, b) ∈ q.graph
    rwa [hEq]

theorem permLiftName_eq_of_hasSupport {M : ZFClass.{u}} {S : Set (OmegaTwoIdx M)}
    {x : ZFSet.{u}} (hx : HasSupport S x) {σ : Equiv.Perm (OmegaTwoIdx M)}
    (hσ : ∀ α ∈ S, σ α = α) :
    permLiftName σ x = x := by
  induction x using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h x ih =>
    ext z
    by_cases hp : ∃ y p, z = ZFSet.pair y p
    · obtain ⟨y, p, rfl⟩ := hp
      rw [pair_mem_permLiftName_iff]
      constructor
      · rintro ⟨y₀, p₀, hmem₀, rfl, rfl⟩
        obtain ⟨⟨q, rfl, hqS⟩, hy₀⟩ := (hasSupport_iff.mp hx) y₀ p₀ hmem₀
        have hyEq : permLiftName σ y₀ = y₀ := ih y₀ (ZFSet.rank_lt_of_pair_mem hmem₀) hy₀
        have hpEq : permZF σ q.toZFSet = q.toZFSet := by
          rw [permZF_toZFSet, permLiftCond_eq_of_fix_dom fun α hα ↦ hσ α (hqS hα)]
        rwa [hyEq, hpEq]
      · intro hmem
        obtain ⟨⟨q, hqEq, hqS⟩, hy⟩ := (hasSupport_iff.mp hx) y p hmem
        have hyEq : permLiftName σ y = y := ih y (ZFSet.rank_lt_of_pair_mem hmem) hy
        have hpEq : permZF σ p = p := by
          rw [hqEq, permZF_toZFSet, permLiftCond_eq_of_fix_dom fun α hα ↦ hσ α (hqS hα)]
        exact ⟨y, p, hmem, hyEq.symm, hpEq.symm⟩
    · exact nonpair_mem_permLiftName_iff σ hp

theorem hasSupport_permLiftName {M : ZFClass.{u}} {S : Set (OmegaTwoIdx M)}
    {x : ZFSet.{u}} (hx : HasSupport S x) (σ : Equiv.Perm (OmegaTwoIdx M)) :
    HasSupport (σ '' S) (permLiftName σ x) := by
  induction x using (InvImage.wf ZFSet.rank wellFounded_lt).induction with
  | h x ih =>
    rw [hasSupport_iff]
    intro y' p' hmem
    obtain ⟨y, p, hmem₀, rfl, rfl⟩ := (pair_mem_permLiftName_iff σ x y' p').mp hmem
    obtain ⟨⟨q, rfl, hqS⟩, hy⟩ := (hasSupport_iff.mp hx) y p hmem₀
    refine ⟨⟨CohenCond.permLiftCond σ q, permZF_toZFSet σ q, fun β hβ ↦ ?_⟩,
      ih y (ZFSet.rank_lt_of_pair_mem hmem₀) hy⟩
    obtain ⟨b, hb⟩ := CohenCond.mem_dom_iff.mp hβ
    rw [CohenCond.mem_permLiftCond_graph] at hb
    exact ⟨σ.symm β, hqS (CohenCond.mem_dom_iff.mpr ⟨b, hb⟩), σ.apply_symm_apply β⟩

theorem hasSupport_niceSubName {M : ZFClass.{u}} {X F : ZFSet.{u}}
    {S : Set (OmegaTwoIdx M)}
    (hS : ∀ x ∈ X, ∀ A, ZFSet.pair x A ∈ F → ∀ p ∈ A,
      ∃ q : CohenCond (OmegaTwoIdx M), p = q.toZFSet ∧ (q.dom : Set (OmegaTwoIdx M)) ⊆ S) :
    HasSupport S (ZFClass.niceSubName ∅ X (cohenPSet M) F) := by
  rw [hasSupport_iff]
  intro y p hmem
  obtain ⟨x, hxX, p', _, hEq, A, hFA, hp'A⟩ := ZFClass.mem_niceSubName_iff.mp hmem
  obtain ⟨h1, h2⟩ := ZFSet.pair_injective hEq
  subst h1 h2
  exact ⟨hS x hxX A hFA p hp'A, hasSupport_checkName S x⟩

end NameSupports

/-! ### 2. Finite Swaps and Internal Representation in `M` -/

section FiniteSwaps

universe u

/-- Involution swapping two disjoint finite sets `S₁, S₂` along a bijection `e : S₁ ≃ S₂` and
fixing all coordinates outside `S₁ ∪ S₂`. -/
noncomputable def swapFinEquiv {I : Type u} [DecidableEq I]
    {S₁ S₂ : Finset I} (hdisj : Disjoint S₁ S₂) (e : S₁ ≃ S₂) : Equiv.Perm I where
  toFun α :=
    if h₁ : α ∈ S₁ then (e ⟨α, h₁⟩).1
    else if h₂ : α ∈ S₂ then (e.symm ⟨α, h₂⟩).1
    else α
  invFun α :=
    if h₁ : α ∈ S₁ then (e ⟨α, h₁⟩).1
    else if h₂ : α ∈ S₂ then (e.symm ⟨α, h₂⟩).1
    else α
  left_inv α := by
    by_cases h₁ : α ∈ S₁
    · have h2 : (e ⟨α, h₁⟩).1 ∉ S₁ :=
        Finset.disjoint_left.mp hdisj.symm (e ⟨α, h₁⟩).2
      simp [h₁, h2, (e ⟨α, h₁⟩).2]
    · by_cases h₂ : α ∈ S₂
      · have h1 : (e.symm ⟨α, h₂⟩).1 ∈ S₁ := (e.symm ⟨α, h₂⟩).2
        simp [h₁, h₂, h1]
      · simp [h₁, h₂]
  right_inv α := by
    by_cases h₁ : α ∈ S₁
    · have h2 : (e ⟨α, h₁⟩).1 ∉ S₁ :=
        Finset.disjoint_left.mp hdisj.symm (e ⟨α, h₁⟩).2
      simp [h₁, h2, (e ⟨α, h₁⟩).2]
    · by_cases h₂ : α ∈ S₂
      · have h1 : (e.symm ⟨α, h₂⟩).1 ∈ S₁ := (e.symm ⟨α, h₂⟩).2
        simp [h₁, h₂, h1]
      · simp [h₁, h₂]

theorem swapFinEquiv_involutive {I : Type u} [DecidableEq I]
    {S₁ S₂ : Finset I} (hdisj : Disjoint S₁ S₂) (e : S₁ ≃ S₂) (α : I) :
    swapFinEquiv hdisj e (swapFinEquiv hdisj e α) = α :=
  (swapFinEquiv hdisj e).left_inv α

theorem swapFinEquiv_apply_left {I : Type u} [DecidableEq I]
    {S₁ S₂ : Finset I} (hdisj : Disjoint S₁ S₂) (e : S₁ ≃ S₂) {α : I} (hα : α ∈ S₁) :
    swapFinEquiv hdisj e α = (e ⟨α, hα⟩).1 := by
  simp [swapFinEquiv, hα]

theorem swapFinEquiv_apply_of_notMem {I : Type u} [DecidableEq I]
    {S₁ S₂ : Finset I} (hdisj : Disjoint S₁ S₂) (e : S₁ ≃ S₂) {α : I}
    (h₁ : α ∉ S₁) (h₂ : α ∉ S₂) :
    swapFinEquiv hdisj e α = α := by
  simp [swapFinEquiv, h₁, h₂]

/-- Every finite swap `swapFinEquiv hdisj e` on `OmegaTwoIdx M` is represented as an internal
bijection `ModelOmegaTwoPerm M` inside `M`. -/
noncomputable def modelOmegaTwoPerm_swapFinEquiv {M : ZFClass.{u}} (hM : M.IsZFModel)
    (hΩ₂ : M.modelOmegaTwo.toZFSet ∈ M) [DecidableEq (OmegaTwoIdx M)]
    {S₁ S₂ : Finset (OmegaTwoIdx M)} (hdisj : Disjoint S₁ S₂) (e : S₁ ≃ S₂) :
    ModelOmegaTwoPerm M := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  let σ := swapFinEquiv hdisj e
  let D : Finset (OmegaTwoIdx M) := S₁ ∪ S₂
  let DSet : ZFSet.{u} := ZFSet.iUnion fun α : D ↦ {α.1.1}
  have hDSetM : DSet ∈ M := by
    suffices hs : ∀ s : Finset (OmegaTwoIdx M), (ZFSet.iUnion fun α : s ↦ {α.1.1}) ∈ M by
      exact hs D
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (ZFSet.iUnion fun α : (∅ : Finset (OmegaTwoIdx M)) ↦ {α.1.1}) = ∅ := by
        ext z; simp
      rw [h0]; exact hrud.empty_mem
    | @insert a t _ ih =>
      have hu : (ZFSet.iUnion fun α : (insert a t : Finset (OmegaTwoIdx M)) ↦ {α.1.1}) =
          {a.1} ∪ (ZFSet.iUnion fun α : t ↦ {α.1.1}) := by
        ext z
        simp only [ZFSet.mem_iUnion, ZFSet.mem_union, ZFSet.mem_singleton]
        constructor
        · rintro ⟨⟨k, hk⟩, hEq⟩
          rcases Finset.mem_insert.mp hk with rfl | hkt
          · exact .inl hEq
          · exact .inr ⟨⟨k, hkt⟩, hEq⟩
        · rintro (rfl | ⟨⟨k, hkt⟩, hEq⟩)
          · exact ⟨⟨a, Finset.mem_insert_self a t⟩, rfl⟩
          · exact ⟨⟨k, Finset.mem_insert_of_mem hkt⟩, hEq⟩
      rw [hu]
      exact hrud.union_mem (hrud.singleton_mem (htr.mem_of_mem hΩ₂ a.2)) ih
  let finGraph : ZFSet.{u} := ZFSet.iUnion fun α : D ↦ {ZFSet.pair α.1.1 (σ α.1).1}
  have hfinGraphM : finGraph ∈ M := by
    suffices hs : ∀ s : Finset (OmegaTwoIdx M),
        (ZFSet.iUnion fun α : s ↦ {ZFSet.pair α.1.1 (σ α.1).1}) ∈ M by
      exact hs D
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (ZFSet.iUnion fun α : (∅ : Finset (OmegaTwoIdx M)) ↦
          {ZFSet.pair α.1.1 (σ α.1).1}) = ∅ := by
        ext z; simp
      rw [h0]; exact hrud.empty_mem
    | @insert a t _ ih =>
      have hu : (ZFSet.iUnion fun α : (insert a t : Finset (OmegaTwoIdx M)) ↦
          {ZFSet.pair α.1.1 (σ α.1).1}) =
          {ZFSet.pair a.1 (σ a).1} ∪
            (ZFSet.iUnion fun α : t ↦ {ZFSet.pair α.1.1 (σ α.1).1}) := by
        ext z
        simp only [ZFSet.mem_iUnion, ZFSet.mem_union, ZFSet.mem_singleton]
        constructor
        · rintro ⟨⟨k, hk⟩, hEq⟩
          rcases Finset.mem_insert.mp hk with rfl | hkt
          · exact .inl hEq
          · exact .inr ⟨⟨k, hkt⟩, hEq⟩
        · rintro (rfl | ⟨⟨k, hkt⟩, hEq⟩)
          · exact ⟨⟨a, Finset.mem_insert_self a t⟩, rfl⟩
          · exact ⟨⟨k, Finset.mem_insert_of_mem hkt⟩, hEq⟩
      rw [hu]
      exact hrud.union_mem (hrud.singleton_mem
        (hrud.pair_mem (htr.mem_of_mem hΩ₂ a.2) (htr.mem_of_mem hΩ₂ (σ a).2))) ih
  let idOffD : ZFSet.{u} := (M.modelOmegaTwo.toZFSet.prod M.modelOmegaTwo.toZFSet).sep fun z ↦
    ∃ a b : M, z = ZFSet.pair a.1 b.1 ∧ a = b ∧ a.1 ∉ DSet
  have hidOffDM : idOffD ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      ModelDef.ex (ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
        (ModelDef.of_eq 1 0).and <|
        (ModelDef.of_mem_const 1 ⟨DSet, hDSetM⟩).not)).sep_mem
      htr hM.satisfiesComprehension (hrud.prod_mem hΩ₂ hΩ₂)
  let graph : ZFSet.{u} := idOffD ∪ finGraph
  have hgraphM : graph ∈ M := hrud.union_mem hidOffDM hfinGraphM
  have hmem_graph_iff : ∀ α β : OmegaTwoIdx M, ZFSet.pair α.1 β.1 ∈ graph ↔ σ α = β := by
    intro α β
    simp only [graph, ZFSet.mem_union, idOffD, finGraph, ZFSet.mem_sep, ZFSet.pair_mem_prod,
      ZFSet.mem_iUnion, ZFSet.mem_singleton]
    by_cases hαD : α ∈ D
    · have hnotId : ¬ ((α.1 ∈ M.modelOmegaTwo.toZFSet ∧ β.1 ∈ M.modelOmegaTwo.toZFSet) ∧
          ∃ a b : M, ZFSet.pair α.1 β.1 = ZFSet.pair a.1 b.1 ∧ a = b ∧ a.1 ∉ DSet) := by
        rintro ⟨_, a, b, hEq, _, haD⟩
        obtain ⟨haEq, _⟩ := ZFSet.pair_injective hEq
        apply haD
        rw [← haEq]
        exact ZFSet.mem_iUnion.mpr ⟨⟨α, hαD⟩, ZFSet.mem_singleton.mpr rfl⟩
      simp only [hnotId, false_or]
      constructor
      · rintro ⟨⟨γ, hγD⟩, hEq⟩
        obtain ⟨hαγ, hβEq⟩ := ZFSet.pair_injective hEq
        have hγ_eq : α = γ := Subtype.ext hαγ
        subst hγ_eq
        exact Subtype.ext hβEq.symm
      · rintro rfl
        exact ⟨⟨α, hαD⟩, rfl⟩
    · have hnotFin : ¬ ∃ γ : D, ZFSet.pair α.1 β.1 = ZFSet.pair γ.1.1 (σ γ.1).1 := by
        rintro ⟨⟨γ, hγD⟩, hEq⟩
        obtain ⟨hαγ, _⟩ := ZFSet.pair_injective hEq
        exact hαD ((Subtype.ext hαγ : α = γ) ▸ hγD)
      simp only [hnotFin, or_false]
      have hσ_fix : σ α = α := by
        simp only [D, Finset.mem_union, not_or] at hαD
        exact swapFinEquiv_apply_of_notMem hdisj e hαD.1 hαD.2
      constructor
      · rintro ⟨_, a, b, hEq, hab, _⟩
        obtain ⟨haEq, hbEq⟩ := ZFSet.pair_injective hEq
        have hαβ : α = β := Subtype.ext (haEq.trans ((congrArg Subtype.val hab).trans hbEq.symm))
        rw [hσ_fix, hαβ]
      · rintro rfl
        rw [hσ_fix]
        refine ⟨⟨α.2, α.2⟩,
          ⟨α.1, htr.mem_of_mem hΩ₂ α.2⟩, ⟨α.1, htr.mem_of_mem hΩ₂ α.2⟩, rfl, rfl, fun hmemD ↦ ?_⟩
        obtain ⟨⟨γ, hγD⟩, hEq⟩ := ZFSet.mem_iUnion.mp hmemD
        exact hαD ((Subtype.ext (ZFSet.mem_singleton.mp hEq) : α = γ) ▸ hγD)
  refine ⟨σ, graph, hgraphM, ⟨⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩,
    fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦ ?_, fun b hb ↦ ?_⟩, hmem_graph_iff⟩
  · rcases ZFSet.mem_union.mp hz with hz1 | hz2
    · exact (ZFSet.mem_sep.mp hz1).1
    · obtain ⟨⟨γ, _⟩, hEq⟩ := ZFSet.mem_iUnion.mp hz2
      rw [ZFSet.mem_singleton.mp hEq]
      exact ZFSet.pair_mem_prod.mpr ⟨γ.2, (σ γ).2⟩
  · refine ⟨(σ ⟨a, ha⟩).1, (hmem_graph_iff ⟨a, ha⟩ (σ ⟨a, ha⟩)).mpr rfl, fun b' hb' ↦ ?_⟩
    have hb'Ω : b' ∈ M.modelOmegaTwo.toZFSet := by
      rcases ZFSet.mem_union.mp hb' with hb1 | hb2
      · exact (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hb1).1).2
      · obtain ⟨⟨γ, _⟩, hEq⟩ := ZFSet.mem_iUnion.mp hb2
        obtain ⟨_, hbEq⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp hEq)
        exact hbEq ▸ (σ γ).2
    have hEq := (hmem_graph_iff ⟨a, ha⟩ ⟨b', hb'Ω⟩).mp hb'
    exact congrArg Subtype.val hEq.symm
  · have hbΩ : b ∈ M.modelOmegaTwo.toZFSet := by
      rcases ZFSet.mem_union.mp h1 with h1' | h2'
      · exact (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp h1').1).2
      · obtain ⟨⟨γ, _⟩, hEq⟩ := ZFSet.mem_iUnion.mp h2'
        obtain ⟨_, hbEq⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp hEq)
        exact hbEq ▸ (σ γ).2
    have e1 := (hmem_graph_iff ⟨a₁, ha₁⟩ ⟨b, hbΩ⟩).mp h1
    have e2 := (hmem_graph_iff ⟨a₂, ha₂⟩ ⟨b, hbΩ⟩).mp h2
    exact congrArg Subtype.val (σ.injective (e1.trans e2.symm))
  · refine ⟨(σ.symm ⟨b, hb⟩).1, (σ.symm ⟨b, hb⟩).2, ?_⟩
    exact (hmem_graph_iff (σ.symm ⟨b, hb⟩) ⟨b, hb⟩).mpr (σ.apply_symm_apply _)

end FiniteSwaps

/-! ### 3. Disjoint Finite Extensions off Internally Countable Sets -/

section CountableAvoidance

universe u

/-- No `M`-countable subset `S` can cover `(ω₂)^M`. -/
theorem exists_notMem_of_isModelCountable {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {S : ZFSet.{u}} (hScnt : M.IsModelCountable S) :
    ∃ α : OmegaTwoIdx M, α.1 ∉ S := by
  by_contra hall
  push Not at hall
  let hzf := hM.isZFModel
  have hω1Spec := hzf.modelOmegaOne_spec
  have hω2Spec := hzf.stInnrModelOrdSucc_spc hω1Spec.2.1.1
  have hω2Card : M.IsInnerModelCardinal M.modelOmegaTwo := hω2Spec.2.1
  have hω2M : M.modelOmegaTwo.toZFSet ∈ M := hω2Card.1
  have hsub : M.modelOmegaTwo.toZFSet ⊆ S := fun z hz ↦ hall ⟨z, hz⟩
  have hω2Cnt : M.IsModelCountable M.modelOmegaTwo.toZFSet :=
    hzf.isModelCountable_mono hω2M hsub hScnt
  obtain ⟨_, f, hfM, hfInj⟩ := hω2Cnt
  have hlt : Ordinal.omega0 < M.modelOmegaTwo := hω1Spec.1.trans hω2Spec.1
  exact hzf.stNot_exists_isZFInjection_of_isInnerModelCrdnal hω2Card hlt ⟨f, hfM, hfInj⟩

/-- Every singleton `{x}` of an element `x ∈ M` is internally countable in `M`. -/
theorem isModelCountable_singleton {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {x : ZFSet.{u}} (hxM : x ∈ M) :
    M.IsModelCountable ({x} : ZFSet.{u}) := by
  let hzf := hM.isZFModel
  let hrud := hzf.isRudimentaryClosed
  have h0ω : (∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet := by
    rw [← Ordinal.toZFSet_zero]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
  refine ⟨hrud.singleton_mem hxM, {ZFSet.pair x ∅},
    hrud.singleton_mem (hrud.pair_mem hxM hrud.empty_mem),
    ⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩, fun a₁ _ a₂ _ b h1 h2 ↦ ?_⟩
  · rw [ZFSet.mem_singleton.mp hz]
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, h0ω⟩
  · rw [ZFSet.mem_singleton.mp ha]
    refine ⟨∅, ZFSet.mem_singleton.mpr rfl, fun w hw ↦ ?_⟩
    exact (ZFSet.pair_injective (ZFSet.mem_singleton.mp hw)).2
  · exact (ZFSet.pair_injective (ZFSet.mem_singleton.mp h1)).1.trans
      (ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)).1.symm

/-- Given any `M`-countable set `S` (`M.IsModelCountable S`) and any `n : ℕ`, there exists a
finite subset `F : Finset (OmegaTwoIdx M)` of cardinality `n` disjoint from `S`. -/
theorem exists_finset_disjoint_of_isModelCountable {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {S : ZFSet.{u}} (hScnt : M.IsModelCountable S) (n : ℕ) :
    ∃ F : Finset (OmegaTwoIdx M), F.card = n ∧ ∀ α ∈ F, α.1 ∉ S := by
  classical
  let hzf := hM.isZFModel
  have hω2M : M.modelOmegaTwo.toZFSet ∈ M :=
    (hzf.stInnrModelOrdSucc_spc hzf.modelOmegaOne_spec.2.1.1).2.1.1
  induction n generalizing S with
  | zero => exact ⟨∅, rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | succ n ih =>
    obtain ⟨α, hαS⟩ := exists_notMem_of_isModelCountable hM hScnt
    have hαM : α.1 ∈ M := hzf.isTransitiveClass.mem_of_mem hω2M α.2
    have hS'cnt : M.IsModelCountable (S ∪ {α.1}) :=
      hM.isModelCountable_union hScnt (isModelCountable_singleton hM hαM)
    obtain ⟨F, hcard, hdisj⟩ := ih hS'cnt
    have hαF : α ∉ F := fun hmem ↦
      hdisj α hmem (ZFSet.mem_union.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
    refine ⟨insert α F, by simp [Finset.card_insert_of_notMem hαF, hcard], fun β hβ hβS ↦ ?_⟩
    rcases Finset.mem_insert.mp hβ with rfl | hβF
    · exact hαS hβS
    · exact hdisj β hβF (ZFSet.mem_union.mpr (.inl hβS))

/-- Every finite subset `F : Finset (OmegaTwoIdx M)` determines an `M`-countable set in `M`. -/
theorem exists_isModelCountable_finset {M : ZFClass.{u}} (hM : M.IsZFCModel)
    (F : Finset (OmegaTwoIdx M)) :
    ∃ FSet : ZFSet.{u}, M.IsModelCountable FSet ∧ ∀ α : OmegaTwoIdx M, α ∈ F ↔ α.1 ∈ FSet := by
  classical
  let hzf := hM.isZFModel
  let hrud := hzf.isRudimentaryClosed
  have hω2M : M.modelOmegaTwo.toZFSet ∈ M :=
    (hzf.stInnrModelOrdSucc_spc hzf.modelOmegaOne_spec.2.1.1).2.1.1
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨∅, ⟨hrud.empty_mem, ∅, hrud.empty_mem,
      ⟨fun _ h ↦ (ZFSet.notMem_empty _ h).elim, fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩,
      fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩, fun α ↦ by simp⟩
  | @insert α t hαt ih =>
    obtain ⟨tSet, htCnt, htIff⟩ := ih
    have hαM : α.1 ∈ M := hzf.isTransitiveClass.mem_of_mem hω2M α.2
    refine ⟨{α.1} ∪ tSet, hM.isModelCountable_union (isModelCountable_singleton hM hαM) htCnt,
      fun β ↦ ?_⟩
    simp only [Finset.mem_insert, ZFSet.mem_union, ZFSet.mem_singleton, Subtype.ext_iff, htIff]

end CountableAvoidance

/-! ### 4. Symmetric Permutation Lemma & Small-Domain Decisions -/

section SymmetricAndSmallDomain

universe u

private theorem exists_le_forces_not_of_not_forces
    {pSet leSet one q : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hq : q ∈ pSet) {α : Type*} {n : ℕ} {M : ZFClass.{u}}
    (φ : Language.set.BoundedFormula α n) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hnot : ¬ PfaForces M pSet leSet q φ v xs) :
    ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧ PfaForces M pSet leSet r φ.not v xs := by
  by_contra! hall
  apply hnot
  refine forces_of_dense hP hq fun r hr hrq ↦ ?_
  by_contra! hnotφ
  have hnotr := hall r hr hrq
  apply hnotr
  rw [BoundedFormula.not, pfa_imp]
  refine ⟨hr, fun s hs hsr hsφ ↦ ?_⟩
  exact hnotφ s hs hsr hsφ

/-- Restriction lemma for names with `M`-countable support: if `p` forces `φ(v̌, xs)` and every
`xs i` has support contained in `S₁`, then `p.restrict S₁` already forces `φ(v̌, xs)`. -/
theorem pfaForces_restrict_of_hasSupport {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {S₁ : Set (OmegaTwoIdx M)} {S₁Set : ZFSet.{u}}
    (hS₁ : ∀ α : OmegaTwoIdx M, α ∈ S₁ ↔ α.1 ∈ S₁Set)
    (hS₁cnt : M.IsModelCountable S₁Set)
    {α : Type*} {n : ℕ} (φ : Language.set.BoundedFormula α n)
    (v : α → ZFSet.{u}) (hv : ∀ a, HasSupport S₁ (v a))
    (xs : Fin n → ZFSet.{u}) (hxs : ∀ i, HasSupport S₁ (xs i))
    {p : CohenCond (OmegaTwoIdx M)}
    (hp : PfaForces M (cohenPSet M) (cohenLeSet M) p.toZFSet φ v xs) :
    PfaForces M (cohenPSet M) (cohenLeSet M) (p.restrict S₁).toZFSet φ v xs := by
  classical
  let hzf := hM.isZFModel
  have hω2M : M.modelOmegaTwo.toZFSet ∈ M :=
    (hzf.stInnrModelOrdSucc_spc hzf.modelOmegaOne_spec.2.1.1).2.1.1
  have hP := isZFForcingPoset_cohen hzf hω2M
  by_contra hnot
  obtain ⟨rZ, hrP, hrle, hrnot⟩ :=
    exists_le_forces_not_of_not_forces hP
      ((mem_cohenPSet_iff hzf hω2M).mpr ⟨p.restrict S₁, rfl⟩) φ v xs hnot
  obtain ⟨r, rfl⟩ := (mem_cohenPSet_iff hzf hω2M).mp hrP
  obtain ⟨r', p', hreq, hpeq, hrle_p⟩ := (pair_mem_cohenLeSet_iff hzf hω2M).mp hrle
  have hr_eq : r = r' := CohenCond.toZFSet_injective hreq
  have hp_eq : p.restrict S₁ = p' := CohenCond.toZFSet_injective hpeq
  subst hr_eq hp_eq
  let F₁ : Finset (OmegaTwoIdx M) := r.dom.filter (fun β ↦ β ∉ S₁)
  obtain ⟨DSet, hDCnt, hDIff⟩ := exists_isModelCountable_finset hM (p.dom ∪ r.dom)
  obtain ⟨F₂, hF₂card, hF₂disj⟩ :=
    exists_finset_disjoint_of_isModelCountable hM (hM.isModelCountable_union hS₁cnt hDCnt) F₁.card
  have hF₁₂ : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun β hβ₁ hβ₂ ↦
    hF₂disj β hβ₂ (ZFSet.mem_union.mpr (.inr ((hDIff β).mp
      (Finset.mem_union_right _ (Finset.mem_filter.mp hβ₁).1))))
  let e : F₁ ≃ F₂ := Fintype.equivOfCardEq (by simp [hF₂card])
  let π := modelOmegaTwoPerm_swapFinEquiv hzf hω2M hF₁₂ e
  have hfixS₁ : ∀ β ∈ S₁, π.perm β = β := by
    intro β hβS₁
    have h1 : β ∉ F₁ := fun h ↦ (Finset.mem_filter.mp h).2 hβS₁
    have h2 : β ∉ F₂ := fun h ↦ hF₂disj β h (ZFSet.mem_union.mpr (.inl ((hS₁ β).mp hβS₁)))
    exact swapFinEquiv_apply_of_notMem hF₁₂ e h1 h2
  have hv_fix : (fun a ↦ permLiftName π.perm (v a)) = v :=
    funext fun a ↦ permLiftName_eq_of_hasSupport (hv a) hfixS₁
  have hxs_fix : (fun i ↦ permLiftName π.perm (xs i)) = xs :=
    funext fun i ↦ permLiftName_eq_of_hasSupport (hxs i) hfixS₁
  have hπr_not : PfaForces M (cohenPSet M) (cohenLeSet M)
      (CohenCond.permLiftCond π.perm r).toZFSet φ.not v xs := by
    rw [← hv_fix, ← hxs_fix]
    exact (pfaForces_permLiftName_iff hzf hω2M π φ.not r v xs).mpr hrnot
  have hcompat : (CohenCond.permLiftCond π.perm r).compat p := by
    intro a hβr b hβp hβEq
    rcases a with ⟨β, b₁⟩
    rcases b with ⟨β', b₂⟩
    dsimp only at hβEq
    subst hβEq
    rw [CohenCond.mem_permLiftCond_graph] at hβr
    have hβ_notF₂ : β ∉ F₂ := fun h ↦
      hF₂disj β h (ZFSet.mem_union.mpr (.inr ((hDIff β).mp
        (Finset.mem_union_left _ (CohenCond.mem_dom_iff.mpr ⟨b₂, hβp⟩)))))
    have hβ_notF₁ : β ∉ F₁ := fun h ↦ by
      have hsymm_eq : π.perm.symm β = π.perm β :=
        π.perm.injective (by
          dsimp only [π, modelOmegaTwoPerm_swapFinEquiv]
          rw [Equiv.apply_symm_apply, swapFinEquiv_involutive hF₁₂ e β])
      have hmemF₂ : π.perm β ∈ F₂ := by
        dsimp only [π, modelOmegaTwoPerm_swapFinEquiv]
        rw [swapFinEquiv_apply_left hF₁₂ e h]
        exact (e ⟨β, h⟩).2
      rw [hsymm_eq] at hβr
      exact hF₂disj (π.perm β) hmemF₂ (ZFSet.mem_union.mpr (.inr ((hDIff (π.perm β)).mp
        (Finset.mem_union_right _ (CohenCond.mem_dom_iff.mpr ⟨b₁, hβr⟩)))))
    have hsymm_fix : π.perm.symm β = β :=
      π.perm.injective (by
        dsimp only [π, modelOmegaTwoPerm_swapFinEquiv]
        rw [Equiv.apply_symm_apply]
        exact (swapFinEquiv_apply_of_notMem hF₁₂ e hβ_notF₁ hβ_notF₂).symm)
    rw [hsymm_fix] at hβr
    have hβS₁ : β ∈ S₁ := by
      by_contra hnotS₁
      exact hβ_notF₁ (Finset.mem_filter.mpr ⟨CohenCond.mem_dom_iff.mpr ⟨b₁, hβr⟩, hnotS₁⟩)
    have hβ_res : (β, b₂) ∈ (p.restrict S₁).graph :=
      CohenCond.mem_restrict_graph.mpr ⟨hβp, hβS₁⟩
    exact r.singleVal (β, b₁) hβr (β, b₂) (hrle_p hβ_res) rfl
  let w : CohenCond (OmegaTwoIdx M) := (CohenCond.permLiftCond π.perm r).union p hcompat
  have hwP : w.toZFSet ∈ cohenPSet M := (mem_cohenPSet_iff hzf hω2M).mpr ⟨w, rfl⟩
  have hw_le_πr : ZFSet.pair w.toZFSet (CohenCond.permLiftCond π.perm r).toZFSet ∈ cohenLeSet M :=
    (pair_mem_cohenLeSet_iff hzf hω2M).mpr ⟨w, _, rfl, rfl, CohenCond.union_le_left _ _ _⟩
  have hw_le_p : ZFSet.pair w.toZFSet p.toZFSet ∈ cohenLeSet M :=
    (pair_mem_cohenLeSet_iff hzf hω2M).mpr ⟨w, _, rfl, rfl, CohenCond.union_le_right _ _ _⟩
  have hw_not : PfaForces M (cohenPSet M) (cohenLeSet M) w.toZFSet φ.not v xs :=
    PfaForces.mono hP hwP hw_le_πr hπr_not
  have hw_pos : PfaForces M (cohenPSet M) (cohenLeSet M) w.toZFSet φ v xs :=
    PfaForces.mono hP hwP hw_le_p hp
  rw [BoundedFormula.not, pfa_imp] at hw_not
  exact hw_not.2 w.toZFSet hwP (hP.2.2.1 w.toZFSet hwP) hw_pos

/-- **Symmetric Permutation Lemma**:
if $p \in \mathbb{P}$ is $(\sigma, S_1, S_2)$-symmetric where $\sigma = \sigma^{-1}$,
$\sigma[S_1] = S_2$, and $S_1, S_2$ are internally countable in $M$, then for any formula
$\varphi$ with ground-model parameters and names supported in $S_1$,
$p \Vdash^* \varphi(\check{v}, \dot{x}) \iff
p \Vdash^* \varphi(\check{v}, \sigma^{\dot{\mathbb{P}}}(\dot{x}))$. -/
theorem forces_iff_of_isSymmetricCond {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {S₁ S₂ : Set (OmegaTwoIdx M)} {S₁Set S₂Set : ZFSet.{u}}
    (hS₁ : ∀ α : OmegaTwoIdx M, α ∈ S₁ ↔ α.1 ∈ S₁Set)
    (hS₂ : ∀ α : OmegaTwoIdx M, α ∈ S₂ ↔ α.1 ∈ S₂Set)
    (hS₁cnt : M.IsModelCountable S₁Set)
    (hS₂cnt : M.IsModelCountable S₂Set)
    {σ : ModelOmegaTwoPerm M} (hσ : ∀ α, σ.perm (σ.perm α) = α)
    (hS : σ.perm '' S₁ = S₂)
    {p : CohenCond (OmegaTwoIdx M)} (hp : p.IsSymmetricCond σ.perm S₁ S₂)
    {α : Type*} {n : ℕ} (φ : Language.set.BoundedFormula α n)
    (v : α → M) (xs : Fin n → ZFSet.{u}) (hxs : ∀ i, HasSupport S₁ (xs i)) :
    PfaForces M (cohenPSet M) (cohenLeSet M) p.toZFSet φ
      (fun a ↦ ZFSet.checkName ∅ (v a).1) xs ↔
    PfaForces M (cohenPSet M) (cohenLeSet M) p.toZFSet φ
      (fun a ↦ ZFSet.checkName ∅ (v a).1) (fun i ↦ permLiftName σ.perm (xs i)) := by
  let hzf := hM.isZFModel
  have hω2M : M.modelOmegaTwo.toZFSet ∈ M :=
    (hzf.stInnrModelOrdSucc_spc hzf.modelOmegaOne_spec.2.1.1).2.1.1
  have hP := isZFForcingPoset_cohen hzf hω2M
  have hpP : p.toZFSet ∈ cohenPSet M := (mem_cohenPSet_iff hzf hω2M).mpr ⟨p, rfl⟩
  have hv_check : (fun a ↦ permLiftName σ.perm (ZFSet.checkName ∅ (v a).1)) =
      (fun a ↦ ZFSet.checkName ∅ (v a).1) :=
    funext fun a ↦ permLiftName_checkName σ.perm (v a).1
  constructor
  · intro hfor
    have hres₁ := pfaForces_restrict_of_hasSupport hM hS₁ hS₁cnt φ
      (fun a ↦ ZFSet.checkName ∅ (v a).1) (fun a ↦ hasSupport_checkName S₁ (v a).1)
      xs hxs hfor
    have hlift := (pfaForces_permLiftName_iff hzf hω2M σ φ (p.restrict S₁)
      (fun a ↦ ZFSet.checkName ∅ (v a).1) xs).mpr hres₁
    have hpEq : CohenCond.permLiftCond σ.perm (p.restrict S₁) = p.restrict S₂ := hp
    rw [hv_check, hpEq] at hlift
    have hp_le : ZFSet.pair p.toZFSet (p.restrict S₂).toZFSet ∈ cohenLeSet M :=
      (pair_mem_cohenLeSet_iff hzf hω2M).mpr ⟨p, _, rfl, rfl, p.restrict_le S₂⟩
    exact PfaForces.mono hP hpP hp_le hlift
  · intro hfor
    have hp' : p.IsSymmetricCond σ.perm S₂ S₁ :=
      (CohenCond.IsSymmetricCond.symm hσ).mp hp
    have hS' : σ.perm '' S₂ = S₁ := by
      ext β
      constructor
      · rintro ⟨γ, hγS₂, rfl⟩
        rw [← hS] at hγS₂
        rcases hγS₂ with ⟨δ, hδS₁, rfl⟩
        rwa [hσ δ]
      · intro hβS₁
        refine ⟨σ.perm β, ?_, hσ β⟩
        rw [← hS]
        exact ⟨β, hβS₁, rfl⟩
    have hxs' : ∀ i, HasSupport S₂ (permLiftName σ.perm (xs i)) := fun i ↦
      hS ▸ hasSupport_permLiftName (hxs i) σ.perm
    have hres₂ := pfaForces_restrict_of_hasSupport hM hS₂ hS₂cnt φ
      (fun a ↦ ZFSet.checkName ∅ (v a).1) (fun a ↦ hasSupport_checkName S₂ (v a).1)
      (fun i ↦ permLiftName σ.perm (xs i)) hxs' hfor
    have hlift := (pfaForces_permLiftName_iff hzf hω2M σ φ (p.restrict S₂)
      (fun a ↦ ZFSet.checkName ∅ (v a).1) (fun i ↦ permLiftName σ.perm (xs i))).mpr hres₂
    have hxs_back : (fun i ↦ permLiftName σ.perm (permLiftName σ.perm (xs i))) = xs := by
      have hinv : σ.perm.symm = σ.perm := Equiv.ext fun β ↦ σ.perm.injective (by simp [hσ β])
      funext i
      conv_lhs => arg 1; rw [← hinv]
      exact permLiftName_symm_left σ.perm (xs i)
    have hpEq' : CohenCond.permLiftCond σ.perm (p.restrict S₂) = p.restrict S₁ := hp'
    rw [hv_check, hxs_back, hpEq'] at hlift
    have hp_le : ZFSet.pair p.toZFSet (p.restrict S₁).toZFSet ∈ cohenLeSet M :=
      (pair_mem_cohenLeSet_iff hzf hω2M).mpr ⟨p, _, rfl, rfl, p.restrict_le S₁⟩
    exact PfaForces.mono hP hpP hp_le hlift

/-- **Small-Domain Decision Lemma**: if `r ≤ p` decides `τ = y̌` for a
ground-model element `y ∈ M` and `HasSupport S τ` where `S` is internally countable in `M`, then
`q := r.restrict (p.dom ∪ S)` satisfies `q ≤ p`, `dom(q) \ dom(p) ⊆ S`, and `q` already decides
`τ = y̌`. -/
theorem exists_decide_ground_small_dom {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {S : Set (OmegaTwoIdx M)} {SSet : ZFSet.{u}}
    (hS : ∀ α : OmegaTwoIdx M, α ∈ S ↔ α.1 ∈ SSet)
    (hScnt : M.IsModelCountable SSet)
    {τ : ZFSet.{u}} (hτ : HasSupport S τ) (y : ZFSet.{u})
    {p r : CohenCond (OmegaTwoIdx M)} (hrp : r ≤ p)
    (hr : ForcesEq (cohenPSet M) (cohenLeSet M) r.toZFSet (ZFSet.checkName ∅ y) τ) :
    ∃ q : CohenCond (OmegaTwoIdx M),
      q ≤ p ∧ ((q.dom : Set (OmegaTwoIdx M)) \ (p.dom : Set (OmegaTwoIdx M)) ⊆ S) ∧
      ForcesEq (cohenPSet M) (cohenLeSet M) q.toZFSet (ZFSet.checkName ∅ y) τ := by
  obtain ⟨pDomSet, hpDomCnt, hpDomIff⟩ := exists_isModelCountable_finset hM p.dom
  let S' : Set (OmegaTwoIdx M) := (p.dom : Set (OmegaTwoIdx M)) ∪ S
  let q : CohenCond (OmegaTwoIdx M) := r.restrict S'
  refine ⟨q, ?_, ?_, ?_⟩
  · intro x hx
    exact CohenCond.mem_restrict_graph.mpr
      ⟨hrp hx, .inl (CohenCond.mem_dom_iff.mpr ⟨x.2, hx⟩)⟩
  · intro α ⟨hαq, hαp⟩
    obtain ⟨b, hb⟩ := CohenCond.mem_dom_iff.mp hαq
    rcases (CohenCond.mem_restrict_graph.mp hb).2 with h1 | h2
    · exact (hαp h1).elim
    · exact h2
  · have hEqForm := (pfa_equal (M := M) (pSet := cohenPSet M) (leSet := cohenLeSet M)
      (p := r.toZFSet) (t₁ := Term.var (.inr 0)) (t₂ := Term.var (.inr 1))
      (v := Empty.elim) (xs := ![ZFSet.checkName ∅ y, τ])).mpr hr
    have hres := pfaForces_restrict_of_hasSupport hM
      (S₁ := S') (S₁Set := pDomSet ∪ SSet)
      (fun α ↦ by simp [S', hpDomIff, hS])
      (hM.isModelCountable_union hpDomCnt hScnt)
      (BoundedFormula.equal (Term.var (.inr 0)) (Term.var (.inr 1)))
      Empty.elim (fun a ↦ Empty.elim a)
      ![ZFSet.checkName ∅ y, τ]
      (fun i ↦ Fin.cases (hasSupport_checkName S' y)
        (fun j ↦ Fin.cases (hasSupport_mono Set.subset_union_right hτ) (fun k ↦ Fin.elim0 k) j) i)
      hEqForm
    exact (pfa_equal (M := M) (pSet := cohenPSet M) (leSet := cohenLeSet M)
      (p := q.toZFSet) (t₁ := Term.var (.inr 0)) (t₂ := Term.var (.inr 1))
      (v := Empty.elim) (xs := ![ZFSet.checkName ∅ y, τ])).mp hres

/-- **Small-Domain Function Decision Lemma**: if `r ≤ p` decides
`⟨ň, m̌⟩ ∈ hDot` where `HasSupport S hDot` with `S` internally countable in `M`, then
`q := r.restrict (p.dom ∪ S)` satisfies `q ≤ p`, `dom(q) \ dom(p) ⊆ S`, and `q` already decides
`⟨ň, m̌⟩ ∈ hDot`. -/
theorem exists_decide_natFun_small_dom {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {S : Set (OmegaTwoIdx M)} {SSet : ZFSet.{u}}
    (hS : ∀ α : OmegaTwoIdx M, α ∈ S ↔ α.1 ∈ SSet)
    (hScnt : M.IsModelCountable SSet)
    {hDot : ZFSet.{u}} (hh : HasSupport S hDot) (n m : ℕ)
    {p r : CohenCond (OmegaTwoIdx M)} (hrp : r ≤ p)
    (hr : ForcesMem (cohenPSet M) (cohenLeSet M) r.toZFSet
      (ZFSet.checkName ∅ (ZFSet.pair (n : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet))
      hDot) :
    ∃ q : CohenCond (OmegaTwoIdx M),
      q ≤ p ∧ ((q.dom : Set (OmegaTwoIdx M)) \ (p.dom : Set (OmegaTwoIdx M)) ⊆ S) ∧
      ForcesMem (cohenPSet M) (cohenLeSet M) q.toZFSet
        (ZFSet.checkName ∅ (ZFSet.pair (n : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet))
        hDot := by
  obtain ⟨pDomSet, hpDomCnt, hpDomIff⟩ := exists_isModelCountable_finset hM p.dom
  let S' : Set (OmegaTwoIdx M) := (p.dom : Set (OmegaTwoIdx M)) ∪ S
  let q : CohenCond (OmegaTwoIdx M) := r.restrict S'
  let pairCheck :=
    ZFSet.checkName ∅ (ZFSet.pair (n : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet)
  refine ⟨q, ?_, ?_, ?_⟩
  · intro x hx
    exact CohenCond.mem_restrict_graph.mpr
      ⟨hrp hx, .inl (CohenCond.mem_dom_iff.mpr ⟨x.2, hx⟩)⟩
  · intro α ⟨hαq, hαp⟩
    obtain ⟨b, hb⟩ := CohenCond.mem_dom_iff.mp hαq
    rcases (CohenCond.mem_restrict_graph.mp hb).2 with h1 | h2
    · exact (hαp h1).elim
    · exact h2
  · have hMemForm := (forces_mem (M := M) (pSet := cohenPSet M) (leSet := cohenLeSet M)
      (p := r.toZFSet) (ts := ![Term.var (.inr 0), Term.var (.inr 1)])
      (v := Empty.elim) (xs := ![pairCheck, hDot])).mpr hr
    have hres := pfaForces_restrict_of_hasSupport hM
      (S₁ := S') (S₁Set := pDomSet ∪ SSet)
      (fun α ↦ by simp [S', hpDomIff, hS])
      (hM.isModelCountable_union hpDomCnt hScnt)
      (BoundedFormula.rel .mem ![Term.var (.inr 0), Term.var (.inr 1)])
      Empty.elim (fun a ↦ Empty.elim a)
      ![pairCheck, hDot]
      (fun i ↦ Fin.cases (hasSupport_checkName S' _)
        (fun j ↦ Fin.cases (hasSupport_mono Set.subset_union_right hh) (fun k ↦ Fin.elim0 k) j) i)
      hMemForm
    exact (forces_mem (M := M) (pSet := cohenPSet M) (leSet := cohenLeSet M)
      (p := q.toZFSet) (ts := ![Term.var (.inr 0), Term.var (.inr 1)])
      (v := Empty.elim) (xs := ![pairCheck, hDot])).mp hres

end SymmetricAndSmallDomain

end Papers.arxiv_2412_11191

end
