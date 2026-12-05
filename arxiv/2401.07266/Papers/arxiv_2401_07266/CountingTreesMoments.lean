module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Dheer Noal Desai, Michael Tait,
   "A general theorem in spectral extremal graph theory", arXiv:2401.07266,
   https://arxiv.org/abs/2401.07266. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07266.AlmostAllTrees

/-!
# Multi-Cherry Leaf Stripping and Disjoint Double-Cherry Tree Enumeration

Enumerative foundations for Section 2.6 ("Forbidden trees", `main2.tex`, lines 558–584) of
Byrne, Desai, and Tait (`arXiv:2401.07266`).

## Main declarations

- `Papers.«arxiv-2401.07266».IsDoubleCherryAttachment`: anchored double-cherry configuration.
- `Papers.«arxiv-2401.07266».ncard_isTree_doubleCherryAttachment_eq`: exact `(T, p)` count.
- `Papers.«arxiv-2401.07266».ncard_isTree_doubleCherryEdge_le`,
  `Papers.«arxiv-2401.07266».ncard_isTree_doubleCherryEdge_fin11_lt`: `|A_{ij}|` bound & `Fin 11`.
- `Papers.«arxiv-2401.07266».ncard_attachmentPairs_disjoint_le`,
  `Papers.«arxiv-2401.07266».ncard_isTree_doubleCherryEdge_disjoint_le`: `|A_{ij} ∩ A_{kℓ}|`.

## Source correspondence & errata

`main2.tex`, Section 2.6 (lines 558–584). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2401_07266

open Finset SimpleGraph

/-! ### 1. Cherry Leaf-Stripping Bijection and Multi-Cherry Enumeration -/

private lemma image_subtype_val_eq_singleton_iff {V : Type*} {p : V → Prop}
    {s : Set {z : V // p z}} {w : {z : V // p z}} :
    Subtype.val '' s = {w.1} ↔ s = {w} := by
  rw [← Set.image_singleton, Set.image_eq_image Subtype.coe_injective]

private lemma image_subtype_val_union_singleton_eq_iff {V : Type*} {u₀ : V}
    {s t : Set {z : V // z ≠ u₀}} :
    Subtype.val '' s ∪ {u₀} = Subtype.val '' t ∪ {u₀} ↔ s = t := by
  refine ⟨fun h ↦ Set.ext fun z ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hz := Set.ext_iff.mp h z.1
  simp only [Set.mem_union, Set.mem_image, Set.mem_singleton_iff, z.2, or_false] at hz
  exact ⟨fun hzs ↦ by obtain ⟨y, hyt, hyz⟩ := hz.mp ⟨z, hzs, rfl⟩; exact Subtype.ext hyz ▸ hyt,
    fun hzt ↦ by obtain ⟨y, hys, hyz⟩ := hz.mpr ⟨z, hzt, rfl⟩; exact Subtype.ext hyz ▸ hys⟩

private def cherryTreeEquiv {V : Type*} {x u l₁ l₂ : V}
    (hxu : x ≠ u) (hx1 : x ≠ l₁) (hx2 : x ≠ l₂)
    (hu1 : u ≠ l₁) (hu2 : u ≠ l₂) (h12 : l₁ ≠ l₂) :
    {T : SimpleGraph V // T.IsTree ∧
      T.neighborSet l₁ = {u} ∧ T.neighborSet l₂ = {u} ∧ T.neighborSet u = {x, l₁, l₂}} ≃
      {T' : SimpleGraph {z : V // z ∉ ({u, l₁, l₂} : Set V)} // T'.IsTree} := by
  let V₁ := {z : V // z ≠ l₁}
  let x₁ : V₁ := ⟨x, hx1⟩; let u₁ : V₁ := ⟨u, hu1⟩; let l₂₁ : V₁ := ⟨l₂, h12.symm⟩
  have hu1_l2 : u₁ ≠ l₂₁ := fun h ↦ hu2 (congrArg Subtype.val h)
  have hx1_l2 : x₁ ≠ l₂₁ := fun h ↦ hx2 (congrArg Subtype.val h)
  let V₂ := {z : V₁ // z ≠ l₂₁}
  let x₂ : V₂ := ⟨x₁, hx1_l2⟩; let u₂ : V₂ := ⟨u₁, hu1_l2⟩
  have hx2_u2 : x₂ ≠ u₂ := fun h ↦ hxu (congrArg (fun z : V₂ ↦ z.1.1) h)
  let V₃ := {z : V₂ // z ≠ u₂}
  have hstep1 : ∀ T₁ : SimpleGraph V₁,
      ((attachLeaf l₁ u T₁).neighborSet l₂ = {u} ∧
        (attachLeaf l₁ u T₁).neighborSet u = {x, l₁, l₂}) ↔
      (T₁.neighborSet l₂₁ = {u₁} ∧ T₁.neighborSet u₁ = {x₁, l₂₁}) := fun T₁ ↦ by
    rw [neighborSet_attachLeaf_of_ne T₁ h12.symm hu2.symm,
      image_subtype_val_eq_singleton_iff (w := u₁), neighborSet_attachLeaf_target hu1 T₁]
    refine and_congr_right fun _ ↦ ?_
    have hrhs : ({x, l₁, l₂} : Set V) = Subtype.val '' ({x₁, l₂₁} : Set V₁) ∪ {l₁} := by
      ext z; simp [x₁, l₂₁, or_left_comm]
    rw [hrhs, image_subtype_val_union_singleton_eq_iff]
  have hstep2 : ∀ T₂ : SimpleGraph V₂,
      (attachLeaf l₂₁ u₁ T₂).neighborSet u₁ = {x₁, l₂₁} ↔ T₂.neighborSet u₂ = {x₂} := fun T₂ ↦ by
    rw [neighborSet_attachLeaf_target hu1_l2 T₂]
    have hrhs : ({x₁, l₂₁} : Set V₁) = Subtype.val '' ({x₂} : Set V₂) ∪ {l₂₁} := by
      ext z; simp [x₂, or_comm]
    rw [hrhs, image_subtype_val_union_singleton_eq_iff]
  let e1 : {T : SimpleGraph V // T.IsTree ∧
      T.neighborSet l₁ = {u} ∧ T.neighborSet l₂ = {u} ∧ T.neighborSet u = {x, l₁, l₂}} ≃
      {T₁ : SimpleGraph V₁ // T₁.IsTree ∧
        T₁.neighborSet l₂₁ = {u₁} ∧ T₁.neighborSet u₁ = {x₁, l₂₁}} :=
    { toFun := fun ⟨T, hT, hl1, hl2, hu⟩ ↦
        let T₁ := attachLeafTreeEquiv hu1 ⟨T, hT, hl1⟩
        have hT1 : attachLeaf l₁ u T₁.1 = T := by
          dsimp only [T₁]; rw [attachLeafTreeEquiv_apply_coe, attachLeaf_induce_compl_singleton hl1]
        ⟨T₁.1, T₁.2, (hstep1 T₁.1).mp (hT1.symm ▸ ⟨hl2, hu⟩)⟩
      invFun := fun ⟨T₁, hT₁, hl2, hu⟩ ↦
        let T := (attachLeafTreeEquiv hu1).symm ⟨T₁, hT₁⟩
        ⟨T.1, T.2.1, T.2.2, (hstep1 T₁).mpr ⟨hl2, hu⟩⟩
      left_inv := fun ⟨_, _, hl1, _, _⟩ ↦ Subtype.ext (attachLeaf_induce_compl_singleton hl1)
      right_inv := fun ⟨T₁, _, _, _⟩ ↦ Subtype.ext (induce_compl_singleton_attachLeaf l₁ u T₁) }
  let e2 : {T₁ : SimpleGraph V₁ // T₁.IsTree ∧
      T₁.neighborSet l₂₁ = {u₁} ∧ T₁.neighborSet u₁ = {x₁, l₂₁}} ≃
      {T₂ : SimpleGraph V₂ // T₂.IsTree ∧ T₂.neighborSet u₂ = {x₂}} :=
    { toFun := fun ⟨T₁, hT₁, hl2, hu⟩ ↦
        let T₂ := attachLeafTreeEquiv hu1_l2 ⟨T₁, hT₁, hl2⟩
        have hT2 : attachLeaf l₂₁ u₁ T₂.1 = T₁ := by
          dsimp only [T₂]; rw [attachLeafTreeEquiv_apply_coe, attachLeaf_induce_compl_singleton hl2]
        ⟨T₂.1, T₂.2, (hstep2 T₂.1).mp (hT2.symm ▸ hu)⟩
      invFun := fun ⟨T₂, hT₂, hu⟩ ↦
        let T₁ := (attachLeafTreeEquiv hu1_l2).symm ⟨T₂, hT₂⟩
        ⟨T₁.1, T₁.2.1, T₁.2.2, (hstep2 T₂).mpr hu⟩
      left_inv := fun ⟨_, _, hl2, _⟩ ↦ Subtype.ext (attachLeaf_induce_compl_singleton hl2)
      right_inv := fun ⟨T₂, _, _⟩ ↦ Subtype.ext (induce_compl_singleton_attachLeaf l₂₁ u₁ T₂) }
  let eV : {z : V // z ∉ ({u, l₁, l₂} : Set V)} ≃ V₃ :=
    { toFun := fun z ↦ ⟨⟨⟨z.1, fun h ↦ z.2 (Or.inr (Or.inl h))⟩,
          fun h ↦ z.2 (Or.inr (Or.inr (congrArg Subtype.val h)))⟩,
          fun h ↦ z.2 (Or.inl (congrArg (fun y : V₂ ↦ y.1.1) h))⟩
      invFun := fun z ↦ ⟨z.1.1.1, by
        rintro (h | h | h)
        · exact z.2 (Subtype.ext (Subtype.ext h))
        · exact z.1.1.2 h
        · exact z.1.2 (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e4 : {T₃ : SimpleGraph V₃ // T₃.IsTree} ≃
      {T' : SimpleGraph {z : V // z ∉ ({u, l₁, l₂} : Set V)} // T'.IsTree} :=
    ⟨fun ⟨T₃, hT₃⟩ ↦ ⟨T₃.comap eV, (isTree_comap_equiv_iff eV).mpr hT₃⟩,
      fun ⟨T', hT'⟩ ↦ ⟨T'.comap eV.symm, (isTree_comap_equiv_iff eV.symm).mpr hT'⟩,
      fun ⟨_, _⟩ ↦ Subtype.ext (by ext _ _; simp), fun ⟨_, _⟩ ↦ Subtype.ext (by ext _ _; simp)⟩
  exact ((e1.trans e2).trans (attachLeafTreeEquiv hx2_u2)).trans e4

private lemma cherryTreeEquiv_apply_coe {V : Type*} {x u l₁ l₂ : V}
    (hxu : x ≠ u) (hx1 : x ≠ l₁) (hx2 : x ≠ l₂)
    (hu1 : u ≠ l₁) (hu2 : u ≠ l₂) (h12 : l₁ ≠ l₂)
    (T : {T : SimpleGraph V // T.IsTree ∧
      T.neighborSet l₁ = {u} ∧ T.neighborSet l₂ = {u} ∧ T.neighborSet u = {x, l₁, l₂}}) :
    (cherryTreeEquiv hxu hx1 hx2 hu1 hu2 h12 T).1 = T.1.induce ({u, l₁, l₂}ᶜ) := by
  ext _ _; rfl

private lemma neighborSet_induce_compl_cherry_iff {V : Type*} {T : SimpleGraph V}
    {x u l₁ l₂ z : V} (hl1 : T.neighborSet l₁ = {u}) (hl2 : T.neighborSet l₂ = {u})
    (hu : T.neighborSet u = {x, l₁, l₂}) (hzx : z ≠ x) (hz : z ∉ ({u, l₁, l₂} : Set V))
    {A : Set V} (hA : Disjoint A ({u, l₁, l₂} : Set V)) :
    (T.induce ({u, l₁, l₂}ᶜ)).neighborSet ⟨z, hz⟩ =
        {w : {v : V // v ∉ ({u, l₁, l₂} : Set V)} | w.1 ∈ A} ↔
      T.neighborSet z = A := by
  have hz_not_adj : ∀ y ∈ ({u, l₁, l₂} : Set V), ¬ T.Adj z y := by
    rintro y (rfl | rfl | rfl) hadj
    · rcases (hu ▸ hadj.symm : z ∈ ({x, l₁, l₂} : Set V)) with rfl | rfl | rfl
      exacts [hzx rfl, hz (by simp), hz (by simp)]
    · have hzu : z = u := Set.mem_singleton_iff.mp (hl1 ▸ (hadj.symm : z ∈ T.neighborSet _))
      exact hz (by simp [hzu])
    · have hzu : z = u := Set.mem_singleton_iff.mp (hl2 ▸ (hadj.symm : z ∈ T.neighborSet _))
      exact hz (by simp [hzu])
  refine ⟨fun hind ↦ Set.ext fun y ↦ ?_, fun hN ↦ Set.ext fun ⟨y, _⟩ ↦ Set.ext_iff.mp hN y⟩
  by_cases hy : y ∈ ({u, l₁, l₂} : Set V)
  · exact iff_of_false (hz_not_adj y hy) (Set.disjoint_right.mp hA hy)
  · exact Set.ext_iff.mp hind ⟨y, hy⟩

/-- Union of the vertex triples `(u, l₁, l₂)` appearing in a cherry list `cs`. -/
def cherryVerts {V : Type*} : List (V × V × V × V) → Set V
  | [] => ∅
  | (_, u, l₁, l₂) :: rest => ({u, l₁, l₂} : Set V) ∪ cherryVerts rest

private def HasCleanCherries {V : Type*} (T : SimpleGraph V) : List (V × V × V × V) → Prop
  | [] => True
  | (x, u, l₁, l₂) :: rest =>
      (T.neighborSet l₁ = {u} ∧ T.neighborSet l₂ = {u} ∧ T.neighborSet u = {x, l₁, l₂}) ∧
        HasCleanCherries T rest

/-- Predicate stating that every entry `(x, u, l₁, l₂)` in `cs` has anchor `x ∈ K` and
pairwise disjoint cherry triples `{u, l₁, l₂}` disjoint from `K`. -/
def ValidCherryList {V : Type*} (K : Set V) : List (V × V × V × V) → Prop
  | [] => True
  | (x, u, l₁, l₂) :: rest =>
      x ∈ K ∧ u ∉ K ∧ l₁ ∉ K ∧ l₂ ∉ K ∧ u ≠ l₁ ∧ u ≠ l₂ ∧ l₁ ≠ l₂ ∧
        Disjoint ({u, l₁, l₂} : Set V) (cherryVerts rest) ∧ ValidCherryList K rest

/-- A valid cherry list on core `K` has cherry vertices disjoint from `K`. -/
theorem disjoint_core_cherryVerts {V : Type*} {K : Set V} :
    ∀ {cs : List (V × V × V × V)}, ValidCherryList K cs → Disjoint K (cherryVerts cs)
  | [], _ => Set.disjoint_empty K
  | (_, _, _, _) :: _, ⟨_, hu, hl1, hl2, _, _, _, _, hrest⟩ =>
      Set.disjoint_union_right.mpr
        ⟨Set.disjoint_right.mpr fun _ hz ↦ by rcases hz with rfl | rfl | rfl <;> assumption,
          disjoint_core_cherryVerts hrest⟩

private lemma anchor_mem_of_validCherryList {V : Type*} {K : Set V} :
    ∀ {cs : List (V × V × V × V)}, ValidCherryList K cs → ∀ q ∈ cs, q.1 ∈ K
  | [], _, _, hq => nomatch hq
  | (_, _, _, _) :: _, ⟨hx, _, _, _, _, _, _, _, hrest⟩, _, hq =>
      (List.mem_cons.mp hq).elim (fun h ↦ h ▸ hx) (anchor_mem_of_validCherryList hrest _)

private lemma finite_cherryVerts {V : Type*} :
    ∀ (cs : List (V × V × V × V)), (cherryVerts cs).Finite
  | [] => Set.finite_empty
  | (_, _, _, _) :: tl => (Set.toFinite _).union (finite_cherryVerts tl)

private lemma ncard_cherryVerts {V : Type*} {K : Set V} :
    ∀ {cs : List (V × V × V × V)}, ValidCherryList K cs → (cherryVerts cs).ncard = 3 * cs.length
  | [], _ => by simp [cherryVerts]
  | (_, u, l₁, l₂) :: rest, ⟨_, _, _, _, hu1, hu2, h12, hdisj, hrest⟩ => by
    dsimp only [cherryVerts, List.length_cons]
    rw [Set.ncard_union_eq hdisj (Set.toFinite _) (finite_cherryVerts rest),
      ncard_cherryVerts hrest, Set.ncard_insert_of_notMem (by simp [hu1, hu2]),
      Set.ncard_insert_of_notMem (Set.notMem_singleton_iff.mpr h12), Set.ncard_singleton]
    omega

private def liftCherries {V : Type*} {K S₁ : Set V} (hKS : Disjoint K S₁) :
    (r : List (V × V × V × V)) → (∀ q ∈ r, q.1 ∈ K) → Disjoint S₁ (cherryVerts r) →
      List ({z : V // z ∉ S₁} × {z : V // z ∉ S₁} × {z : V // z ∉ S₁} × {z : V // z ∉ S₁})
  | [], _, _ => []
  | (x', u', l₁', l₂') :: tl, hmem, hdisj =>
      (⟨x', Set.disjoint_left.mp hKS (hmem _ List.mem_cons_self)⟩,
       ⟨u', fun h ↦ Set.disjoint_left.mp hdisj h (Or.inl (by simp))⟩,
       ⟨l₁', fun h ↦ Set.disjoint_left.mp hdisj h (Or.inl (by simp))⟩,
       ⟨l₂', fun h ↦ Set.disjoint_left.mp hdisj h (Or.inl (by simp))⟩) ::
        liftCherries hKS tl (fun q hq ↦ hmem q (List.mem_cons_of_mem _ hq))
          (hdisj.mono_right Set.subset_union_right)

private lemma mem_cherryVerts_liftCherries {V : Type*} {K S₁ : Set V} (hKS : Disjoint K S₁) :
    ∀ (r : List (V × V × V × V)) (hmem : ∀ q ∈ r, q.1 ∈ K)
      (hdisj : Disjoint S₁ (cherryVerts r)) (z : {z : V // z ∉ S₁}),
      z ∈ cherryVerts (liftCherries hKS r hmem hdisj) ↔ z.1 ∈ cherryVerts r
  | [], _, _, _ => Iff.rfl
  | (_, _, _, _) :: tl, _, _, z => by
    dsimp only [liftCherries, cherryVerts]
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
    exact or_congr Iff.rfl (mem_cherryVerts_liftCherries hKS tl _ _ z)

private lemma validCherryList_liftCherries {V : Type*} {K S₁ : Set V} (hKS : Disjoint K S₁) :
    ∀ {r : List (V × V × V × V)} (hval : ValidCherryList K r)
      (hdisj : Disjoint S₁ (cherryVerts r)),
      ValidCherryList {z : {z : V // z ∉ S₁} | z.1 ∈ K}
        (liftCherries hKS r (anchor_mem_of_validCherryList hval) hdisj)
  | [], _, _ => trivial
  | (_, _, _, _) :: _, ⟨hx, hu, hl1, hl2, hu1, hu2, h12, hd, htl⟩, hdisj => by
    refine ⟨hx, hu, hl1, hl2, fun h ↦ hu1 (congrArg Subtype.val h),
      fun h ↦ hu2 (congrArg Subtype.val h), fun h ↦ h12 (congrArg Subtype.val h),
      Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_,
      validCherryList_liftCherries hKS htl (hdisj.mono_right Set.subset_union_right)⟩
    rw [mem_cherryVerts_liftCherries] at hz2
    exact Set.disjoint_left.mp hd (by rcases hz1 with rfl | rfl | rfl <;> simp) hz2

private lemma hasCleanCherries_induce_liftCherries {V : Type*} {K : Set V}
    {x u l₁ l₂ : V} (hxK : x ∈ K) (hKS : Disjoint K ({u, l₁, l₂} : Set V))
    {T : SimpleGraph V} (hl1 : T.neighborSet l₁ = {u}) (hl2 : T.neighborSet l₂ = {u})
    (hu : T.neighborSet u = {x, l₁, l₂}) :
    ∀ {r : List (V × V × V × V)} (hval : ValidCherryList K r)
      (hdisj : Disjoint ({u, l₁, l₂} : Set V) (cherryVerts r)),
      HasCleanCherries (T.induce ({u, l₁, l₂}ᶜ))
          (liftCherries hKS r (anchor_mem_of_validCherryList hval) hdisj) ↔
        HasCleanCherries T r
  | [], _, _ => Iff.rfl
  | (x', u', l₁', l₂') :: _, ⟨hx'K, hu'K, hl1'K, hl2'K, _, _, _, _, htl⟩, hdisj => by
    dsimp only [liftCherries, HasCleanCherries]
    have hx'S : x' ∉ ({u, l₁, l₂} : Set V) := Set.disjoint_left.mp hKS hx'K
    have hu'S : u' ∉ ({u, l₁, l₂} : Set V) :=
      fun h ↦ Set.disjoint_left.mp hdisj h (Or.inl (by simp))
    have hl1'S : l₁' ∉ ({u, l₁, l₂} : Set V) :=
      fun h ↦ Set.disjoint_left.mp hdisj h (Or.inl (by simp))
    have hl2'S : l₂' ∉ ({u, l₁, l₂} : Set V) :=
      fun h ↦ Set.disjoint_left.mp hdisj h (Or.inl (by simp))
    have hdisj_u' : Disjoint ({u'} : Set V) ({u, l₁, l₂} : Set V) :=
      Set.disjoint_singleton_left.mpr hu'S
    have hdisj_tr : Disjoint ({x', l₁', l₂'} : Set V) ({u, l₁, l₂} : Set V) :=
      Set.disjoint_left.mpr fun _ hz ↦ by rcases hz with rfl | rfl | rfl <;> assumption
    have h1 := neighborSet_induce_compl_cherry_iff hl1 hl2 hu
      (fun h : l₁' = x ↦ hl1'K (h ▸ hxK)) hl1'S hdisj_u'
    have h2 := neighborSet_induce_compl_cherry_iff hl1 hl2 hu
      (fun h : l₂' = x ↦ hl2'K (h ▸ hxK)) hl2'S hdisj_u'
    have h3 := neighborSet_induce_compl_cherry_iff hl1 hl2 hu
      (fun h : u' = x ↦ hu'K (h ▸ hxK)) hu'S hdisj_tr
    have hset1 : {w : {v : V // v ∉ ({u, l₁, l₂} : Set V)} | w.1 ∈ ({u'} : Set V)} =
        {⟨u', hu'S⟩} := by ext w; simp [Subtype.ext_iff]
    have hset3 : {w : {v : V // v ∉ ({u, l₁, l₂} : Set V)} | w.1 ∈ ({x', l₁', l₂'} : Set V)} =
        {⟨x', hx'S⟩, ⟨l₁', hl1'S⟩, ⟨l₂', hl2'S⟩} := by ext w; simp [Subtype.ext_iff]
    rw [hset1] at h1 h2; rw [hset3] at h3
    exact and_congr (and_congr h1 (and_congr h2 h3))
      (hasCleanCherries_induce_liftCherries hxK hKS hl1 hl2 hu htl
        (hdisj.mono_right Set.subset_union_right))

private lemma liftCherries_length {V : Type*} {K S₁ : Set V} (hKS : Disjoint K S₁) :
    ∀ (r : List (V × V × V × V)) (hmem : ∀ q ∈ r, q.1 ∈ K) (hdisj : Disjoint S₁ (cherryVerts r)),
      (liftCherries hKS r hmem hdisj).length = r.length
  | [], _, _ => rfl
  | (_, _, _, _) :: tl, _, _ => congrArg (· + 1) (liftCherries_length hKS tl _ _)

private lemma ncard_isTree_adj_hasCleanCherries_aux :
    ∀ (n : ℕ) {V : Type*} {K : Set V} {a b c d : V}
      (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
      {cs : List (V × V × V × V)} (_ : cs.length = n) (hval : ValidCherryList K cs),
      let hdisj := disjoint_core_cherryVerts hval
      {T : SimpleGraph V | T.IsTree ∧ T.Adj a b ∧ T.Adj c d ∧ HasCleanCherries T cs}.ncard =
        {T' : SimpleGraph {z : V // z ∉ cherryVerts cs} | T'.IsTree ∧
          T'.Adj ⟨a, Set.disjoint_left.mp hdisj ha⟩ ⟨b, Set.disjoint_left.mp hdisj hb⟩ ∧
          T'.Adj ⟨c, Set.disjoint_left.mp hdisj hc⟩ ⟨d, Set.disjoint_left.mp hdisj hd⟩}.ncard
  | 0, V, _, _, _, _, _, _, _, _, _, [], _, _ => by
    simp only [← Nat.card_coe_set_eq]
    let e0 : V ≃ {z : V // z ∉ cherryVerts ([] : List (V × V × V × V))} :=
      ⟨fun v ↦ ⟨v, Set.notMem_empty v⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact Nat.card_congr
      ⟨fun ⟨T, hT, hab, hcd, _⟩ ↦
          ⟨T.comap e0.symm, (isTree_comap_equiv_iff e0.symm).mpr hT, hab, hcd⟩,
        fun ⟨T', hT', hab, hcd⟩ ↦
          ⟨T'.comap e0, (isTree_comap_equiv_iff e0).mpr hT', hab, hcd, trivial⟩,
        fun ⟨_, _, _, _, _⟩ ↦ Subtype.ext (by ext _ _; rfl),
        fun ⟨_, _, _, _⟩ ↦ Subtype.ext (by ext _ _; rfl)⟩
  | n + 1, V, K, a, b, c, d, ha, hb, hc, hd, (x, u, l₁, l₂) :: rest, hlen, hval => by
    obtain ⟨hxK, huK, hl1K, hl2K, hu1, hu2, h12, hd_rest, hrest⟩ := hval
    have hKS : Disjoint K ({u, l₁, l₂} : Set V) :=
      Set.disjoint_right.mpr fun _ hz ↦ by rcases hz with rfl | rfl | rfl <;> assumption
    let S₁ : Set V := {u, l₁, l₂}; let V' := {z : V // z ∉ S₁}
    let rest' := liftCherries hKS rest (anchor_mem_of_validCherryList hrest) hd_rest
    let ec := cherryTreeEquiv (fun h : x = u ↦ huK (h ▸ hxK))
      (fun h : x = l₁ ↦ hl1K (h ▸ hxK)) (fun h : x = l₂ ↦ hl2K (h ▸ hxK)) hu1 hu2 h12
    have hstep : {T : SimpleGraph V | T.IsTree ∧ T.Adj a b ∧ T.Adj c d ∧
        HasCleanCherries T ((x, u, l₁, l₂) :: rest)}.ncard =
      {T₁ : SimpleGraph V' | T₁.IsTree ∧
        T₁.Adj ⟨a, Set.disjoint_left.mp hKS ha⟩ ⟨b, Set.disjoint_left.mp hKS hb⟩ ∧
        T₁.Adj ⟨c, Set.disjoint_left.mp hKS hc⟩ ⟨d, Set.disjoint_left.mp hKS hd⟩ ∧
        HasCleanCherries T₁ rest'}.ncard := by
      simp only [← Nat.card_coe_set_eq]
      refine Nat.card_congr
        ⟨fun G ↦
            let T₁ := ec ⟨G.1, G.2.1, G.2.2.2.2.1⟩
            have hcoe : T₁.1 = G.1.induce (S₁ᶜ) := cherryTreeEquiv_apply_coe _ _ _ hu1 hu2 h12 _
            ⟨T₁.1, T₁.2, hcoe ▸ G.2.2.1, hcoe ▸ G.2.2.2.1, hcoe ▸
              (hasCleanCherries_induce_liftCherries hxK hKS G.2.2.2.2.1.1 G.2.2.2.2.1.2.1
                G.2.2.2.2.1.2.2 hrest hd_rest).mpr G.2.2.2.2.2⟩,
          fun G₁ ↦
            let T := ec.symm ⟨G₁.1, G₁.2.1⟩
            have hind : T.1.induce (S₁ᶜ) = G₁.1 :=
              (cherryTreeEquiv_apply_coe _ _ _ hu1 hu2 h12 T).symm.trans
                (congrArg Subtype.val (ec.apply_symm_apply ⟨G₁.1, G₁.2.1⟩))
            ⟨T.1, T.2.1,
              (by have h := G₁.2.2.1; rw [← hind] at h; exact h),
              (by have h := G₁.2.2.2.1; rw [← hind] at h; exact h), T.2.2,
              (hasCleanCherries_induce_liftCherries hxK hKS T.2.2.1 T.2.2.2.1 T.2.2.2.2
                hrest hd_rest).mp (hind.symm ▸ G₁.2.2.2.2)⟩,
          fun G ↦ Subtype.ext (by
            dsimp only
            exact congrArg Subtype.val (ec.symm_apply_apply ⟨G.1, G.2.1, G.2.2.2.2.1⟩)),
          fun G₁ ↦ Subtype.ext (by
            dsimp only; exact congrArg Subtype.val (ec.apply_symm_apply ⟨G₁.1, G₁.2.1⟩))⟩
    rw [hstep, ncard_isTree_adj_hasCleanCherries_aux n (K := {z : V' | z.1 ∈ K}) ha hb hc hd
      ((liftCherries_length hKS rest _ hd_rest).trans (Nat.succ.inj hlen))
      (validCherryList_liftCherries hKS hrest hd_rest)]
    simp only [← Nat.card_coe_set_eq]
    let eSub : {w : V' // w ∉ cherryVerts rest'} ≃
        {z : V // z ∉ cherryVerts ((x, u, l₁, l₂) :: rest)} :=
      ⟨fun w ↦ ⟨w.1.1, fun h ↦ h.elim w.1.2 fun h2 ↦
          w.2 ((mem_cherryVerts_liftCherries hKS rest _ hd_rest w.1).mpr h2)⟩,
        fun z ↦ ⟨⟨z.1, fun h ↦ z.2 (Or.inl h)⟩, fun h ↦
          z.2 (Or.inr ((mem_cherryVerts_liftCherries hKS rest _ hd_rest _).mp h))⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact Nat.card_congr
      ⟨fun ⟨G, hG, hab, hcd⟩ ↦
          ⟨G.comap eSub.symm, (isTree_comap_equiv_iff eSub.symm).mpr hG, hab, hcd⟩,
        fun ⟨G', hG', hab, hcd⟩ ↦ ⟨G'.comap eSub, (isTree_comap_equiv_iff eSub).mpr hG', hab, hcd⟩,
        fun ⟨_, _, _, _⟩ ↦ Subtype.ext (by ext _ _; rfl),
        fun ⟨_, _, _, _⟩ ↦ Subtype.ext (by ext _ _; rfl)⟩

private lemma ncard_isTree_adj_hasCleanCherries {V : Type*} {K : Set V} {a b c d : V}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    {cs : List (V × V × V × V)} (hval : ValidCherryList K cs) :
    let hdisj := disjoint_core_cherryVerts hval
    {T : SimpleGraph V | T.IsTree ∧ T.Adj a b ∧ T.Adj c d ∧ HasCleanCherries T cs}.ncard =
      {T' : SimpleGraph {z : V // z ∉ cherryVerts cs} | T'.IsTree ∧
        T'.Adj ⟨a, Set.disjoint_left.mp hdisj ha⟩ ⟨b, Set.disjoint_left.mp hdisj hb⟩ ∧
        T'.Adj ⟨c, Set.disjoint_left.mp hdisj hc⟩ ⟨d, Set.disjoint_left.mp hdisj hd⟩}.ncard :=
  ncard_isTree_adj_hasCleanCherries_aux cs.length ha hb hc hd rfl hval

/-- Cardinality of the complement of `cherryVerts cs` for a valid cherry list `cs`. -/
theorem natCard_compl_cherryVerts {V : Type*} [Finite V] {K : Set V}
    {cs : List (V × V × V × V)} (hval : ValidCherryList K cs) :
    Nat.card {z : V // z ∉ cherryVerts cs} = Nat.card V - 3 * cs.length := by
  let _ := Fintype.ofFinite V
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := V), Fintype.card_subtype_compl,
    ← Nat.card_eq_fintype_card (α := ↑(cherryVerts cs)), Nat.card_coe_set_eq,
    ncard_cherryVerts hval]

/-! ### 2. Anchored Double-Cherry Attachments and Structural Disjointness -/

/-- An anchored double-cherry attachment `(u, L₁, v, L₂)` on edge `i ~ j` in `T`: `u ≠ j` has
neighborhood `insert i L₁` with two degree-1 leaves `L₁`, and `v ≠ i` has neighborhood
`insert j L₂` with two degree-1 leaves `L₂` (`main2.tex`, lines 559 and 571). -/
def IsDoubleCherryAttachment {m : ℕ} (T : SimpleGraph (Fin m)) (i j : Fin m)
    (p : Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) : Prop :=
  T.Adj i j ∧ p.1 ≠ j ∧ p.2.2.1 ≠ i ∧ p.2.1.card = 2 ∧ p.2.2.2.card = 2 ∧
    (∀ l ∈ p.2.1, (T.neighborSet l).ncard = 1) ∧
    T.neighborSet p.1 = insert i (p.2.1 : Set (Fin m)) ∧
    (∀ l ∈ p.2.2.2, (T.neighborSet l).ncard = 1) ∧
    T.neighborSet p.2.2.1 = insert j (p.2.2.2 : Set (Fin m))

theorem isDoubleCherryAttachment_def {m : ℕ} (T : SimpleGraph (Fin m)) (i j : Fin m)
    (p : Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) :
    IsDoubleCherryAttachment T i j p =
      (T.Adj i j ∧ p.1 ≠ j ∧ p.2.2.1 ≠ i ∧ p.2.1.card = 2 ∧ p.2.2.2.card = 2 ∧
        (∀ l ∈ p.2.1, (T.neighborSet l).ncard = 1) ∧
        T.neighborSet p.1 = insert i (p.2.1 : Set (Fin m)) ∧
        (∀ l ∈ p.2.2.2, (T.neighborSet l).ncard = 1) ∧
        T.neighborSet p.2.2.1 = insert j (p.2.2.2 : Set (Fin m))) := by rfl

/-- Number of anchored double-cherry attachments on `(i, j)` in `T`. -/
noncomputable def doubleCherryAttachmentCount {m : ℕ} (T : SimpleGraph (Fin m))
    (i j : Fin m) : ℕ :=
  {p | IsDoubleCherryAttachment T i j p}.ncard

theorem doubleCherryAttachmentCount_def {m : ℕ} (T : SimpleGraph (Fin m)) (i j : Fin m) :
    doubleCherryAttachmentCount T i j = {p | IsDoubleCherryAttachment T i j p}.ncard := by rfl

/-- Total number of anchored double-cherry attachments across all pairs `i < j` in `T`. -/
noncomputable def totalDoubleCherryAttachments {m : ℕ} (T : SimpleGraph (Fin m)) : ℕ :=
  {q : (Fin m × Fin m) × (Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) |
    q.1.1 < q.1.2 ∧ IsDoubleCherryAttachment T q.1.1 q.1.2 q.2}.ncard

theorem totalDoubleCherryAttachments_def {m : ℕ} (T : SimpleGraph (Fin m)) :
    totalDoubleCherryAttachments T =
      {q : (Fin m × Fin m) × (Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) |
        q.1.1 < q.1.2 ∧ IsDoubleCherryAttachment T q.1.1 q.1.2 q.2}.ncard := by rfl

/-- Random variable `X(T) = ∑_{i < j} X_{ij}(T)` counting edges `i < j` satisfying event `A_{ij}`
(`DoubleCherryEdge T i j`, `main2.tex`, line 559). -/
noncomputable def doubleCherryEdgeCount {m : ℕ} (T : SimpleGraph (Fin m)) : ℕ :=
  {p : Fin m × Fin m | p.1 < p.2 ∧ DoubleCherryEdge T p.1 p.2}.ncard

theorem doubleCherryEdgeCount_def {m : ℕ} (T : SimpleGraph (Fin m)) :
    doubleCherryEdgeCount T =
      {p : Fin m × Fin m | p.1 < p.2 ∧ DoubleCherryEdge T p.1 p.2}.ncard := by rfl

/-- Event `DoubleCherryEdge T i j` holds if and only if at least one anchored double-cherry
attachment exists on `(i, j)`. -/
theorem doubleCherryEdge_iff_exists_attachment {m : ℕ} (T : SimpleGraph (Fin m)) (i j : Fin m) :
    DoubleCherryEdge T i j ↔ ∃ p, IsDoubleCherryAttachment T i j p := by
  rw [doubleCherryEdge_def]
  constructor
  · rintro ⟨hij, ⟨u, huj, l₁, l₂, hl12, hl1, hl2, hnu⟩, ⟨v, hvi, l₃, l₄, hl34, hl3, hl4, hnv⟩⟩
    refine ⟨(u, {l₁, l₂}, v, {l₃, l₄}), hij, huj, hvi, Finset.card_pair hl12,
      Finset.card_pair hl34, fun l hl ↦ ?_, by simpa using hnu, fun l hl ↦ ?_, by simpa using hnv⟩
    · exact (Finset.mem_insert.mp hl).elim (· ▸ hl1) (Finset.mem_singleton.mp · ▸ hl2)
    · exact (Finset.mem_insert.mp hl).elim (· ▸ hl3) (Finset.mem_singleton.mp · ▸ hl4)
  · rintro ⟨⟨u, L₁, v, L₂⟩, hij, huj, hvi, hL1, hL2, hl12, hnu, hl34, hnv⟩
    obtain ⟨l₁, l₂, hne12, rfl⟩ := Finset.card_eq_two.mp hL1
    obtain ⟨l₃, l₄, hne34, rfl⟩ := Finset.card_eq_two.mp hL2
    exact ⟨hij, ⟨u, huj, l₁, l₂, hne12, hl12 l₁ (by simp), hl12 l₂ (by simp), by simpa using hnu⟩,
      ⟨v, hvi, l₃, l₄, hne34, hl34 l₃ (by simp), hl34 l₄ (by simp), by simpa using hnv⟩⟩

/-- `doubleCherryEdgeCount T = 0` (`X(T) = 0`) if and only if `totalDoubleCherryAttachments T = 0`.
-/
theorem doubleCherryEdgeCount_eq_zero_iff {m : ℕ} (T : SimpleGraph (Fin m)) :
    doubleCherryEdgeCount T = 0 ↔ totalDoubleCherryAttachments T = 0 := by
  rw [doubleCherryEdgeCount, totalDoubleCherryAttachments, Set.ncard_eq_zero (Set.toFinite _),
    Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem,
    Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h ⟨⟨i, j⟩, p⟩ ⟨hij, hp⟩ ↦
      h (i, j) ⟨hij, (doubleCherryEdge_iff_exists_attachment T i j).mpr ⟨p, hp⟩⟩,
    fun h ⟨i, j⟩ ⟨hij, hA⟩ ↦ let ⟨p, hp⟩ := (doubleCherryEdge_iff_exists_attachment T i j).mp hA
      h ((i, j), p) ⟨hij, hp⟩⟩

/-- Swapping the two ends of an anchored double-cherry attachment preserves the relation on
`(j, i)`. -/
theorem isDoubleCherryAttachment_swap {m : ℕ} {T : SimpleGraph (Fin m)} {i j : Fin m}
    {p : Fin m × Finset (Fin m) × Fin m × Finset (Fin m)} (h : IsDoubleCherryAttachment T i j p) :
    IsDoubleCherryAttachment T j i (p.2.2.1, p.2.2.2, p.1, p.2.1) :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- A cherry `(u, L)` attached at `x` in `T`: `L` has two degree-1 leaves and `u` has
neighborhood `insert x L`. -/
def IsCherryAt {m : ℕ} (T : SimpleGraph (Fin m))
    (x u : Fin m) (L : Finset (Fin m)) : Prop :=
  L.card = 2 ∧ (∀ l ∈ L, (T.neighborSet l).ncard = 1) ∧
    T.neighborSet u = insert x (L : Set (Fin m))

private lemma cherry_props {m : ℕ} {T : SimpleGraph (Fin m)} {x u : Fin m} {L : Finset (Fin m)}
    (hx2 : 2 ≤ (T.neighborSet x).ncard) (hc : IsCherryAt T x u L) :
    u ≠ x ∧ x ∉ L ∧ u ∉ L ∧ (∀ l ∈ L, T.neighborSet l = {u}) ∧
      (T.neighborSet u).ncard = 3 ∧
      (∀ w, T.Adj u w → (T.neighborSet w).ncard ≠ 1 → w = x) := by
  obtain ⟨hcard, hleaves, hnu⟩ := hc
  have hux : T.Adj u x := by rw [← mem_neighborSet, hnu]; exact Set.mem_insert x _
  have hxL : x ∉ L := fun h ↦ by have := hleaves x h; omega
  have huL : u ∉ L := fun h ↦
    T.loopless.irrefl u (by rw [← mem_neighborSet, hnu]; exact Or.inr h)
  have hl_eq : ∀ l ∈ L, T.neighborSet l = {u} := fun l hl ↦ by
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp (hleaves l hl)
    have hul : u ∈ T.neighborSet l :=
      (by rw [← mem_neighborSet, hnu]; exact Or.inr hl : T.Adj u l).symm
    exact Set.mem_singleton_iff.mp (hz ▸ hul) ▸ hz
  have hnc3 : (T.neighborSet u).ncard = 3 := by
    rw [hnu, Set.ncard_insert_of_notMem (by simpa using hxL), Set.ncard_coe_finset, hcard]
  refine ⟨hux.ne, hxL, huL, hl_eq, hnc3, fun w huw hdw ↦ ?_⟩
  exact (hnu ▸ huw : w ∈ insert x (L : Set (Fin m))).elim id fun hwL ↦ (hdw (hleaves w hwL)).elim

private lemma doubleCherryEdge_endpoint_props {m : ℕ} {T : SimpleGraph (Fin m)} {x y : Fin m}
    (hA : DoubleCherryEdge T x y) :
    2 ≤ (T.neighborSet x).ncard ∧
      ∃ a b : Fin m, a ≠ b ∧ T.Adj x a ∧ T.Adj x b ∧
        (T.neighborSet a).ncard ≠ 1 ∧ (T.neighborSet b).ncard ≠ 1 := by
  obtain ⟨⟨u, L₁, v, L₂⟩, hxy, huy, hvx, hL1, hL2, hl1, hnu, _, hnv⟩ :=
    (doubleCherryEdge_iff_exists_attachment T x y).mp hA
  have h2_of : ∀ {z w c : Fin m} {L : Finset (Fin m)},
      T.Adj z w → c ≠ w → T.neighborSet c = insert z (L : Set (Fin m)) →
        2 ≤ (T.neighborSet z).ncard := fun {z w c L} hzw hcw hnc ↦ by
    have hcz : T.Adj c z := by rw [← mem_neighborSet, hnc]; exact Set.mem_insert _ _
    have hsub : ({c, w} : Set (Fin m)) ⊆ T.neighborSet z := fun q hq ↦
      hq.elim (· ▸ hcz.symm) (Set.mem_singleton_iff.mp · ▸ hzw)
    exact Set.ncard_pair hcw ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  have hx2 := h2_of hxy huy hnu; have hy2 := h2_of hxy.symm hvx hnv
  obtain ⟨_, _, _, _, hnu3, _⟩ := cherry_props hx2 ⟨hL1, hl1, hnu⟩
  have hux : T.Adj u x := by rw [← mem_neighborSet, hnu]; exact Set.mem_insert x _
  exact ⟨hx2, u, y, huy, hux.symm, hxy, by dsimp only at hnu3; omega, by omega⟩

/-- Extract `T.Adj x y`, `DoubleCherryEdge T x y`, and both endpoint cherries from an anchored
double-cherry attachment. -/
theorem attachment_cherries {m : ℕ} {T : SimpleGraph (Fin m)} {x y : Fin m}
    {p : Fin m × Finset (Fin m) × Fin m × Finset (Fin m)} (hp : IsDoubleCherryAttachment T x y p) :
    T.Adj x y ∧ DoubleCherryEdge T x y ∧
      (2 ≤ (T.neighborSet x).ncard ∧ IsCherryAt T x p.1 p.2.1) ∧
      (2 ≤ (T.neighborSet y).ncard ∧ IsCherryAt T y p.2.2.1 p.2.2.2) := by
  have hA := (doubleCherryEdge_iff_exists_attachment T x y).mpr ⟨p, hp⟩
  exact ⟨hp.1, hA,
    ⟨(doubleCherryEdge_endpoint_props hA).1, hp.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1⟩,
    ⟨(doubleCherryEdge_endpoint_props hA.symm).1,
      hp.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩⟩

private lemma cherry_disjoint_endpoint {m : ℕ} {T : SimpleGraph (Fin m)} {z w x u : Fin m}
    {L : Finset (Fin m)} (hEnd : DoubleCherryEdge T z w)
    (hx2 : 2 ≤ (T.neighborSet x).ncard) (hc : IsCherryAt T x u L) :
    z ≠ u ∧ z ∉ L := by
  obtain ⟨_, a, b, hab, hza, hzb, hda, hdb⟩ := doubleCherryEdge_endpoint_props hEnd
  obtain ⟨_, _, _, _, _, huniq⟩ := cherry_props hx2 hc
  exact ⟨fun hzu ↦ hab ((huniq a (hzu ▸ hza) hda).trans (huniq b (hzu ▸ hzb) hdb).symm),
    fun hzL ↦ by have := hc.2.1 z hzL; omega⟩

/-- Two cherries attached to degree-at-least-2 vertices either have equal centers (hence equal
anchors and leaf sets) or disjoint vertex sets `insert u L`. -/
theorem cherry_eq_or_disjoint {m : ℕ} {T : SimpleGraph (Fin m)}
    {x₁ u₁ x₂ u₂ : Fin m} {L₁ L₂ : Finset (Fin m)}
    (hx1 : 2 ≤ (T.neighborSet x₁).ncard) (hc1 : IsCherryAt T x₁ u₁ L₁)
    (hx2 : 2 ≤ (T.neighborSet x₂).ncard) (hc2 : IsCherryAt T x₂ u₂ L₂) :
    (u₁ = u₂ → x₁ = x₂ ∧ L₁ = L₂) ∧
      (u₁ ≠ u₂ → Disjoint (insert u₁ (L₁ : Set (Fin m))) (insert u₂ (L₂ : Set (Fin m)))) := by
  obtain ⟨_, hx1L, _, hl1_eq, hnc1, _⟩ := cherry_props hx1 hc1
  obtain ⟨_, hx2L, _, hl2_eq, hnc2, huniq2⟩ := cherry_props hx2 hc2
  refine ⟨fun hu_eq ↦ ?_, fun hu_ne ↦ Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_⟩
  · subst hu_eq
    have hu1x1 : T.Adj u₁ x₁ := by rw [← mem_neighborSet, hc1.2.2]; exact Set.mem_insert x₁ _
    have hx_eq : x₁ = x₂ := huniq2 x₁ hu1x1 (by omega)
    subst hx_eq
    refine ⟨rfl, Finset.ext fun z ↦ ?_⟩
    by_cases hzx : z = x₁
    · subst hzx; exact iff_of_false hx1L hx2L
    · simpa [hzx] using Set.ext_iff.mp (hc1.2.2.symm.trans hc2.2.2) z
  · rcases hz1 with rfl | hzL1 <;> rcases hz2 with rfl | hzL2
    · exact hu_ne rfl
    · have := hc2.2.1 z hzL2; omega
    · have := hc1.2.1 z hzL1; omega
    · exact hu_ne (Set.singleton_eq_singleton_iff.mp ((hl1_eq z hzL1).symm.trans (hl2_eq z hzL2)))

/-- Distinct anchors or distinct cherry centers force distinct cherry centers `u₁ ≠ u₂`. -/
theorem cherry_center_ne {m : ℕ} {T : SimpleGraph (Fin m)} {x₁ x₂ u₁ u₂ : Fin m}
    {L₁ L₂ : Finset (Fin m)}
    (hc1 : 2 ≤ (T.neighborSet x₁).ncard ∧ IsCherryAt T x₁ u₁ L₁)
    (hc2 : 2 ≤ (T.neighborSet x₂).ncard ∧ IsCherryAt T x₂ u₂ L₂)
    (h : x₁ ≠ x₂ ∨ u₁ ≠ u₂) : u₁ ≠ u₂ :=
  h.elim (fun hne hEq ↦ hne ((cherry_eq_or_disjoint hc1.1 hc1.2 hc2.1 hc2.2).1 hEq).1) id

private lemma min_max_pair_of_lt {m : ℕ} {a b : Fin m} (hlt : a < b)
    (hne : ({a, b} : Finset (Fin m)).Nonempty) :
    ({a, b} : Finset (Fin m)).min' hne = a ∧ ({a, b} : Finset (Fin m)).max' hne = b :=
  ⟨le_antisymm (Finset.min'_le _ a (by simp)) (Finset.le_min' _ _ _ fun _ hy ↦
      (Finset.mem_insert.mp hy).elim (· ▸ le_rfl) (fun h ↦ (Finset.mem_singleton.mp h ▸ hlt).le)),
   le_antisymm (Finset.max'_le _ _ _ fun _ hy ↦
      (Finset.mem_insert.mp hy).elim (· ▸ hlt.le) (Finset.mem_singleton.mp · ▸ le_rfl))
      (Finset.le_max' _ b (by simp))⟩

private lemma pair_min_max_of_card_eq_two {m : ℕ} {L : Finset (Fin m)} (hL : L.card = 2) :
    let hne : L.Nonempty := Finset.card_pos.mp (by omega)
    L.min' hne < L.max' hne ∧ L = {L.min' hne, L.max' hne} := by
  intro hne
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hL
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · obtain ⟨h1, h2⟩ := min_max_pair_of_lt hlt hne; rw [h1, h2]; exact ⟨hlt, rfl⟩
  · obtain ⟨h1, h2⟩ := min_max_pair_of_lt hgt (by simp)
    simp_rw [Finset.pair_comm a b]; rw [h1, h2]; exact ⟨hgt, rfl⟩

private def toCherryEntry {m : ℕ} (x u : Fin m) (L : Finset (Fin m)) :
    Fin m × Fin m × Fin m × Fin m :=
  if h : L.Nonempty then (x, u, L.min' h, L.max' h) else (x, u, u, u)

private lemma toCherryEntry_of_card_two {m : ℕ} (x u : Fin m) {L : Finset (Fin m)}
    (hL : L.card = 2) :
    let hne : L.Nonempty := Finset.card_pos.mp (by omega)
    toCherryEntry x u L = (x, u, L.min' hne, L.max' hne) := by
  intro hne; simp [toCherryEntry, hne]

private lemma cherryEntry_verts_eq {m : ℕ} (x u : Fin m) {L : Finset (Fin m)} (hL : L.card = 2) :
    let q := toCherryEntry x u L
    ({q.2.1, q.2.2.1, q.2.2.2} : Set (Fin m)) = insert u (L : Set (Fin m)) := by
  obtain ⟨_, hEq⟩ := pair_min_max_of_card_eq_two hL
  dsimp only; rw [toCherryEntry_of_card_two x u hL]; (conv_rhs => rw [hEq]); simp

private lemma isCherryAt_iff_cleanEntry {m : ℕ} {T : SimpleGraph (Fin m)} {x u : Fin m}
    {L : Finset (Fin m)} (hL : L.card = 2) (hx2 : 2 ≤ (T.neighborSet x).ncard) :
    let q := toCherryEntry x u L
    IsCherryAt T x u L ↔
      (T.neighborSet q.2.2.1 = {q.2.1} ∧ T.neighborSet q.2.2.2 = {q.2.1} ∧
        T.neighborSet q.2.1 = {q.1, q.2.2.1, q.2.2.2}) := by
  obtain ⟨_, hEq⟩ := pair_min_max_of_card_eq_two hL
  dsimp only; rw [toCherryEntry_of_card_two x u hL]
  refine ⟨fun hc ↦ ?_, fun ⟨h1, h2, hu⟩ ↦ ⟨hL, fun l hl ↦ ?_, ?_⟩⟩
  · obtain ⟨_, _, _, hl_eq, _, _⟩ := cherry_props hx2 hc
    have hne : L.Nonempty := Finset.card_pos.mp (by omega)
    refine ⟨hl_eq _ (Finset.min'_mem L hne), hl_eq _ (Finset.max'_mem L hne), ?_⟩
    rw [hc.2.2]; (conv_lhs => rw [hEq]); simp
  · rcases Finset.mem_insert.mp (hEq ▸ hl) with rfl | hl'
    · rw [h1, Set.ncard_singleton]
    · rw [Finset.mem_singleton.mp hl', h2, Set.ncard_singleton]
  · (conv_rhs => rw [hEq]); simpa using hu

private lemma validCherryEntry_of_disjoint {m : ℕ} {K : Set (Fin m)} {x u : Fin m}
    {L : Finset (Fin m)} (hxK : x ∈ K) (huK : u ∉ K) (hLK : Disjoint K (L : Set (Fin m)))
    (huL : u ∉ L) (hL : L.card = 2) {rest : List (Fin m × Fin m × Fin m × Fin m)}
    (hd : Disjoint (insert u (L : Set (Fin m))) (cherryVerts rest))
    (hrest : ValidCherryList K rest) :
    ValidCherryList K (toCherryEntry x u L :: rest) := by
  obtain ⟨hlt, _⟩ := pair_min_max_of_card_eq_two hL
  rw [toCherryEntry_of_card_two x u hL]
  have hm1 : L.min' (Finset.card_pos.mp (by omega)) ∈ L := Finset.min'_mem _ _
  have hm2 : L.max' (Finset.card_pos.mp (by omega)) ∈ L := Finset.max'_mem _ _
  have hverts := cherryEntry_verts_eq x u hL; dsimp only at hverts
  rw [toCherryEntry_of_card_two x u hL] at hverts
  exact ⟨hxK, huK, Set.disjoint_right.mp hLK hm1, Set.disjoint_right.mp hLK hm2,
    fun h ↦ huL (h ▸ hm1), fun h ↦ huL (h ▸ hm2), hlt.ne, hverts.symm ▸ hd, hrest⟩

/-! ### 3. First and Second Moment Combinatorial Enumeration (`main2.tex` lines 571–584) -/

private lemma finite_simpleGraph (V : Type*) [Finite V] : Finite (SimpleGraph V) :=
  Finite.of_injective (fun G : SimpleGraph V ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h

/-- Fiber summation identity for finite product predicates indexed by a `Finset`. -/
theorem ncard_prod_fiber_eq {α β : Type*} [Finite β] (S : Finset α) (P : β → α → Prop) :
    {bp : β × α | bp.2 ∈ S ∧ P bp.1 bp.2}.ncard = ∑ a ∈ S, {b : β | P b a}.ncard := by
  let _ := Fintype.ofFinite β
  classical
  rw [← Nat.card_coe_set_eq]
  let e : ({bp : β × α | bp.2 ∈ S ∧ P bp.1 bp.2} : Set (β × α)) ≃
      Σ a : S, ({b : β | P b a.1} : Set β) :=
    ⟨fun ⟨⟨b, a⟩, ha, hP⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hP⟩⟩, fun ⟨⟨a, ha⟩, ⟨b, hP⟩⟩ ↦ ⟨(b, a), ha, hP⟩,
      fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_sigma]
  simp_rw [Nat.card_coe_set_eq]
  exact Finset.sum_coe_sort S (fun a ↦ {b : β | P b a}.ncard)

private lemma ncard_injOn_fiber_le {γ α β : Type*} [Finite β]
    {E : Set γ} (φ : γ → β × α) (U : Finset α) (V : α → Prop) (P : β → α → Prop) (B : ℕ)
    (hinj : Set.InjOn φ E)
    (hmem : ∀ z ∈ E, (φ z).2 ∈ U ∧ V (φ z).2 ∧ P (φ z).1 (φ z).2)
    (hfib : ∀ a ∈ U, V a → {b : β | P b a}.ncard ≤ B) :
    E.ncard ≤ U.card * B := by
  classical
  have himg : φ '' E ⊆ {bp : β × α | bp.2 ∈ U.filter V ∧ P bp.1 bp.2} := fun _ ⟨z, hz, e⟩ ↦
    e ▸ ⟨Finset.mem_filter.mpr ⟨(hmem z hz).1, (hmem z hz).2.1⟩, (hmem z hz).2.2⟩
  have hfin : {bp : β × α | bp.2 ∈ U.filter V ∧ P bp.1 bp.2}.Finite :=
    (Set.finite_univ.prod (U.filter V).finite_toSet).subset fun _ ⟨h1, _⟩ ↦ ⟨trivial, h1⟩
  calc E.ncard = (φ '' E).ncard := hinj.ncard_image.symm
    _ ≤ {bp : β × α | bp.2 ∈ U.filter V ∧ P bp.1 bp.2}.ncard := Set.ncard_le_ncard himg hfin
    _ = ∑ a ∈ U.filter V, {b : β | P b a}.ncard := ncard_prod_fiber_eq (U.filter V) P
    _ ≤ ∑ _a ∈ U.filter V, B :=
      Finset.sum_le_sum fun a ha ↦ hfib a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
    _ = (U.filter V).card * B := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ U.card * B := Nat.mul_le_mul_right B (Finset.card_filter_le U V)

private def validAttachments {m : ℕ} (i j : Fin m) :
    Finset (Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) :=
  (((Finset.univ \ {i, j}).sigma fun u ↦
    ((Finset.univ \ {i, j, u}).powersetCard 2).sigma fun L₁ ↦
      (Finset.univ \ ({i, j, u} ∪ L₁)).sigma fun v ↦
        (Finset.univ \ ({i, j, u, v} ∪ L₁)).powersetCard 2)).map
    ⟨fun s ↦ (s.1, s.2.1, s.2.2.1, s.2.2.2), fun a b h ↦ by
      rcases a with ⟨_, _, _, _⟩; rcases b with ⟨_, _, _, _⟩; cases h; rfl⟩

private lemma card_validAttachments {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    (validAttachments i j).card =
      (m - 2) * (m - 3).choose 2 * (m - 5) * (m - 6).choose 2 := by
  rw [validAttachments, Finset.card_map, Finset.card_sigma]
  have h1 : ∀ u ∈ (Finset.univ : Finset (Fin m)) \ {i, j},
      (((Finset.univ \ {i, j, u}).powersetCard 2).sigma fun L₁ ↦
        (Finset.univ \ ({i, j, u} ∪ L₁)).sigma fun v ↦
          (Finset.univ \ ({i, j, u, v} ∪ L₁)).powersetCard 2).card =
        (m - 3).choose 2 * (m - 5) * (m - 6).choose 2 := fun u hu ↦ by
    have hui : u ≠ i := fun h ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h])
    have huj : u ≠ j := fun h ↦ (Finset.mem_sdiff.mp hu).2 (by simp [h])
    have hc3 : ({i, j, u} : Finset (Fin m)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair huj.symm]; simp [hij, hui.symm]
    rw [Finset.card_sigma]
    have h2 : ∀ L₁ ∈ (Finset.univ \ {i, j, u}).powersetCard 2,
        ((Finset.univ \ ({i, j, u} ∪ L₁)).sigma fun v ↦
          (Finset.univ \ ({i, j, u, v} ∪ L₁)).powersetCard 2).card =
          (m - 5) * (m - 6).choose 2 := fun L₁ hL₁ ↦ by
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hL₁
      have hc5 : (({i, j, u} : Finset (Fin m)) ∪ L₁).card = 5 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z hz hzl ↦
          (Finset.mem_sdiff.mp (hsub hzl)).2 hz), hc3, hcard]
      rw [Finset.card_sigma]
      have h3 : ∀ v ∈ Finset.univ \ ({i, j, u} ∪ L₁),
          ((Finset.univ \ ({i, j, u, v} ∪ L₁)).powersetCard 2).card = (m - 6).choose 2 :=
        fun v hv ↦ by
          rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin,
            show ({i, j, u, v} : Finset (Fin m)) ∪ L₁ = insert v ({i, j, u} ∪ L₁) by
              ext z; simp [or_left_comm],
            Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2, hc5]
      rw [Finset.sum_congr rfl h3, Finset.sum_const,
        Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hc5, smul_eq_mul]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hc3,
      smul_eq_mul, mul_assoc]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, Finset.card_pair hij, smul_eq_mul]; ring

private lemma mem_validAttachments_of_isDoubleCherryAttachment {m : ℕ}
    {T : SimpleGraph (Fin m)} {i j : Fin m}
    {p : Fin m × Finset (Fin m) × Fin m × Finset (Fin m)}
    (hp : IsDoubleCherryAttachment T i j p) : p ∈ validAttachments i j := by
  rcases p with ⟨u, L₁, v, L₂⟩
  obtain ⟨hij, hA, ⟨hi2, hc1⟩, ⟨hj2, hc2⟩⟩ := attachment_cherries hp
  obtain ⟨hi_u, hi_L1⟩ := cherry_disjoint_endpoint hA hi2 hc1
  obtain ⟨hj_u, hj_L1⟩ := cherry_disjoint_endpoint hA.symm hi2 hc1
  obtain ⟨hi_v, hi_L2⟩ := cherry_disjoint_endpoint hA hj2 hc2
  obtain ⟨hj_v, hj_L2⟩ := cherry_disjoint_endpoint hA.symm hj2 hc2
  obtain ⟨_, _, hu_L1, _, _, _⟩ := cherry_props hi2 hc1
  obtain ⟨_, _, hv_L2, _, _, _⟩ := cherry_props hj2 hc2
  have huv : u ≠ v := cherry_center_ne ⟨hi2, hc1⟩ ⟨hj2, hc2⟩ (Or.inl hij.ne)
  have hdisj := (cherry_eq_or_disjoint hi2 hc1 hj2 hc2).2 huv
  rw [validAttachments, Finset.mem_map]
  refine ⟨⟨u, L₁, v, L₂⟩, Finset.mem_sigma.mpr ⟨by simp [hi_u.symm, hj_u.symm],
    Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_, hc1.1⟩,
      Finset.mem_sigma.mpr ⟨?_, Finset.mem_powersetCard.mpr ⟨fun z hz ↦ ?_, hc2.1⟩⟩⟩⟩, rfl⟩
  · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or]
    exact ⟨fun h ↦ hi_L1 (h ▸ hz), fun h ↦ hj_L1 (h ▸ hz), fun h ↦ hu_L1 (h ▸ hz)⟩
  · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or]
    exact ⟨⟨hi_v.symm, hj_v.symm, huv.symm⟩,
      fun hvL1 ↦ Set.disjoint_left.mp hdisj (Or.inr hvL1) (Or.inl rfl)⟩
  · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or]
    exact ⟨⟨fun h ↦ hi_L2 (h ▸ hz), fun h ↦ hj_L2 (h ▸ hz),
      fun h ↦ Set.disjoint_left.mp hdisj (Or.inl rfl) (Or.inr (h ▸ hz)),
      fun h ↦ hv_L2 (h ▸ hz)⟩,
      fun hz1 ↦ Set.disjoint_left.mp hdisj (Or.inr hz1) (Or.inr hz)⟩

/-- **Exact anchored double-cherry enumeration (`main2.tex` line 573)**: for `9 ≤ m` and `i ≠ j` in
`Fin m`, the number of pairs `(T, p)` of a labeled tree `T` on `Fin m` and an anchored
double-cherry attachment `p` on `(i, j)` equals
`(m - 2) * (m - 3).choose 2 * (m - 5) * (m - 6).choose 2 * (2 * (m - 6) ^ (m - 9))`. -/
theorem ncard_isTree_doubleCherryAttachment_eq {m : ℕ} (hm : 9 ≤ m) {i j : Fin m} (hij : i ≠ j) :
    {Tp : SimpleGraph (Fin m) × (Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) |
      Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 i j Tp.2}.ncard =
      (m - 2) * (m - 3).choose 2 * (m - 5) * (m - 6).choose 2 * (2 * (m - 6) ^ (m - 9)) := by
  let _ := finite_simpleGraph (Fin m)
  rw [show {Tp : SimpleGraph (Fin m) × _ | Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 i j Tp.2} =
      {Tp | Tp.2 ∈ validAttachments i j ∧ Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 i j Tp.2}
    from Set.ext fun ⟨_, _⟩ ↦ ⟨fun ⟨hT, hp⟩ ↦ ⟨mem_validAttachments_of_isDoubleCherryAttachment hp,
      hT, hp⟩, fun ⟨_, hT, hp⟩ ↦ ⟨hT, hp⟩⟩,
    ncard_prod_fiber_eq (validAttachments i j)
      (fun T p ↦ T.IsTree ∧ IsDoubleCherryAttachment T i j p)]
  have hfib : ∀ p ∈ validAttachments i j,
      {T : SimpleGraph (Fin m) | T.IsTree ∧ IsDoubleCherryAttachment T i j p}.ncard =
        2 * (m - 6) ^ (m - 9) := fun p hp ↦ by
    rw [validAttachments, Finset.mem_map] at hp
    obtain ⟨⟨u, L₁, v, L₂⟩, hmem, hp_eq⟩ := hp; change (u, L₁, v, L₂) = p at hp_eq; subst hp_eq
    obtain ⟨hu', h1⟩ := Finset.mem_sigma.mp hmem; obtain ⟨hL₁', h2⟩ := Finset.mem_sigma.mp h1
    obtain ⟨hv', hL₂'⟩ := Finset.mem_sigma.mp h2
    obtain ⟨hL1_sub, hL1_card⟩ := Finset.mem_powersetCard.mp hL₁'
    obtain ⟨hL2_sub, hL2_card⟩ := Finset.mem_powersetCard.mp hL₂'
    have hu_not := (Finset.mem_sdiff.mp hu').2; have hv_not := (Finset.mem_sdiff.mp hv').2
    dsimp only at hu_not hv_not hL1_sub hL1_card hL2_sub hL2_card
    let K : Set (Fin m) := {i, j}; let q₁ := toCherryEntry i u L₁; let q₂ := toCherryEntry j v L₂
    have hq1 := toCherryEntry_of_card_two i u hL1_card
    have hq2 := toCherryEntry_of_card_two j v hL2_card
    have hval2 : ValidCherryList K [q₂] := validCherryEntry_of_disjoint (by simp [K])
      (by rintro (rfl | rfl) <;> exact hv_not (by simp))
      (Set.disjoint_left.mpr fun z hz hzL2 ↦ by
        rcases hz with rfl | rfl <;> exact (Finset.mem_sdiff.mp (hL2_sub hzL2)).2 (by simp))
      (fun hvL2 ↦ (Finset.mem_sdiff.mp (hL2_sub hvL2)).2 (by simp)) hL2_card
      (Set.disjoint_empty _) trivial
    have hval12 : ValidCherryList K [q₁, q₂] := by
      refine validCherryEntry_of_disjoint (by simp [K])
        (by rintro (rfl | rfl) <;> exact hu_not (by simp))
        (Set.disjoint_left.mpr fun z hz hzL1 ↦ by
          rcases hz with rfl | rfl <;> exact (Finset.mem_sdiff.mp (hL1_sub hzL1)).2 (by simp))
        (fun huL1 ↦ (Finset.mem_sdiff.mp (hL1_sub huL1)).2 (by simp)) hL1_card ?_ hval2
      dsimp only [cherryVerts]; rw [Set.union_empty, cherryEntry_verts_eq j v hL2_card]
      refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
      rcases hz1 with rfl | hzL1 <;> rcases hz2 with hzv | hzL2
      exacts [hv_not (Finset.mem_union_left _ (by simp [hzv])),
        (Finset.mem_sdiff.mp (hL2_sub hzL2)).2 (Finset.mem_union_left _ (by simp)),
        hv_not (Finset.mem_union_right _ (hzv ▸ hzL1)),
        (Finset.mem_sdiff.mp (hL2_sub hzL2)).2 (Finset.mem_union_right _ hzL1)]
    have hleaf_nc : ∀ {T : SimpleGraph (Fin m)} {a b w : Fin m} {L : Finset (Fin m)},
        L.card = 2 → T.neighborSet a = {w} → T.neighborSet b = {w} →
        L = {a, b} → ∀ l ∈ L, (T.neighborSet l).ncard = 1 := fun _ ha hb hEq l hl ↦ by
      rcases Finset.mem_insert.mp (hEq ▸ hl) with rfl | hl'
      · rw [ha, Set.ncard_singleton]
      · rw [Finset.mem_singleton.mp hl', hb, Set.ncard_singleton]
    have hiff : ∀ T : SimpleGraph (Fin m),
        (T.IsTree ∧ IsDoubleCherryAttachment T i j (u, L₁, v, L₂)) ↔
          (T.IsTree ∧ T.Adj i j ∧ T.Adj i j ∧ HasCleanCherries T [q₁, q₂]) := fun T ↦ by
      refine and_congr_right fun _ ↦ ⟨fun hatt ↦ ?_, fun ⟨hadj, _, hclean⟩ ↦ ?_⟩
      · obtain ⟨_, _, ⟨hi2, hc1⟩, ⟨hj2, hc2⟩⟩ := attachment_cherries hatt
        have h1 := (isCherryAt_iff_cleanEntry hL1_card hi2).mp hc1
        have h2 := (isCherryAt_iff_cleanEntry hL2_card hj2).mp hc2
        dsimp only at h1 h2; rw [hq1] at h1; rw [hq2] at h2
        dsimp only [q₁, q₂]; rw [hq1, hq2]; exact ⟨hatt.1, hatt.1, h1, h2, trivial⟩
      · dsimp only [q₁, q₂] at hclean; rw [hq1, hq2] at hclean
        obtain ⟨⟨h1a, h1b, h1u⟩, ⟨h2a, h2b, h2v⟩, _⟩ := hclean
        obtain ⟨_, hEq1⟩ := pair_min_max_of_card_eq_two hL1_card
        obtain ⟨_, hEq2⟩ := pair_min_max_of_card_eq_two hL2_card
        refine ⟨hadj, fun (h : u = j) ↦ hu_not (by simp [h]),
          fun (h : v = i) ↦ hv_not (Finset.mem_union_left _ (by simp [h])),
          hL1_card, hL2_card, hleaf_nc hL1_card h1a h1b hEq1,
          by (conv_rhs => rw [hEq1]); simpa using h1u,
          hleaf_nc hL2_card h2a h2b hEq2, by (conv_rhs => rw [hEq2]); simpa using h2v⟩
    rw [show {T : SimpleGraph (Fin m) | T.IsTree ∧ IsDoubleCherryAttachment T i j (u, L₁, v, L₂)} =
        {T | T.IsTree ∧ T.Adj i j ∧ T.Adj i j ∧ HasCleanCherries T [q₁, q₂]} from Set.ext hiff,
      ncard_isTree_adj_hasCleanCherries (by simp [K]) (by simp [K]) (by simp [K]) (by simp [K])
        hval12]
    have hi0 : i ∉ cherryVerts [q₁, q₂] :=
      Set.disjoint_left.mp (disjoint_core_cherryVerts hval12) (by simp [K])
    have hj0 : j ∉ cherryVerts [q₁, q₂] :=
      Set.disjoint_left.mp (disjoint_core_cherryVerts hval12) (by simp [K])
    have hcard_sub : Nat.card {z : Fin m // z ∉ cherryVerts [q₁, q₂]} = m - 6 := by
      rw [natCard_compl_cherryVerts hval12, Nat.card_fin]; rfl
    simp_rw [show ∀ G : SimpleGraph {z : Fin m // z ∉ cherryVerts [q₁, q₂]},
      (G.IsTree ∧ G.Adj ⟨i, hi0⟩ ⟨j, hj0⟩ ∧ G.Adj ⟨i, hi0⟩ ⟨j, hj0⟩) ↔
        (G.IsTree ∧ G.Adj ⟨i, hi0⟩ ⟨j, hj0⟩) from fun _ ↦ by tauto]
    rw [ncard_setOf_isTree_adj (by omega) (fun h ↦ hij (congrArg Subtype.val h)), hcard_sub,
      Nat.sub_sub]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, card_validAttachments hij, smul_eq_mul]

/-- **Upper bound on `|A_{ij}|` (`main2.tex` line 573)**: for `9 ≤ m` and `i ≠ j`, the number of
labeled trees on `Fin m` realizing `DoubleCherryEdge T i j` is at most the anchored attachment
count `(m - 2) * (m - 3).choose 2 * (m - 5) * (m - 6).choose 2 * (2 * (m - 6) ^ (m - 9))`. -/
theorem ncard_isTree_doubleCherryEdge_le {m : ℕ} (hm : 9 ≤ m) {i j : Fin m} (hij : i ≠ j) :
    {T : SimpleGraph (Fin m) | T.IsTree ∧ DoubleCherryEdge T i j}.ncard ≤
      (m - 2) * (m - 3).choose 2 * (m - 5) * (m - 6).choose 2 * (2 * (m - 6) ^ (m - 9)) := by
  let _ := finite_simpleGraph (Fin m)
  rw [← ncard_isTree_doubleCherryAttachment_eq hm hij]
  refine (Set.ncard_le_ncard (s := {T | T.IsTree ∧ DoubleCherryEdge T i j})
    (t := Prod.fst '' {Tp : SimpleGraph (Fin m) × _ |
      Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 i j Tp.2}) (fun T ⟨hT, hA⟩ ↦ ?_)
    (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
  obtain ⟨p, hp⟩ := (doubleCherryEdge_iff_exists_attachment T i j).mp hA
  exact ⟨(T, p), ⟨hT, hp⟩, rfl⟩

/-- **Genuine `Fin 11` strict-multiplicity witness for `main2.tex` line 573**: on `11` vertices, a
tree can carry two distinct cherry neighbors on vertex `0` alongside a cherry neighbor on `1`, so
`|A_{01}|` is strictly smaller than `(11 - 2) * 8.choose 2 * (11 - 5) * 5.choose 2 * N_5(01)`. -/
theorem ncard_isTree_doubleCherryEdge_fin11_lt :
    {T : SimpleGraph (Fin 11) | T.IsTree ∧ DoubleCherryEdge T 0 1}.ncard <
      (11 - 2) * (11 - 3).choose 2 * (11 - 5) * (11 - 6).choose 2 *
        (2 * (11 - 6) ^ (11 - 9)) := by
  let _ := finite_simpleGraph (Fin 11)
  rw [← ncard_isTree_doubleCherryAttachment_eq (by decide : 9 ≤ 11) (by decide : (0 : Fin 11) ≠ 1)]
  let K : Set (Fin 11) := {0, 1}
  let cs₃ : List (Fin 11 × Fin 11 × Fin 11 × Fin 11) :=
    [(0, 2, 3, 4), (0, 5, 6, 7), (1, 8, 9, 10)]
  have hval : ValidCherryList K cs₃ := by
    refine ⟨by simp [K], by decide, by decide, by decide, by decide, by decide, by decide, ?_,
      ⟨by simp [K], by decide, by decide, by decide, by decide, by decide, by decide, ?_,
        ⟨by simp [K], by decide, by decide, by decide, by decide, by decide, by decide,
          Set.disjoint_empty _, trivial⟩⟩⟩
    · rw [Set.disjoint_left]; rintro z (rfl | rfl | rfl) hz <;> simp [cherryVerts] at hz
    · rw [Set.disjoint_left]; rintro z (rfl | rfl | rfl) hz <;> simp [cherryVerts] at hz
  have hnc_one : {T : SimpleGraph (Fin 11) |
      T.IsTree ∧ T.Adj 0 1 ∧ T.Adj 0 1 ∧ HasCleanCherries T cs₃}.ncard = 1 := by
    rw [ncard_isTree_adj_hasCleanCherries (by simp [K]) (by simp [K]) (by simp [K]) (by simp [K])
      hval]
    have h0 : (0 : Fin 11) ∉ cherryVerts cs₃ :=
      Set.disjoint_left.mp (disjoint_core_cherryVerts hval) (by simp [K])
    have h1 : (1 : Fin 11) ∉ cherryVerts cs₃ :=
      Set.disjoint_left.mp (disjoint_core_cherryVerts hval) (by simp [K])
    simp_rw [show ∀ G : SimpleGraph {z : Fin 11 // z ∉ cherryVerts cs₃},
      (G.IsTree ∧ G.Adj ⟨0, h0⟩ ⟨1, h1⟩ ∧ G.Adj ⟨0, h0⟩ ⟨1, h1⟩) ↔
        (G.IsTree ∧ G.Adj ⟨0, h0⟩ ⟨1, h1⟩) from fun _ ↦ by tauto]
    exact ncard_setOf_isTree_adj_of_card_eq_two
      (by rw [natCard_compl_cherryVerts hval, Nat.card_fin]; rfl)
      (fun h ↦ (by decide : (0 : Fin 11) ≠ 1) (congrArg Subtype.val h))
  obtain ⟨T₀, hT₀, hadj₀, _, ⟨h3, h4, h2⟩, ⟨h6, h7, h5⟩, ⟨h9, h10, h8⟩, _⟩ :=
    (Set.ncard_pos (Set.toFinite _)).mp (by omega : 0 < {T : SimpleGraph (Fin 11) |
      T.IsTree ∧ T.Adj 0 1 ∧ T.Adj 0 1 ∧ HasCleanCherries T cs₃}.ncard)
  have hleaf : ∀ {a b u : Fin 11}, T₀.neighborSet a = {u} → T₀.neighborSet b = {u} →
      ∀ l ∈ ({a, b} : Finset (Fin 11)), (T₀.neighborSet l).ncard = 1 := fun ha hb l hl ↦
    (Finset.mem_insert.mp hl).elim (· ▸ by rw [ha, Set.ncard_singleton])
      (Finset.mem_singleton.mp · ▸ by rw [hb, Set.ncard_singleton])
  let S := {Tp : SimpleGraph (Fin 11) × (Fin 11 × Finset (Fin 11) × Fin 11 × Finset (Fin 11)) |
    Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 0 1 Tp.2}
  let p₁ : Fin 11 × Finset (Fin 11) × Fin 11 × Finset (Fin 11) := (2, {3, 4}, 8, {9, 10})
  let p₂ : Fin 11 × Finset (Fin 11) × Fin 11 × Finset (Fin 11) := (5, {6, 7}, 8, {9, 10})
  obtain ⟨h21, h51, h80, hc34, hc67, hc910⟩ : (2 : Fin 11) ≠ 1 ∧ (5 : Fin 11) ≠ 1 ∧
      (8 : Fin 11) ≠ 0 ∧ ({3, 4} : Finset (Fin 11)).card = 2 ∧
      ({6, 7} : Finset (Fin 11)).card = 2 ∧ ({9, 10} : Finset (Fin 11)).card = 2 := by decide
  have hp₁ : (T₀, p₁) ∈ S := ⟨hT₀, hadj₀, h21, h80, hc34, hc910,
    hleaf h3 h4, by simpa [p₁] using h2, hleaf h9 h10, by simpa [p₁] using h8⟩
  have hp₂ : (T₀, p₂) ∈ S := ⟨hT₀, hadj₀, h51, h80, hc67, hc910,
    hleaf h6 h7, by simpa [p₂] using h5, hleaf h9 h10, by simpa [p₂] using h8⟩
  have hp12_ne : (T₀, p₁) ≠ (T₀, p₂) := fun h ↦
    (by decide : (2 : Fin 11) ≠ 5) (congrArg (fun z : _ × (Fin 11 × _ × _ × _) ↦ z.2.1) h)
  have hsub_img : {T : SimpleGraph (Fin 11) | T.IsTree ∧ DoubleCherryEdge T 0 1} ⊆
      Prod.fst '' (S \ {(T₀, p₂)}) := fun T ⟨hT, hA⟩ ↦ by
    obtain ⟨p, hp⟩ := (doubleCherryEdge_iff_exists_attachment T 0 1).mp hA
    exact (eq_or_ne (T, p) (T₀, p₂)).elim
      (fun h ↦ by cases h; exact ⟨(T₀, p₁), ⟨hp₁, Set.notMem_singleton_iff.mpr hp12_ne⟩, rfl⟩)
      (fun h ↦ ⟨(T, p), ⟨⟨hT, hp⟩, Set.notMem_singleton_iff.mpr h⟩, rfl⟩)
  have hle1 := (Set.ncard_le_ncard hsub_img (Set.toFinite _)).trans
    (Set.ncard_image_le (Set.toFinite _))
  have hdiff := Set.ncard_sdiff_singleton_add_one hp₂ (Set.toFinite S)
  dsimp only [S] at hle1 hdiff; omega

private def singleCherryBox (m : ℕ) : Finset (Fin m × Finset (Fin m)) :=
  Finset.univ ×ˢ (Finset.univ : Finset (Fin m)).powersetCard 2

private lemma card_singleCherryBox (m : ℕ) : (singleCherryBox m).card = m * m.choose 2 := by
  rw [singleCherryBox, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private def cherryBoxes (m : ℕ) : ℕ → Finset (List (Fin m × Finset (Fin m)))
  | 0 => {[]}
  | r + 1 => (singleCherryBox m ×ˢ cherryBoxes m r).map
      ⟨fun p ↦ p.1 :: p.2, fun _ _ h ↦ Prod.ext (List.cons.inj h).1 (List.cons.inj h).2⟩

private lemma card_cherryBoxes (m r : ℕ) : (cherryBoxes m r).card = (m * m.choose 2) ^ r := by
  induction r with
  | zero => simp [cherryBoxes]
  | succ r ih =>
    rw [cherryBoxes, Finset.card_map, Finset.card_product, card_singleCherryBox, ih, pow_succ']

private lemma mem_cherryBoxes {m r : ℕ} {cs : List (Fin m × Finset (Fin m))}
    (hlen : cs.length = r) (hc : ∀ p ∈ cs, p.2.card = 2) : cs ∈ cherryBoxes m r := by
  induction r generalizing cs with
  | zero => cases cs with | nil => simp [cherryBoxes] | cons _ _ => cases hlen
  | succ r ih => cases cs with
    | nil => cases hlen
    | cons p tl =>
      rw [cherryBoxes, Finset.mem_map]
      exact ⟨(p, tl), Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc p List.mem_cons_self⟩⟩,
        ih (Nat.succ.inj hlen) fun q hq ↦ hc q (List.mem_cons_of_mem _ hq)⟩, rfl⟩

private lemma forall₂_exists_left {α β : Type*} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction h with
  | nil => intro _ hy; nomatch hy
  | cons hxy _ ih =>
    intro y hy
    exact (List.mem_cons.mp hy).elim (fun e ↦ ⟨_, List.mem_cons_self, e ▸ hxy⟩)
      fun htl ↦ let ⟨x, hx, hR⟩ := ih y htl; ⟨x, List.mem_cons_of_mem _ hx, hR⟩

private lemma validAndClean_zipWith_toCherryEntry {m : ℕ} {T : SimpleGraph (Fin m)}
    {K : Set (Fin m)} (hK : ∀ v ∈ K, ∃ w, DoubleCherryEdge T v w) :
    ∀ {xs : List (Fin m)} {cs : List (Fin m × Finset (Fin m))},
      (∀ x ∈ xs, x ∈ K) →
      List.Forall₂ (fun x p ↦ 2 ≤ (T.neighborSet x).ncard ∧ IsCherryAt T x p.1 p.2) xs cs →
      List.Pairwise (fun p₁ p₂ ↦ p₁.1 ≠ p₂.1) cs →
      let entries := List.zipWith (fun x (p : Fin m × Finset (Fin m)) ↦ toCherryEntry x p.1 p.2)
        xs cs
      ValidCherryList K entries ∧ HasCleanCherries T entries ∧
        cherryVerts entries = ⋃ p ∈ cs, insert p.1 (p.2 : Set (Fin m))
  | _, _, _, .nil, _ => ⟨trivial, trivial, by simp [cherryVerts]⟩
  | x :: xs_tl, p :: cs_tl, hxsK, .cons ⟨hx2, hc⟩ hfor_tl, hpair => by
    obtain ⟨hne_hd, hpair_tl⟩ := List.pairwise_cons.mp hpair
    obtain ⟨hval_tl, hclean_tl, hverts_tl⟩ := validAndClean_zipWith_toCherryEntry hK
      (fun x' hx' ↦ hxsK x' (List.mem_cons_of_mem _ hx')) hfor_tl hpair_tl
    obtain ⟨_, _, huL, _, _, _⟩ := cherry_props hx2 hc
    have huK : p.1 ∉ K := fun huK' ↦
      let ⟨_, hw⟩ := hK _ huK'; (cherry_disjoint_endpoint hw hx2 hc).1 rfl
    have hLK : Disjoint K (p.2 : Set (Fin m)) := Set.disjoint_left.mpr fun z hzK hzL ↦
      let ⟨_, hw⟩ := hK z hzK; (cherry_disjoint_endpoint hw hx2 hc).2 hzL
    have hd_tl : Disjoint (insert p.1 (p.2 : Set (Fin m)))
        (cherryVerts (List.zipWith (fun x' (q : Fin m × Finset (Fin m)) ↦
          toCherryEntry x' q.1 q.2) xs_tl cs_tl)) := by
      rw [hverts_tl, Set.disjoint_iUnion₂_right]
      intro q hq
      obtain ⟨_, _, hq2, hqc⟩ := forall₂_exists_left hfor_tl q hq
      exact (cherry_eq_or_disjoint hx2 hc hq2 hqc).2 (hne_hd q hq)
    refine ⟨validCherryEntry_of_disjoint (hxsK x List.mem_cons_self) huK hLK huL hc.1
        hd_tl hval_tl,
      ⟨(isCherryAt_iff_cleanEntry hc.1 hx2).mp hc, hclean_tl⟩, ?_⟩
    dsimp only [List.zipWith, cherryVerts]
    rw [cherryEntry_verts_eq x p.1 hc.1, hverts_tl]; ext z; simp

/-- Multi-cherry fiber counting bound for families `E` injecting into `(T, cs)` with `r` pairwise
distinct clean cherries anchored in `K`. -/
theorem ncard_cherryList_le {γ : Type*} {m : ℕ}
    {K : Set (Fin m)} {a b c d : Fin m} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hd : d ∈ K)
    (xs : List (Fin m)) (hxsK : ∀ x ∈ xs, x ∈ K) {E : Set γ}
    (τ : γ → SimpleGraph (Fin m)) (φ : γ → List (Fin m × Finset (Fin m))) (B : ℕ)
    (hinj : Set.InjOn (fun z ↦ (τ z, φ z)) E)
    (hE : ∀ z ∈ E, (τ z).IsTree ∧ (τ z).Adj a b ∧ (τ z).Adj c d ∧
      (∀ v ∈ K, ∃ w, DoubleCherryEdge (τ z) v w) ∧
      List.Forall₂ (fun x p ↦ 2 ≤ ((τ z).neighborSet x).ncard ∧ IsCherryAt (τ z) x p.1 p.2)
        xs (φ z) ∧
      List.Pairwise (fun p₁ p₂ ↦ p₁.1 ≠ p₂.1) (φ z))
    (hB : ∀ (cs : List (Fin m × Fin m × Fin m × Fin m)) (hval : ValidCherryList K cs),
      cs.length = xs.length →
      let hdisj := disjoint_core_cherryVerts hval
      {T' : SimpleGraph {z : Fin m // z ∉ cherryVerts cs} | T'.IsTree ∧
        T'.Adj ⟨a, Set.disjoint_left.mp hdisj ha⟩ ⟨b, Set.disjoint_left.mp hdisj hb⟩ ∧
        T'.Adj ⟨c, Set.disjoint_left.mp hdisj hc⟩ ⟨d, Set.disjoint_left.mp hdisj hd⟩}.ncard ≤ B) :
    E.ncard ≤ (m * m.choose 2) ^ xs.length * B := by
  let _ := finite_simpleGraph (Fin m)
  let mkEntries (cs : List (Fin m × Finset (Fin m))) :=
    List.zipWith (fun x (p : Fin m × Finset (Fin m)) ↦ toCherryEntry x p.1 p.2) xs cs
  rw [← card_cherryBoxes m xs.length]
  refine ncard_injOn_fiber_le (fun z ↦ (τ z, φ z)) (cherryBoxes m xs.length)
    (fun cs ↦ cs.length = xs.length ∧ ValidCherryList K (mkEntries cs))
    (fun T cs ↦ T.IsTree ∧ T.Adj a b ∧ T.Adj c d ∧ HasCleanCherries T (mkEntries cs))
    B hinj (fun z hz ↦ ?_) (fun cs _ ⟨hlen, hval⟩ ↦ ?_)
  · obtain ⟨hT, hab, hcd, hK_end, hfor, hpair⟩ := hE z hz
    obtain ⟨hval, hclean, _⟩ := validAndClean_zipWith_toCherryEntry hK_end hxsK hfor hpair
    exact ⟨mem_cherryBoxes hfor.length_eq.symm fun p hp ↦
        (forall₂_exists_left hfor p hp).choose_spec.2.2.1,
      ⟨hfor.length_eq.symm, hval⟩, hT, hab, hcd, hclean⟩
  · rw [ncard_isTree_adj_hasCleanCherries ha hb hc hd hval]
    exact hB (mkEntries cs) hval (by simp [mkEntries, hlen])

/-- **Disjoint-edge attachment-pair bound (`main2.tex` line 583)**: for `m : ℕ` and pairwise
distinct `i, j, k, ℓ : Fin m`, the number of triples `(T, p₁, p₂)` where `T` is a labeled tree on
`Fin m` with attachments `p₁` on `(i, j)` and `p₂` on `(k, ℓ)` is at most
`m ^ 4 * (m.choose 2) ^ 4 * (4 * (m - 12) ^ (m - 16))`. -/
theorem ncard_attachmentPairs_disjoint_le {m : ℕ} {i j k ℓ : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hiℓ : i ≠ ℓ)
    (hjk : j ≠ k) (hjℓ : j ≠ ℓ) (hkℓ : k ≠ ℓ) :
    {Tp : SimpleGraph (Fin m) ×
        ((Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) ×
         (Fin m × Finset (Fin m) × Fin m × Finset (Fin m))) |
      Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 i j Tp.2.1 ∧
        IsDoubleCherryAttachment Tp.1 k ℓ Tp.2.2}.ncard ≤
      m ^ 4 * (m.choose 2) ^ 4 * (4 * (m - 12) ^ (m - 16)) := by
  let _ := finite_simpleGraph (Fin m)
  let K : Set (Fin m) := {i, j, k, ℓ}
  let P := (Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) ×
    (Fin m × Finset (Fin m) × Fin m × Finset (Fin m))
  have hle := ncard_cherryList_le (K := K) (a := i) (b := j) (c := k) (d := ℓ)
    (by simp [K]) (by simp [K]) (by simp [K]) (by simp [K]) [i, j, k, ℓ] (by simp [K])
    (E := {Tp : SimpleGraph (Fin m) × P |
      Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 i j Tp.2.1 ∧
        IsDoubleCherryAttachment Tp.1 k ℓ Tp.2.2})
    Prod.fst (fun z : SimpleGraph (Fin m) × P ↦ [(z.2.1.1, z.2.1.2.1),
      (z.2.1.2.2.1, z.2.1.2.2.2), (z.2.2.1, z.2.2.2.1), (z.2.2.2.2.1, z.2.2.2.2.2)])
    (4 * (m - 12) ^ (m - 16))
    (fun ⟨_, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ _ ⟨_, ⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ _ h ↦ by cases h; rfl)
    (fun ⟨T, _, _⟩ ⟨hT, hp1, hp2⟩ ↦ ?_) (fun cs hval hlen ↦ ?_)
  · exact hle.trans (by dsimp only [List.length_cons, List.length_nil]; ring_nf; exact le_rfl)
  · obtain ⟨hadj1, hA1, hc1, hc2⟩ := attachment_cherries hp1
    obtain ⟨hadj2, hA2, hc3, hc4⟩ := attachment_cherries hp2
    refine ⟨hT, hadj1, hadj2, fun v hv ↦ ?_, .cons hc1 (.cons hc2 (.cons hc3 (.cons hc4 .nil))), ?_⟩
    · rcases hv with rfl | rfl | rfl | rfl
      exacts [⟨j, hA1⟩, ⟨i, hA1.symm⟩, ⟨ℓ, hA2⟩, ⟨k, hA2.symm⟩]
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
      exact ⟨⟨cherry_center_ne hc1 hc2 (Or.inl hij), cherry_center_ne hc1 hc3 (Or.inl hik),
          cherry_center_ne hc1 hc4 (Or.inl hiℓ)⟩,
        ⟨cherry_center_ne hc2 hc3 (Or.inl hjk), cherry_center_ne hc2 hc4 (Or.inl hjℓ)⟩,
        cherry_center_ne hc3 hc4 (Or.inl hkℓ)⟩
  · dsimp only
    rw [ncard_setOf_isTree_adj_adj_disjoint
      (fun h ↦ hij (congrArg Subtype.val h)) (fun h ↦ hik (congrArg Subtype.val h))
      (fun h ↦ hiℓ (congrArg Subtype.val h)) (fun h ↦ hjk (congrArg Subtype.val h))
      (fun h ↦ hjℓ (congrArg Subtype.val h)) (fun h ↦ hkℓ (congrArg Subtype.val h)),
      show Nat.card {z : Fin m // z ∉ cherryVerts cs} = m - 12 by
        rw [natCard_compl_cherryVerts hval, Nat.card_fin, hlen]; rfl, Nat.sub_sub]

/-- **Upper bound on `|A_{ij} ∩ A_{kℓ}|` (`main2.tex` line 583)**. -/
theorem ncard_isTree_doubleCherryEdge_disjoint_le {m : ℕ} {i j k ℓ : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hiℓ : i ≠ ℓ)
    (hjk : j ≠ k) (hjℓ : j ≠ ℓ) (hkℓ : k ≠ ℓ) :
    {T : SimpleGraph (Fin m) | T.IsTree ∧ DoubleCherryEdge T i j ∧ DoubleCherryEdge T k ℓ}.ncard ≤
      m ^ 4 * (m.choose 2) ^ 4 * (4 * (m - 12) ^ (m - 16)) := by
  let _ := finite_simpleGraph (Fin m)
  let P := (Fin m × Finset (Fin m) × Fin m × Finset (Fin m)) ×
    (Fin m × Finset (Fin m) × Fin m × Finset (Fin m))
  refine (le_trans ?_ (Set.ncard_image_le (s := {Tp : SimpleGraph (Fin m) × P |
    Tp.1.IsTree ∧ IsDoubleCherryAttachment Tp.1 i j Tp.2.1 ∧
      IsDoubleCherryAttachment Tp.1 k ℓ Tp.2.2}) (f := Prod.fst) (Set.toFinite _))).trans
    (ncard_attachmentPairs_disjoint_le hij hik hiℓ hjk hjℓ hkℓ)
  refine Set.ncard_le_ncard (fun T ⟨hT, hA1, hA2⟩ ↦ ?_) (Set.toFinite _)
  obtain ⟨p₁, hp₁⟩ := (doubleCherryEdge_iff_exists_attachment T i j).mp hA1
  obtain ⟨p₂, hp₂⟩ := (doubleCherryEdge_iff_exists_attachment T k ℓ).mp hA2
  exact ⟨(T, p₁, p₂), ⟨hT, hp₁, hp₂⟩, rfl⟩

end Papers.arxiv_2401_07266
