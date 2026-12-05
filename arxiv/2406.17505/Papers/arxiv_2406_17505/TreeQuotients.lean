module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulin Gong, Wenbo Li, Shiping Liu,
   "Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
   regular graphs", arXiv:2406.17505 (v3), https://arxiv.org/abs/2406.17505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GraphOfGroups.QuotientTree
public import Papers.arxiv_2406_17505.NonBacktrackingWalks
public import TauCeti.GroupTheory.GTree.Basic

/-!
# Free Tree Quotients, Regularity Descent, and Unique Path Lifting

This module develops the Bass–Serre tree quotient infrastructure underlying Section 5.3
(`\subsection{Relation to harmonic analysis on regular trees}`) of Gong, Li, and Liu (*Discrete
trace formulas and holomorphic functional calculus for the adjacency matrix of regular graphs*,
`arXiv:2406.17505v3`) under standard Lean axioms:

- Orbit quotient Serre graphs (`gTreeQuotient`), canonical projections (`gTreeQuotientHom`), and
  free vertex actions (`IsFreeVertexAction`).
- Local dart fiber equivalence `outDartsEquivOfFree` and regularity descent
  `isRegular_gTreeQuotient`.
- Unique path lifting and reducedness preservation (`eq_of_mapE_eq_from_start`, `path_unique_lift`,
  `existsUnique_lift_path`, `existsUnique_lift_path_darts`, `isReduced_mapPath_of_free`).
-/

public section

namespace Papers.arxiv_2406_17505

open TauCeti TauCeti.SerreGraph

/-! ### 1. Free Tree Quotients and Preservation of Regularity -/

section TreeQuotients

/-- Every `TauCeti.GTree G` induces a `SerreGraph.IsGraphAction` on its underlying Serre tree. -/
theorem gTree_isGraphAction {G : Type*} [Group G] (T : GTree G) :
    T.toSerreGraph.IsGraphAction G :=
  ⟨T.src_smul, T.rev_smul⟩

/-- Every `TauCeti.GTree G` acts without inversions on its underlying Serre tree. -/
theorem gTree_hasNoInversions {G : Type*} [Group G] (T : GTree G) :
    T.toSerreGraph.HasNoInversions G :=
  ⟨T.smul_ne_rev⟩

/-- Orbit quotient Serre graph $G \backslash T$ associated to `T : TauCeti.GTree G`. -/
@[expose] def gTreeQuotient {G : Type*} [Group G] (T : GTree G) : SerreGraph :=
  @SerreGraph.quotientGraph T.toSerreGraph G _ _ _
    (gTree_isGraphAction T) (gTree_hasNoInversions T)

/-- Canonical quotient morphism $T \to G \backslash T$ for `T : TauCeti.GTree G`. -/
@[expose] def gTreeQuotientHom {G : Type*} [Group G] (T : GTree G) :
    T.toSerreGraph.Hom (gTreeQuotient T) :=
  @SerreGraph.quotientHom T.toSerreGraph G _ _ _
    (gTree_isGraphAction T) (gTree_hasNoInversions T)

/-- Agreement of `gTreeQuotient T` with `T.toSerreGraph.quotientGraph G` for arbitrary graph-action
and no-inversions instances. -/
theorem gTreeQuotient_eq_quotientGraph {G : Type*} [Group G] (T : GTree G)
    [T.toSerreGraph.IsGraphAction G] [T.toSerreGraph.HasNoInversions G] :
    gTreeQuotient T = T.toSerreGraph.quotientGraph G := rfl

/-- Free vertex action hypothesis on `T : GTree G`. -/
@[expose] def IsFreeVertexAction {G : Type*} [Group G] (T : GTree G) : Prop :=
  ∀ (g : G) (v : T.V), g • v = v → g = 1

/-- Every non-identity element of a freely acting `GTree G` is hyperbolic. -/
theorem isHyperbolic_of_ne_one {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) {g : G} (hg : g ≠ 1) : T.IsHyperbolic g :=
  T.isHyperbolic_iff.mpr fun v hv ↦ hg (hfree g v hv)

/-- Equivalence between free vertex action and every non-identity element being hyperbolic. -/
theorem isFreeVertexAction_iff_forall_isHyperbolic {G : Type*} [Group G] (T : GTree G) :
    IsFreeVertexAction T ↔ ∀ g : G, g ≠ 1 → T.IsHyperbolic g := by
  refine ⟨fun hfree g hg ↦ isHyperbolic_of_ne_one hfree hg, fun hhyp g v hv ↦ ?_⟩
  by_contra hne
  exact T.isHyperbolic_iff.mp (hhyp g hne) v hv

/-- Two vertices of `T` project to the same vertex of `gTreeQuotient T` iff they lie in the same
`G`-orbit. -/
theorem quotientHom_mapV_eq_iff {G : Type*} [Group G] (T : GTree G) {x y : T.V} :
    (gTreeQuotientHom T).mapV x = (gTreeQuotientHom T).mapV y ↔ ∃ g : G, g • x = y := by
  let instA := gTree_isGraphAction T
  let instN := gTree_hasNoInversions T
  exact @SerreGraph.quotientHom_mapV_eq_iff T.toSerreGraph G _ _ _ instA instN x y

/-- Two darts of `T` project to the same dart of `gTreeQuotient T` iff they lie in the same
`G`-orbit. -/
theorem quotientHom_mapE_eq_iff {G : Type*} [Group G] (T : GTree G) {e f : T.E} :
    (gTreeQuotientHom T).mapE e = (gTreeQuotientHom T).mapE f ↔ ∃ g : G, g • e = f := by
  let instA := gTree_isGraphAction T
  let instN := gTree_hasNoInversions T
  exact @SerreGraph.quotientHom_mapE_eq_iff T.toSerreGraph G _ _ _ instA instN e f

/-- Surjectivity of vertex projection `T.V → (gTreeQuotient T).V`. -/
theorem quotientHom_mapV_surjective {G : Type*} [Group G] (T : GTree G) :
    Function.Surjective (gTreeQuotientHom T).mapV := by
  let instA := gTree_isGraphAction T
  let instN := gTree_hasNoInversions T
  exact @SerreGraph.quotientHom_mapV_surjective T.toSerreGraph G _ _ _ instA instN

/-- Orbit invariance of `(gTreeQuotientHom T).mapV`. -/
@[simp] theorem quotientHom_mapV_smul {G : Type*} [Group G] (T : GTree G) (g : G) (x : T.V) :
    (gTreeQuotientHom T).mapV (g • x) = (gTreeQuotientHom T).mapV x := by
  let instA := gTree_isGraphAction T
  let instN := gTree_hasNoInversions T
  exact @SerreGraph.quotientHom_mapV_smul T.toSerreGraph G _ _ _ instA instN g x

/-- Orbit invariance of `(gTreeQuotientHom T).mapE`. -/
@[simp] theorem quotientHom_mapE_smul {G : Type*} [Group G] (T : GTree G) (g : G) (e : T.E) :
    (gTreeQuotientHom T).mapE (g • e) = (gTreeQuotientHom T).mapE e := by
  let instA := gTree_isGraphAction T
  let instN := gTree_hasNoInversions T
  exact @SerreGraph.quotientHom_mapE_smul T.toSerreGraph G _ _ _ instA instN g e

/-- Connectedness of the quotient graph `gTreeQuotient T`. -/
theorem quotientGraph_connected_of_gTree {G : Type*} [Group G] (T : GTree G) :
    (gTreeQuotient T).Connected := by
  let instA := gTree_isGraphAction T
  let instN := gTree_hasNoInversions T
  exact @SerreGraph.quotientGraph_connected T.toSerreGraph G _ _ _ instA instN
    T.isTree.connected

/-- Under a free vertex action on a `GTree G`, the quotient projection restricts to a bijection
between outgoing darts at `x : T.V` and outgoing darts at `(gTreeQuotientHom T).mapV x`. -/
@[expose] noncomputable def outDartsEquivOfFree {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) (x : T.V) :
    ↥(outDarts T.toSerreGraph x) ≃
      ↥(outDarts (gTreeQuotient T) ((gTreeQuotientHom T).mapV x)) :=
  Equiv.ofBijective
    (fun e ↦ ⟨(gTreeQuotientHom T).mapE e.1, by
      rw [mem_outDarts_iff, (gTreeQuotientHom T).map_src, mem_outDarts_iff.mp e.2]⟩)
    ⟨by
      rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
      have hmap : (gTreeQuotientHom T).mapE e₁ = (gTreeQuotientHom T).mapE e₂ :=
        congrArg Subtype.val h
      obtain ⟨g, hg⟩ := (quotientHom_mapE_eq_iff T).mp hmap
      have hv : g • x = x := by
        calc g • x = g • T.src e₁ := by rw [mem_outDarts_iff.mp he₁]
          _ = T.src (g • e₁) := (T.src_smul g e₁).symm
          _ = T.src e₂ := by rw [hg]
          _ = x := mem_outDarts_iff.mp he₂
      obtain rfl := hfree g x hv
      rw [one_smul] at hg
      exact Subtype.ext hg,
     by
      rintro ⟨d, hd⟩
      let instA := gTree_isGraphAction T
      let instN := gTree_hasNoInversions T
      obtain ⟨e₀, he₀⟩ :=
        @SerreGraph.quotientHom_mapE_surjective T.toSerreGraph G _ _ _ instA instN d
      have he₀' : (gTreeQuotientHom T).mapE e₀ = d := he₀
      have hv : (gTreeQuotientHom T).mapV (T.src e₀) = (gTreeQuotientHom T).mapV x := by
        rw [← (gTreeQuotientHom T).map_src, he₀', mem_outDarts_iff.mp hd]
      obtain ⟨g, hg⟩ := (quotientHom_mapV_eq_iff T).mp hv
      refine ⟨⟨g • e₀, ?_⟩, Subtype.ext ?_⟩
      · rw [mem_outDarts_iff, T.src_smul, hg]
      · dsimp only
        rw [quotientHom_mapE_smul, he₀']⟩

/-- Evaluation of `outDartsEquivOfFree` on an outgoing dart. -/
@[simp] theorem outDartsEquivOfFree_apply {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) (x : T.V) (e : ↥(outDarts T.toSerreGraph x)) :
    (outDartsEquivOfFree hfree x e).1 = (gTreeQuotientHom T).mapE e.1 := rfl

/-- Regularity descends from a `GTree G` to its free quotient: if `T` is `d`-regular and `G` acts
freely on vertices, then `gTreeQuotient T` is `d`-regular. -/
theorem isRegular_gTreeQuotient {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) {d : ℕ} (hReg : IsRegular T.toSerreGraph d) :
    IsRegular (gTreeQuotient T) d := by
  intro v
  obtain ⟨x, rfl⟩ := quotientHom_mapV_surjective T v
  have hfin_x : Finite ↥(outDarts T.toSerreGraph x) := (hReg x).1
  have hfin_v : Finite ↥(outDarts (gTreeQuotient T) ((gTreeQuotientHom T).mapV x)) :=
    Finite.of_equiv _ (outDartsEquivOfFree hfree x)
  refine ⟨Set.finite_coe_iff.mp hfin_v, ?_⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (outDartsEquivOfFree hfree x), Nat.card_coe_set_eq]
  exact (hReg x).2

end TreeQuotients

/-! ### 2. Unique Path Lifting on Free Tree Quotients -/

section PathLifting

/-- Dart sequences of Serre paths form a walk chain matching target to next source. -/
theorem isWalkChain_darts {Γ : SerreGraph} {u v : Γ.V} (p : Γ.Path u v) :
    (Path.darts Γ p).IsChain fun a b ↦ Γ.tgt a = Γ.src b := by
  induction p with
  | nil => rw [Path.darts_nil]; exact List.isChain_nil
  | @cons w v p e ih =>
    rw [Path.darts_cons, List.isChain_append]
    refine ⟨ih, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
    simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
    subst hy
    have hxt : Γ.tgt x = w := Path.tgt_eq_of_mem_getLast?_darts Γ p hx
    exact hxt.trans e.2.1.symm

private lemma liftDart_unique {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) {x : T.V} {e₁ e₂ : T.E}
    (h1 : T.src e₁ = x) (h2 : T.src e₂ = x)
    (he : (gTreeQuotientHom T).mapE e₁ = (gTreeQuotientHom T).mapE e₂) :
    e₁ = e₂ :=
  congrArg Subtype.val ((outDartsEquivOfFree hfree x).injective
    (Subtype.ext he : outDartsEquivOfFree hfree x ⟨e₁, h1⟩ =
      outDartsEquivOfFree hfree x ⟨e₂, h2⟩))

/-- Two walk chains in `T` starting at the same vertex with identical quotient projection are
equal. -/
theorem eq_of_mapE_eq_from_start {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) :
    ∀ {E₁ E₂ : List T.E} {x : T.V},
      (∀ e ∈ E₁.head?, T.src e = x) →
      (∀ e ∈ E₂.head?, T.src e = x) →
      E₁.IsChain (fun a b ↦ T.tgt a = T.src b) →
      E₂.IsChain (fun a b ↦ T.tgt a = T.src b) →
      E₁.map (gTreeQuotientHom T).mapE = E₂.map (gTreeQuotientHom T).mapE →
      E₁ = E₂ := by
  intro E₁
  induction E₁ with
  | nil =>
    intro E₂ x _ _ _ _ hmap
    cases E₂ with
    | nil => rfl
    | cons _ _ => simp at hmap
  | cons e₁ es₁ ih =>
    intro E₂ x hs₁ hs₂ hc₁ hc₂ hmap
    cases E₂ with
    | nil => simp at hmap
    | cons e₂ es₂ =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      have he : e₁ = e₂ := liftDart_unique hfree (hs₁ e₁ rfl) (hs₂ e₂ rfl) hmap.1
      subst he
      congr 1
      refine ih (x := T.tgt e₁)
        (fun a ha ↦ ?_) (fun a ha ↦ ?_) hc₁.tail hc₂.tail hmap.2
      · cases es₁ with
        | nil => simp at ha
        | cons b bs =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
          subst ha
          exact ((List.isChain_cons_cons.mp hc₁).1).symm
      · cases es₂ with
        | nil => simp at ha
        | cons b bs =>
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
          subst ha
          exact ((List.isChain_cons_cons.mp hc₂).1).symm

/-- Uniqueness of path lifts starting at a fixed vertex `x₀ : T.V`. -/
theorem path_unique_lift {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) {x₀ x₁ x₂ : T.V}
    (p₁ : T.toSerreGraph.Path x₀ x₁) (p₂ : T.toSerreGraph.Path x₀ x₂)
    (hmap : (Path.darts T.toSerreGraph p₁).map (gTreeQuotientHom T).mapE =
      (Path.darts T.toSerreGraph p₂).map (gTreeQuotientHom T).mapE) :
    x₁ = x₂ ∧ Path.darts T.toSerreGraph p₁ = Path.darts T.toSerreGraph p₂ := by
  have hdarts : Path.darts T.toSerreGraph p₁ = Path.darts T.toSerreGraph p₂ :=
    eq_of_mapE_eq_from_start hfree
      (fun e he ↦ Path.src_eq_of_mem_head?_darts T.toSerreGraph p₁ he)
      (fun e he ↦ Path.src_eq_of_mem_head?_darts T.toSerreGraph p₂ he)
      (isWalkChain_darts p₁) (isWalkChain_darts p₂) hmap
  refine ⟨?_, hdarts⟩
  cases p₁ with
  | nil =>
    rw [Path.darts_nil] at hdarts
    exact Path.eq_of_darts_eq_nil T.toSerreGraph p₂ hdarts.symm
  | @cons w₁ x₁ p₁' e₁ =>
    have he₁ : e₁.1 ∈ (Path.darts T.toSerreGraph (p₁'.cons e₁)).getLast? := by
      rw [Path.darts_cons, List.getLast?_concat]; exact rfl
    have he₂ : e₁.1 ∈ (Path.darts T.toSerreGraph p₂).getLast? := by
      rwa [← hdarts]
    exact (Path.tgt_eq_of_mem_getLast?_darts T.toSerreGraph (p₁'.cons e₁) he₁).symm.trans
      (Path.tgt_eq_of_mem_getLast?_darts T.toSerreGraph p₂ he₂)

/-- Existence and reducedness preservation for path lifts from `x₀ : T.V`. -/
theorem existsUnique_lift_path {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) (x₀ : T.V) :
    ∀ {u₁ : (gTreeQuotient T).V} (q : (gTreeQuotient T).Path ((gTreeQuotientHom T).mapV x₀) u₁),
      ∃ x₁ : T.V, ∃ p : T.toSerreGraph.Path x₀ x₁,
        (gTreeQuotientHom T).mapV x₁ = u₁ ∧
        (Path.darts T.toSerreGraph p).map (gTreeQuotientHom T).mapE =
          Path.darts (gTreeQuotient T) q ∧
        (Path.IsReduced (gTreeQuotient T) q → Path.IsReduced T.toSerreGraph p) := by
  intro u₁ q
  induction q with
  | nil =>
    exact ⟨x₀, .nil, rfl, by simp [Path.darts_nil],
      fun _ ↦ Path.isReduced_nil T.toSerreGraph x₀⟩
  | @cons b c q' d ih =>
    obtain ⟨x', p', hmap_x', hdarts', hred'⟩ := ih
    let dElem : ↥(outDarts (gTreeQuotient T) ((gTreeQuotientHom T).mapV x')) :=
      ⟨d.1, by rw [mem_outDarts_iff, hmap_x']; exact d.2.1⟩
    let eSub := (outDartsEquivOfFree hfree x').symm dElem
    have he_src : T.src eSub.1 = x' := eSub.2
    have he_map : (gTreeQuotientHom T).mapE eSub.1 = d.1 :=
      congrArg Subtype.val ((outDartsEquivOfFree hfree x').apply_symm_apply dElem)
    let eHom : @Quiver.Hom T.V T.toSerreGraph.toQuiver x' (T.tgt eSub.1) :=
      ⟨eSub.1, he_src, rfl⟩
    refine ⟨T.tgt eSub.1, p'.cons eHom, ?_, ?_, fun hred ↦ ?_⟩
    · rw [← (gTreeQuotientHom T).map_tgt, he_map]; exact d.2.2
    · rw [Path.darts_cons, Path.darts_cons, List.map_append, hdarts', List.map_singleton, he_map]
    · rw [Path.isReduced_iff_isChain, Path.darts_cons]
      have hp'_red := hred' (hred.of_cons (gTreeQuotient T))
      rw [Path.isReduced_iff_isChain] at hp'_red
      rw [List.isChain_append]
      refine ⟨hp'_red, List.isChain_singleton _, fun f hf _ hx ↦ ?_⟩
      simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hx
      subst hx
      intro hrev
      have hq_ch := (Path.isReduced_iff_isChain _ _).mp hred
      rw [Path.darts_cons, List.isChain_append] at hq_ch
      have hfm : (gTreeQuotientHom T).mapE f ∈ (Path.darts (gTreeQuotient T) q').getLast? := by
        rw [← hdarts', List.getLast?_map, hf]; rfl
      have hcontra := hq_ch.2.2 _ hfm d.1 (by simp)
      apply hcontra
      calc d.1 = (gTreeQuotientHom T).mapE eHom.1 := he_map.symm
        _ = (gTreeQuotientHom T).mapE (T.rev f) := congrArg _ hrev
        _ = (gTreeQuotient T).rev ((gTreeQuotientHom T).mapE f) :=
            (gTreeQuotientHom T).map_rev f

/-- Unique path lifting (`∃!`) in `T` over a fixed basepoint lift `x₀`. -/
theorem existsUnique_lift_path_darts {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) (x₀ : T.V) {u₁ : (gTreeQuotient T).V}
    (q : (gTreeQuotient T).Path ((gTreeQuotientHom T).mapV x₀) u₁) :
    ∃! p : Σ x₁ : T.V, T.toSerreGraph.Path x₀ x₁,
      (Path.darts T.toSerreGraph p.2).map (gTreeQuotientHom T).mapE =
        Path.darts (gTreeQuotient T) q := by
  obtain ⟨x₁, p, _, hp, _⟩ := existsUnique_lift_path hfree x₀ q
  refine ⟨⟨x₁, p⟩, hp, ?_⟩
  rintro ⟨x₂, p₂⟩ hp₂
  obtain ⟨hx, hd⟩ := path_unique_lift hfree p₂ p (hp₂.trans hp.symm)
  subst hx
  exact congrArg (Sigma.mk x₂) (path_eq_of_darts_eq hd)

/-- Projections of reduced paths under a free vertex action remain reduced in `gTreeQuotient T`. -/
theorem isReduced_mapPath_of_free {G : Type*} [Group G] {T : GTree G}
    (hfree : IsFreeVertexAction T) {a b : T.V} (p : T.toSerreGraph.Path a b)
    (hp : Path.IsReduced T.toSerreGraph p) :
    Path.IsReduced (gTreeQuotient T) ((gTreeQuotientHom T).toPrefunctor.mapPath p) := by
  rw [Path.isReduced_iff_isChain, Hom.darts_mapPath]
  rw [Path.isReduced_iff_isChain] at hp
  induction p with
  | nil => rw [Path.darts_nil]; exact List.isChain_nil
  | @cons w b p' e ih =>
    rw [Path.darts_cons, List.map_append, List.map_singleton, List.isChain_append]
    rw [Path.darts_cons] at hp
    have hp_app := List.isChain_append.mp hp
    refine ⟨ih hp_app.1, List.isChain_singleton _, fun d hd y hy ↦ ?_⟩
    simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
    subst hy
    rw [List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hd
    obtain ⟨f, hf, rfl⟩ := hd
    intro hrev
    rw [← (gTreeQuotientHom T).map_rev f] at hrev
    obtain ⟨g, hg⟩ := (quotientHom_mapE_eq_iff T).mp hrev.symm
    have hsrc_f : T.tgt f = w := Path.tgt_eq_of_mem_getLast?_darts T.toSerreGraph p' hf
    have hgw : g • w = w := by
      calc g • w = g • T.tgt f := by rw [hsrc_f]
        _ = g • T.src (T.rev f) := by rw [T.src_rev]
        _ = T.src (g • T.rev f) := (T.src_smul g _).symm
        _ = T.src e.1 := by rw [hg]
        _ = w := e.2.1
    obtain rfl := hfree g w hgw
    rw [one_smul] at hg
    exact hp_app.2.2 f hf e.1 (by simp) hg.symm

end PathLifting

end Papers.arxiv_2406_17505
