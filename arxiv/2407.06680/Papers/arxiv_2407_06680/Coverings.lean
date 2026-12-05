module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia S. Dergacheva and Anton A. Klyachko, "Forester's lattices and small non-Leighton
complexes", arXiv:2407.06680, https://arxiv.org/abs/2407.06680 (DOI: 10.1142/S1793525324500547).
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2407_06680.BaumslagSolitarComplex

/-!
# Combinatorial Coverings from $X_{2, 4}$ onto $L$ and $K$

This module defines genuine combinatorial covering maps of polygonal complexes
(`PolygonalCoveringMap`), constructs the explicit combinatorial covering maps
`covToL : PolygonalCoveringMap bsComplex24 complexL` and
`covToK : PolygonalCoveringMap bsComplex24 complexK` exhibiting $X_{2, 4}$ as a common universal
cover of $L$ and $K$, and disproves the literal parity rule from Section 4 of `arXiv:2407.06680`
for $X_{2, 4} \to K$.

## Main declarations

- `PolygonalCoveringMap`, `PolygonalCoveringMap.toOneSkeletonMap`,
  `PolygonalCoveringMap.starEquiv`, `PolygonalCoveringMap.cornerEquiv`,
  `PolygonalCoveringMap.cornerBijective_of_dartCornerBijective`: combinatorial covering maps of
  polygonal complexes with star and corner bijections.
- `covToLMapV`, `covToLMapE`, `covToLMapF`, `covToL`: explicit combinatorial covering map
  $X_{2, 4} \to L$ from Section 4.
- `covToKMapE`, `covToKMapF`, `covToK`: repaired combinatorial covering map $X_{2, 4} \to K$
  using the shifted parity $i + \delta(e)$.
- `literalEdgeMapToK`, `literalEdgeMapToK_not_star_injective`,
  `literalEdgeMapToK_not_star_surjective`: refutation of the literal Section 4 edge rule for
  $X_{2, 4} \to K$.

## Source correspondence

- `arXiv:2407.06680`, Section 4: the covering map $X_{2, 4} \to L$ and the covering map
  $X_{2, 4} \to K$.

## Formalization notes

- In Section 4 of `arXiv:2407.06680`, the formula for the covering $X_{2, 4} \to K$ writes
  $e_i \mapsto d$ if $i$ is even and $e_i \mapsto z$ if $i$ is odd (independently of $\delta(e)$).
  At any vertex $v_{2k}$ with even height, both outgoing edges $e_{2k}$ map to $d$ and neither maps
  to $z$, so the literal map fails both injectivity and surjectivity on vertex stars
  (`literalEdgeMapToK_not_star_injective`, `literalEdgeMapToK_not_star_surjective`). Shifting the
  parity by $\delta(e)$ ($i + \delta(e)$ even $\mapsto d$, odd $\mapsto z$) yields a genuine
  combinatorial covering map (`covToK`).
-/

public section

namespace Papers.arxiv_2407_06680

open TauCeti TauCeti.PolygonalComplex

/-! ### 1. Combinatorial Covering Maps of Polygonal Complexes -/

/-- A genuine combinatorial covering map between polygonal complexes `C₁` and `C₂`: a non-collapsing
cellular morphism on vertices, darts, and faces preserving face boundaries and inducing bijections
on vertex stars (outgoing darts) and vertex corners at every vertex `v : C₁.graph.V`. -/
structure PolygonalCoveringMap (C₁ C₂ : PolygonalComplex) where
  /-- Map on vertices. -/
  mapV : C₁.graph.V → C₂.graph.V
  /-- Map on darts (non-collapsing). -/
  mapE : C₁.graph.E → C₂.graph.E
  /-- Map on faces. -/
  mapF : C₁.Face → C₂.Face
  /-- Compatibility with dart sources. -/
  map_src : ∀ d, C₂.graph.src (mapE d) = mapV (C₁.graph.src d)
  /-- Compatibility with dart reversal. -/
  map_rev : ∀ d, mapE (C₁.graph.rev d) = C₂.graph.rev (mapE d)
  /-- Face side-count preservation. -/
  map_sides : ∀ f, C₂.sides (mapF f) = C₁.sides f
  /-- Face boundary compatibility: side `k` of `f` maps to side `k` of `mapF f`. -/
  map_side : ∀ (f : C₁.Face) (k : Fin (C₁.sides f)),
    mapE (C₁.side f k) = C₂.side (mapF f) (k.cast (map_sides f).symm)
  /-- Local star bijection at every vertex `v`. -/
  starBijective : ∀ v : C₁.graph.V,
    Function.Bijective (fun d : { d : C₁.graph.E // C₁.graph.src d = v } ↦
      (⟨mapE d.1, (map_src d.1).trans (congrArg mapV d.2)⟩ :
        { e : C₂.graph.E // C₂.graph.src e = mapV v }))
  /-- Local corner bijection at every vertex `v`. -/
  cornerBijective : ∀ v : C₁.graph.V,
    Function.Bijective (fun c : { c : C₁.Corner // C₁.cornerVertex c = v } ↦
      (⟨⟨mapF c.1.1, c.1.2.cast (map_sides c.1.1).symm⟩, by
        rw [← C₂.src_outgoing, PolygonalComplex.outgoing_def, ← map_side, map_src,
          ← PolygonalComplex.outgoing_def, C₁.src_outgoing]
        exact congrArg mapV c.2⟩ :
        { c' : C₂.Corner // C₂.cornerVertex c' = mapV v }))

namespace PolygonalCoveringMap

/-- Every `PolygonalCoveringMap` induces a non-collapsing `OneSkeletonMap`. -/
@[expose] def toOneSkeletonMap {C₁ C₂ : PolygonalComplex} (φ : PolygonalCoveringMap C₁ C₂) :
    OneSkeletonMap C₁ C₂ where
  mapV := φ.mapV; mapE d := some (φ.mapE d); mapE_rev d := by simp [φ.map_rev]
  src_mapE_eq_some h := by cases Option.some.inj h; exact φ.map_src _
  tgt_mapE_eq_some h := by
    cases Option.some.inj h; rw [SerreGraph.tgt_def, ← φ.map_rev, φ.map_src, SerreGraph.src_rev]
  src_eq_tgt_of_mapE_eq_none h := by cases h

/-- Induced star equivalence at a vertex `v` from `PolygonalCoveringMap`. -/
noncomputable def starEquiv {C₁ C₂ : PolygonalComplex} (φ : PolygonalCoveringMap C₁ C₂)
    (v : C₁.graph.V) :
    { d : C₁.graph.E // C₁.graph.src d = v } ≃
      { e : C₂.graph.E // C₂.graph.src e = φ.mapV v } :=
  Equiv.ofBijective _ (φ.starBijective v)

/-- Induced corner equivalence at a vertex `v` from `PolygonalCoveringMap`. -/
noncomputable def cornerEquiv {C₁ C₂ : PolygonalComplex} (φ : PolygonalCoveringMap C₁ C₂)
    (v : C₁.graph.V) :
    { c : C₁.Corner // C₁.cornerVertex c = v } ≃
      { c' : C₂.Corner // C₂.cornerVertex c' = φ.mapV v } :=
  Equiv.ofBijective _ (φ.cornerBijective v)

/-- Constructing `cornerBijective` from `starBijective` and per-dart corner bijectivity. -/
theorem cornerBijective_of_dartCornerBijective {C₁ C₂ : PolygonalComplex}
    (mapV : C₁.graph.V → C₂.graph.V) (mapE : C₁.graph.E → C₂.graph.E) (mapF : C₁.Face → C₂.Face)
    (map_src : ∀ d, C₂.graph.src (mapE d) = mapV (C₁.graph.src d))
    (map_sides : ∀ f, C₂.sides (mapF f) = C₁.sides f)
    (map_side : ∀ (f : C₁.Face) (k : Fin (C₁.sides f)),
      mapE (C₁.side f k) = C₂.side (mapF f) (k.cast (map_sides f).symm))
    (hstar : ∀ v : C₁.graph.V,
      Function.Bijective (fun d : { d : C₁.graph.E // C₁.graph.src d = v } ↦
        (⟨mapE d.1, (map_src d.1).trans (congrArg mapV d.2)⟩ :
          { e : C₂.graph.E // C₂.graph.src e = mapV v })))
    (hdart : ∀ d : C₁.graph.E,
      Function.Bijective (fun c : { c : C₁.Corner // C₁.outgoing c = d } ↦
        (⟨⟨mapF c.1.1, c.1.2.cast (map_sides c.1.1).symm⟩, by
          rw [PolygonalComplex.outgoing_def, ← map_side, ← PolygonalComplex.outgoing_def, c.2]⟩ :
          { c' : C₂.Corner // C₂.outgoing c' = mapE d }))) :
    ∀ v : C₁.graph.V,
      Function.Bijective (fun c : { c : C₁.Corner // C₁.cornerVertex c = v } ↦
        (⟨⟨mapF c.1.1, c.1.2.cast (map_sides c.1.1).symm⟩, by
          rw [← C₂.src_outgoing, PolygonalComplex.outgoing_def, ← map_side, map_src,
            ← PolygonalComplex.outgoing_def, C₁.src_outgoing]
          exact congrArg mapV c.2⟩ :
          { c' : C₂.Corner // C₂.cornerVertex c' = mapV v })) := by
  intro v; constructor
  · rintro ⟨c₁, hv₁⟩ ⟨c₂, hv₂⟩ hEq
    have hEq' : (⟨mapF c₁.1, c₁.2.cast (map_sides c₁.1).symm⟩ : C₂.Corner) =
        ⟨mapF c₂.1, c₂.2.cast (map_sides c₂.1).symm⟩ := congrArg Subtype.val hEq
    have hc1 : mapE (C₁.outgoing c₁) =
        C₂.outgoing ⟨mapF c₁.1, c₁.2.cast (map_sides c₁.1).symm⟩ := by
      rw [PolygonalComplex.outgoing_def, PolygonalComplex.outgoing_def]; exact map_side c₁.1 c₁.2
    have hc2 : mapE (C₁.outgoing c₂) =
        C₂.outgoing ⟨mapF c₂.1, c₂.2.cast (map_sides c₂.1).symm⟩ := by
      rw [PolygonalComplex.outgoing_def, PolygonalComplex.outgoing_def]; exact map_side c₂.1 c₂.2
    have hout : mapE (C₁.outgoing c₁) = mapE (C₁.outgoing c₂) := by rw [hc1, hc2, hEq']
    have hd : C₁.outgoing c₁ = C₁.outgoing c₂ := congrArg Subtype.val
      ((hstar v).1 (a₁ := ⟨C₁.outgoing c₁, (C₁.src_outgoing c₁).trans hv₁⟩)
        (a₂ := ⟨C₁.outgoing c₂, (C₁.src_outgoing c₂).trans hv₂⟩) (Subtype.ext hout))
    have hc := (hdart (C₁.outgoing c₁)).1
      (a₁ := ⟨c₁, rfl⟩) (a₂ := ⟨c₂, hd.symm⟩) (Subtype.ext hEq')
    have hc_val : c₁ = c₂ := congrArg Subtype.val hc
    exact Subtype.ext hc_val
  · rintro ⟨c', hv'⟩
    obtain ⟨⟨d, hds⟩, hde⟩ := (hstar v).2 ⟨C₂.outgoing c', (C₂.src_outgoing c').trans hv'⟩
    obtain ⟨⟨c, hcd⟩, hce⟩ := (hdart d).2 ⟨c', (congrArg Subtype.val hde).symm⟩
    have hce_val : (⟨mapF c.1, c.2.cast (map_sides c.1).symm⟩ : C₂.Corner) = c' :=
      congrArg Subtype.val hce
    exact ⟨⟨c, by rw [← C₁.src_outgoing, hcd, hds]⟩, Subtype.ext hce_val⟩

end PolygonalCoveringMap

private theorem bijective_of_comp_equiv {α β γ : Type*} (e : α ≃ β) (f : β → γ)
    (hf : Function.Bijective (f ∘ e)) : Function.Bijective f := by
  refine ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩
  · have h' : (f ∘ e) (e.symm x) = (f ∘ e) (e.symm y) := by simp [Function.comp, h]
    exact e.symm.injective (hf.1 h')
  · obtain ⟨a, ha⟩ := hf.2 z; exact ⟨e a, ha⟩

private theorem shiftParity_eq_iff_delta (i : ℤ) (δ₁ δ₂ : Bool) :
    shiftParity i δ₁ = shiftParity i δ₂ ↔ δ₁ = δ₂ :=
  ⟨fun h ↦ by_contradiction fun hne ↦ shiftParity_ne_of_ne hne h, fun h ↦ h ▸ rfl⟩

/-! ### 2. The Covering Map $X_{2, 4} \to L$ -/

/-- Vertex map $X_{2, 4} \to L$: `false ↦ black`, `true ↦ white`. -/
@[expose] def covToLMapV (x : bsComplex24.graph.V) : complexL.graph.V :=
  if bsTreeColor x.1 then LVertex.white else LVertex.black

/-- Forward horizontal edge label in `LEdge` for a forward edge `e` of `bsTree` at height `i`. -/
@[expose] def covToLHorizEdge (e : bsTree.E) (i : ℤ) : LEdge :=
  if bsTreeColor (bsTree.src e) then
    if shiftParity i (bsTreeDelta e) then .t1 else .t
  else
    if bsTreeDelta e then .z else .y

/-- Dart map $X_{2, 4} \to L$ verbatim from Section 4 of `arXiv:2407.06680`. -/
@[expose] def covToLMapE : bsComplex24.graph.E → complexL.graph.E
  | .vert v _ fwd => (if bsTreeColor v then .cWhite else .cBlack, !fwd)
  | .horiz d i =>
      if bsTreeIsForward d then (covToLHorizEdge d i, false)
      else (covToLHorizEdge (bsTree.rev d) i, true)

/-- Face map $X_{2, 4} \to L$ verbatim from Section 4 of `arXiv:2407.06680`. -/
@[expose] def covToLMapF (f : bsComplex24.Face) : complexL.Face :=
  if bsTreeColor (bsTree.src f.1.1) then
    if shiftParity f.2 (bsTreeDelta f.1.1) then .C else .D
  else
    if bsTreeDelta f.1.1 then .B else .A

private theorem covToL_map_src (d : bsComplex24.graph.E) :
    complexL.graph.src (covToLMapE d) = covToLMapV (bsComplex24.graph.src d) := by
  rcases d with ⟨v, i, fwd⟩ | ⟨e, i⟩
  · cases fwd
    · have hsrc : bsComplex24.graph.src (.vert v i false) = (v, i + 1) :=
        bsGraph24_src_vert_false v i
      cases hc : bsTreeColor v <;>
        · rw [hsrc]; simp [covToLMapE, covToLMapV, hc]; rfl
    · have hsrc : bsComplex24.graph.src (.vert v i true) = (v, i) :=
        bsGraph24_src_vert_true v i
      cases hc : bsTreeColor v <;>
        · rw [hsrc]; simp [covToLMapE, covToLMapV, hc]; rfl
  · let d : bsTree.E := e
    cases hf : bsTreeIsForward d with
    | true =>
        change complexL.graph.src (covToLMapE (.horiz d i)) =
          covToLMapV (bsGraph24.src (.horiz d i))
        rw [bsGraph24_src_horiz_fwd hf]
        simp only [covToLMapE, hf, ↓reduceIte, covToLHorizEdge, covToLMapV]
        cases bsTreeColor (bsTree.src d) <;>
          [cases bsTreeDelta d; cases shiftParity i (bsTreeDelta d)] <;> rfl
    | false =>
        have hcol : bsTreeColor (bsTree.src (bsTree.rev d)) = !(bsTreeColor (bsTree.src d)) := by
          rw [bsTree.src_rev d, bsTreeColor_tgt d]
        change complexL.graph.src (covToLMapE (.horiz d i)) =
          covToLMapV (bsGraph24.src (.horiz d i))
        rw [bsGraph24_src_horiz_bwd hf]
        simp only [covToLMapE, hf, Bool.false_eq_true, ↓reduceIte, covToLHorizEdge, covToLMapV,
          hcol]
        cases bsTreeColor (bsTree.src d) <;> [cases shiftParity i (bsTreeDelta (bsTree.rev d));
          cases bsTreeDelta (bsTree.rev d)] <;> rfl

private theorem covToL_map_rev (d : bsComplex24.graph.E) :
    covToLMapE (bsComplex24.graph.rev d) = complexL.graph.rev (covToLMapE d) := by
  rcases d with ⟨v, _, fwd⟩ | ⟨e, i⟩
  · cases fwd <;> cases bsTreeColor v <;> rfl
  · let e' : bsTree.E := e
    cases hf : bsTreeIsForward e' with
    | true =>
        have hrf : bsTreeIsForward (bsTree.rev e') = false := by rw [bsTreeIsForward_rev, hf]; rfl
        have hrr : covToLHorizEdge (bsTree.rev (bsTree.rev e')) i = covToLHorizEdge e' i := by
          rw [bsTree.rev_rev]
        change (if bsTreeIsForward (bsTree.rev e') then _
          else (covToLHorizEdge (bsTree.rev (bsTree.rev e')) i, true)) =
          complexL.graph.rev (if bsTreeIsForward e' then (covToLHorizEdge e' i, false) else _)
        rw [hf, hrf, hrr]; rfl
    | false =>
        have hrf : bsTreeIsForward (bsTree.rev e') = true := by rw [bsTreeIsForward_rev, hf]; rfl
        change (if bsTreeIsForward (bsTree.rev e') then (covToLHorizEdge (bsTree.rev e') i, false)
          else _) =
          complexL.graph.rev (if bsTreeIsForward e' then _
            else (covToLHorizEdge (bsTree.rev e') i, true))
        rw [hf, hrf]; rfl

private theorem covToL_map_side (f : bsComplex24.Face) (k : Fin (bsComplex24.sides f)) :
    covToLMapE (bsComplex24.side f k) =
      complexL.side (covToLMapF f) (k.cast rfl) := by
  rcases f with ⟨⟨e, he⟩, i⟩
  have hrf : bsTreeIsForward (bsTree.rev e) = false := by rw [bsTreeIsForward_rev, he]; rfl
  have hcol_tgt : bsTreeColor (bsTree.tgt e) = !(bsTreeColor (bsTree.src e)) := bsTreeColor_tgt e
  change Fin 5 at k; fin_cases k
  · change covToLMapE (.horiz (bsTree.rev e) i) = _
    simp only [covToLMapE, hrf, Bool.false_eq_true, ↓reduceIte, bsTree.rev_rev, covToLHorizEdge,
      covToLMapF]
    cases bsTreeColor (bsTree.src e) <;> [cases bsTreeDelta e; cases shiftParity i (bsTreeDelta e)]
      <;> rfl
  · change covToLMapE (.vert (bsTree.src e) i true) = _
    simp only [covToLMapE, Bool.not_true, covToLMapF]
    cases bsTreeColor (bsTree.src e) <;> [cases bsTreeDelta e; cases shiftParity i (bsTreeDelta e)]
      <;> rfl
  · change covToLMapE (.horiz e (i + 1)) = _
    simp only [covToLMapE, he, ↓reduceIte, covToLHorizEdge, covToLMapF, shiftParity_add_one]
    cases bsTreeColor (bsTree.src e) <;> [cases bsTreeDelta e; cases shiftParity i (bsTreeDelta e)]
      <;> rfl
  · change covToLMapE (.vert (bsTree.tgt e) (2 * i + 1 + boolToInt (bsTreeGamma e)) false) = _
    simp only [covToLMapE, Bool.not_false, hcol_tgt, covToLMapF]
    cases bsTreeColor (bsTree.src e) <;> [cases bsTreeDelta e; cases shiftParity i (bsTreeDelta e)]
      <;> rfl
  · change covToLMapE (.vert (bsTree.tgt e) (2 * i + boolToInt (bsTreeGamma e)) false) = _
    simp only [covToLMapE, Bool.not_false, hcol_tgt, covToLMapF]
    cases bsTreeColor (bsTree.src e) <;> [cases bsTreeDelta e; cases shiftParity i (bsTreeDelta e)]
      <;> rfl

private theorem covToL_starTag_eval (v : bsTree.V) (k : ℤ) (t : BSStarTag) :
    covToLMapE (bsStarEquiv v k t).1 =
      match t with
      | .vert fwd => (if bsTreeColor v then .cWhite else .cBlack, !fwd)
      | .out δ =>
          (if bsTreeColor v then (if shiftParity k δ then .t1 else .t)
            else (if δ then .z else .y), false)
      | .inn δ =>
          (if !(bsTreeColor v) then (if shiftParity (k / 2) δ then .t1 else .t)
            else (if δ then .z else .y), true) := by
  cases t with
  | vert fwd => cases fwd <;> rfl
  | out δ =>
      let e := (bsTreeOutEquiv v).symm δ
      change (if bsTreeIsForward e.1 then (covToLHorizEdge e.1 k, false) else _) = _
      rw [e.2.2]; dsimp; rw [covToLHorizEdge, e.2.1, bsTreeOutEquiv_symm_delta]
  | inn δ =>
      let e := (bsTreeInEquiv v).symm (intMod2Bool k, δ)
      have hcol : bsTreeColor (bsTree.src (bsTree.rev e.1)) = !(bsTreeColor v) := by
        rw [bsTree.src_rev, bsTreeColor_tgt, e.2.1]
      change (if bsTreeIsForward e.1 then _ else (covToLHorizEdge (bsTree.rev e.1) (k / 2), true))
        = _
      rw [e.2.2]; dsimp; rw [covToLHorizEdge, hcol, bsTreeDelta_rev, bsTreeInEquiv_symm_delta]

private theorem covToL_starBijective (x : bsComplex24.graph.V) :
    Function.Bijective (fun d : { d : bsComplex24.graph.E // bsComplex24.graph.src d = x } ↦
      (⟨covToLMapE d.1, (covToL_map_src d.1).trans (congrArg covToLMapV d.2)⟩ :
        { e : complexL.graph.E // complexL.graph.src e = covToLMapV x })) := by
  rcases x with ⟨v, k⟩
  let φ := fun d : { d : bsComplex24.graph.E // bsComplex24.graph.src d = bsVert v k } ↦
    (⟨covToLMapE d.1, (covToL_map_src d.1).trans (congrArg covToLMapV d.2)⟩ :
      { e : complexL.graph.E // complexL.graph.src e = covToLMapV (bsVert v k) })
  refine bijective_of_comp_equiv (bsStarEquiv v k) φ ⟨fun t₁ t₂ hEq ↦ ?_, fun ⟨⟨le, lb⟩, hsrc⟩ ↦ ?_⟩
  · have h1 : covToLMapE (bsStarEquiv v k t₁).1 = covToLMapE (bsStarEquiv v k t₂).1 :=
      congrArg Subtype.val hEq
    rw [covToL_starTag_eval v k t₁, covToL_starTag_eval v k t₂] at h1
    have hfst := congrArg Prod.fst h1; have hsnd := congrArg Prod.snd h1
    cases hc : bsTreeColor v <;> rw [hc] at hfst hsnd
    · cases t₁ with
      | vert f₁ =>
          cases t₂ with
          | vert f₂ => cases f₁ <;> cases f₂ <;> first | rfl | (simp at hsnd)
          | out δ₂ => cases f₁ <;> [simp at hsnd; cases δ₂ <;> simp at hfst]
          | inn δ₂ =>
              cases f₁ <;> [cases h : shiftParity (k / 2) δ₂ <;> simp [h] at hfst; simp at hsnd]
      | out δ₁ =>
          cases t₂ with
          | vert f₂ => cases f₂ <;> [simp at hsnd; cases δ₁ <;> simp at hfst]
          | out δ₂ => cases δ₁ <;> cases δ₂ <;> first | rfl | (simp at hfst)
          | inn _ => simp at hsnd
      | inn δ₁ =>
          cases t₂ with
          | vert f₂ =>
              cases f₂ <;> [cases h : shiftParity (k / 2) δ₁ <;> simp [h] at hfst; simp at hsnd]
          | out _ => simp at hsnd
          | inn δ₂ =>
              refine congrArg BSStarTag.inn ((shiftParity_eq_iff_delta (k / 2) δ₁ δ₂).mp ?_)
              cases h₁ : shiftParity (k / 2) δ₁ <;> cases h₂ : shiftParity (k / 2) δ₂ <;>
                simp [h₁, h₂] at hfst ⊢
    · cases t₁ with
      | vert f₁ =>
          cases t₂ with
          | vert f₂ => cases f₁ <;> cases f₂ <;> first | rfl | (simp at hsnd)
          | out δ₂ =>
              cases f₁ <;> [simp at hsnd; cases h : shiftParity k δ₂ <;> simp [h] at hfst]
          | inn δ₂ => cases f₁ <;> [cases δ₂ <;> simp at hfst; simp at hsnd]
      | out δ₁ =>
          cases t₂ with
          | vert f₂ =>
              cases f₂ <;> [simp at hsnd; cases h : shiftParity k δ₁ <;> simp [h] at hfst]
          | out δ₂ =>
              refine congrArg BSStarTag.out ((shiftParity_eq_iff_delta k δ₁ δ₂).mp ?_)
              cases h₁ : shiftParity k δ₁ <;> cases h₂ : shiftParity k δ₂ <;>
                simp [h₁, h₂] at hfst ⊢
          | inn _ => simp at hsnd
      | inn δ₁ =>
          cases t₂ with
          | vert f₂ => cases f₂ <;> [cases δ₁ <;> simp at hfst; simp at hsnd]
          | out _ => simp at hsnd
          | inn δ₂ => cases δ₁ <;> cases δ₂ <;> first | rfl | (simp at hfst)
  · have mkLift (t : BSStarTag) (ht : covToLMapE (bsStarEquiv v k t).1 = (le, lb)) :
        ∃ a, (φ ∘ bsStarEquiv v k) a = ⟨(le, lb), hsrc⟩ := ⟨t, Subtype.ext ht⟩
    cases hc : bsTreeColor v
    · have hs : complexL.graph.src (le, lb) = .black :=
        hsrc.trans (by change covToLMapV (v, k) = _; simp [covToLMapV, hc]; rfl)
      cases le <;> cases lb <;> simp at hs
      · exact mkLift (.vert true) ((covToL_starTag_eval v k _).trans (by simp [hc]; rfl))
      · exact mkLift (.vert false) ((covToL_starTag_eval v k _).trans (by simp [hc]; rfl))
      · exact mkLift (.out false) ((covToL_starTag_eval v k _).trans (by simp [hc]; rfl))
      · exact mkLift (.out true) ((covToL_starTag_eval v k _).trans (by simp [hc]; rfl))
      · exact mkLift (.inn (false != shiftParity (k / 2) false))
          ((covToL_starTag_eval v k _).trans (by dsimp; rw [hc, shiftParity_xor]; rfl))
      · exact mkLift (.inn (true != shiftParity (k / 2) false))
          ((covToL_starTag_eval v k _).trans (by dsimp; rw [hc, shiftParity_xor]; rfl))
    · have hs : complexL.graph.src (le, lb) = .white :=
        hsrc.trans (by change covToLMapV (v, k) = _; simp [covToLMapV, hc]; rfl)
      cases le <;> cases lb <;> simp at hs
      · exact mkLift (.vert true) ((covToL_starTag_eval v k _).trans (by simp [hc]; rfl))
      · exact mkLift (.vert false) ((covToL_starTag_eval v k _).trans (by simp [hc]; rfl))
      · exact mkLift (.inn false) ((covToL_starTag_eval v k _).trans (by simp [hc]; rfl))
      · exact mkLift (.inn true) ((covToL_starTag_eval v k _).trans (by simp [hc]; rfl))
      · exact mkLift (.out (false != shiftParity k false))
          ((covToL_starTag_eval v k _).trans (by dsimp; rw [hc, shiftParity_xor]; rfl))
      · exact mkLift (.out (true != shiftParity k false))
          ((covToL_starTag_eval v k _).trans (by dsimp; rw [hc, shiftParity_xor]; rfl))

private def lCornerEquiv : LFace × Fin 5 ≃ complexL.Corner where
  toFun p := ⟨p.1, p.2⟩; invFun c := (c.1, c.2)
  left_inv := fun ⟨_, _⟩ ↦ rfl; right_inv := fun ⟨_, _⟩ ↦ rfl

private theorem covToL_map_side_corner (c : bsComplex24.Corner) :
    complexL.outgoing (lCornerEquiv (covToLMapF c.1, c.2.cast rfl)) =
      covToLMapE (bsComplex24.outgoing c) := by
  dsimp [lCornerEquiv]
  rw [PolygonalComplex.outgoing_def, PolygonalComplex.outgoing_def]
  exact (covToL_map_side c.1 c.2).symm

private theorem lSide_cBlack_false {lf : LFace} {lk : Fin 5}
    (h : complexL.side lf lk = (.cBlack, false)) : (lf = .A ∧ lk = 1) ∨ (lf = .B ∧ lk = 1) := by
  have h' : (lFaceDarts lf)[lk.1]'(by cases lf <;> exact lk.2) = (.cBlack, false) := h
  cases lf <;> fin_cases lk <;> simp at h' ⊢

private theorem lSide_cWhite_false {lf : LFace} {lk : Fin 5}
    (h : complexL.side lf lk = (.cWhite, false)) : (lf = .C ∧ lk = 1) ∨ (lf = .D ∧ lk = 1) := by
  have h' : (lFaceDarts lf)[lk.1]'(by cases lf <;> exact lk.2) = (.cWhite, false) := h
  cases lf <;> fin_cases lk <;> simp at h' ⊢

private theorem lSide_cBlack_true {lf : LFace} {lk : Fin 5}
    (h : complexL.side lf lk = (.cBlack, true)) :
    (lf = .C ∧ lk = 3) ∨ (lf = .C ∧ lk = 4) ∨ (lf = .D ∧ lk = 3) ∨ (lf = .D ∧ lk = 4) := by
  have h' : (lFaceDarts lf)[lk.1]'(by cases lf <;> exact lk.2) = (.cBlack, true) := h
  cases lf <;> fin_cases lk <;> simp at h' ⊢

private theorem lSide_cWhite_true {lf : LFace} {lk : Fin 5}
    (h : complexL.side lf lk = (.cWhite, true)) :
    (lf = .A ∧ lk = 3) ∨ (lf = .A ∧ lk = 4) ∨ (lf = .B ∧ lk = 3) ∨ (lf = .B ∧ lk = 4) := by
  have h' : (lFaceDarts lf)[lk.1]'(by cases lf <;> exact lk.2) = (.cWhite, true) := h
  cases lf <;> fin_cases lk <;> simp at h' ⊢

private theorem lSide_eq_list (f : LFace) (k : Fin 5) :
    complexL.side f k = (lFaceDarts f)[k.1]'(by cases f <;> exact k.2) := rfl

private theorem lSide_horiz_inj {f₁ f₂ : LFace} {k₁ k₂ : Fin 5}
    (hk₁ : k₁ = ⟨0, by decide⟩ ∨ k₁ = ⟨2, by decide⟩)
    (h : complexL.side f₁ k₁ = complexL.side f₂ k₂) : (f₁, k₁) = (f₂, k₂) := by
  rcases hk₁ with rfl | rfl <;> cases f₁ <;> cases f₂ <;> fin_cases k₂ <;> first | rfl |
    (rw [lSide_eq_list, lSide_eq_list] at h; cases h)

private theorem covToL_dartCornerBijective (d : bsComplex24.graph.E) :
    Function.Bijective (fun c : { c : bsComplex24.Corner // bsComplex24.outgoing c = d } ↦
      (⟨lCornerEquiv (covToLMapF c.1.1, c.1.2.cast rfl), by
        rw [covToL_map_side_corner, c.2]⟩ :
        { c' : complexL.Corner // complexL.outgoing c' = covToLMapE d })) := by
  rcases d with ⟨v, i, fwd⟩ | ⟨e, i⟩
  · let v' : bsTree.V := v
    cases fwd with
    | true =>
        let ψ := fun c : { c : bsComplex24.Corner //
            bsComplex24.outgoing c = bsDartE (.vert v' i true) } ↦
          (⟨lCornerEquiv (covToLMapF c.1.1, c.1.2.cast rfl), by
            rw [covToL_map_side_corner, c.2]⟩ :
            { c' : complexL.Corner //
              complexL.outgoing c' = covToLMapE (bsDartE (.vert v' i true)) })
        have hVal (δ : Bool) : (ψ (bsVertTrueCornerEquiv v' i δ)).1 =
            lCornerEquiv (if bsTreeColor v' then (if shiftParity i δ then .C else .D)
              else (if δ then .B else .A), ⟨1, by decide⟩) := by
          let eo := (bsTreeOutEquiv v').symm δ
          refine congrArg lCornerEquiv (Prod.ext ?_ rfl)
          change (if bsTreeColor (bsTree.src eo.1) then
            (if shiftParity i (bsTreeDelta eo.1) then LFace.C else LFace.D)
            else (if bsTreeDelta eo.1 then LFace.B else LFace.A)) = _
          rw [eo.2.1, bsTreeOutEquiv_symm_delta]
        refine bijective_of_comp_equiv (bsVertTrueCornerEquiv v' i) ψ ⟨?_, ?_⟩
        · intro δ₁ δ₂ hEq
          have h1 := congrArg Prod.fst (lCornerEquiv.injective
            ((hVal δ₁).symm.trans ((congrArg Subtype.val hEq).trans (hVal δ₂))))
          dsimp at h1
          cases hc : bsTreeColor v' <;> rw [hc] at h1
          · cases δ₁ <;> cases δ₂ <;> first | rfl | (simp at h1)
          · refine (shiftParity_eq_iff_delta i δ₁ δ₂).mp ?_
            cases h₁ : shiftParity i δ₁ <;> cases h₂ : shiftParity i δ₂ <;> simp [h₁, h₂] at h1 ⊢
        · rintro ⟨c', hlc⟩
          obtain ⟨⟨lf, lk⟩, rfl⟩ := lCornerEquiv.surjective c'
          cases hc : bsTreeColor v'
          · have hs : complexL.side lf lk = (.cBlack, false) :=
              (PolygonalComplex.outgoing_def complexL _).symm.trans (hlc.trans (by
                change covToLMapE (.vert v' i true) = _; simp [covToLMapE, hc]; rfl))
            rcases lSide_cBlack_false hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨false, Subtype.ext ((hVal false).trans (by simp [hc]))⟩
            · exact ⟨true, Subtype.ext ((hVal true).trans (by simp [hc]))⟩
          · have hs : complexL.side lf lk = (.cWhite, false) :=
              (PolygonalComplex.outgoing_def complexL _).symm.trans (hlc.trans (by
                change covToLMapE (.vert v' i true) = _; simp [covToLMapE, hc]; rfl))
            rcases lSide_cWhite_false hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨true != shiftParity i false, Subtype.ext
                ((hVal _).trans (congrArg lCornerEquiv (Prod.ext
                  (by dsimp; rw [hc, shiftParity_xor]; rfl) rfl)))⟩
            · exact ⟨false != shiftParity i false, Subtype.ext
                ((hVal _).trans (congrArg lCornerEquiv (Prod.ext
                  (by dsimp; rw [hc, shiftParity_xor]; rfl) rfl)))⟩
    | false =>
        let ψ := fun c : { c : bsComplex24.Corner //
            bsComplex24.outgoing c = bsDartE (.vert v' i false) } ↦
          (⟨lCornerEquiv (covToLMapF c.1.1, c.1.2.cast rfl), by
            rw [covToL_map_side_corner, c.2]⟩ :
            { c' : complexL.Corner //
              complexL.outgoing c' = covToLMapE (bsDartE (.vert v' i false)) })
        have hVal (b δ : Bool) : (ψ (bsVertFalseCornerEquiv v' i (b, δ))).1 =
            lCornerEquiv (if !(bsTreeColor v') then
              (if shiftParity (if b then i / 2 else (i - 1) / 2) δ then .C else .D)
              else (if δ then .B else .A),
              if b then ⟨4, by decide⟩ else ⟨3, by decide⟩) := by
          cases b
          · let er := (bsTreeInEquiv v').symm (intMod2Bool (i - 1), δ)
            have hcol : bsTreeColor (bsTree.src (bsTree.rev er.1)) = !(bsTreeColor v') := by
              rw [bsTree.src_rev, bsTreeColor_tgt, er.2.1]
            refine congrArg lCornerEquiv (Prod.ext ?_ rfl)
            change (if bsTreeColor (bsTree.src (bsTree.rev er.1)) then
              (if shiftParity ((i - 1) / 2) (bsTreeDelta (bsTree.rev er.1)) then LFace.C
                else LFace.D)
              else (if bsTreeDelta (bsTree.rev er.1) then LFace.B else LFace.A)) = _
            rw [hcol, bsTreeDelta_rev, bsTreeInEquiv_symm_delta]; rfl
          · let er := (bsTreeInEquiv v').symm (intMod2Bool i, δ)
            have hcol : bsTreeColor (bsTree.src (bsTree.rev er.1)) = !(bsTreeColor v') := by
              rw [bsTree.src_rev, bsTreeColor_tgt, er.2.1]
            refine congrArg lCornerEquiv (Prod.ext ?_ rfl)
            change (if bsTreeColor (bsTree.src (bsTree.rev er.1)) then
              (if shiftParity (i / 2) (bsTreeDelta (bsTree.rev er.1)) then LFace.C else LFace.D)
              else (if bsTreeDelta (bsTree.rev er.1) then LFace.B else LFace.A)) = _
            rw [hcol, bsTreeDelta_rev, bsTreeInEquiv_symm_delta]; rfl
        refine bijective_of_comp_equiv (bsVertFalseCornerEquiv v' i) ψ ⟨?_, ?_⟩
        · rintro ⟨b₁, δ₁⟩ ⟨b₂, δ₂⟩ hEq
          have h1 := lCornerEquiv.injective
            ((hVal b₁ δ₁).symm.trans ((congrArg Subtype.val hEq).trans (hVal b₂ δ₂)))
          have hb : b₁ = b₂ := by
            have hk := congrArg (fun p : LFace × Fin 5 ↦ p.2.1) h1
            cases b₁ <;> cases b₂ <;> simp at hk ⊢
          subst hb
          have hf := congrArg Prod.fst h1; dsimp at hf
          refine Prod.ext rfl ?_
          cases hc : bsTreeColor v' <;> rw [hc] at hf
          · refine (shiftParity_eq_iff_delta (if b₁ then i / 2 else (i - 1) / 2) δ₁ δ₂).mp ?_
            cases h₁ : shiftParity (if b₁ then i / 2 else (i - 1) / 2) δ₁ <;>
              cases h₂ : shiftParity (if b₁ then i / 2 else (i - 1) / 2) δ₂ <;>
              simp [h₁, h₂] at hf ⊢
          · cases δ₁ <;> cases δ₂ <;> first | rfl | (simp at hf)
        · rintro ⟨c', hlc⟩
          have hValT (δ : Bool) : (ψ (bsVertFalseCornerEquiv v' i (true, δ))).1 =
              lCornerEquiv (if !(bsTreeColor v') then (if shiftParity (i / 2) δ then .C else .D)
                else (if δ then .B else .A), ⟨4, by decide⟩) := hVal true δ
          have hValF (δ : Bool) : (ψ (bsVertFalseCornerEquiv v' i (false, δ))).1 =
              lCornerEquiv (if !(bsTreeColor v') then
                (if shiftParity ((i - 1) / 2) δ then .C else .D)
                else (if δ then .B else .A), ⟨3, by decide⟩) := hVal false δ
          obtain ⟨⟨lf, lk⟩, rfl⟩ := lCornerEquiv.surjective c'
          cases hc : bsTreeColor v'
          · have hs : complexL.side lf lk = (.cBlack, true) :=
              (PolygonalComplex.outgoing_def complexL _).symm.trans (hlc.trans (by
                change covToLMapE (.vert v' i false) = _; simp [covToLMapE, hc]; rfl))
            rcases lSide_cBlack_true hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨(false, true != shiftParity ((i - 1) / 2) false), Subtype.ext
                ((hValF _).trans (congrArg lCornerEquiv (Prod.ext
                  (by dsimp; rw [hc, shiftParity_xor]; rfl) rfl)))⟩
            · exact ⟨(true, true != shiftParity (i / 2) false), Subtype.ext
                ((hValT _).trans (congrArg lCornerEquiv (Prod.ext
                  (by dsimp; rw [hc, shiftParity_xor]; rfl) rfl)))⟩
            · exact ⟨(false, false != shiftParity ((i - 1) / 2) false), Subtype.ext
                ((hValF _).trans (congrArg lCornerEquiv (Prod.ext
                  (by dsimp; rw [hc, shiftParity_xor]; rfl) rfl)))⟩
            · exact ⟨(true, false != shiftParity (i / 2) false), Subtype.ext
                ((hValT _).trans (congrArg lCornerEquiv (Prod.ext
                  (by dsimp; rw [hc, shiftParity_xor]; rfl) rfl)))⟩
          · have hs : complexL.side lf lk = (.cWhite, true) :=
              (PolygonalComplex.outgoing_def complexL _).symm.trans (hlc.trans (by
                change covToLMapE (.vert v' i false) = _; simp [covToLMapE, hc]; rfl))
            rcases lSide_cWhite_true hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨(false, false), Subtype.ext ((hValF false).trans (by simp [hc]))⟩
            · exact ⟨(true, false), Subtype.ext ((hValT false).trans (by simp [hc]))⟩
            · exact ⟨(false, true), Subtype.ext ((hValF true).trans (by simp [hc]))⟩
            · exact ⟨(true, true), Subtype.ext ((hValT true).trans (by simp [hc]))⟩
  · let e' : bsTree.E := e
    refine ⟨fun c₁ c₂ _ ↦ (bsHorizCorner_unique c₁).trans (bsHorizCorner_unique c₂).symm,
      fun ⟨c', hlc⟩ ↦ ⟨bsHorizCorner e' i, Subtype.ext ?_⟩⟩
    obtain ⟨⟨lf, lk⟩, rfl⟩ := lCornerEquiv.surjective c'
    let c0 := bsHorizCorner e' i
    let k0 : Fin 5 := c0.1.2.cast rfl
    have h1 : complexL.outgoing (lCornerEquiv (covToLMapF c0.1.1, k0)) =
        covToLMapE (bsDartE (.horiz e' i)) := by
      have hc2 : bsComplex24.outgoing c0.1 = bsDartE (.horiz e' i) := c0.2
      exact (covToL_map_side_corner c0.1).trans (congrArg covToLMapE hc2)
    have h2 : complexL.side (covToLMapF c0.1.1) k0 = complexL.side lf lk :=
      (PolygonalComplex.outgoing_def complexL _).symm.trans
        ((h1.trans hlc.symm).trans (PolygonalComplex.outgoing_def complexL _))
    have hk0 : k0 = ⟨0, by decide⟩ ∨ k0 = ⟨2, by decide⟩ :=
      bsHorizCorner_side_eq_zero_or_two e' i
    exact congrArg lCornerEquiv (lSide_horiz_inj hk0 h2)

/-- The combinatorial covering map $X_{2, 4} \to L$ from Section 4 of `arXiv:2407.06680`. -/
def covToL : PolygonalCoveringMap bsComplex24 complexL where
  mapV := covToLMapV; mapE := covToLMapE; mapF := covToLMapF
  map_src := covToL_map_src; map_rev := covToL_map_rev
  map_sides _ := rfl; map_side f k := covToL_map_side f k
  starBijective := covToL_starBijective
  cornerBijective := PolygonalCoveringMap.cornerBijective_of_dartCornerBijective
    covToLMapV covToLMapE covToLMapF covToL_map_src (fun _ ↦ rfl) covToL_map_side
    covToL_starBijective covToL_dartCornerBijective

/-! ### 3. Repaired Covering Map $X_{2, 4} \to K$ and Refutation of the Literal Rule -/

/-- Repaired horizontal edge label in `KGen`: $e_i \mapsto d$ if $i + \delta(e)$ is even, and
$e_i \mapsto z$ if $i + \delta(e)$ is odd. -/
@[expose] def covToKHorizEdge (e : bsTree.E) (i : ℤ) : KGen :=
  if shiftParity i (bsTreeDelta e) then .z else .d

/-- Dart map for the repaired covering $X_{2, 4} \to K$. -/
@[expose] def covToKMapE : bsComplex24.graph.E → complexK.graph.E
  | .vert _ _ true => Sum.inl .c
  | .vert _ _ false => Sum.inr .c
  | .horiz d i =>
      if bsTreeIsForward d then Sum.inl (covToKHorizEdge d i)
      else Sum.inr (covToKHorizEdge (bsTree.rev d) i)

/-- Face map for the repaired covering $X_{2, 4} \to K$: $D_{e, i} \mapsto \mathrm{face0}$ if
$i + \delta(e)$ is even, $\mathrm{face1}$ if odd. -/
@[expose] def covToKMapF (f : bsComplex24.Face) : complexK.Face :=
  if shiftParity f.2 (bsTreeDelta f.1.1) then KFace.face1 else KFace.face0

private theorem covToK_map_rev (d : bsComplex24.graph.E) :
    covToKMapE (bsComplex24.graph.rev d) = complexK.graph.rev (covToKMapE d) := by
  rcases d with ⟨_, _, fwd⟩ | ⟨e, i⟩
  · cases fwd <;> rfl
  · let e' : bsTree.E := e
    cases hf : bsTreeIsForward e' with
    | true =>
        have hrf : bsTreeIsForward (bsTree.rev e') = false := by rw [bsTreeIsForward_rev, hf]; rfl
        have hrr : covToKHorizEdge (bsTree.rev (bsTree.rev e')) i = covToKHorizEdge e' i := by
          rw [bsTree.rev_rev]
        change (if bsTreeIsForward (bsTree.rev e') then _
          else Sum.inr (covToKHorizEdge (bsTree.rev (bsTree.rev e')) i)) =
          complexK.graph.rev (if bsTreeIsForward e' then Sum.inl (covToKHorizEdge e' i) else _)
        rw [hf, hrf, hrr]; rfl
    | false =>
        have hrf : bsTreeIsForward (bsTree.rev e') = true := by rw [bsTreeIsForward_rev, hf]; rfl
        change (if bsTreeIsForward (bsTree.rev e') then
          Sum.inl (covToKHorizEdge (bsTree.rev e') i) else _) =
          complexK.graph.rev (if bsTreeIsForward e' then _
            else Sum.inr (covToKHorizEdge (bsTree.rev e') i))
        rw [hf, hrf]; rfl

private theorem covToK_map_side (f : bsComplex24.Face) (k : Fin (bsComplex24.sides f)) :
    covToKMapE (bsComplex24.side f k) =
      complexK.side (covToKMapF f) (k.cast (by cases covToKMapF f <;> rfl)) := by
  rcases f with ⟨⟨e, he⟩, i⟩
  have hrf : bsTreeIsForward (bsTree.rev e) = false := by rw [bsTreeIsForward_rev, he]; rfl
  change Fin 5 at k
  have aux (b : Bool) (hb : shiftParity i (bsTreeDelta e) = b) :
      covToKMapE (bsComplex24.side (⟨e, he⟩, i) k) =
        complexK.side (if b then KFace.face1 else KFace.face0) (k.cast (by cases b <;> rfl)) := by
    cases b <;> fin_cases k
    · change (if bsTreeIsForward (bsTree.rev e) then _
        else Sum.inr (covToKHorizEdge (bsTree.rev (bsTree.rev e)) i)) = Sum.inr .d
      rw [hrf, bsTree.rev_rev]; simp [covToKHorizEdge, hb]
    · rfl
    · change (if bsTreeIsForward e then Sum.inl (covToKHorizEdge e (i + 1)) else _) = Sum.inl .z
      rw [he]; simp [covToKHorizEdge, shiftParity_add_one, hb]
    · rfl
    · rfl
    · change (if bsTreeIsForward (bsTree.rev e) then _
        else Sum.inr (covToKHorizEdge (bsTree.rev (bsTree.rev e)) i)) = Sum.inr .z
      rw [hrf, bsTree.rev_rev]; simp [covToKHorizEdge, hb]
    · rfl
    · change (if bsTreeIsForward e then Sum.inl (covToKHorizEdge e (i + 1)) else _) = Sum.inl .d
      rw [he]; simp [covToKHorizEdge, shiftParity_add_one, hb]
    · rfl
    · rfl
  exact aux (shiftParity i (bsTreeDelta e)) rfl

private theorem covToK_starTag_eval (v : bsTree.V) (k : ℤ) (t : BSStarTag) :
    covToKMapE (bsStarEquiv v k t).1 =
      match t with
      | .vert true => Sum.inl .c
      | .vert false => Sum.inr .c
      | .out δ => Sum.inl (if shiftParity k δ then .z else .d)
      | .inn δ => Sum.inr (if shiftParity (k / 2) δ then .z else .d) := by
  cases t with
  | vert fwd => cases fwd <;> rfl
  | out δ =>
      let e := (bsTreeOutEquiv v).symm δ
      change (if bsTreeIsForward e.1 then Sum.inl (covToKHorizEdge e.1 k) else _) = _
      rw [e.2.2]; dsimp; rw [covToKHorizEdge, bsTreeOutEquiv_symm_delta]
  | inn δ =>
      let e := (bsTreeInEquiv v).symm (intMod2Bool k, δ)
      change (if bsTreeIsForward e.1 then _ else Sum.inr (covToKHorizEdge (bsTree.rev e.1) (k / 2)))
        = _
      rw [e.2.2]; dsimp; rw [covToKHorizEdge, bsTreeDelta_rev, bsTreeInEquiv_symm_delta]

private theorem covToK_starBijective (x : bsComplex24.graph.V) :
    Function.Bijective (fun d : { d : bsComplex24.graph.E // bsComplex24.graph.src d = x } ↦
      (⟨covToKMapE d.1, rfl⟩ : { e : complexK.graph.E // complexK.graph.src e = () })) := by
  rcases x with ⟨v, k⟩
  let φ := fun d : { d : bsComplex24.graph.E // bsComplex24.graph.src d = bsVert v k } ↦
    (⟨covToKMapE d.1, rfl⟩ : { e : complexK.graph.E // complexK.graph.src e = () })
  refine bijective_of_comp_equiv (bsStarEquiv v k) φ ⟨fun t₁ t₂ hEq ↦ ?_, fun ⟨ke, _⟩ ↦ ?_⟩
  · have h1 : covToKMapE (bsStarEquiv v k t₁).1 = covToKMapE (bsStarEquiv v k t₂).1 :=
      congrArg Subtype.val hEq
    rw [covToK_starTag_eval v k t₁, covToK_starTag_eval v k t₂] at h1
    cases t₁ with
    | vert f₁ =>
        cases t₂ with
        | vert f₂ => cases f₁ <;> cases f₂ <;> first | rfl | cases h1
        | out δ₂ =>
            cases f₁
            · cases h1
            · cases h : shiftParity k δ₂ <;> (dsimp at h1; rw [h] at h1; cases h1)
        | inn δ₂ =>
            cases f₁
            · cases h : shiftParity (k / 2) δ₂ <;> (dsimp at h1; rw [h] at h1; cases h1)
            · cases h1
    | out δ₁ =>
        cases t₂ with
        | vert f₂ =>
            cases f₂
            · cases h1
            · cases h : shiftParity k δ₁ <;> (dsimp at h1; rw [h] at h1; cases h1)
        | out δ₂ =>
            refine congrArg BSStarTag.out ((shiftParity_eq_iff_delta k δ₁ δ₂).mp ?_)
            cases h₁ : shiftParity k δ₁ <;> cases h₂ : shiftParity k δ₂ <;>
              first | rfl | (dsimp at h1; rw [h₁, h₂] at h1; cases h1)
        | inn δ₂ =>
            cases h₁ : shiftParity k δ₁ <;> cases h₂ : shiftParity (k / 2) δ₂ <;>
              simp [h₁, h₂] at h1
    | inn δ₁ =>
        cases t₂ with
        | vert f₂ =>
            cases f₂
            · cases h : shiftParity (k / 2) δ₁ <;> (dsimp at h1; rw [h] at h1; cases h1)
            · cases h1
        | out δ₂ =>
            cases h₁ : shiftParity (k / 2) δ₁ <;> cases h₂ : shiftParity k δ₂ <;>
              simp [h₁, h₂] at h1
        | inn δ₂ =>
            refine congrArg BSStarTag.inn ((shiftParity_eq_iff_delta (k / 2) δ₁ δ₂).mp ?_)
            cases h₁ : shiftParity (k / 2) δ₁ <;> cases h₂ : shiftParity (k / 2) δ₂ <;>
              first | rfl | (dsimp at h1; rw [h₁, h₂] at h1; cases h1)
  · have mkLift (t : BSStarTag) (ht : covToKMapE (bsStarEquiv v k t).1 = ke) :
        ∃ a, (φ ∘ bsStarEquiv v k) a = ⟨ke, rfl⟩ := ⟨t, Subtype.ext ht⟩
    rcases ke with g | g <;> cases g
    · exact mkLift (.vert true) (covToK_starTag_eval v k (.vert true))
    · exact mkLift (.out (false != shiftParity k false))
        ((covToK_starTag_eval v k _).trans (by dsimp; rw [shiftParity_xor]; rfl))
    · exact mkLift (.out (true != shiftParity k false))
        ((covToK_starTag_eval v k _).trans (by dsimp; rw [shiftParity_xor]; rfl))
    · exact mkLift (.vert false) (covToK_starTag_eval v k (.vert false))
    · exact mkLift (.inn (false != shiftParity (k / 2) false))
        ((covToK_starTag_eval v k _).trans (by dsimp; rw [shiftParity_xor]; rfl))
    · exact mkLift (.inn (true != shiftParity (k / 2) false))
        ((covToK_starTag_eval v k _).trans (by dsimp; rw [shiftParity_xor]; rfl))

private def kCornerEquiv : KFace × Fin 5 ≃ complexK.Corner where
  toFun p := ⟨p.1, p.2.cast (by cases p.1 <;> rfl)⟩
  invFun c := (c.1, c.2.cast (by cases c.1 <;> rfl))
  left_inv := fun ⟨f, _⟩ ↦ by cases f <;> rfl
  right_inv := fun ⟨f, _⟩ ↦ by cases f <;> rfl

private theorem covToK_map_side_corner (c : bsComplex24.Corner) :
    complexK.outgoing (kCornerEquiv (covToKMapF c.1, c.2.cast rfl)) =
      covToKMapE (bsComplex24.outgoing c) := by
  dsimp [kCornerEquiv]
  rw [PolygonalComplex.outgoing_def, PolygonalComplex.outgoing_def]
  exact (covToK_map_side c.1 c.2).symm

private theorem complexK_side_cast_eq_face0 (k : Fin 5) :
    complexK.side KFace.face0 (k.cast (by rfl)) =
      ([.inr .d, .inl .c, .inl .z, .inr .c, .inr .c] : List (KGen ⊕ KGen))[k.1] := rfl

private theorem complexK_side_cast_eq_face1 (k : Fin 5) :
    complexK.side KFace.face1 (k.cast (by rfl)) =
      ([.inr .z, .inl .c, .inl .d, .inr .c, .inr .c] : List (KGen ⊕ KGen))[k.1] := rfl

private theorem kSide_horiz_inj {f₁ f₂ : KFace} {k₁ k₂ : Fin 5}
    (hk₁ : k₁ = ⟨0, by decide⟩ ∨ k₁ = ⟨2, by decide⟩)
    (h : complexK.side f₁ (k₁.cast (by cases f₁ <;> rfl)) =
      complexK.side f₂ (k₂.cast (by cases f₂ <;> rfl))) : (f₁, k₁) = (f₂, k₂) := by
  rcases hk₁ with rfl | rfl <;> cases f₁ <;> cases f₂ <;> fin_cases k₂ <;> first | rfl |
    ((first | rw [complexK_side_cast_eq_face0, complexK_side_cast_eq_face0] at h
            | rw [complexK_side_cast_eq_face0, complexK_side_cast_eq_face1] at h
            | rw [complexK_side_cast_eq_face1, complexK_side_cast_eq_face0] at h
            | rw [complexK_side_cast_eq_face1, complexK_side_cast_eq_face1] at h);
     cases h)

private theorem covToK_dartCornerBijective (d : bsComplex24.graph.E) :
    Function.Bijective (fun c : { c : bsComplex24.Corner // bsComplex24.outgoing c = d } ↦
      (⟨kCornerEquiv (covToKMapF c.1.1, c.1.2.cast rfl), by
        rw [covToK_map_side_corner, c.2]⟩ :
        { c' : complexK.Corner // complexK.outgoing c' = covToKMapE d })) := by
  rcases d with ⟨v, i, fwd⟩ | ⟨e, i⟩
  · let v' : bsTree.V := v
    cases fwd with
    | true =>
        let ψ := fun c : { c : bsComplex24.Corner //
            bsComplex24.outgoing c = bsDartE (.vert v' i true) } ↦
          (⟨kCornerEquiv (covToKMapF c.1.1, c.1.2.cast rfl), by
            rw [covToK_map_side_corner, c.2]⟩ :
            { c' : complexK.Corner //
              complexK.outgoing c' = covToKMapE (bsDartE (.vert v' i true)) })
        have hVal (δ : Bool) : (ψ (bsVertTrueCornerEquiv v' i δ)).1 =
            kCornerEquiv (if shiftParity i δ then .face1 else .face0, ⟨1, by decide⟩) := by
          refine congrArg kCornerEquiv (Prod.ext ?_ rfl)
          let eo := (bsTreeOutEquiv v').symm δ
          change (if shiftParity i (bsTreeDelta eo.1) then KFace.face1 else KFace.face0) = _
          rw [bsTreeOutEquiv_symm_delta]
        refine bijective_of_comp_equiv (bsVertTrueCornerEquiv v' i) ψ ⟨?_, ?_⟩
        · intro δ₁ δ₂ hEq
          have h1 := congrArg Prod.fst (kCornerEquiv.injective
            ((hVal δ₁).symm.trans ((congrArg Subtype.val hEq).trans (hVal δ₂))))
          dsimp at h1
          refine (shiftParity_eq_iff_delta i δ₁ δ₂).mp ?_
          cases h₁ : shiftParity i δ₁ <;> cases h₂ : shiftParity i δ₂ <;> simp [h₁, h₂] at h1 ⊢
        · rintro ⟨c', hkc⟩
          obtain ⟨⟨kf, kk⟩, rfl⟩ := kCornerEquiv.surjective c'
          have hs : complexK.side kf (kk.cast (by cases kf <;> rfl)) = Sum.inl .c :=
            (PolygonalComplex.outgoing_def complexK _).symm.trans hkc
          cases kf
          · fin_cases kk <;> rw [complexK_side_cast_eq_face0] at hs <;> cases hs
            exact ⟨false != shiftParity i false, Subtype.ext ((hVal _).trans
              (congrArg kCornerEquiv (Prod.ext (by dsimp; rw [shiftParity_xor]; rfl) rfl)))⟩
          · fin_cases kk <;> rw [complexK_side_cast_eq_face1] at hs <;> cases hs
            exact ⟨true != shiftParity i false, Subtype.ext ((hVal _).trans
              (congrArg kCornerEquiv (Prod.ext (by dsimp; rw [shiftParity_xor]; rfl) rfl)))⟩
    | false =>
        let ψ := fun c : { c : bsComplex24.Corner //
            bsComplex24.outgoing c = bsDartE (.vert v' i false) } ↦
          (⟨kCornerEquiv (covToKMapF c.1.1, c.1.2.cast rfl), by
            rw [covToK_map_side_corner, c.2]⟩ :
            { c' : complexK.Corner //
              complexK.outgoing c' = covToKMapE (bsDartE (.vert v' i false)) })
        have hVal (b δ : Bool) : (ψ (bsVertFalseCornerEquiv v' i (b, δ))).1 =
            kCornerEquiv (if shiftParity (if b then i / 2 else (i - 1) / 2) δ then .face1
              else .face0, if b then ⟨4, by decide⟩ else ⟨3, by decide⟩) := by
          cases b
          · let er := (bsTreeInEquiv v').symm (intMod2Bool (i - 1), δ)
            refine congrArg kCornerEquiv (Prod.ext ?_ rfl)
            change (if shiftParity ((i - 1) / 2) (bsTreeDelta (bsTree.rev er.1)) then KFace.face1
              else KFace.face0) = _
            rw [bsTreeDelta_rev, bsTreeInEquiv_symm_delta]; rfl
          · let er := (bsTreeInEquiv v').symm (intMod2Bool i, δ)
            refine congrArg kCornerEquiv (Prod.ext ?_ rfl)
            change (if shiftParity (i / 2) (bsTreeDelta (bsTree.rev er.1)) then KFace.face1
              else KFace.face0) = _
            rw [bsTreeDelta_rev, bsTreeInEquiv_symm_delta]; rfl
        refine bijective_of_comp_equiv (bsVertFalseCornerEquiv v' i) ψ ⟨?_, ?_⟩
        · rintro ⟨b₁, δ₁⟩ ⟨b₂, δ₂⟩ hEq
          have h1 := kCornerEquiv.injective
            ((hVal b₁ δ₁).symm.trans ((congrArg Subtype.val hEq).trans (hVal b₂ δ₂)))
          have hb : b₁ = b₂ := by
            have hk := congrArg (fun x : KFace × Fin 5 ↦ x.2.1) h1
            cases b₁ <;> cases b₂ <;> simp at hk ⊢
          subst hb
          have hf := congrArg Prod.fst h1; dsimp at hf
          refine Prod.ext rfl ((shiftParity_eq_iff_delta
            (if b₁ then i / 2 else (i - 1) / 2) δ₁ δ₂).mp ?_)
          cases h₁ : shiftParity (if b₁ then i / 2 else (i - 1) / 2) δ₁ <;>
            cases h₂ : shiftParity (if b₁ then i / 2 else (i - 1) / 2) δ₂ <;>
            simp [h₁, h₂] at hf ⊢
        · rintro ⟨c', hkc⟩
          have hValT (δ : Bool) : (ψ (bsVertFalseCornerEquiv v' i (true, δ))).1 =
              kCornerEquiv (if shiftParity (i / 2) δ then .face1 else .face0, ⟨4, by decide⟩) :=
            hVal true δ
          have hValF (δ : Bool) : (ψ (bsVertFalseCornerEquiv v' i (false, δ))).1 =
              kCornerEquiv (if shiftParity ((i - 1) / 2) δ then .face1 else .face0,
                ⟨3, by decide⟩) := hVal false δ
          obtain ⟨⟨kf, kk⟩, rfl⟩ := kCornerEquiv.surjective c'
          have hs : complexK.side kf (kk.cast (by cases kf <;> rfl)) = Sum.inr .c :=
            (PolygonalComplex.outgoing_def complexK _).symm.trans hkc
          cases kf
          · fin_cases kk <;> rw [complexK_side_cast_eq_face0] at hs <;> cases hs
            · exact ⟨(false, false != shiftParity ((i - 1) / 2) false), Subtype.ext
                ((hValF _).trans (congrArg kCornerEquiv (Prod.ext
                  (by dsimp; rw [shiftParity_xor]; rfl) rfl)))⟩
            · exact ⟨(true, false != shiftParity (i / 2) false), Subtype.ext
                ((hValT _).trans (congrArg kCornerEquiv (Prod.ext
                  (by dsimp; rw [shiftParity_xor]; rfl) rfl)))⟩
          · fin_cases kk <;> rw [complexK_side_cast_eq_face1] at hs <;> cases hs
            · exact ⟨(false, true != shiftParity ((i - 1) / 2) false), Subtype.ext
                ((hValF _).trans (congrArg kCornerEquiv (Prod.ext
                  (by dsimp; rw [shiftParity_xor]; rfl) rfl)))⟩
            · exact ⟨(true, true != shiftParity (i / 2) false), Subtype.ext
                ((hValT _).trans (congrArg kCornerEquiv (Prod.ext
                  (by dsimp; rw [shiftParity_xor]; rfl) rfl)))⟩
  · let e' : bsTree.E := e
    refine ⟨fun c₁ c₂ _ ↦ (bsHorizCorner_unique c₁).trans (bsHorizCorner_unique c₂).symm,
      fun ⟨c', hkc⟩ ↦ ⟨bsHorizCorner e' i, Subtype.ext ?_⟩⟩
    obtain ⟨⟨kf, kk⟩, rfl⟩ := kCornerEquiv.surjective c'
    let c0 := bsHorizCorner e' i
    let k0 : Fin 5 := c0.1.2.cast rfl
    have h1 : complexK.outgoing (kCornerEquiv (covToKMapF c0.1.1, k0)) =
        covToKMapE (bsDartE (.horiz e' i)) := by
      have hc2 : bsComplex24.outgoing c0.1 = bsDartE (.horiz e' i) := c0.2
      exact (covToK_map_side_corner c0.1).trans (congrArg covToKMapE hc2)
    have h2 : complexK.side (covToKMapF c0.1.1) (k0.cast (by cases covToKMapF c0.1.1 <;> rfl)) =
        complexK.side kf (kk.cast (by cases kf <;> rfl)) :=
      (PolygonalComplex.outgoing_def complexK _).symm.trans
        ((h1.trans hkc.symm).trans (PolygonalComplex.outgoing_def complexK _))
    have hk0 : k0 = ⟨0, by decide⟩ ∨ k0 = ⟨2, by decide⟩ :=
      bsHorizCorner_side_eq_zero_or_two e' i
    exact congrArg kCornerEquiv (kSide_horiz_inj hk0 h2)

/-- The repaired combinatorial covering map $X_{2, 4} \to K$, using the parity rule
$e_i \mapsto d$ if $i + \delta(e)$ is even and $e_i \mapsto z$ if $i + \delta(e)$ is odd. -/
def covToK : PolygonalCoveringMap bsComplex24 complexK where
  mapV _ := (); mapE := covToKMapE; mapF := covToKMapF
  map_src _ := rfl; map_rev := covToK_map_rev
  map_sides f := by cases covToKMapF f <;> rfl
  map_side f k := covToK_map_side f k
  starBijective := covToK_starBijective
  cornerBijective := PolygonalCoveringMap.cornerBijective_of_dartCornerBijective
    (fun _ ↦ ()) covToKMapE covToKMapF (fun _ ↦ rfl) (fun f ↦ by cases covToKMapF f <;> rfl)
    covToK_map_side covToK_starBijective covToK_dartCornerBijective

/-- Literal dart map for $X_{2, 4} \to K$ verbatim from Section 4 of `arXiv:2407.06680`:
$\epsilon_{v, i} \mapsto c$, and $e_i \mapsto d$ if $i$ is even and $e_i \mapsto z$ if $i$ is odd
(without the $\delta(e)$ shift). -/
@[expose] def literalEdgeMapToK : bsComplex24.graph.E → complexK.graph.E
  | .vert _ _ true => Sum.inl .c
  | .vert _ _ false => Sum.inr .c
  | .horiz d i =>
      let g : KGen := if i % 2 = 0 then .d else .z
      if bsTreeIsForward d then Sum.inl g else Sum.inr g

private theorem literalEdgeMapToK_starTag_eval (v : bsTree.V) (k : ℤ) (t : BSStarTag) :
    literalEdgeMapToK (bsStarEquiv v (2 * k) t).1 =
      match t with
      | .vert true => Sum.inl KGen.c
      | .vert false => Sum.inr KGen.c
      | .out _ => Sum.inl KGen.d
      | .inn _ => Sum.inr (if k % 2 = 0 then KGen.d else KGen.z) := by
  cases t with
  | vert fwd => cases fwd <;> rfl
  | out δ =>
      let e := (bsTreeOutEquiv v).symm δ
      have hk : (2 * k) % 2 = 0 := by omega
      change (if bsTreeIsForward e.1 then Sum.inl (if (2 * k) % 2 = 0 then KGen.d else KGen.z)
        else _) = _
      rw [e.2.2, hk]; rfl
  | inn δ =>
      let e := (bsTreeInEquiv v).symm (intMod2Bool (2 * k), δ)
      have hk2 : (2 * k) / 2 = k := by omega
      change (if bsTreeIsForward e.1 then _ else
        Sum.inr (if ((2 * k) / 2) % 2 = 0 then KGen.d else KGen.z)) = _
      rw [e.2.2, hk2]; rfl

/-- At every vertex `(v, 2 * k)` of `bsComplex24`, `literalEdgeMapToK` fails to be injective on the
outgoing star: both distinct forward horizontal edges at `(v, 2 * k)` map to `Sum.inl KGen.d`. -/
theorem literalEdgeMapToK_not_star_injective (v : bsTree.V) (k : ℤ) :
    ¬ Function.Injective
      (fun d : { d : bsComplex24.graph.E // bsComplex24.graph.src d = (v, 2 * k) } ↦
        (⟨literalEdgeMapToK d.1, rfl⟩ :
          { e : complexK.graph.E // complexK.graph.src e = () })) := by
  intro hinj
  let d0 := bsStarEquiv v (2 * k) (.out false)
  let d1 := bsStarEquiv v (2 * k) (.out true)
  have hne : d0 ≠ d1 := fun h ↦ by cases (bsStarEquiv v (2 * k)).injective h
  exact hne (hinj (Subtype.ext ((literalEdgeMapToK_starTag_eval v k (.out false)).trans
    (literalEdgeMapToK_starTag_eval v k (.out true)).symm)))

/-- At every vertex `(v, 2 * k)` of `bsComplex24`, `literalEdgeMapToK` fails to be surjective on
the outgoing star: no dart starting at `(v, 2 * k)` maps to `Sum.inl KGen.z`. -/
theorem literalEdgeMapToK_not_star_surjective (v : bsTree.V) (k : ℤ) :
    ¬ Function.Surjective
      (fun d : { d : bsComplex24.graph.E // bsComplex24.graph.src d = (v, 2 * k) } ↦
        (⟨literalEdgeMapToK d.1, rfl⟩ :
          { e : complexK.graph.E // complexK.graph.src e = () })) := by
  intro hsurj
  obtain ⟨d, hEq⟩ := hsurj ⟨Sum.inl KGen.z, rfl⟩
  obtain ⟨t, rfl⟩ := (bsStarEquiv v (2 * k)).surjective d
  have hmap : literalEdgeMapToK (bsStarEquiv v (2 * k) t).1 = Sum.inl KGen.z :=
    congrArg Subtype.val hEq
  have hm := (literalEdgeMapToK_starTag_eval v k t).symm.trans hmap
  cases t with
  | vert fwd => cases fwd <;> cases hm
  | out _ => cases hm
  | inn _ => cases hm

end Papers.arxiv_2407_06680

