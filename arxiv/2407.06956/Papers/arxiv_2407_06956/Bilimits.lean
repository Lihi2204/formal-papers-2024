module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, Martín Hötzel Escardó,
   "Continuous and algebraic domains in univalent foundations", arXiv:2407.06956v5,
   https://arxiv.org/abs/2407.06956, DOI: https://doi.org/10.1016/j.jpaa.2025.108072. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06956.BasicDomainTheory

/-!
# Bilimits of Dcpos (Section 3.6)

Formalization of directed bilimits of dcpos via embedding-projection pairs from Section 3.6 of
Tom de Jong and Martín Hötzel Escardó, *Continuous and algebraic domains in univalent foundations*
(`submission.tex`, lines 1373–1665).

## Main declarations

- **Deflations and embedding-projection pairs** (Sec. 3.6): `IsDeflation`, `EPPair`
  (Definition 3.30), `EPPair.id`, `EPPair.comp`, `EPPair.exp`.
- **Directed ep-diagrams and bilimit dcpo** (Sec. 3.6): `Preorder.LeWitness`,
  `IsDirectedIndexPreorder`, `DirectedEPDiagram` (Eq. (1),
  Eq. (2)), `BilimitElem`, `bilimitPoset`, `bilimitDCPO` (Definition 3.31),
  `pointedBilimitDCPO`, `locallySmallBilimit` (Proposition 3.42).
- **Canonical projections, embeddings, and universal properties** (Sec. 3.6): `bilimitProj`
  (Definition 3.34), `BilimitUpperBound`, `bilimitKappa` (Definition 3.35),
  `bilimitKappa_isConst` (Lemma 3.36), `bilimitRho`, `bilimitRho_eq`
  (Eq. (3)), `bilimitEmb` (Definition 3.38), `bilimitEPPair`
  (Theorem 3.39), `bilimit_sigma_eq_sup` (Lemma 3.41),
  `bilimit_isLimit`, `bilimit_isColimit` (Theorem 3.40).
- **Exponential helpers**: `dcpoExp_coord_isDirected`, `dcpoExp_sup_apply`,
  `dcpoExp_isSup_of_coord`, `EPPair.exp`.

## Source correspondence

- Section 3.6 (ll. 1373–1665): `IsDeflation`,
  Definition 3.30 -> `EPPair`, `EPPair.id`, `EPPair.comp`,
  Eq. (1) / Eq. (2) -> `DirectedEPDiagram`,
  Definition 3.31 -> `BilimitElem` / `bilimitDCPO`, Definition 3.34 -> `bilimitProj`,
  Definition 3.35 -> `bilimitKappa`, Lemma 3.36 -> `bilimitKappa_isConst`,
  Eq. (3) -> `bilimitRho` / `bilimitRho_eq`, Definition 3.38 -> `bilimitEmb`,
  Theorem 3.39 -> `bilimitEPPair`, Theorem 3.40 -> `bilimit_isLimit` /
  `bilimit_isColimit`, Lemma 3.41 -> `bilimit_sigma_eq_sup`,
  Proposition 3.42 -> `locallySmallBilimit`.
-/

namespace Papers.arxiv_2407_06956

public section

universe v u t u' t' u'' t'' u''' t''' w

/-! ### Deflations and embedding-projection pairs (Sec. 3.6, ll. 1393–1403) -/

/-- A Scott continuous endofunction `f : D → D` is a deflation if `f(x) ≤ x` for all `x : D`. -/
@[expose]
def IsDeflation {D : DCPO.{v, u, t}} (f : ScottContinuousHom D D) : Prop :=
  ∀ x : D.carrier, D.Le (f.toFun x) x

/-- Definition 3.30 (Sec. 3.6, l. 1397):
An embedding-projection pair from `D` to `E` consists of Scott continuous maps `ε : D → E`
and `π : E → D` such that `π ∘ ε = id` and `ε ∘ π` is a deflation. -/
structure EPPair (D : DCPO.{v, u, t}) (E : DCPO.{v, u', t'}) :
    Type (max (v + 1) u t u' t') where
  /-- Embedding Scott continuous map `ε : D → E`. -/
  embedding : ScottContinuousHom D E
  /-- Projection Scott continuous map `π : E → D`. -/
  projection : ScottContinuousHom E D
  /-- Section identity `π (ε x) = x` for every `x : D`. -/
  sectionSpec : ∀ x : D.carrier, PLift (projection.toFun (embedding.toFun x) = x)
  /-- Deflation property `ε (π y) ≤ y` for every `y : E`. -/
  deflationSpec : PLift (IsDeflation (embedding.comp projection))

@[simp] theorem EPPair.section_eq {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (ep : EPPair D E) (x : D.carrier) :
    ep.projection.toFun (ep.embedding.toFun x) = x :=
  (ep.sectionSpec x).down

theorem EPPair.deflation {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (ep : EPPair D E) : IsDeflation (ep.embedding.comp ep.projection) :=
  ep.deflationSpec.down

theorem EPPair.emb_proj_le {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (ep : EPPair D E) (y : E.carrier) :
    E.Le (ep.embedding.toFun (ep.projection.toFun y)) y :=
  ep.deflation y

/-- Forget an `EPPair` to its underlying `ContinuousRetract`. -/
@[expose]
def EPPair.toContinuousRetract {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (ep : EPPair D E) : ContinuousRetract D E where
  sectionHom := ep.embedding
  retractionHom := ep.projection
  retractSpec := ep.sectionSpec

theorem EPPair.emb_le_iff {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (ep : EPPair D E) {x₁ x₂ : D.carrier} :
    E.Le (ep.embedding.toFun x₁) (ep.embedding.toFun x₂) ↔ D.Le x₁ x₂ := by
  constructor
  · intro h
    have hp := ep.projection.monotone h
    rwa [ep.section_eq x₁, ep.section_eq x₂] at hp
  · intro h
    exact ep.embedding.monotone h

theorem EPPair.emb_injective {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (ep : EPPair D E) {x₁ x₂ : D.carrier}
    (h : ep.embedding.toFun x₁ = ep.embedding.toFun x₂) : x₁ = x₂ := by
  have := congrArg ep.projection.toFun h
  rwa [ep.section_eq x₁, ep.section_eq x₂] at this

@[ext]
theorem EPPair.ext {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {ep₁ ep₂ : EPPair D E}
    (he : ep₁.embedding = ep₂.embedding) (hp : ep₁.projection = ep₂.projection) :
    ep₁ = ep₂ := by
  rcases ep₁ with ⟨e₁, p₁, hs₁, hd₁⟩
  rcases ep₂ with ⟨e₂, p₂, hs₂, hd₂⟩
  dsimp at he hp
  subst he hp
  have hs : hs₁ = hs₂ := funext fun _ ↦ Subsingleton.elim _ _
  have hd : hd₁ = hd₂ := Subsingleton.elim _ _
  subst hs hd
  rfl

/-- Identity embedding-projection pair on a `v`-dcpo `D`. -/
@[expose]
def EPPair.id (D : DCPO.{v, u, t}) : EPPair D D where
  embedding := ScottContinuousHom.id D
  projection := ScottContinuousHom.id D
  sectionSpec _ := PLift.up rfl
  deflationSpec := PLift.up (fun x ↦ D.le_refl x)

@[simp] theorem EPPair.id_embedding (D : DCPO.{v, u, t}) :
    (EPPair.id D).embedding = ScottContinuousHom.id D := rfl

@[simp] theorem EPPair.id_projection (D : DCPO.{v, u, t}) :
    (EPPair.id D).projection = ScottContinuousHom.id D := rfl

/-- Composition of embedding-projection pairs `(ε₂ ∘ ε₁, π₁ ∘ π₂)`. -/
@[expose]
def EPPair.comp {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} {F : DCPO.{v, u'', t''}}
    (ep₂ : EPPair E F) (ep₁ : EPPair D E) : EPPair D F where
  embedding := ep₂.embedding.comp ep₁.embedding
  projection := ep₁.projection.comp ep₂.projection
  sectionSpec x := PLift.up (by
    dsimp only [ScottContinuousHom.comp_apply]
    rw [ep₂.section_eq, ep₁.section_eq])
  deflationSpec := PLift.up (fun z ↦ by
    dsimp only [ScottContinuousHom.comp_apply]
    exact F.le_trans (ep₂.embedding.monotone (ep₁.emb_proj_le (ep₂.projection.toFun z)))
      (ep₂.emb_proj_le z))

@[simp] theorem EPPair.comp_embedding {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {F : DCPO.{v, u'', t''}} (ep₂ : EPPair E F) (ep₁ : EPPair D E) :
    (ep₂.comp ep₁).embedding = ep₂.embedding.comp ep₁.embedding := rfl

@[simp] theorem EPPair.comp_projection {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {F : DCPO.{v, u'', t''}} (ep₂ : EPPair E F) (ep₁ : EPPair D E) :
    (ep₂.comp ep₁).projection = ep₁.projection.comp ep₂.projection := rfl

theorem EPPair.comp_assoc {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {F : DCPO.{v, u'', t''}} {G : DCPO.{v, u''', t'''}}
    (ep₃ : EPPair F G) (ep₂ : EPPair E F) (ep₁ : EPPair D E) :
    (ep₃.comp ep₂).comp ep₁ = ep₃.comp (ep₂.comp ep₁) := by
  ext x <;> rfl

theorem EPPair.comp_id {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (ep : EPPair D E) : ep.comp (EPPair.id D) = ep := by
  rcases ep with ⟨_, _, _, _⟩
  ext x <;> rfl

theorem EPPair.id_comp {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (ep : EPPair D E) : (EPPair.id E).comp ep = ep := by
  rcases ep with ⟨_, _, _, _⟩
  ext x <;> rfl

theorem EPPair.projection_strict {D : PointedDCPO.{v, u, t}} {E : PointedDCPO.{v, u', t'}}
    (ep : EPPair D.toDCPO E.toDCPO) : IsStrict ep.projection := by
  have h1 : E.toDCPO.Le (ep.embedding.toFun (ep.projection.toFun E.bot))
      (ep.embedding.toFun D.bot) :=
    E.toDCPO.le_trans (ep.emb_proj_le E.bot) (E.bot_le _)
  have h2 := ep.projection.monotone h1
  rw [ep.section_eq, ep.section_eq] at h2
  exact D.toDCPO.le_antisymm h2 (D.bot_le _)

theorem EPPair.embedding_strict {D : PointedDCPO.{v, u, t}} {E : PointedDCPO.{v, u', t'}}
    (ep : EPPair D.toDCPO E.toDCPO) : IsStrict ep.embedding := by
  have h1 : D.toDCPO.Le D.bot (ep.projection.toFun E.bot) := D.bot_le _
  have h2 := ep.embedding.monotone h1
  exact E.toDCPO.le_antisymm (E.toDCPO.le_trans h2 (ep.emb_proj_le E.bot)) (E.bot_le _)

/-! ### Directed diagrams of dcpos with embedding-projection pairs (Sec. 3.6, ll. 1405–1425) -/

/-- Witness type `(P.le x y).Witness` in universe `w` for a `Preorder`. -/
abbrev Preorder.LeWitness (P : Preorder.{v, w}) (x y : P.carrier) : Type w :=
  (P.le x y).Witness

theorem Preorder.leWitness_isProp (P : Preorder.{v, w}) (x y : P.carrier) :
    IsProp (P.LeWitness x y) :=
  Omega.Witness.isProp (P.le x y)

@[simp] theorem Preorder.le_iff_witness (P : Preorder.{v, w}) {x y : P.carrier} :
    P.Le x y ↔ Nonempty (P.LeWitness x y) :=
  ⟨fun h ↦ ⟨Omega.witnessOfHolds h⟩, fun ⟨w⟩ ↦ Omega.holdsOfWitness w⟩

/-- A preorder `(I, ⊑)` is directed if `I` is inhabited and semidirected. -/
@[expose]
def IsDirectedIndexPreorder (I : Preorder.{v, w}) : Prop :=
  Nonempty I.carrier ∧ ∀ i j : I.carrier, ∃ k : I.carrier, I.Le i k ∧ I.Le j k

/-- Constructive truncated directedness of an index preorder `I`. -/
@[expose]
def IsDirectedIndexPreorderTrunc (I : Preorder.{v, w}) : Type (max v w) :=
  PropTrunc I.carrier ×
    ((i j : I.carrier) → ExistsTrunc I.carrier (fun k ↦ I.LeWitness i k × I.LeWitness j k))

/-- Extract `Prop`-valued `IsDirectedIndexPreorder` from `IsDirectedIndexPreorderTrunc`. -/
theorem isDirectedIndexPreorder_of_trunc {I : Preorder.{v, w}}
    (h : IsDirectedIndexPreorderTrunc I) : IsDirectedIndexPreorder I :=
  ⟨PropTrunc.rec (fun i ↦ ⟨i⟩) h.1,
   fun i j ↦ ExistsTrunc.rec (fun k ⟨hik, hjk⟩ ↦
     ⟨k, Omega.holdsOfWitness hik, Omega.holdsOfWitness hjk⟩) (h.2 i j)⟩

/-- Directed diagram of `v`-dcpos and embedding-projection pairs satisfying
Eq. (1) and Eq. (2) (Sec. 3.6, ll. 1408–1425). -/
structure DirectedEPDiagram.{bv, bu, bt, bw} :
    Type (max (bv + 1) (bu + 1) (bt + 1) (bw + 1)) where
  /-- Directed index preorder `I`. -/
  I : Preorder.{bv, bw}
  /-- Constructive witness that `I` is inhabited and semidirected. -/
  directedTrunc : IsDirectedIndexPreorderTrunc I
  /-- Family of `bv`-dcpos `D_i` indexed by `I`. -/
  D : I.carrier → DCPO.{bv, bu, bt}
  /-- Transition embedding-projection pairs `(ε_{i, j}, π_{i, j})` for `i ⊑ j`. -/
  ep : ∀ {i j : I.carrier}, I.LeWitness i j → EPPair (D i) (D j)
  /-- Identity coherence `ep hii = EPPair.id (D i)`. -/
  epId : ∀ {i : I.carrier} (hii : I.LeWitness i i),
    PLift (ep hii = EPPair.id (D i))
  /-- Composition coherence `ep hik = (ep hjk).comp (ep hij)`. -/
  epComp : ∀ {i j k : I.carrier} (hij : I.LeWitness i j) (hjk : I.LeWitness j k)
    (hik : I.LeWitness i k),
    PLift (ep hik = (ep hjk).comp (ep hij))

/-- `PLift (IsDirectedIndexPreorder diagram.I)` derived from `diagram.directedTrunc`. -/
@[expose]
def DirectedEPDiagram.directed (diagram : DirectedEPDiagram.{v, u, t, w}) :
    PLift (IsDirectedIndexPreorder diagram.I) :=
  PLift.up (isDirectedIndexPreorder_of_trunc diagram.directedTrunc)

/-- Extract the `EPPair` associated to a `Prop`-valued order relation `i ⊑ j`. -/
@[expose]
def DirectedEPDiagram.epOfLe (diagram : DirectedEPDiagram.{v, u, t, w})
    {i j : diagram.I.carrier} (hij : diagram.I.Le i j) :
    EPPair (diagram.D i) (diagram.D j) :=
  diagram.ep (Omega.witnessOfHolds hij)

/-- Embedding map `ε_{i, j} : D_i → D_j` for `i ⊑ j` in a `DirectedEPDiagram`. -/
@[expose]
def DirectedEPDiagram.emb (diagram : DirectedEPDiagram.{v, u, t, w})
    {i j : diagram.I.carrier} (hij : diagram.I.Le i j) :
    ScottContinuousHom (diagram.D i) (diagram.D j) :=
  (diagram.epOfLe hij).embedding

/-- Projection map `π_{i, j} : D_j → D_i` for `i ⊑ j` in a `DirectedEPDiagram`. -/
@[expose]
def DirectedEPDiagram.proj (diagram : DirectedEPDiagram.{v, u, t, w})
    {i j : diagram.I.carrier} (hij : diagram.I.Le i j) :
    ScottContinuousHom (diagram.D j) (diagram.D i) :=
  (diagram.epOfLe hij).projection

theorem DirectedEPDiagram.ep_irrel (diagram : DirectedEPDiagram.{v, u, t, w})
    {i j : diagram.I.carrier} (h₁ h₂ : diagram.I.LeWitness i j) :
    diagram.ep h₁ = diagram.ep h₂ := by
  have h : h₁ = h₂ := diagram.I.leWitness_isProp i j h₁ h₂
  subst h
  rfl

theorem DirectedEPDiagram.epOfLe_id (diagram : DirectedEPDiagram.{v, u, t, w})
    (i : diagram.I.carrier) (hii : diagram.I.Le i i) :
    diagram.epOfLe hii = EPPair.id (diagram.D i) :=
  (diagram.epId (Omega.witnessOfHolds hii)).down

theorem DirectedEPDiagram.epOfLe_comp (diagram : DirectedEPDiagram.{v, u, t, w})
    {i j k : diagram.I.carrier} (hij : diagram.I.Le i j) (hjk : diagram.I.Le j k)
    (hik : diagram.I.Le i k) :
    diagram.epOfLe hik = (diagram.epOfLe hjk).comp (diagram.epOfLe hij) :=
  (diagram.epComp (Omega.witnessOfHolds hij) (Omega.witnessOfHolds hjk)
    (Omega.witnessOfHolds hik)).down

theorem DirectedEPDiagram.emb_id (diagram : DirectedEPDiagram.{v, u, t, w})
    (i : diagram.I.carrier) (hii : diagram.I.Le i i) :
    diagram.emb hii = ScottContinuousHom.id (diagram.D i) := by
  dsimp only [DirectedEPDiagram.emb]
  rw [diagram.epOfLe_id i hii]
  rfl

theorem DirectedEPDiagram.proj_id (diagram : DirectedEPDiagram.{v, u, t, w})
    (i : diagram.I.carrier) (hii : diagram.I.Le i i) :
    diagram.proj hii = ScottContinuousHom.id (diagram.D i) := by
  dsimp only [DirectedEPDiagram.proj]
  rw [diagram.epOfLe_id i hii]
  rfl

theorem DirectedEPDiagram.emb_comp (diagram : DirectedEPDiagram.{v, u, t, w})
    {i j k : diagram.I.carrier} (hij : diagram.I.Le i j) (hjk : diagram.I.Le j k)
    (hik : diagram.I.Le i k) :
    diagram.emb hik = (diagram.emb hjk).comp (diagram.emb hij) := by
  dsimp only [DirectedEPDiagram.emb]
  rw [diagram.epOfLe_comp hij hjk hik]
  rfl

theorem DirectedEPDiagram.proj_comp (diagram : DirectedEPDiagram.{v, u, t, w})
    {i j k : diagram.I.carrier} (hij : diagram.I.Le i j) (hjk : diagram.I.Le j k)
    (hik : diagram.I.Le i k) :
    diagram.proj hik = (diagram.proj hij).comp (diagram.proj hjk) := by
  dsimp only [DirectedEPDiagram.proj]
  rw [diagram.epOfLe_comp hij hjk hik]
  rfl

/-! ### Bilimit dcpo `D_∞` (Sec. 3.6, ll. 1444–1482, 1649–1664) -/

/-- Elements of the bilimit Definition 3.31 (Sec. 3.6, l. 1444): compatible families
`σ : Π_{i : I} D_i` satisfying `π_{i, j} (σ_j) = σ_i` for all `i ⊑ j`. -/
structure BilimitElem (diagram : DirectedEPDiagram.{v, u, t, w}) : Type (max u v w) where
  /-- Component `σ_i : D_i` at stage `i`. -/
  val : (i : diagram.I.carrier) → (diagram.D i).carrier
  /-- Projection compatibility `π_{i, j}(σ_j) = σ_i` for `i ⊑ j`. -/
  compat : (i j : diagram.I.carrier) → (hij : diagram.I.LeWitness i j) →
    PLift ((diagram.ep hij).projection.toFun (val j) = val i)

@[ext]
theorem BilimitElem.ext {diagram : DirectedEPDiagram.{v, u, t, w}}
    {σ τ : BilimitElem diagram} (h : ∀ i : diagram.I.carrier, σ.val i = τ.val i) :
    σ = τ := by
  rcases σ with ⟨v₁, c₁⟩
  rcases τ with ⟨v₂, c₂⟩
  dsimp at h
  obtain rfl : v₁ = v₂ := funext h
  have hc : c₁ = c₂ :=
    funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ Subsingleton.elim _ _
  subst hc
  rfl

theorem BilimitElem.proj_eq {diagram : DirectedEPDiagram.{v, u, t, w}}
    (σ : BilimitElem diagram) {i j : diagram.I.carrier} (hij : diagram.I.Le i j) :
    (diagram.proj hij).toFun (σ.val j) = σ.val i :=
  (σ.compat i j (Omega.witnessOfHolds hij)).down

/-- Underlying poset of the bilimit `D_∞` ordered coordinatewise. -/
@[expose]
def bilimitPoset (diagram : DirectedEPDiagram.{v, u, t, w}) :
    Poset.{max u v w, max u t} where
  toPreorder :=
    { carrier := BilimitElem diagram
      le := fun σ τ ↦
        Omega.ofProp.{max u t} (∀ i : diagram.I.carrier, (diagram.D i).Le (σ.val i) (τ.val i))
      leRefl := fun σ ↦ Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr fun i ↦
        (diagram.D i).le_refl (σ.val i))
      leTrans := fun _ _ _ h₁ h₂ ↦ Omega.witnessOfHolds ((Omega.holds_ofProp _).mpr fun i ↦
        (diagram.D i).le_trans
          (((Omega.holds_ofProp _).mp (Omega.holdsOfWitness h₁)) i)
          (((Omega.holds_ofProp _).mp (Omega.holdsOfWitness h₂)) i)) }
  leAntisymm := fun _ _ h₁ h₂ ↦ PLift.up (BilimitElem.ext fun i ↦
    (diagram.D i).le_antisymm
      (((Omega.holds_ofProp _).mp (Omega.holdsOfWitness h₁)) i)
      (((Omega.holds_ofProp _).mp (Omega.holdsOfWitness h₂)) i))

theorem bilimitPoset_coord_isDirected (diagram : DirectedEPDiagram.{v, u, t, w})
    {J : Type v} (α : J → (bilimitPoset diagram).carrier)
    (hdir : IsDirected (bilimitPoset diagram) α) (i : diagram.I.carrier) :
    IsDirected (diagram.D i).toPoset (fun a ↦ (α a).val i) := by
  rw [isDirected_iff] at hdir ⊢
  refine ⟨hdir.1, fun a b ↦ ?_⟩
  rcases hdir.2 a b with ⟨c, hac, hbc⟩
  exact ⟨c, ((Omega.holds_ofProp _).mp hac) i, ((Omega.holds_ofProp _).mp hbc) i⟩

/-- Bilimit `v`-dcpo `D_∞` (Definition 3.31 and Lemma ll. 1467–1470):
directed completeness holds coordinatewise, with carrier in `max u v w` and order in `max u t`. -/
@[expose]
def bilimitDCPO (diagram : DirectedEPDiagram.{v, u, t, w}) :
    DCPO.{v, max u v w, max u t} where
  toPoset := bilimitPoset diagram
  dirSup := fun _ α hdir ↦
    let hd : ∀ i : diagram.I.carrier,
        IsDirected (diagram.D i).toPoset (fun a ↦ (α a).val i) :=
      bilimitPoset_coord_isDirected diagram α hdir.down
    { val := fun i ↦ (diagram.D i).sup (fun a ↦ (α a).val i) (hd i)
      compat := fun i j hij ↦ PLift.up (by
        have hsc := (diagram.ep hij).projection.continuous (fun a ↦ (α a).val j) (hd j)
        have heq_fn : (diagram.ep hij).projection.toFun ∘ (fun a ↦ (α a).val j) =
            (fun a ↦ (α a).val i) :=
          funext fun a ↦ ((α a).compat i j hij).down
        rw [heq_fn] at hsc
        exact isSupremum_unique (diagram.D i).toPoset hsc ((diagram.D i).isSup_sup _ (hd i))) }
  isSupDirSup := fun _ α hdir ↦ PLift.up (by
    let hd : ∀ i : diagram.I.carrier,
        IsDirected (diagram.D i).toPoset (fun a ↦ (α a).val i) :=
      bilimitPoset_coord_isDirected diagram α hdir.down
    refine ⟨fun a ↦ (Omega.holds_ofProp _).mpr fun i ↦
        (diagram.D i).le_sup (fun b ↦ (α b).val i) (hd i) a,
      fun τ hτ ↦ (Omega.holds_ofProp _).mpr fun i ↦
        (diagram.D i).sup_le (hd i) fun a ↦ ((Omega.holds_ofProp _).mp (hτ a)) i⟩)

theorem bilimitDCPO_le_iff {diagram : DirectedEPDiagram.{v, u, t, w}}
    (σ τ : (bilimitDCPO diagram).carrier) :
    (bilimitDCPO diagram).Le σ τ ↔
      ∀ i : diagram.I.carrier, (diagram.D i).Le (σ.val i) (τ.val i) :=
  Omega.holds_ofProp _

theorem bilimitDCPO_coord_isDirected (diagram : DirectedEPDiagram.{v, u, t, w})
    {J : Type v} (α : J → (bilimitDCPO diagram).carrier)
    (hdir : IsDirected (bilimitDCPO diagram).toPoset α) (i : diagram.I.carrier) :
    IsDirected (diagram.D i).toPoset (fun a ↦ (α a).val i) := by
  rw [isDirected_iff] at hdir ⊢
  refine ⟨hdir.1, fun a b ↦ ?_⟩
  rcases hdir.2 a b with ⟨c, hac, hbc⟩
  exact ⟨c, (bilimitDCPO_le_iff _ _).mp hac i, (bilimitDCPO_le_iff _ _).mp hbc i⟩

@[simp] theorem bilimitDCPO_sup_val {diagram : DirectedEPDiagram.{v, u, t, w}}
    {J : Type v} (α : J → (bilimitDCPO diagram).carrier)
    (hdir : IsDirected (bilimitDCPO diagram).toPoset α) (i : diagram.I.carrier) :
    ((bilimitDCPO diagram).sup α hdir).val i =
      (diagram.D i).sup (fun a ↦ (α a).val i) (bilimitDCPO_coord_isDirected diagram α hdir i) :=
  rfl

theorem bilimitDCPO_isSup_of_coord {diagram : DirectedEPDiagram.{v, u, t, w}}
    {J : Type*} (α : J → (bilimitDCPO diagram).carrier)
    (σ : (bilimitDCPO diagram).carrier)
    (hcoord : ∀ i : diagram.I.carrier,
      IsSupremum (diagram.D i).toPoset (fun a ↦ (α a).val i) (σ.val i)) :
    IsSupremum (bilimitDCPO diagram).toPoset α σ :=
  ⟨fun a ↦ (bilimitDCPO_le_iff _ _).mpr fun i ↦ (hcoord i).1 a,
   fun τ hτ ↦ (bilimitDCPO_le_iff _ _).mpr fun i ↦
     (hcoord i).2 (τ.val i) fun a ↦ (bilimitDCPO_le_iff _ _).mp (hτ a) i⟩

theorem bilimitDCPO_isSup_iff {diagram : DirectedEPDiagram.{v, u, t, w}}
    {J : Type v} {α : J → (bilimitDCPO diagram).carrier}
    (hdir : IsDirected (bilimitDCPO diagram).toPoset α)
    (σ : (bilimitDCPO diagram).carrier) :
    IsSupremum (bilimitDCPO diagram).toPoset α σ ↔
      ∀ i : diagram.I.carrier,
        IsSupremum (diagram.D i).toPoset (fun a ↦ (α a).val i) (σ.val i) := by
  constructor
  · intro hsup i
    have heq : σ = (bilimitDCPO diagram).sup α hdir :=
      isSupremum_unique (bilimitDCPO diagram).toPoset hsup ((bilimitDCPO diagram).isSup_sup α hdir)
    rw [heq, bilimitDCPO_sup_val]
    exact (diagram.D i).isSup_sup _ (bilimitDCPO_coord_isDirected diagram α hdir i)
  · exact bilimitDCPO_isSup_of_coord α σ

/-- Proposition 3.42 (Sec. 3.6, l. 1649):
the bilimit of locally small dcpos is locally small. -/
@[expose]
def locallySmallBilimit (diagram : DirectedEPDiagram.{v, u, t, w})
    (hloc : ∀ i : diagram.I.carrier, LocalSmall.{v, u, t} (diagram.D i)) :
    LocalSmall.{v, max u v w, max u t} (bilimitDCPO diagram) :=
  fun σ τ ↦
    ⟨(i : diagram.I.carrier) → (hloc i (σ.val i) (τ.val i)).1,
     { toFun := fun f ↦ Omega.witnessOfHolds ((bilimitDCPO_le_iff σ τ).mpr fun i ↦
         Omega.holdsOfWitness ((hloc i (σ.val i) (τ.val i)).2 (f i)))
       invFun := fun w i ↦
         (hloc i (σ.val i) (τ.val i)).2.symm
           (Omega.witnessOfHolds ((bilimitDCPO_le_iff σ τ).mp (Omega.holdsOfWitness w) i))
       left_inv := fun _ ↦ funext fun i ↦
         isProp_equiv_left (hloc i (σ.val i) (τ.val i)).2
           ((diagram.D i).toPoset.leWitness_isProp _ _) _ _
       right_inv := fun _ ↦ (bilimitDCPO diagram).toPoset.leWitness_isProp _ _ _ _ }⟩

/-- Pointed bilimit `PointedDCPO` when every `D_i` has a least element `bot i`. -/
@[expose]
def pointedBilimitDCPO (diagram : DirectedEPDiagram.{v, u, t, w})
    (bot : ∀ i : diagram.I.carrier, (diagram.D i).carrier)
    (botLe : ∀ (i : diagram.I.carrier) (x : (diagram.D i).carrier), (diagram.D i).Le (bot i) x) :
    PointedDCPO.{v, max u v w, max u t} where
  toDCPO := bilimitDCPO diagram
  bot :=
    { val := bot
      compat := fun i j hij ↦ PLift.up (by
        have h1 : (diagram.D j).Le
            ((diagram.ep hij).embedding.toFun ((diagram.ep hij).projection.toFun (bot j)))
            ((diagram.ep hij).embedding.toFun (bot i)) :=
          (diagram.D j).le_trans ((diagram.ep hij).emb_proj_le (bot j)) (botLe j _)
        have h2 := (diagram.ep hij).projection.monotone h1
        rw [(diagram.ep hij).section_eq, (diagram.ep hij).section_eq] at h2
        exact (diagram.D i).le_antisymm h2 (botLe i _)) }
  botLe := fun σ ↦ Omega.witnessOfHolds ((bilimitDCPO_le_iff _ _).mpr fun i ↦ botLe i (σ.val i))

@[simp] theorem pointedBilimitDCPO_toDCPO (diagram : DirectedEPDiagram.{v, u, t, w})
    (bot : ∀ i : diagram.I.carrier, (diagram.D i).carrier)
    (botLe : ∀ (i : diagram.I.carrier) (x : (diagram.D i).carrier), (diagram.D i).Le (bot i) x) :
    (pointedBilimitDCPO diagram bot botLe).toDCPO = bilimitDCPO diagram := rfl

@[simp] theorem pointedBilimitDCPO_bot_val (diagram : DirectedEPDiagram.{v, u, t, w})
    (bot : ∀ i : diagram.I.carrier, (diagram.D i).carrier)
    (botLe : ∀ (i : diagram.I.carrier) (x : (diagram.D i).carrier), (diagram.D i).Le (bot i) x)
    (i : diagram.I.carrier) :
    (pointedBilimitDCPO diagram bot botLe).bot.val i = bot i := rfl

/-! ### Canonical projections, embeddings, and universal properties (Sec. 3.6, ll. 1483–1648) -/

/-- Definition 3.34 (Sec. 3.6, l. 1483): canonical projection `π_{i, ∞} : D_∞ → D_i`
sending `σ` to `σ_i`. -/
@[expose]
def bilimitProj (diagram : DirectedEPDiagram.{v, u, t, w}) (i : diagram.I.carrier) :
    ScottContinuousHom (bilimitDCPO diagram) (diagram.D i) where
  toFun σ := σ.val i
  continuous' := ULift.up (PLift.up (fun α hdir ↦ by
    change IsSupremum (diagram.D i).toPoset (fun a ↦ (α a).val i)
      (((bilimitDCPO diagram).sup α hdir).val i)
    rw [bilimitDCPO_sup_val]
    exact (diagram.D i).isSup_sup _ (bilimitDCPO_coord_isDirected diagram α hdir i)))

@[simp] theorem bilimitProj_apply (diagram : DirectedEPDiagram.{v, u, t, w})
    (i : diagram.I.carrier) (σ : (bilimitDCPO diagram).carrier) :
    (bilimitProj diagram i).toFun σ = σ.val i := rfl

/-- Domain `Σ k : I, (i ⊑ k) × (j ⊑ k)` for `bilimitKappa` (Sec. 3.6, l. 1520). -/
@[expose]
def BilimitUpperBound (diagram : DirectedEPDiagram.{v, u, t, w})
    (i j : diagram.I.carrier) : Type (max v w) :=
  Σ k : diagram.I.carrier, diagram.I.LeWitness i k × diagram.I.LeWitness j k

/-- Definition 3.35 (Sec. 3.6, l. 1517): map
`κ_{i, j}^x : (Σ k, (i ⊑ k) × (j ⊑ k)) → D_j` sending `(k, hik, hjk)` to `π_{j, k}(ε_{i, k}(x))`. -/
@[expose]
def bilimitKappa (diagram : DirectedEPDiagram.{v, u, t, w})
    (i j : diagram.I.carrier) (x : (diagram.D i).carrier) :
    BilimitUpperBound diagram i j → (diagram.D j).carrier :=
  fun u ↦ (diagram.ep u.2.2).projection.toFun ((diagram.ep u.2.1).embedding.toFun x)

/-- Lemma 3.36 (Sec. 3.6, l. 1527): `κ_{i, j}^x` is a constant map,
hence factors uniquely through the propositional truncation `PropTrunc (BilimitUpperBound i j)`. -/
theorem bilimitKappa_isConst (diagram : DirectedEPDiagram.{v, u, t, w})
    (i j : diagram.I.carrier) (x : (diagram.D i).carrier) :
    IsConstMap (bilimitKappa diagram i j x) := by
  rintro ⟨k₁, hik₁, hjk₁⟩ ⟨k₂, hik₂, hjk₂⟩
  rcases diagram.directed.down.2 k₁ k₂ with ⟨k, hk₁k, hk₂k⟩
  have h1 := Omega.witnessOfHolds hk₁k
  have h2 := Omega.witnessOfHolds hk₂k
  have hik : diagram.I.LeWitness i k := diagram.I.leTrans i k₁ k hik₁ h1
  have hjk : diagram.I.LeWitness j k := diagram.I.leTrans j k₁ k hjk₁ h1
  have step1 : bilimitKappa diagram i j x ⟨k₁, hik₁, hjk₁⟩ =
      (diagram.ep hjk).projection.toFun ((diagram.ep hik).embedding.toFun x) := by
    dsimp only [bilimitKappa]
    rw [← (diagram.ep h1).section_eq ((diagram.ep hik₁).embedding.toFun x)]
    have hcomp_e : (diagram.ep h1).embedding.comp (diagram.ep hik₁).embedding =
        (diagram.ep hik).embedding := by
      have h := (diagram.epComp hik₁ h1 hik).down
      exact congrArg EPPair.embedding h.symm
    have hcomp_p : (diagram.ep hjk₁).projection.comp (diagram.ep h1).projection =
        (diagram.ep hjk).projection := by
      have h := (diagram.epComp hjk₁ h1 hjk).down
      exact congrArg EPPair.projection h.symm
    have he1 : (diagram.ep h1).embedding.toFun ((diagram.ep hik₁).embedding.toFun x) =
        (diagram.ep hik).embedding.toFun x :=
      congrArg (fun f ↦ f.toFun x) hcomp_e
    rw [he1]
    exact congrArg (fun f ↦ f.toFun ((diagram.ep hik).embedding.toFun x)) hcomp_p
  have step2 : bilimitKappa diagram i j x ⟨k₂, hik₂, hjk₂⟩ =
      (diagram.ep hjk).projection.toFun ((diagram.ep hik).embedding.toFun x) := by
    dsimp only [bilimitKappa]
    rw [← (diagram.ep h2).section_eq ((diagram.ep hik₂).embedding.toFun x)]
    have hcomp_e : (diagram.ep h2).embedding.comp (diagram.ep hik₂).embedding =
        (diagram.ep hik).embedding := by
      have h := (diagram.epComp hik₂ h2 hik).down
      exact congrArg EPPair.embedding h.symm
    have hcomp_p : (diagram.ep hjk₂).projection.comp (diagram.ep h2).projection =
        (diagram.ep hjk).projection := by
      have h := (diagram.epComp hjk₂ h2 hjk).down
      exact congrArg EPPair.projection h.symm
    have he2 : (diagram.ep h2).embedding.toFun ((diagram.ep hik₂).embedding.toFun x) =
        (diagram.ep hik).embedding.toFun x :=
      congrArg (fun f ↦ f.toFun x) hcomp_e
    rw [he2]
    exact congrArg (fun f ↦ f.toFun ((diagram.ep hik).embedding.toFun x)) hcomp_p
  exact step1.trans step2.symm

/-- Transition map `ρ_{i, j} : D_i → D_j` obtained by factoring `κ_{i, j}^x` through
`PropTrunc (BilimitUpperBound diagram i j)` via `constantMapToSetFactorsThroughTruncation`
(Sec. 3.6, ll. 1556–1566), choice-free via `diagram.directedTrunc`. -/
@[expose]
def bilimitRho (diagram : DirectedEPDiagram.{v, u, t, w})
    (i j : diagram.I.carrier) (x : (diagram.D i).carrier) : (diagram.D j).carrier :=
  (constantMapToSetFactorsThroughTruncation
    (bilimitKappa diagram i j x) (bilimitKappa_isConst diagram i j x)).1
    (diagram.directedTrunc.2 i j)

/-- Eq. (3) (Sec. 3.6, l. 1562): for any `k` with `i ⊑ k` and `j ⊑ k`,
`ρ_{i, j}(x) = π_{j, k}(ε_{i, k}(x))`. -/
theorem bilimitRho_eq (diagram : DirectedEPDiagram.{v, u, t, w})
    {i j k : diagram.I.carrier} (hik : diagram.I.Le i k) (hjk : diagram.I.Le j k)
    (x : (diagram.D i).carrier) :
    bilimitRho diagram i j x = (diagram.proj hjk).toFun ((diagram.emb hik).toFun x) := by
  dsimp only [bilimitRho]
  let u : BilimitUpperBound diagram i j := ⟨k, Omega.witnessOfHolds hik, Omega.witnessOfHolds hjk⟩
  have hprop : diagram.directedTrunc.2 i j = PropTrunc.mk u :=
    PropTrunc.isProp _ _ _
  rw [hprop, constant_map_factors_through_truncation_apply]
  rfl

theorem bilimitRho_eq_emb (diagram : DirectedEPDiagram.{v, u, t, w})
    {i j : diagram.I.carrier} (hij : diagram.I.Le i j) (x : (diagram.D i).carrier) :
    bilimitRho diagram i j x = (diagram.emb hij).toFun x := by
  rw [bilimitRho_eq diagram hij (diagram.I.le_refl j) x, diagram.proj_id j (diagram.I.le_refl j)]
  rfl

theorem bilimitRho_eq_proj (diagram : DirectedEPDiagram.{v, u, t, w})
    {i j : diagram.I.carrier} (hji : diagram.I.Le j i) (x : (diagram.D i).carrier) :
    bilimitRho diagram i j x = (diagram.proj hji).toFun x := by
  rw [bilimitRho_eq diagram (diagram.I.le_refl i) hji x, diagram.emb_id i (diagram.I.le_refl i)]
  rfl

@[simp] theorem bilimitRho_self (diagram : DirectedEPDiagram.{v, u, t, w})
    (i : diagram.I.carrier) (x : (diagram.D i).carrier) :
    bilimitRho diagram i i x = x := by
  rw [bilimitRho_eq_emb diagram (diagram.I.le_refl i) x, diagram.emb_id i (diagram.I.le_refl i)]
  rfl

theorem bilimitRho_scottContinuous (diagram : DirectedEPDiagram.{v, u, t, w})
    (i j : diagram.I.carrier) :
    ScottContinuous (diagram.D i) (diagram.D j) (bilimitRho diagram i j) := by
  rcases diagram.directed.down.2 i j with ⟨k, hik, hjk⟩
  have hfn : bilimitRho diagram i j =
      ((diagram.proj hjk).comp (diagram.emb hik)).toFun :=
    funext fun x ↦ bilimitRho_eq diagram hik hjk x
  rw [hfn]
  exact fun {I} α hdir ↦ ((diagram.proj hjk).comp (diagram.emb hik)).continuous α hdir

/-- Definition 3.38 (Sec. 3.6, l. 1568): canonical embedding
`ε_{i, ∞} : D_i → D_∞` mapping `x` to `(j ↦ ρ_{i, j}(x))`. -/
@[expose]
def bilimitEmb (diagram : DirectedEPDiagram.{v, u, t, w})
    (i : diagram.I.carrier) :
    ScottContinuousHom (diagram.D i) (bilimitDCPO diagram) where
  toFun x :=
    { val := fun j ↦ bilimitRho diagram i j x
      compat := fun j₁ j₂ hj₁₂ ↦ PLift.up (by
        have hj12 : diagram.I.Le j₁ j₂ := Omega.holdsOfWitness hj₁₂
        rcases diagram.directed.down.2 i j₂ with ⟨k, hik, hj₂k⟩
        have hj₁k : diagram.I.Le j₁ k := diagram.I.le_trans hj12 hj₂k
        rw [bilimitRho_eq diagram hik hj₂k x, bilimitRho_eq diagram hik hj₁k x]
        change ((diagram.proj hj12).comp (diagram.proj hj₂k)).toFun
            ((diagram.emb hik).toFun x) =
          (diagram.proj hj₁k).toFun ((diagram.emb hik).toFun x)
        rw [← diagram.proj_comp hj12 hj₂k hj₁k]) }
  continuous' := ULift.up (PLift.up (fun {J} α hdir ↦ by
    refine bilimitDCPO_isSup_of_coord _ _ fun j ↦ ?_
    exact bilimitRho_scottContinuous diagram i j α hdir))

@[simp] theorem bilimitEmb_apply_val (diagram : DirectedEPDiagram.{v, u, t, w})
    (i j : diagram.I.carrier) (x : (diagram.D i).carrier) :
    ((bilimitEmb diagram i).toFun x).val j = bilimitRho diagram i j x :=
  rfl

theorem bilimitEmb_apply_val_of_le (diagram : DirectedEPDiagram.{v, u, t, w})
    {i j : diagram.I.carrier} (hij : diagram.I.Le i j) (x : (diagram.D i).carrier) :
    ((bilimitEmb diagram i).toFun x).val j = (diagram.emb hij).toFun x :=
  bilimitRho_eq_emb diagram hij x

theorem bilimitEmb_apply_val_of_ge (diagram : DirectedEPDiagram.{v, u, t, w})
    {i j : diagram.I.carrier} (hji : diagram.I.Le j i) (x : (diagram.D i).carrier) :
    ((bilimitEmb diagram i).toFun x).val j = (diagram.proj hji).toFun x :=
  bilimitRho_eq_proj diagram hji x

theorem bilimitEmb_apply_val_self (diagram : DirectedEPDiagram.{v, u, t, w})
    (i : diagram.I.carrier) (x : (diagram.D i).carrier) :
    ((bilimitEmb diagram i).toFun x).val i = x :=
  bilimitRho_self diagram i x

/-- Theorem 3.39 (Sec. 3.6, l. 1602):
for every `i : I`, `(ε_{i, ∞}, π_{i, ∞})` is an embedding-projection pair from `D_i` to `D_∞`. -/
@[expose]
def bilimitEPPair (diagram : DirectedEPDiagram.{v, u, t, w})
    (i : diagram.I.carrier) :
    EPPair (diagram.D i) (bilimitDCPO diagram) where
  embedding := bilimitEmb diagram i
  projection := bilimitProj diagram i
  sectionSpec x := PLift.up (bilimitEmb_apply_val_self diagram i x)
  deflationSpec := PLift.up (fun σ ↦ (bilimitDCPO_le_iff _ _).mpr fun j ↦ by
    dsimp only [ScottContinuousHom.comp_apply, bilimitProj_apply, bilimitEmb_apply_val]
    rcases diagram.directed.down.2 i j with ⟨k, hik, hjk⟩
    rw [bilimitRho_eq diagram hik hjk (σ.val i), ← σ.proj_eq hik, ← σ.proj_eq hjk]
    exact (diagram.proj hjk).monotone ((diagram.epOfLe hik).emb_proj_le (σ.val k)))

@[simp] theorem bilimitEPPair_embedding (diagram : DirectedEPDiagram.{v, u, t, w})
    (i : diagram.I.carrier) :
    (bilimitEPPair diagram i).embedding = bilimitEmb diagram i := rfl

@[simp] theorem bilimitEPPair_projection (diagram : DirectedEPDiagram.{v, u, t, w})
    (i : diagram.I.carrier) :
    (bilimitEPPair diagram i).projection = bilimitProj diagram i := rfl

theorem bilimit_emb_comp_emb (diagram : DirectedEPDiagram.{v, u, t, w})
    {i j : diagram.I.carrier} (hij : diagram.I.Le i j) :
    (bilimitEmb diagram j).comp (diagram.emb hij) = bilimitEmb diagram i := by
  ext x
  refine BilimitElem.ext fun k ↦ ?_
  dsimp only [ScottContinuousHom.comp_apply, bilimitEmb_apply_val]
  rcases diagram.directed.down.2 j k with ⟨m, hjm, hkm⟩
  have him : diagram.I.Le i m := diagram.I.le_trans hij hjm
  rw [bilimitRho_eq diagram hjm hkm _, bilimitRho_eq diagram him hkm x]
  change (diagram.proj hkm).toFun (((diagram.emb hjm).comp (diagram.emb hij)).toFun x) =
    (diagram.proj hkm).toFun ((diagram.emb him).toFun x)
  rw [← diagram.emb_comp hij hjm him]

theorem bilimit_proj_comp_proj (diagram : DirectedEPDiagram.{v, u, t, w})
    {i j : diagram.I.carrier} (hij : diagram.I.Le i j) :
    (diagram.proj hij).comp (bilimitProj diagram j) = bilimitProj diagram i := by
  ext σ
  exact σ.proj_eq hij

theorem bilimit_sigma_family_isDirected (diagram : DirectedEPDiagram.{v, u, t, w})
    (σ : (bilimitDCPO diagram).carrier) :
    IsDirected (bilimitDCPO diagram).toPoset
      (fun i ↦ (bilimitEmb diagram i).toFun (σ.val i)) := by
  rw [isDirected_iff]
  refine ⟨diagram.directed.down.1, fun i j ↦ ?_⟩
  rcases diagram.directed.down.2 i j with ⟨k, hik, hjk⟩
  refine ⟨k, ?_, ?_⟩
  · dsimp only
    have heq := congrArg (fun f ↦ f.toFun (σ.val i)) (bilimit_emb_comp_emb diagram hik)
    rw [← heq]
    refine (bilimitEmb diagram k).monotone ?_
    rw [← σ.proj_eq hik]
    exact (diagram.epOfLe hik).emb_proj_le (σ.val k)
  · dsimp only
    have heq := congrArg (fun f ↦ f.toFun (σ.val j)) (bilimit_emb_comp_emb diagram hjk)
    rw [← heq]
    refine (bilimitEmb diagram k).monotone ?_
    rw [← σ.proj_eq hjk]
    exact (diagram.epOfLe hjk).emb_proj_le (σ.val k)

theorem bilimit_sigma_isSup (diagram : DirectedEPDiagram.{v, u, t, w})
    (σ : (bilimitDCPO diagram).carrier) :
    IsSupremum (bilimitDCPO diagram).toPoset
      (fun i ↦ (bilimitEmb diagram i).toFun (σ.val i)) σ := by
  refine ⟨fun i ↦ (bilimitEPPair diagram i).emb_proj_le σ, fun τ hτ ↦ ?_⟩
  refine (bilimitDCPO_le_iff _ _).mpr fun i ↦ ?_
  have hi := (bilimitDCPO_le_iff _ _).mp (hτ i) i
  simpa only [bilimitEmb_apply_val_self] using hi

/-- Lemma 3.41 (Sec. 3.6, l. 1645):
every `σ : D_∞` is the directed supremum `⊔_{i : I} ε_{i, ∞}(σ_i)`. -/
theorem bilimit_sigma_eq_sup (diagram : DirectedEPDiagram.{v, u, t, w})
    (σ : (bilimitDCPO diagram).carrier) :
    σ = (bilimitDCPO diagram).sup (fun i ↦ (bilimitEmb diagram i).toFun (σ.val i))
      (bilimit_sigma_family_isDirected diagram σ) :=
  isSupremum_unique (bilimitDCPO diagram).toPoset (bilimit_sigma_isSup diagram σ)
    ((bilimitDCPO diagram).isSup_sup _ (bilimit_sigma_family_isDirected diagram σ))

/-- Theorem 3.40 (Sec. 3.6, l. 1608), limit part:
`(D_∞, (π_{i, ∞})_{i : I})` is the limit of `(D_i, π_{i, j})` with respect to any `v`-dcpo
`E : DCPO.{v, u', t'}`. -/
theorem bilimit_isLimit (diagram : DirectedEPDiagram.{v, u, t, w})
    (E : DCPO.{v, u', t'})
    (f : ∀ i : diagram.I.carrier, ScottContinuousHom E (diagram.D i))
    (hf : ∀ {i j : diagram.I.carrier} (hij : diagram.I.Le i j),
      (diagram.proj hij).comp (f j) = f i) :
    ∃! fInf : ScottContinuousHom E (bilimitDCPO diagram),
      ∀ i : diagram.I.carrier, (bilimitProj diagram i).comp fInf = f i := by
  let fInf : ScottContinuousHom E (bilimitDCPO diagram) :=
    { toFun := fun x ↦
        { val := fun i ↦ (f i).toFun x
          compat := fun i j hij ↦ PLift.up (by
            have h := hf (Omega.holdsOfWitness hij)
            exact congrArg (fun g ↦ g.toFun x) h) }
      continuous' := ULift.up (PLift.up (fun {J} α hdir ↦ by
        refine bilimitDCPO_isSup_of_coord _ _ fun i ↦ ?_
        exact (f i).continuous α hdir)) }
  refine ⟨fInf, fun i ↦ ScottContinuousHom.ext (fun _ ↦ rfl), fun g hg ↦ ?_⟩
  ext x
  refine BilimitElem.ext fun i ↦ ?_
  exact congrArg (fun h ↦ h.toFun x) (hg i)

/-- Theorem 3.40 (Sec. 3.6, l. 1633), colimit part:
`(D_∞, (ε_{i, ∞})_{i : I})` is the colimit of `(D_i, ε_{i, j})` with respect to any `v`-dcpo
`E : DCPO.{v, u', t'}`. -/
theorem bilimit_isColimit (diagram : DirectedEPDiagram.{v, u, t, w})
    (E : DCPO.{v, u', t'})
    (g : ∀ i : diagram.I.carrier, ScottContinuousHom (diagram.D i) E)
    (hg : ∀ {i j : diagram.I.carrier} (hij : diagram.I.Le i j),
      (g j).comp (diagram.emb hij) = g i) :
    ∃! gInf : ScottContinuousHom (bilimitDCPO diagram) E,
      ∀ i : diagram.I.carrier, gInf.comp (bilimitEmb diagram i) = g i := by
  have hmono : ∀ (σ : (bilimitDCPO diagram).carrier) {i j : diagram.I.carrier}
      (hij : diagram.I.Le i j), E.Le ((g i).toFun (σ.val i)) ((g j).toFun (σ.val j)) := by
    intro σ i j hij
    have hcomp := congrArg (fun h ↦ h.toFun (σ.val i)) (hg hij)
    rw [← hcomp]
    refine (g j).monotone ?_
    rw [← σ.proj_eq hij]
    exact (diagram.epOfLe hij).emb_proj_le (σ.val j)
  have hdir_g : ∀ σ : (bilimitDCPO diagram).carrier,
      IsDirected E.toPoset (fun i ↦ (g i).toFun (σ.val i)) := fun σ ↦ by
    rw [isDirected_iff]
    refine ⟨diagram.directed.down.1, fun i j ↦ ?_⟩
    rcases diagram.directed.down.2 i j with ⟨k, hik, hjk⟩
    exact ⟨k, hmono σ hik, hmono σ hjk⟩
  let gInf : ScottContinuousHom (bilimitDCPO diagram) E :=
    { toFun := fun σ ↦ E.sup (fun i ↦ (g i).toFun (σ.val i)) (hdir_g σ)
      continuous' := ULift.up (PLift.up (fun {J} α hα ↦ by
        let supα := (bilimitDCPO diagram).sup α hα
        refine ⟨fun a ↦ E.sup_le (hdir_g (α a)) fun i ↦ ?_, fun y hy ↦ ?_⟩
        · exact E.le_trans ((g i).monotone ((bilimitDCPO_le_iff _ _).mp
              ((bilimitDCPO diagram).le_sup α hα a) i))
            (E.le_sup (fun k ↦ (g k).toFun (supα.val k)) (hdir_g supα) i)
        · refine E.sup_le (hdir_g supα) fun i ↦ ?_
          have hsc := (g i).continuous (fun a ↦ (α a).val i)
            (bilimitDCPO_coord_isDirected diagram α hα i)
          change IsSupremum E.toPoset (fun a ↦ (g i).toFun ((α a).val i))
            ((g i).toFun (supα.val i)) at hsc
          refine hsc.2 y fun a ↦ ?_
          exact E.le_trans (E.le_sup (fun k ↦ (g k).toFun ((α a).val k)) (hdir_g (α a)) i)
            (hy a))) }
  refine ⟨gInf, fun i ↦ ScottContinuousHom.ext fun x ↦ ?_, fun h hh ↦ ?_⟩
  · dsimp only [ScottContinuousHom.comp_apply, gInf, bilimitEmb_apply_val]
    refine isSupremum_unique E.toPoset (E.isSup_sup _ (hdir_g ((bilimitEmb diagram i).toFun x)))
      ⟨fun j ↦ ?_, fun y hy ↦ ?_⟩
    · rcases diagram.directed.down.2 i j with ⟨k, hik, hjk⟩
      have h1 : E.Le ((g j).toFun (bilimitRho diagram i j x))
          ((g k).toFun (bilimitRho diagram i k x)) :=
        hmono ((bilimitEmb diagram i).toFun x) hjk
      have heq_k : bilimitRho diagram i k x = (diagram.emb hik).toFun x :=
        bilimitRho_eq_emb diagram hik x
      rw [heq_k] at h1
      have hcomp := congrArg (fun f ↦ f.toFun x) (hg hik)
      dsimp only [ScottContinuousHom.comp_apply] at hcomp
      rw [hcomp] at h1
      exact h1
    · have hi := hy i
      dsimp only at hi
      rwa [bilimitEmb_apply_val_self] at hi
  · ext σ
    have hsup := bilimit_sigma_isSup diagram σ
    have hdir_emb := bilimit_sigma_family_isDirected diagram σ
    have hsc := h.continuous (fun i ↦ (bilimitEmb diagram i).toFun (σ.val i)) hdir_emb
    have heq_fn : h.toFun ∘ (fun i ↦ (bilimitEmb diagram i).toFun (σ.val i)) =
        (fun i ↦ (g i).toFun (σ.val i)) := funext fun i ↦ by
      exact congrArg (fun f ↦ f.toFun (σ.val i)) (hh i)
    have hsup_σ : (bilimitDCPO diagram).sup
        (fun i ↦ (bilimitEmb diagram i).toFun (σ.val i)) hdir_emb = σ :=
      (bilimit_sigma_eq_sup diagram σ).symm
    rw [hsup_σ, heq_fn] at hsc
    exact isSupremum_unique E.toPoset hsc (E.isSup_sup _ (hdir_g σ))

/-! ### Exponential supremum helpers and `EPPair.exp` -/

theorem dcpoExp_coord_isDirected {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {I : Type v} (α : I → (dcpoExp D E).carrier)
    (hdir : IsDirected (dcpoExp D E).toPoset α) (x : D.carrier) :
    IsDirected E.toPoset (fun i ↦ (α i).toFun x) := by
  rw [isDirected_iff] at hdir ⊢
  refine ⟨hdir.1, fun i j ↦ ?_⟩
  rcases hdir.2 i j with ⟨k, hik, hjk⟩
  exact ⟨k, (dcpoExp_le_iff _ _).mp hik x, (dcpoExp_le_iff _ _).mp hjk x⟩

theorem dcpoExp_sup_apply {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {I : Type v} (α : I → (dcpoExp D E).carrier)
    (hdir : IsDirected (dcpoExp D E).toPoset α) (x : D.carrier) :
    ((dcpoExp D E).sup α hdir).toFun x =
      E.sup (fun i ↦ (α i).toFun x) (dcpoExp_coord_isDirected α hdir x) := by
  have h1 : IsSupremum E.toPoset (fun i ↦ (α i).toFun x)
      (((dcpoExp D E).sup α hdir).toFun x) := by
    refine ⟨fun i ↦ (dcpoExp_le_iff _ _).mp ((dcpoExp D E).le_sup α hdir i) x, fun y hy ↦ ?_⟩
    let α' : I → (dcpoProd (dcpoExp D E) D).carrier := fun i ↦ (α i, x)
    have hα' : IsDirected (dcpoProd (dcpoExp D E) D).toPoset α' := by
      rw [isDirected_iff] at hdir ⊢
      refine ⟨hdir.1, fun i j ↦ ?_⟩
      rcases hdir.2 i j with ⟨k, hik, hjk⟩
      exact ⟨k, (dcpoProd_le_iff _ _).mpr ⟨hik, D.le_refl x⟩,
        (dcpoProd_le_iff _ _).mpr ⟨hjk, D.le_refl x⟩⟩
    have hsup_prod : (dcpoProd (dcpoExp D E) D).sup α' hα' =
        ((dcpoExp D E).sup α hdir, x) := by
      refine isSupremum_unique (dcpoProd (dcpoExp D E) D).toPoset
        ((dcpoProd (dcpoExp D E) D).isSup_sup α' hα') ⟨fun i ↦ ?_, fun z hz ↦ ?_⟩
      · exact (dcpoProd_le_iff _ _).mpr ⟨(dcpoExp D E).le_sup α hdir i, D.le_refl x⟩
      · rcases ((isDirected_iff _).mp hdir).1 with ⟨i₀⟩
        exact (dcpoProd_le_iff _ _).mpr
          ⟨(dcpoExp D E).sup_le hdir fun i ↦ ((dcpoProd_le_iff _ _).mp (hz i)).1,
           ((dcpoProd_le_iff _ _).mp (hz i₀)).2⟩
    have hsc := (dcpoEval D E).continuous α' hα'
    rw [hsup_prod] at hsc
    exact hsc.2 y hy
  exact isSupremum_unique E.toPoset h1
    (E.isSup_sup (fun i ↦ (α i).toFun x) (dcpoExp_coord_isDirected α hdir x))

theorem dcpoExp_isSup_of_coord {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {I : Type*} (α : I → (dcpoExp D E).carrier) (f : (dcpoExp D E).carrier)
    (hcoord : ∀ x : D.carrier, IsSupremum E.toPoset (fun i ↦ (α i).toFun x) (f.toFun x)) :
    IsSupremum (dcpoExp D E).toPoset α f :=
  ⟨fun i ↦ (dcpoExp_le_iff _ _).mpr fun x ↦ (hcoord x).1 i,
   fun g hg ↦ (dcpoExp_le_iff _ _).mpr fun x ↦
     (hcoord x).2 (g.toFun x) fun i ↦ (dcpoExp_le_iff _ _).mp (hg i) x⟩

/-- Functorial action of `dcpoExp` on embedding-projection pairs: given `ep₁ : D₁ ⇄ E₁` and
`ep₂ : D₂ ⇄ E₂`, sends `f : D₂^{D₁}` to `ep₂.ε ∘ f ∘ ep₁.π` and `g : E₂^{E₁}` to
`ep₂.π ∘ g ∘ ep₁.ε`. -/
@[expose]
def EPPair.exp {D₁ : DCPO.{v, u, t}} {E₁ : DCPO.{v, u', t'}}
    {D₂ : DCPO.{v, u'', t''}} {E₂ : DCPO.{v, u''', t'''}}
    (ep₁ : EPPair D₁ E₁) (ep₂ : EPPair D₂ E₂) :
    EPPair (dcpoExp D₁ D₂) (dcpoExp E₁ E₂) where
  embedding :=
    { toFun := fun f ↦ ep₂.embedding.comp (f.comp ep₁.projection)
      continuous' := ULift.up (PLift.up (fun {I} α hdir ↦ by
        refine dcpoExp_isSup_of_coord
          (fun i ↦ ep₂.embedding.comp ((α i).comp ep₁.projection))
          (ep₂.embedding.comp (((dcpoExp D₁ D₂).sup α hdir).comp ep₁.projection)) fun y ↦ ?_
        have hsup := dcpoExp_sup_apply (D := D₁) (E := D₂) α hdir (ep₁.projection.toFun y)
        have hsc := ep₂.embedding.continuous _
          (dcpoExp_coord_isDirected (D := D₁) (E := D₂) α hdir (ep₁.projection.toFun y))
        rw [← hsup] at hsc
        exact hsc)) }
  projection :=
    { toFun := fun g ↦ ep₂.projection.comp (g.comp ep₁.embedding)
      continuous' := ULift.up (PLift.up (fun {I} β hdir ↦ by
        refine dcpoExp_isSup_of_coord
          (fun i ↦ ep₂.projection.comp ((β i).comp ep₁.embedding))
          (ep₂.projection.comp (((dcpoExp E₁ E₂).sup β hdir).comp ep₁.embedding)) fun x ↦ ?_
        have hsup := dcpoExp_sup_apply (D := E₁) (E := E₂) β hdir (ep₁.embedding.toFun x)
        have hsc := ep₂.projection.continuous _
          (dcpoExp_coord_isDirected (D := E₁) (E := E₂) β hdir (ep₁.embedding.toFun x))
        rw [← hsup] at hsc
        exact hsc)) }
  sectionSpec f := PLift.up (ScottContinuousHom.ext fun x ↦ by
    change ep₂.projection.toFun (ep₂.embedding.toFun
        (f.toFun (ep₁.projection.toFun (ep₁.embedding.toFun x)))) =
      f.toFun x
    rw [ep₁.section_eq x, ep₂.section_eq])
  deflationSpec := PLift.up (fun g ↦ by
    let f1 : ScottContinuousHom E₁ E₂ :=
      ep₂.embedding.comp ((ep₂.projection.comp (g.comp ep₁.embedding)).comp ep₁.projection)
    let f2 : ScottContinuousHom E₁ E₂ := g
    change (dcpoExp E₁ E₂).Le f1 f2
    refine (dcpoExp_le_iff f1 f2).mpr fun y ↦ ?_
    dsimp only [f1, f2, ScottContinuousHom.comp_apply]
    exact E₂.le_trans
      (ep₂.emb_proj_le (g.toFun (ep₁.embedding.toFun (ep₁.projection.toFun y))))
      (g.monotone (ep₁.emb_proj_le y)))

@[simp] theorem EPPair.exp_embedding_apply {D₁ : DCPO.{v, u, t}} {E₁ : DCPO.{v, u', t'}}
    {D₂ : DCPO.{v, u'', t''}} {E₂ : DCPO.{v, u''', t'''}}
    (ep₁ : EPPair D₁ E₁) (ep₂ : EPPair D₂ E₂)
    (f : (dcpoExp D₁ D₂).carrier) :
    (ep₁.exp ep₂).embedding.toFun f = ep₂.embedding.comp (f.comp ep₁.projection) := rfl

@[simp] theorem EPPair.exp_projection_apply {D₁ : DCPO.{v, u, t}} {E₁ : DCPO.{v, u', t'}}
    {D₂ : DCPO.{v, u'', t''}} {E₂ : DCPO.{v, u''', t'''}}
    (ep₁ : EPPair D₁ E₁) (ep₂ : EPPair D₂ E₂)
    (g : (dcpoExp E₁ E₂).carrier) :
    (ep₁.exp ep₂).projection.toFun g = ep₂.projection.comp (g.comp ep₁.embedding) := rfl

end
end Papers.arxiv_2407_06956
