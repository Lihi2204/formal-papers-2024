module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, "Domain theory in univalent
   foundations I: Directed complete posets and Scott's $D_\infty$", arXiv:2407.06952 (v1),
   https://arxiv.org/abs/2407.06952v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06952.ProductsExponentials

/-!
# Directed Bilimits of dcpos

Formalizes Section 7 (`sec:bilimits`) of Tom de Jong,
*Domain theory in univalent foundations I: Directed complete posets and Scott's $D_\infty$*
(`arXiv:2407.06952v1`).

## Main declarations

- `Papers.arxiv_2407_06952.IsDeflation`, `Papers.arxiv_2407_06952.EPPair`,
  `Papers.arxiv_2407_06952.EPPair.id`, `Papers.arxiv_2407_06952.EPPair.comp`:
  deflations and embedding-projection pairs between $\mathcal{V}$-dcpos.
- `Papers.arxiv_2407_06952.DirectedEPDiagram`:
  directed diagrams of $\mathcal{V}$-dcpos and embedding-projection pairs.
- `Papers.arxiv_2407_06952.Bilimit`, `Papers.arxiv_2407_06952.Bilimit.dcpo`,
  `Papers.arxiv_2407_06952.Bilimit.projInfty`:
  the bilimit $D_\infty$ of a directed diagram of embedding-projection pairs, its
  $\mathcal{V}$-dcpo structure with pointwise order and suprema, and the limit projections
  $\pi_{i,\infty} : D_\infty \to D_i$.
- `Papers.arxiv_2407_06952.Bilimit.UpperCone`, `Papers.arxiv_2407_06952.Bilimit.kappa`,
  `Papers.arxiv_2407_06952.Bilimit.kappaFactor`, `Papers.arxiv_2407_06952.Bilimit.rho`,
  `Papers.arxiv_2407_06952.Bilimit.rhoHom`, `Papers.arxiv_2407_06952.Bilimit.embInfty`,
  `Papers.arxiv_2407_06952.Bilimit.epPairInfty`:
  construction of the colimit embeddings $\varepsilon_{i,\infty} : D_i \to D_\infty$ via
  Kraus et al. Theorem 5.4 (`truncRecOfConst`), forming embedding-projection pairs
  $(\varepsilon_{i,\infty}, \pi_{i,\infty})$.
- `Papers.arxiv_2407_06952.Bilimit.coneHom`, `Papers.arxiv_2407_06952.Bilimit.coconeHom`:
  universal properties of $D_\infty$ as both a limit and a colimit.
- `Papers.arxiv_2407_06952.Bilimit.isLocallySmall`:
  local smallness of directed bilimits of locally small dcpos.

## Source correspondence

- `part-1.tex`, Section 7:
  - Definition 7.1: `IsDeflation`
  - Definition 7.2: `EPPair`, `EPPair.id`, `EPPair.comp`, `EPPair.id_comp`, `EPPair.comp_id`,
    `EPPair.comp_assoc`
  - Setup: `DirectedEPDiagram`
  - Definition 7.4 & Lemma 7.5: `Bilimit`, `Bilimit.dcpo`,
    `Bilimit.le_iff`, `Bilimit.sup_apply`, `Bilimit.chainSup_apply`
  - Definition 7.7 & Lemma 7.8:
    `Bilimit.projInfty`, `Bilimit.projInfty_apply`
  - Definition 7.9, Lemma 7.10, &
    Definition 7.11: `Bilimit.UpperCone`, `Bilimit.kappa`,
    `Bilimit.kappa_const`, `Bilimit.kappaFactor`, `Bilimit.rho`, `Bilimit.rho_eq`
  - Definition 7.12, Lemma 7.13, &
    Lemma 7.14:
    `Bilimit.rhoHom`, `Bilimit.embInfty`, `Bilimit.embInfty_apply`
  - Theorem 7.15: `Bilimit.epPairInfty`
  - Lemma 7.16:
    `Bilimit.proj_comp_projInfty`, `Bilimit.embInfty_comp_emb`
  - Theorem 7.17:
    `Bilimit.coneHom`, `Bilimit.projInfty_comp_coneHom`, `Bilimit.coneHom_unique`
  - Lemma 7.18: `Bilimit.embInfty_projInfty_mono`
  - Lemma 7.19: `Bilimit.eq_sup_embInfty_projInfty`
  - Lemma 7.20: `Bilimit.isSupremum_embInfty_comp_projInfty`
  - Theorem 7.21:
    `Bilimit.coconeHom`, `Bilimit.coconeHom_comp_embInfty`, `Bilimit.coconeHom_unique`
  - Proposition 7.22: `Bilimit.isLocallySmall`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_06952

universe v w u u' u₁ u₂ u₃ u₄ t t' t₁ t₂ t₃ t₄

/-! ### Deflations and Embedding-Projection Pairs -/

/-- An endofunction `f : D → D` on a preorder `D` is a deflation if `f x ≤ x` for all `x : D`. -/
def IsDeflation {D : Type u} [Preorder D] (f : D → D) : Prop :=
  ∀ x : D, f x ≤ x

/-- An embedding-projection pair from a `v`-dcpo `D` to a `v`-dcpo `E` consists of two Scott
continuous maps `emb : D → E` (the embedding) and `proj : E → D` (the projection) such that
`emb` is a section of `proj` and `emb ∘ proj` is a deflation. -/
@[ext]
structure EPPair (D : DCPO.{v, u₁, t₁}) (E : DCPO.{v, u₂, t₂}) : Type (max u₁ u₂) where
  /-- The embedding map `ε : D → E`. -/
  emb : DCPOHom D E
  /-- The projection map `π : E → D`. -/
  proj : DCPOHom E D
  /-- `emb` is a section (right inverse) of `proj`. -/
  proj_emb : ∀ x : D, proj (emb x) = x
  /-- `emb ∘ proj` is a deflation on `E`. -/
  emb_proj_le : IsDeflation (emb.comp proj)

namespace EPPair

/-- The identity embedding-projection pair on a `v`-dcpo `D`. -/
def id (D : DCPO.{v, u, t}) : EPPair D D where
  emb := DCPOHom.id D
  proj := DCPOHom.id D
  proj_emb _ := rfl
  emb_proj_le _ := le_rfl

/-- Composition of embedding-projection pairs. -/
def comp {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}} {F : DCPO.{v, u₃, t₃}}
    (g : EPPair E F) (f : EPPair D E) : EPPair D F where
  emb := g.emb.comp f.emb
  proj := f.proj.comp g.proj
  proj_emb x := by
    change f.proj (g.proj (g.emb (f.emb x))) = x
    rw [g.proj_emb, f.proj_emb]
  emb_proj_le z := by
    change g.emb (f.emb (f.proj (g.proj z))) ≤ z
    exact le_trans (g.emb.monotone (f.emb_proj_le (g.proj z))) (g.emb_proj_le z)

@[simp]
theorem id_comp {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}} (f : EPPair D E) :
    (EPPair.id E).comp f = f :=
  EPPair.ext (DCPOHom.id_comp f.emb) (DCPOHom.comp_id f.proj)

@[simp]
theorem comp_id {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}} (f : EPPair D E) :
    f.comp (EPPair.id D) = f :=
  EPPair.ext (DCPOHom.comp_id f.emb) (DCPOHom.id_comp f.proj)

theorem comp_assoc {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}}
    {F : DCPO.{v, u₃, t₃}} {G : DCPO.{v, u₄, t₄}}
    (h : EPPair F G) (g : EPPair E F) (f : EPPair D E) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  EPPair.ext (DCPOHom.ext fun _ ↦ rfl) (DCPOHom.ext fun _ ↦ rfl)

end EPPair

/-! ### Directed Diagrams of Embedding-Projection Pairs -/

/-- A directed diagram of `v`-dcpos and embedding-projection pairs indexed by a directed
preorder `index`. -/
structure DirectedEPDiagram : Type (max (v + 1) (w + 1) (u + 1) (t + 1)) where
  /-- The underlying preorder of indices. -/
  index : PreorderU.{v, w}
  /-- Witness that `index` is inhabited. -/
  nonempty : Nonempty index
  /-- Witness that `index` is semidirected. -/
  semidirected : IsSemidirected (fun i : index ↦ i)
  /-- Family of `v`-dcpos indexed by `index`. -/
  dcpo : index → DCPO.{v, u, t}
  /-- Embedding-projection pairs for every pair `i ≤ j`. -/
  ep : ∀ ⦃i j : index⦄, i ≤ j → EPPair (dcpo i) (dcpo j)
  /-- Identity compatibility `ep hii = EPPair.id (dcpo i)`. -/
  ep_id : ∀ (i : index) (hii : i ≤ i), ep hii = EPPair.id (dcpo i)
  /-- Composition compatibility `ep hik = (ep hjk).comp (ep hij)`. -/
  ep_comp : ∀ ⦃i j k : index⦄ (hij : i ≤ j) (hjk : j ≤ k) (hik : i ≤ k),
    ep hik = (ep hjk).comp (ep hij)

namespace DirectedEPDiagram

/-- The identity map on `S.index` is directed. -/
theorem directed (S : DirectedEPDiagram.{v, w, u, t}) :
    IsDirected (fun i : S.index ↦ i) :=
  ⟨S.nonempty, S.semidirected⟩

/-- Identity law for embeddings in `S`. -/
@[simp]
theorem emb_id (S : DirectedEPDiagram.{v, w, u, t}) (i : S.index) (hii : i ≤ i)
    (x : S.dcpo i) :
    (S.ep hii).emb x = x :=
  congrArg (fun p ↦ p.emb x) (S.ep_id i hii)

/-- Identity law for projections in `S`. -/
@[simp]
theorem proj_id (S : DirectedEPDiagram.{v, w, u, t}) (i : S.index) (hii : i ≤ i)
    (x : S.dcpo i) :
    (S.ep hii).proj x = x :=
  congrArg (fun p ↦ p.proj x) (S.ep_id i hii)

/-- Composition law for embeddings in `S`. -/
theorem emb_comp (S : DirectedEPDiagram.{v, w, u, t}) {i j k : S.index}
    (hij : i ≤ j) (hjk : j ≤ k) (hik : i ≤ k) (x : S.dcpo i) :
    (S.ep hik).emb x = (S.ep hjk).emb ((S.ep hij).emb x) :=
  congrArg (fun p ↦ p.emb x) (S.ep_comp hij hjk hik)

/-- Composition law for projections in `S`. -/
theorem proj_comp (S : DirectedEPDiagram.{v, w, u, t}) {i j k : S.index}
    (hij : i ≤ j) (hjk : j ≤ k) (hik : i ≤ k) (z : S.dcpo k) :
    (S.ep hik).proj z = (S.ep hij).proj ((S.ep hjk).proj z) :=
  congrArg (fun p ↦ p.proj z) (S.ep_comp hij hjk hik)

end DirectedEPDiagram

/-! ### The Bilimit $D_\infty$ and Limit Projections -/

/-- The bilimit `D_∞` of a directed diagram `S` of `v`-dcpos and embedding-projection pairs,
consisting of compatible dependent functions `σ : ∀ i : S.index, S.dcpo i` satisfying
`π_{i,j} (σ j) = σ i` whenever `i ≤ j`. -/
@[ext]
structure Bilimit (S : DirectedEPDiagram.{v, w, u, t}) : Type (max u v) where
  /-- The `i`-th component of an element of the bilimit. -/
  toFun : ∀ i : S.index, S.dcpo i
  /-- Compatibility with projections: `π_{i,j} (σ j) = σ i` whenever `i ≤ j`. -/
  compat : ∀ ⦃i j : S.index⦄ (hij : i ≤ j), (S.ep hij).proj (toFun j) = toFun i

instance (S : DirectedEPDiagram.{v, w, u, t}) :
    CoeFun (Bilimit S) (fun _ ↦ ∀ i : S.index, S.dcpo i) :=
  ⟨Bilimit.toFun⟩

instance instPartialOrderBilimit (S : DirectedEPDiagram.{v, w, u, t}) :
    PartialOrder (Bilimit S) where
  le σ τ := ∀ i : S.index, σ i ≤ τ i
  le_refl _ _ := le_rfl
  le_trans _ _ _ hστ hτυ i := le_trans (hστ i) (hτυ i)
  le_antisymm _ _ hστ hτσ := Bilimit.ext (funext fun i ↦ le_antisymm (hστ i) (hτσ i))

namespace Bilimit

/-- The bilimit `Bilimit S` equipped with the pointwise order and pointwise directed suprema
forms a `v`-dcpo in `DCPO.{v, max u v, max v t}`. -/
def dcpo (S : DirectedEPDiagram.{v, w, u, t}) : DCPO.{v, max u v, max v t} where
  Carrier := Bilimit S
  le σ τ := ⟨∀ i : S.index, σ i ≤ τ i⟩
  le_refl _ _ := le_rfl
  le_trans hστ hτυ i := le_trans (hστ i) (hτυ i)
  le_antisymm hστ hτσ := Bilimit.ext (funext fun i ↦ le_antisymm (hστ i) (hτσ i))
  sup α h :=
    { toFun := fun i ↦ (S.dcpo i).sup (fun a ↦ α a i)
        ⟨h.1, fun a b ↦ let ⟨c, hac, hbc⟩ := h.2 a b; ⟨c, hac i, hbc i⟩⟩
      compat := fun {i j} hij ↦ by
        let β : _ → S.dcpo j := fun a ↦ α a j
        have hj : IsDirected β :=
          ⟨h.1, fun a b ↦ let ⟨c, hac, hbc⟩ := h.2 a b; ⟨c, hac j, hbc j⟩⟩
        rw [(S.ep hij).proj.map_sup β hj]
        apply le_antisymm
        · refine (S.dcpo i).sup_le _ _ _ fun a ↦ ?_
          exact le_of_eq_of_le ((α a).compat hij)
            ((S.dcpo i).le_sup (fun b ↦ α b i) _ a)
        · refine (S.dcpo i).sup_le _ _ _ fun a ↦ ?_
          exact le_of_eq_of_le ((α a).compat hij).symm
            ((S.dcpo i).le_sup ((S.ep hij).proj ∘ β) (hj.image (S.ep hij).proj.monotone) a) }
  le_sup α h a i := (S.dcpo i).le_sup (fun b ↦ α b i)
    ⟨h.1, fun a b ↦ let ⟨c, hac, hbc⟩ := h.2 a b; ⟨c, hac i, hbc i⟩⟩ a
  sup_le α h τ hτ i := (S.dcpo i).sup_le (fun a ↦ α a i)
    ⟨h.1, fun a b ↦ let ⟨c, hac, hbc⟩ := h.2 a b; ⟨c, hac i, hbc i⟩⟩ (τ i)
    (fun a ↦ hτ a i)

instance (S : DirectedEPDiagram.{v, w, u, t}) :
    CoeFun (dcpo S) (fun _ ↦ ∀ i : S.index, S.dcpo i) :=
  ⟨fun σ ↦ σ.toFun⟩

/-- Extensionality for elements of `Bilimit.dcpo S`. -/
@[ext]
theorem dcpo_ext {S : DirectedEPDiagram.{v, w, u, t}} {σ τ : dcpo S}
    (h : ∀ i : S.index, σ i = τ i) : σ = τ :=
  Bilimit.ext (funext h)

/-- Pointwise evaluation of a directed family in `Bilimit.dcpo S` is directed in `S.dcpo i`. -/
theorem isDirected_eval {S : DirectedEPDiagram.{v, w, u, t}} {I : Type v}
    {α : I → dcpo S} (h : IsDirected α) (i : S.index) :
    IsDirected (fun a ↦ α a i) :=
  ⟨h.1, fun a b ↦ let ⟨c, hac, hbc⟩ := h.2 a b; ⟨c, hac i, hbc i⟩⟩

/-- Pointwise characterization of the order on `Bilimit.dcpo S`. -/
@[simp]
theorem le_iff {S : DirectedEPDiagram.{v, w, u, t}} (σ τ : dcpo S) :
    σ ≤ τ ↔ ∀ i : S.index, σ i ≤ τ i :=
  Iff.rfl

/-- Suprema in `Bilimit.dcpo S` are computed pointwise. -/
@[simp]
theorem sup_apply {S : DirectedEPDiagram.{v, w, u, t}} {I : Type v}
    (α : I → dcpo S) (h : IsDirected α) (i : S.index) :
    (dcpo S).sup α h i = (S.dcpo i).sup (fun a ↦ α a i) (isDirected_eval h i) :=
  rfl

/-- Suprema of $\omega$-chains in `Bilimit.dcpo S` are computed pointwise. -/
@[simp]
theorem chainSup_apply {S : DirectedEPDiagram.{v, w, u, t}}
    (σ : ℕ → dcpo S) (hσ : IsChain σ) (i : S.index) :
    (dcpo S).chainSup σ hσ i =
      (S.dcpo i).chainSup (fun n ↦ σ n i) (fun n ↦ hσ n i) :=
  rfl

/-- The `i`-th limit projection `π_{i,∞} : Bilimit.dcpo S → S.dcpo i`. -/
def projInfty (S : DirectedEPDiagram.{v, w, u, t}) (i : S.index) :
    DCPOHom (dcpo S) (S.dcpo i) where
  toFun σ := σ i
  continuous _ α h := (S.dcpo i).isSupremum_sup (fun a ↦ α a i) (isDirected_eval h i)

/-- Evaluation rule for `Bilimit.projInfty`. -/
@[simp]
theorem projInfty_apply (S : DirectedEPDiagram.{v, w, u, t}) (i : S.index) (σ : dcpo S) :
    projInfty S i σ = σ i :=
  rfl

/-! ### Colimit Embeddings and Embedding-Projection Pairs into $D_\infty$ -/

/-- An upper cone over `i` and `j` in `S.index` consists of an index `k : S.index` together
with proofs `i ≤ k` and `j ≤ k`. -/
structure UpperCone (S : DirectedEPDiagram.{v, w, u, t}) (i j : S.index) : Type v where
  /-- The upper bound index `k : S.index`. -/
  index : S.index
  /-- Proof that `i ≤ index`. -/
  le_left : i ≤ index
  /-- Proof that `j ≤ index`. -/
  le_right : j ≤ index

/-- For `i, j : S.index` and `x : S.dcpo i`, the map `κ_{i,j}^x` sends an upper cone
`(k, hik, hjk)` over `i` and `j` to `π_{j,k} (ε_{i,k} x) : S.dcpo j`. -/
def kappa (S : DirectedEPDiagram.{v, w, u, t}) (i j : S.index)
    (x : S.dcpo i) (c : UpperCone S i j) : S.dcpo j :=
  (S.ep c.le_right).proj ((S.ep c.le_left).emb x)

/-- `Bilimit.kappa S i j x` is weakly constant on `Bilimit.UpperCone S i j`. -/
theorem kappa_const (S : DirectedEPDiagram.{v, w, u, t}) (i j : S.index)
    (x : S.dcpo i) (c₁ c₂ : UpperCone S i j) :
    kappa S i j x c₁ = kappa S i j x c₂ := by
  rcases S.semidirected c₁.index c₂.index with ⟨k, hk₁, hk₂⟩
  have hik : i ≤ k := le_trans c₁.le_left hk₁
  have hjk : j ≤ k := le_trans c₁.le_right hk₁
  calc
    (S.ep c₁.le_right).proj ((S.ep c₁.le_left).emb x)
      = (S.ep c₁.le_right).proj
          ((S.ep hk₁).proj ((S.ep hk₁).emb ((S.ep c₁.le_left).emb x))) := by
        rw [(S.ep hk₁).proj_emb]
    _ = (S.ep hjk).proj ((S.ep hik).emb x) := by
        rw [← S.proj_comp c₁.le_right hk₁ hjk, ← S.emb_comp c₁.le_left hk₁ hik]
    _ = (S.ep c₂.le_right).proj
          ((S.ep hk₂).proj ((S.ep hk₂).emb ((S.ep c₂.le_left).emb x))) := by
        rw [← S.proj_comp c₂.le_right hk₂ hjk, ← S.emb_comp c₂.le_left hk₂ hik]
    _ = (S.ep c₂.le_right).proj ((S.ep c₂.le_left).emb x) := by
        rw [(S.ep hk₂).proj_emb]

/-- Factorization of `Bilimit.kappa S i j x` through the propositional truncation
`Trunc (UpperCone S i j)`. -/
def kappaFactor (S : DirectedEPDiagram.{v, w, u, t}) (i j : S.index)
    (x : S.dcpo i) : Trunc (UpperCone S i j) → S.dcpo j :=
  truncRecOfConst (posets_are_sets (S.dcpo j).toPosetU)
    (kappa S i j x) (kappa_const S i j x)

/-- Computation rule for `Bilimit.kappaFactor` on `Trunc.mk c`. -/
@[simp]
theorem kappaFactor_mk (S : DirectedEPDiagram.{v, w, u, t}) (i j : S.index)
    (x : S.dcpo i) (c : UpperCone S i j) :
    kappaFactor S i j x (Trunc.mk c) = kappa S i j x c :=
  rfl

/-- Witness of an inhabitant of `Trunc (UpperCone S i j)` from semidirectedness of `S.index`. -/
noncomputable def existsUpperCone (S : DirectedEPDiagram.{v, w, u, t})
    (i j : S.index) : Trunc (UpperCone S i j) :=
  let h := S.semidirected i j
  Trunc.mk ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩

/-- Transition map `ρ_{i,j} : S.dcpo i → S.dcpo j` defined by factoring `Bilimit.kappa S i j x`
through `Trunc (UpperCone S i j)`. -/
noncomputable def rho (S : DirectedEPDiagram.{v, w, u, t}) (i j : S.index)
    (x : S.dcpo i) : S.dcpo j :=
  kappaFactor S i j x (existsUpperCone S i j)

/-- Computation rule for `Bilimit.rho`: whenever `i ≤ k` and `j ≤ k`,
`rho S i j x = (S.ep hjk).proj ((S.ep hik).emb x)`. -/
theorem rho_eq (S : DirectedEPDiagram.{v, w, u, t}) {i j k : S.index}
    (hik : i ≤ k) (hjk : j ≤ k) (x : S.dcpo i) :
    rho S i j x = (S.ep hjk).proj ((S.ep hik).emb x) := by
  change kappaFactor S i j x (existsUpperCone S i j) = _
  rw [Subsingleton.elim (existsUpperCone S i j) (Trunc.mk ⟨k, hik, hjk⟩)]
  rfl

/-- The transition map `Bilimit.rho S i j` bundled as a Scott continuous function
`S.dcpo i → S.dcpo j`. -/
noncomputable def rhoHom (S : DirectedEPDiagram.{v, w, u, t}) (i j : S.index) :
    DCPOHom (S.dcpo i) (S.dcpo j) where
  toFun := rho S i j
  continuous := by
    rcases S.semidirected i j with ⟨k, hik, hjk⟩
    have hfun : rho S i j = ((S.ep hjk).proj.comp (S.ep hik).emb :
        DCPOHom (S.dcpo i) (S.dcpo j)) := by
      funext x
      exact rho_eq S hik hjk x
    rw [hfun]
    exact ((S.ep hjk).proj.comp (S.ep hik).emb).continuous

/-- Evaluation rule for `Bilimit.rhoHom`. -/
@[simp]
theorem rhoHom_apply (S : DirectedEPDiagram.{v, w, u, t}) (i j : S.index) (x : S.dcpo i) :
    rhoHom S i j x = rho S i j x :=
  rfl

/-- The `i`-th colimit embedding `ε_{i,∞} : S.dcpo i → Bilimit.dcpo S`. -/
noncomputable def embInfty (S : DirectedEPDiagram.{v, w, u, t}) (i : S.index) :
    DCPOHom (S.dcpo i) (dcpo S) where
  toFun x :=
    { toFun := fun j ↦ rho S i j x
      compat := fun {j₁ j₂} hj ↦ by
        rcases S.semidirected i j₂ with ⟨k, hik, hj₂k⟩
        have hj₁k : j₁ ≤ k := le_trans hj hj₂k
        rw [rho_eq S hik hj₂k x, rho_eq S hik hj₁k x]
        exact (S.proj_comp hj hj₂k hj₁k ((S.ep hik).emb x)).symm }
  continuous _ α h := by
    refine ⟨fun a j ↦ (rhoHom S i j).monotone ((S.dcpo i).le_sup α h a), fun τ hτ j ↦ ?_⟩
    change rhoHom S i j ((S.dcpo i).sup α h) ≤ τ j
    rw [(rhoHom S i j).map_sup α h]
    exact (S.dcpo j).sup_le _ _ (τ j) (fun a ↦ hτ a j)

/-- Evaluation rule for `Bilimit.embInfty`. -/
@[simp]
theorem embInfty_apply (S : DirectedEPDiagram.{v, w, u, t}) (i : S.index)
    (x : S.dcpo i) (j : S.index) :
    embInfty S i x j = rho S i j x :=
  rfl

/-- For every `i : S.index`, `(embInfty S i, projInfty S i)` forms an embedding-projection pair
between `S.dcpo i` and `Bilimit.dcpo S`. -/
noncomputable def epPairInfty (S : DirectedEPDiagram.{v, w, u, t}) (i : S.index) :
    EPPair (S.dcpo i) (dcpo S) where
  emb := embInfty S i
  proj := projInfty S i
  proj_emb x := by
    change rho S i i x = x
    rw [rho_eq S (le_refl i) (le_refl i) x, S.proj_id, S.emb_id]
  emb_proj_le σ j := by
    change rho S i j (σ i) ≤ σ j
    rcases S.semidirected i j with ⟨k, hik, hjk⟩
    rw [rho_eq S hik hjk (σ i), ← σ.compat hik]
    calc
      (S.ep hjk).proj ((S.ep hik).emb ((S.ep hik).proj (σ k)))
        ≤ (S.ep hjk).proj (σ k) := (S.ep hjk).proj.monotone ((S.ep hik).emb_proj_le (σ k))
      _ = σ j := σ.compat hjk

/-! ### Commutativity and Universal Property as Limit -/

/-- For `i ≤ j`, `(S.ep hij).proj.comp (Bilimit.projInfty S j) = Bilimit.projInfty S i`. -/
@[simp]
theorem proj_comp_projInfty (S : DirectedEPDiagram.{v, w, u, t})
    {i j : S.index} (hij : i ≤ j) :
    (S.ep hij).proj.comp (projInfty S j) = projInfty S i := by
  ext σ
  exact σ.compat hij

/-- For `i ≤ j`, `(Bilimit.embInfty S j).comp (S.ep hij).emb = Bilimit.embInfty S i`. -/
@[simp]
theorem embInfty_comp_emb (S : DirectedEPDiagram.{v, w, u, t})
    {i j : S.index} (hij : i ≤ j) :
    (embInfty S j).comp (S.ep hij).emb = embInfty S i := by
  ext x j'
  change rho S j j' ((S.ep hij).emb x) = rho S i j' x
  rcases S.semidirected j j' with ⟨k, hjk, hj'k⟩
  have hik : i ≤ k := le_trans hij hjk
  rw [rho_eq S hjk hj'k ((S.ep hij).emb x), rho_eq S hik hj'k x, ← S.emb_comp hij hjk hik x]

/-- Mediating Scott continuous map `E → Bilimit.dcpo S` into the bilimit for a cone
`f : ∀ i : S.index, DCPOHom E (S.dcpo i)` satisfying `(S.ep hij).proj.comp (f j) = f i`. -/
def coneHom (S : DirectedEPDiagram.{v, w, u, t}) {E : DCPO.{v, u', t'}}
    (f : ∀ i : S.index, DCPOHom E (S.dcpo i))
    (hf : ∀ ⦃i j : S.index⦄ (hij : i ≤ j), (S.ep hij).proj.comp (f j) = f i) :
    DCPOHom E (dcpo S) where
  toFun y :=
    { toFun := fun i ↦ f i y
      compat := fun {i j} hij ↦ congrArg (fun φ ↦ φ y) (hf hij) }
  continuous _ α h := by
    refine ⟨fun a i ↦ (f i).monotone (E.le_sup α h a), fun τ hτ i ↦ ?_⟩
    change f i (E.sup α h) ≤ τ i
    rw [(f i).map_sup α h]
    exact (S.dcpo i).sup_le _ _ (τ i) (fun a ↦ hτ a i)

/-- Evaluation rule for `Bilimit.coneHom`. -/
@[simp]
theorem coneHom_apply (S : DirectedEPDiagram.{v, w, u, t}) {E : DCPO.{v, u', t'}}
    (f : ∀ i : S.index, DCPOHom E (S.dcpo i))
    (hf : ∀ ⦃i j : S.index⦄ (hij : i ≤ j), (S.ep hij).proj.comp (f j) = f i)
    (y : E) (i : S.index) :
    coneHom S f hf y i = f i y :=
  rfl

/-- `Bilimit.projInfty S i` composed with `Bilimit.coneHom S f hf` equals `f i`. -/
@[simp]
theorem projInfty_comp_coneHom (S : DirectedEPDiagram.{v, w, u, t})
    {E : DCPO.{v, u', t'}} (f : ∀ i : S.index, DCPOHom E (S.dcpo i))
    (hf : ∀ ⦃i j : S.index⦄ (hij : i ≤ j), (S.ep hij).proj.comp (f j) = f i)
    (i : S.index) :
    (projInfty S i).comp (coneHom S f hf) = f i :=
  DCPOHom.ext fun _ ↦ rfl

/-- Uniqueness of the mediating Scott continuous map `Bilimit.coneHom S f hf` into the
bilimit. -/
theorem coneHom_unique (S : DirectedEPDiagram.{v, w, u, t})
    {E : DCPO.{v, u', t'}} (f : ∀ i : S.index, DCPOHom E (S.dcpo i))
    (hf : ∀ ⦃i j : S.index⦄ (hij : i ≤ j), (S.ep hij).proj.comp (f j) = f i)
    (k : DCPOHom E (dcpo S))
    (hk : ∀ i : S.index, (projInfty S i).comp k = f i) :
    k = coneHom S f hf := by
  ext y i
  exact congrArg (fun φ ↦ φ y) (hk i)

/-! ### Approximation of Elements and Universal Property as Colimit -/

/-- For any `σ : Bilimit.dcpo S`, the family `i ↦ Bilimit.embInfty S i (σ i)` is monotone in
`i : S.index`. -/
theorem embInfty_projInfty_mono (S : DirectedEPDiagram.{v, w, u, t}) (σ : dcpo S) :
    Monotone (fun i : S.index ↦ embInfty S i (σ i)) := by
  intro i j hij k
  change rho S i k (σ i) ≤ rho S j k (σ j)
  rcases S.semidirected j k with ⟨m, hjm, hkm⟩
  have him : i ≤ m := le_trans hij hjm
  rw [rho_eq S him hkm (σ i), rho_eq S hjm hkm (σ j), ← σ.compat hij,
    S.emb_comp hij hjm him]
  exact ((S.ep hkm).proj.comp (S.ep hjm).emb).monotone ((S.ep hij).emb_proj_le (σ j))

/-- Every element `σ` of `Bilimit.dcpo S` equals the directed supremum of
`i ↦ Bilimit.embInfty S i (σ i)`. -/
theorem eq_sup_embInfty_projInfty (S : DirectedEPDiagram.{v, w, u, t}) (σ : dcpo S) :
    σ = (dcpo S).sup (fun i : S.index ↦ embInfty S i (σ i))
      (S.directed.image (embInfty_projInfty_mono S σ)) := by
  ext j
  rw [sup_apply]
  apply le_antisymm
  · calc
      σ j = (S.ep (le_refl j)).proj ((S.ep (le_refl j)).emb (σ j)) := by
            rw [S.proj_id, S.emb_id]
      _ = rho S j j (σ j) := (rho_eq S (le_refl j) (le_refl j) (σ j)).symm
      _ = embInfty S j (σ j) j := rfl
      _ ≤ (S.dcpo j).sup (fun i ↦ embInfty S i (σ i) j) _ :=
            (S.dcpo j).le_sup (fun i ↦ embInfty S i (σ i) j) _ j
  · refine (S.dcpo j).sup_le _ _ (σ j) fun i ↦ ?_
    exact (epPairInfty S i).emb_proj_le σ j

/-- The family `i ↦ (Bilimit.embInfty S i).comp (Bilimit.projInfty S i)` is directed in the
exponential `DCPO.exp (Bilimit.dcpo S) (Bilimit.dcpo S)`. -/
theorem isDirected_embInfty_comp_projInfty (S : DirectedEPDiagram.{v, w, u, t}) :
    IsDirected (P := DCPO.exp (dcpo S) (dcpo S))
      (fun i : S.index ↦ (embInfty S i).comp (projInfty S i)) := by
  refine ⟨S.nonempty, fun i j ↦ ?_⟩
  rcases S.semidirected i j with ⟨k, hik, hjk⟩
  exact ⟨k, fun σ ↦ embInfty_projInfty_mono S σ hik,
    fun σ ↦ embInfty_projInfty_mono S σ hjk⟩

/-- The identity `DCPOHom.id (Bilimit.dcpo S)` is the supremum of
`i ↦ (Bilimit.embInfty S i).comp (Bilimit.projInfty S i)` in
`DCPO.exp (Bilimit.dcpo S) (Bilimit.dcpo S)`. -/
theorem isSupremum_embInfty_comp_projInfty (S : DirectedEPDiagram.{v, w, u, t}) :
    IsSupremum (P := DCPO.exp (dcpo S) (dcpo S))
      (fun i : S.index ↦ (embInfty S i).comp (projInfty S i))
      (DCPOHom.id (dcpo S)) := by
  refine ⟨fun i σ ↦ (epPairInfty S i).emb_proj_le σ, fun f hf σ ↦ ?_⟩
  calc
    σ = (dcpo S).sup (fun i : S.index ↦ embInfty S i (σ i))
          (S.directed.image (embInfty_projInfty_mono S σ)) :=
          eq_sup_embInfty_projInfty S σ
    _ ≤ f σ := (dcpo S).sup_le _ _ (f σ) fun i ↦ hf i σ

/-- In `DCPO.exp (Bilimit.dcpo S) (Bilimit.dcpo S)`, the directed supremum of
`i ↦ (Bilimit.embInfty S i).comp (Bilimit.projInfty S i)` equals `DCPOHom.id (Bilimit.dcpo S)`. -/
theorem sup_embInfty_comp_projInfty (S : DirectedEPDiagram.{v, w, u, t}) :
    (DCPO.exp (dcpo S) (dcpo S)).sup
      (fun i : S.index ↦ (embInfty S i).comp (projInfty S i))
      (isDirected_embInfty_comp_projInfty S) =
    DCPOHom.id (dcpo S) :=
  (DCPO.exp (dcpo S) (dcpo S)).sup_eq_of_isSupremum _ _
    (isSupremum_embInfty_comp_projInfty S)

/-- For any cocone `g : ∀ i : S.index, DCPOHom (S.dcpo i) E` and `σ : Bilimit.dcpo S`, the
family `i ↦ g i (σ i)` is directed in `E`. -/
theorem isDirected_cocone (S : DirectedEPDiagram.{v, w, u, t})
    {E : DCPO.{v, u', t'}} (g : ∀ i : S.index, DCPOHom (S.dcpo i) E)
    (hg : ∀ ⦃i j : S.index⦄ (hij : i ≤ j), (g j).comp (S.ep hij).emb = g i)
    (σ : dcpo S) :
    IsDirected (fun i : S.index ↦ g i (σ i)) := by
  refine ⟨S.nonempty, fun i j ↦ ?_⟩
  rcases S.semidirected i j with ⟨k, hik, hjk⟩
  refine ⟨k, ?_, ?_⟩
  · calc
      g i (σ i)
        = g i ((S.ep hik).proj (σ k)) := by rw [σ.compat hik]
      _ = g k ((S.ep hik).emb ((S.ep hik).proj (σ k))) :=
            (congrArg (fun φ ↦ φ ((S.ep hik).proj (σ k))) (hg hik)).symm
      _ ≤ g k (σ k) := (g k).monotone ((S.ep hik).emb_proj_le (σ k))
  · calc
      g j (σ j)
        = g j ((S.ep hjk).proj (σ k)) := by rw [σ.compat hjk]
      _ = g k ((S.ep hjk).emb ((S.ep hjk).proj (σ k))) :=
            (congrArg (fun φ ↦ φ ((S.ep hjk).proj (σ k))) (hg hjk)).symm
      _ ≤ g k (σ k) := (g k).monotone ((S.ep hjk).emb_proj_le (σ k))

/-- Mediating Scott continuous map `Bilimit.dcpo S → E` out of the bilimit for a cocone
`g : ∀ i : S.index, DCPOHom (S.dcpo i) E` satisfying `(g j).comp (S.ep hij).emb = g i`. -/
def coconeHom (S : DirectedEPDiagram.{v, w, u, t}) {E : DCPO.{v, u', t'}}
    (g : ∀ i : S.index, DCPOHom (S.dcpo i) E)
    (hg : ∀ ⦃i j : S.index⦄ (hij : i ≤ j), (g j).comp (S.ep hij).emb = g i) :
    DCPOHom (dcpo S) E where
  toFun σ := E.sup (fun i : S.index ↦ g i (σ i)) (isDirected_cocone S g hg σ)
  continuous := by
    have hmono : Monotone
        (fun σ : dcpo S ↦ E.sup (fun i : S.index ↦ g i (σ i))
          (isDirected_cocone S g hg σ)) := by
      intro σ τ hστ
      exact E.sup_mono (isDirected_cocone S g hg σ) (isDirected_cocone S g hg τ)
        fun i ↦ (g i).monotone (hστ i)
    refine (isScottContinuous_iff_le_sup hmono).mpr fun J α h ↦ ?_
    refine E.sup_le _ _ _ fun i ↦ ?_
    change g i ((dcpo S).sup α h i) ≤ _
    rw [sup_apply, (g i).map_sup (fun a ↦ α a i) (isDirected_eval h i)]
    refine E.sup_le _ _ _ fun a ↦ ?_
    have h1 : g i (α a i) ≤
        E.sup (fun i' ↦ g i' (α a i')) (isDirected_cocone S g hg (α a)) :=
      E.le_sup (fun i' ↦ g i' (α a i')) (isDirected_cocone S g hg (α a)) i
    have h2 : E.sup (fun i' ↦ g i' (α a i')) (isDirected_cocone S g hg (α a)) ≤
        E.sup (fun a' ↦ E.sup (fun i' ↦ g i' (α a' i'))
          (isDirected_cocone S g hg (α a'))) (h.image hmono) :=
      E.le_sup (fun a' ↦ E.sup (fun i' ↦ g i' (α a' i'))
        (isDirected_cocone S g hg (α a'))) (h.image hmono) a
    exact le_trans h1 h2

/-- Evaluation rule for `Bilimit.coconeHom`. -/
@[simp]
theorem coconeHom_apply (S : DirectedEPDiagram.{v, w, u, t})
    {E : DCPO.{v, u', t'}} (g : ∀ i : S.index, DCPOHom (S.dcpo i) E)
    (hg : ∀ ⦃i j : S.index⦄ (hij : i ≤ j), (g j).comp (S.ep hij).emb = g i)
    (σ : dcpo S) :
    coconeHom S g hg σ =
      E.sup (fun i : S.index ↦ g i (σ i)) (isDirected_cocone S g hg σ) :=
  rfl

/-- `Bilimit.coconeHom S g hg` composed with `Bilimit.embInfty S i` equals `g i`. -/
@[simp]
theorem coconeHom_comp_embInfty (S : DirectedEPDiagram.{v, w, u, t})
    {E : DCPO.{v, u', t'}} (g : ∀ i : S.index, DCPOHom (S.dcpo i) E)
    (hg : ∀ ⦃i j : S.index⦄ (hij : i ≤ j), (g j).comp (S.ep hij).emb = g i)
    (i : S.index) :
    (coconeHom S g hg).comp (embInfty S i) = g i := by
  ext x
  change E.sup (fun j : S.index ↦ g j (rho S i j x)) _ = g i x
  apply le_antisymm
  · refine E.sup_le _ _ (g i x) fun j ↦ ?_
    rcases S.semidirected i j with ⟨k, hik, hjk⟩
    calc
      g j (rho S i j x)
        = g j ((S.ep hjk).proj ((S.ep hik).emb x)) := by rw [rho_eq S hik hjk x]
      _ = g k ((S.ep hjk).emb ((S.ep hjk).proj ((S.ep hik).emb x))) :=
            (congrArg (fun φ ↦ φ ((S.ep hjk).proj ((S.ep hik).emb x))) (hg hjk)).symm
      _ ≤ g k ((S.ep hik).emb x) := (g k).monotone ((S.ep hjk).emb_proj_le ((S.ep hik).emb x))
      _ = g i x := congrArg (fun φ ↦ φ x) (hg hik)
  · calc
      g i x
        = g i ((S.ep (le_refl i)).proj ((S.ep (le_refl i)).emb x)) := by
            rw [S.proj_id, S.emb_id]
      _ = g i (rho S i i x) := by rw [rho_eq S (le_refl i) (le_refl i) x]
      _ ≤ E.sup (fun j : S.index ↦ g j (rho S i j x)) _ :=
            E.le_sup (fun j : S.index ↦ g j (rho S i j x)) _ i

/-- Uniqueness of the mediating Scott continuous map `Bilimit.coconeHom S g hg` out of the
bilimit. -/
theorem coconeHom_unique (S : DirectedEPDiagram.{v, w, u, t})
    {E : DCPO.{v, u', t'}} (g : ∀ i : S.index, DCPOHom (S.dcpo i) E)
    (hg : ∀ ⦃i j : S.index⦄ (hij : i ≤ j), (g j).comp (S.ep hij).emb = g i)
    (k : DCPOHom (dcpo S) E)
    (hk : ∀ i : S.index, k.comp (embInfty S i) = g i) :
    k = coconeHom S g hg := by
  ext σ
  let hdir := S.directed.image (embInfty_projInfty_mono S σ)
  calc
    k σ
      = k ((dcpo S).sup (fun i : S.index ↦ embInfty S i (σ i)) hdir) :=
          congrArg k (eq_sup_embInfty_projInfty S σ)
    _ = E.sup (fun i : S.index ↦ k (embInfty S i (σ i))) (hdir.image k.monotone) :=
          k.map_sup (fun i : S.index ↦ embInfty S i (σ i)) hdir
    _ = coconeHom S g hg σ := by
          rw [coconeHom_apply]
          apply le_antisymm
          · refine E.sup_le _ _ _ fun i ↦ ?_
            exact le_of_eq_of_le (congrArg (fun φ ↦ φ (σ i)) (hk i))
              (E.le_sup (fun j ↦ g j (σ j)) (isDirected_cocone S g hg σ) i)
          · refine E.sup_le _ _ _ fun i ↦ ?_
            exact le_of_eq_of_le (congrArg (fun φ ↦ φ (σ i)) (hk i)).symm
              (E.le_sup (fun j ↦ k (embInfty S j (σ j))) (hdir.image k.monotone) i)

/-! ### Local Smallness of Bilimits -/

/-- The bilimit of locally small `v`-dcpos is locally small. -/
def isLocallySmall (S : DirectedEPDiagram.{v, w, u, t})
    (h : ∀ i : S.index, (S.dcpo i).IsLocallySmall) :
    (dcpo S).IsLocallySmall := by
  intro σ τ
  refine ⟨∀ i : S.index, (h i (σ i) (τ i)).1, ?_⟩
  exact
    { toFun := fun f ↦ ⟨⟨fun i ↦ ((h i (σ i) (τ i)).2 (f i)).down.down⟩⟩
      invFun := fun hle i ↦ (h i (σ i) (τ i)).2.symm ⟨⟨hle.down.down i⟩⟩
      left_inv := fun f ↦ funext fun i ↦ (h i (σ i) (τ i)).2.left_inv (f i)
      right_inv := fun _ ↦ Subsingleton.elim _ _ }

end Bilimit

end Papers.arxiv_2407_06952
