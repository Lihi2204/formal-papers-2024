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

public import Papers.arxiv_2407_06952.ScottContinuous

/-!
# Products and Exponentials

Formalizes Section 6 (`sec:products-and-exponentials`) of Tom de Jong,
*Domain theory in univalent foundations I: Directed complete posets and Scott's $D_\infty$*
(`arXiv:2407.06952v1`).

## Main declarations

- `Papers.arxiv_2407_06952.DCPO.prod`, `Papers.arxiv_2407_06952.PointedDCPO.prod`:
  binary products of $\mathcal{V}$-dcpos and pointed $\mathcal{V}$-dcpos with componentwise
  order and componentwise directed suprema.
- `Papers.arxiv_2407_06952.DCPO.fstHom`, `Papers.arxiv_2407_06952.DCPO.sndHom`,
  `Papers.arxiv_2407_06952.DCPO.prodMkHom`, `Papers.arxiv_2407_06952.DCPO.fstHom_prodMkHom`,
  `Papers.arxiv_2407_06952.DCPO.sndHom_prodMkHom`,
  `Papers.arxiv_2407_06952.DCPO.prodMkHom_unique`,
  `Papers.arxiv_2407_06952.DCPO.prodMapHom`:
  Scott continuous projections, pairing, universal property, and functorial action for binary
  products.
- `Papers.arxiv_2407_06952.isScottContinuous_prod_iff`:
  a map out of a binary product is Scott continuous if and only if it is Scott continuous in
  each argument separately.
- `Papers.arxiv_2407_06952.DCPO.exp`, `Papers.arxiv_2407_06952.PointedDCPO.exp`,
  `Papers.arxiv_2407_06952.DCPOHom.postcompHom`,
  `Papers.arxiv_2407_06952.DCPOHom.precompHom`:
  exponentials $E^D$ of $\mathcal{V}$-dcpos and pointed $\mathcal{V}$-dcpos with pointwise
  order and pointwise directed suprema, together with Scott continuous post- and pre-composition.
- `Papers.arxiv_2407_06952.DCPO.evalHom`, `Papers.arxiv_2407_06952.DCPO.curryHom`,
  `Papers.arxiv_2407_06952.DCPO.evalHom_curryHom`,
  `Papers.arxiv_2407_06952.DCPO.curryHom_unique`:
  Scott continuous evaluation, currying, and the universal property of exponentials.
- `Papers.arxiv_2407_06952.isChain_iterate_bot`, `Papers.arxiv_2407_06952.PointedDCPO.lfp`,
  `Papers.arxiv_2407_06952.PointedDCPO.lfp_fixed`,
  `Papers.arxiv_2407_06952.PointedDCPO.lfp_least`,
  `Papers.arxiv_2407_06952.PointedDCPO.lfpHom`:
  Kleene's least fixed point theorem and Scott continuity of the least fixed point operator.

## Source correspondence

- `part-1.tex`, Section 6:
  - Definition 6.1 & Remark 6.2: `DCPO.prod`, `PointedDCPO.prod`
  - Proposition 6.3:
    `DCPO.fstHom`, `DCPO.sndHom`, `DCPO.prodMkHom`, `DCPO.fstHom_prodMkHom`,
    `DCPO.sndHom_prodMkHom`, `DCPO.prodMkHom_unique`
  - Lemma 6.4: `isScottContinuous_prod_iff`
  - Definition 6.5 & Remark 6.6:
    `DCPO.exp`, `PointedDCPO.exp`
  - Proposition 6.7:
    `DCPO.evalHom`, `DCPO.curryHom`, `DCPO.evalHom_curryHom`, `DCPO.curryHom_unique`
  - Theorem 6.8:
    `isChain_iterate_bot`, `PointedDCPO.lfp`, `PointedDCPO.lfp_fixed`,
    `PointedDCPO.lfp_least`, `PointedDCPO.lfpHom`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_06952

universe v u u₁ u₂ u₃ u₄ t t₁ t₂ t₃ t₄

/-! ### Products of (Pointed) dcpos -/

/-- The first projection of a directed family in a product preorder is directed. -/
theorem IsDirected.fst {I : Type v} {P : Type u₁} {Q : Type u₂} [Preorder P] [Preorder Q]
    {α : I → P × Q} (h : IsDirected α) : IsDirected (Prod.fst ∘ α) :=
  ⟨h.1, fun i j ↦ let ⟨k, hik, hjk⟩ := h.2 i j; ⟨k, hik.1, hjk.1⟩⟩

/-- The second projection of a directed family in a product preorder is directed. -/
theorem IsDirected.snd {I : Type v} {P : Type u₁} {Q : Type u₂} [Preorder P] [Preorder Q]
    {α : I → P × Q} (h : IsDirected α) : IsDirected (Prod.snd ∘ α) :=
  ⟨h.1, fun i j ↦ let ⟨k, hik, hjk⟩ := h.2 i j; ⟨k, hik.2, hjk.2⟩⟩

/-- The binary product `D₁ × D₂` of two `v`-dcpos, ordered componentwise with componentwise
directed suprema. -/
def DCPO.prod (D₁ : DCPO.{v, u₁, t₁}) (D₂ : DCPO.{v, u₂, t₂}) :
    DCPO.{v, max u₁ u₂, max t₁ t₂} where
  Carrier := D₁ × D₂
  le p q := ⟨p.1 ≤ q.1 ∧ p.2 ≤ q.2⟩
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans hpq hqr := ⟨le_trans hpq.1 hqr.1, le_trans hpq.2 hqr.2⟩
  le_antisymm hpq hqp := Prod.ext (le_antisymm hpq.1 hqp.1) (le_antisymm hpq.2 hqp.2)
  sup α h := (D₁.sup (Prod.fst ∘ α) (IsDirected.fst h), D₂.sup (Prod.snd ∘ α) (IsDirected.snd h))
  le_sup α h i :=
    ⟨D₁.le_sup (Prod.fst ∘ α) (IsDirected.fst h) i,
     D₂.le_sup (Prod.snd ∘ α) (IsDirected.snd h) i⟩
  sup_le α h y hy :=
    ⟨D₁.sup_le (Prod.fst ∘ α) (IsDirected.fst h) y.1 (fun i ↦ (hy i).1),
     D₂.sup_le (Prod.snd ∘ α) (IsDirected.snd h) y.2 (fun i ↦ (hy i).2)⟩

@[simp]
theorem DCPO.prod_sup {D₁ : DCPO.{v, u₁, t₁}} {D₂ : DCPO.{v, u₂, t₂}}
    {I : Type v} (α : I → DCPO.prod D₁ D₂) (h : IsDirected α) :
    (DCPO.prod D₁ D₂).sup α h =
      (D₁.sup (Prod.fst ∘ α) h.fst, D₂.sup (Prod.snd ∘ α) h.snd) :=
  rfl

@[simp]
theorem DCPO.prod_chainSup {D₁ : DCPO.{v, u₁, t₁}} {D₂ : DCPO.{v, u₂, t₂}}
    (x : ℕ → DCPO.prod D₁ D₂) (hx : IsChain x) :
    (DCPO.prod D₁ D₂).chainSup x hx =
      (D₁.chainSup (fun n ↦ (x n).1) (fun n ↦ (hx n).1),
       D₂.chainSup (fun n ↦ (x n).2) (fun n ↦ (hx n).2)) :=
  rfl

/-- The binary product `D₁ × D₂` of two pointed `v`-dcpos is a pointed `v`-dcpo with
least element `(D₁.bot, D₂.bot)`. -/
def PointedDCPO.prod (D₁ : PointedDCPO.{v, u₁, t₁}) (D₂ : PointedDCPO.{v, u₂, t₂}) :
    PointedDCPO.{v, max u₁ u₂, max t₁ t₂} where
  toDCPO := DCPO.prod D₁.toDCPO D₂.toDCPO
  bot := (D₁.bot, D₂.bot)
  bot_le p := ⟨D₁.bot_le p.1, D₂.bot_le p.2⟩

@[simp]
theorem PointedDCPO.prod_bot (D₁ : PointedDCPO.{v, u₁, t₁})
    (D₂ : PointedDCPO.{v, u₂, t₂}) :
    (PointedDCPO.prod D₁ D₂).bot = (D₁.bot, D₂.bot) :=
  rfl

@[simp]
theorem PointedDCPO.prod_sup {D₁ : PointedDCPO.{v, u₁, t₁}} {D₂ : PointedDCPO.{v, u₂, t₂}}
    {I : Type v} (α : I → PointedDCPO.prod D₁ D₂) (h : IsDirected α) :
    (PointedDCPO.prod D₁ D₂).sup α h =
      (D₁.sup (Prod.fst ∘ α) h.fst, D₂.sup (Prod.snd ∘ α) h.snd) :=
  rfl

/-- Binary products preserve local smallness. -/
def DCPO.prod_isLocallySmall {D₁ : DCPO.{v, u₁, t₁}} {D₂ : DCPO.{v, u₂, t₂}}
    (h₁ : D₁.IsLocallySmall) (h₂ : D₂.IsLocallySmall) :
    (DCPO.prod D₁ D₂).IsLocallySmall := by
  intro p q
  refine ⟨(h₁ p.1 q.1).1 × (h₂ p.2 q.2).1, ?_⟩
  exact
    { toFun := fun ⟨a, b⟩ ↦ ⟨⟨⟨((h₁ p.1 q.1).2 a).down.down, ((h₂ p.2 q.2).2 b).down.down⟩⟩⟩
      invFun := fun h ↦
        ((h₁ p.1 q.1).2.symm ⟨⟨h.down.down.1⟩⟩, (h₂ p.2 q.2).2.symm ⟨⟨h.down.down.2⟩⟩)
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext
        ((h₁ p.1 q.1).2.left_inv a) ((h₂ p.2 q.2).2.left_inv b)
      right_inv := fun _ ↦ Subsingleton.elim _ _ }

/-! ### Universal Property of Binary Products -/

/-- First projection `D₁ × D₂ → D₁` as a Scott continuous map. -/
def DCPO.fstHom (D₁ : DCPO.{v, u₁, t₁}) (D₂ : DCPO.{v, u₂, t₂}) :
    DCPOHom (DCPO.prod D₁ D₂) D₁ where
  toFun := Prod.fst
  continuous _ α h := D₁.isSupremum_sup (Prod.fst ∘ α) (IsDirected.fst h)

@[simp]
theorem DCPO.fstHom_apply (D₁ : DCPO.{v, u₁, t₁}) (D₂ : DCPO.{v, u₂, t₂})
    (p : D₁ × D₂) :
    DCPO.fstHom D₁ D₂ p = p.1 :=
  rfl

/-- Second projection `D₁ × D₂ → D₂` as a Scott continuous map. -/
def DCPO.sndHom (D₁ : DCPO.{v, u₁, t₁}) (D₂ : DCPO.{v, u₂, t₂}) :
    DCPOHom (DCPO.prod D₁ D₂) D₂ where
  toFun := Prod.snd
  continuous _ α h := D₂.isSupremum_sup (Prod.snd ∘ α) (IsDirected.snd h)

@[simp]
theorem DCPO.sndHom_apply (D₁ : DCPO.{v, u₁, t₁}) (D₂ : DCPO.{v, u₂, t₂})
    (p : D₁ × D₂) :
    DCPO.sndHom D₁ D₂ p = p.2 :=
  rfl

/-- Pairing `(f, g) : E → D₁ × D₂` of two Scott continuous maps `f : E → D₁` and
`g : E → D₂`. -/
def DCPO.prodMkHom {E : DCPO.{v, u₃, t₃}} {D₁ : DCPO.{v, u₁, t₁}} {D₂ : DCPO.{v, u₂, t₂}}
    (f : DCPOHom E D₁) (g : DCPOHom E D₂) :
    DCPOHom E (DCPO.prod D₁ D₂) where
  toFun e := (f e, g e)
  continuous _ α h := by
    refine ⟨fun i ↦ ⟨f.monotone (E.le_sup α h i), g.monotone (E.le_sup α h i)⟩, ?_⟩
    intro y hy
    exact ⟨(f.continuous α h).2 y.1 (fun i ↦ (hy i).1),
           (g.continuous α h).2 y.2 (fun i ↦ (hy i).2)⟩

@[simp]
theorem DCPO.prodMkHom_apply {E : DCPO.{v, u₃, t₃}} {D₁ : DCPO.{v, u₁, t₁}}
    {D₂ : DCPO.{v, u₂, t₂}} (f : DCPOHom E D₁) (g : DCPOHom E D₂) (e : E) :
    DCPO.prodMkHom f g e = (f e, g e) :=
  rfl

/-- First projection commutes with pairing `DCPO.prodMkHom`. -/
@[simp]
theorem DCPO.fstHom_prodMkHom {E : DCPO.{v, u₃, t₃}} {D₁ : DCPO.{v, u₁, t₁}}
    {D₂ : DCPO.{v, u₂, t₂}} (f : DCPOHom E D₁) (g : DCPOHom E D₂) :
    (DCPO.fstHom D₁ D₂).comp (DCPO.prodMkHom f g) = f :=
  DCPOHom.ext fun _ ↦ rfl

/-- Second projection commutes with pairing `DCPO.prodMkHom`. -/
@[simp]
theorem DCPO.sndHom_prodMkHom {E : DCPO.{v, u₃, t₃}} {D₁ : DCPO.{v, u₁, t₁}}
    {D₂ : DCPO.{v, u₂, t₂}} (f : DCPOHom E D₁) (g : DCPOHom E D₂) :
    (DCPO.sndHom D₁ D₂).comp (DCPO.prodMkHom f g) = g :=
  DCPOHom.ext fun _ ↦ rfl

/-- Uniqueness in the universal property of the binary product of dcpos. -/
theorem DCPO.prodMkHom_unique {E : DCPO.{v, u₃, t₃}} {D₁ : DCPO.{v, u₁, t₁}}
    {D₂ : DCPO.{v, u₂, t₂}} (f : DCPOHom E D₁) (g : DCPOHom E D₂)
    (k : DCPOHom E (DCPO.prod D₁ D₂))
    (hf : (DCPO.fstHom D₁ D₂).comp k = f)
    (hg : (DCPO.sndHom D₁ D₂).comp k = g) :
    k = DCPO.prodMkHom f g := by
  ext e
  exact Prod.ext
    (congrArg (fun φ ↦ φ e) hf)
    (congrArg (fun φ ↦ φ e) hg)

/-- Functorial action of binary product on Scott continuous maps. -/
def DCPO.prodMapHom {D₁ : DCPO.{v, u₁, t₁}} {E₁ : DCPO.{v, u₂, t₂}}
    {D₂ : DCPO.{v, u₃, t₃}} {E₂ : DCPO.{v, u₄, t₄}}
    (f : DCPOHom D₁ E₁) (g : DCPOHom D₂ E₂) :
    DCPOHom (DCPO.prod D₁ D₂) (DCPO.prod E₁ E₂) :=
  DCPO.prodMkHom (f.comp (DCPO.fstHom D₁ D₂)) (g.comp (DCPO.sndHom D₁ D₂))

@[simp]
theorem DCPO.prodMapHom_apply {D₁ : DCPO.{v, u₁, t₁}} {E₁ : DCPO.{v, u₂, t₂}}
    {D₂ : DCPO.{v, u₃, t₃}} {E₂ : DCPO.{v, u₄, t₄}}
    (f : DCPOHom D₁ E₁) (g : DCPOHom D₂ E₂) (p : D₁ × D₂) :
    DCPO.prodMapHom f g p = (f p.1, g p.2) :=
  rfl

/-! ### Continuity in Both Arguments -/

/-- Composition of Scott continuous maps is Scott continuous. -/
theorem IsScottContinuous.comp {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}}
    {F : DCPO.{v, u₃, t₃}} {g : E → F} {f : D → E}
    (hg : IsScottContinuous E F g) (hf : IsScottContinuous D E f) :
    IsScottContinuous D F (g ∘ f) :=
  ((DCPOHom.mk g hg).comp (DCPOHom.mk f hf)).continuous

/-- A map `f : D₁ × D₂ → E` is Scott continuous if and only if it is Scott continuous in
each argument separately. -/
theorem isScottContinuous_prod_iff
    (D₁ : DCPO.{v, u₁, t₁}) (D₂ : DCPO.{v, u₂, t₂}) (E : DCPO.{v, u₃, t₃})
    (f : D₁ × D₂ → E) :
    IsScottContinuous (DCPO.prod D₁ D₂) E f ↔
      (∀ x : D₁, IsScottContinuous D₂ E (fun y ↦ f (x, y))) ∧
      (∀ y : D₂, IsScottContinuous D₁ E (fun x ↦ f (x, y))) := by
  constructor
  · intro hf
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · exact hf.comp (DCPO.prodMkHom (DCPOHom.const D₂ x) (DCPOHom.id D₂)).continuous
    · exact hf.comp (DCPO.prodMkHom (DCPOHom.id D₁) (DCPOHom.const D₁ y)).continuous
  · rintro ⟨hx, hy⟩
    have hfmono : Monotone f := by
      intro p q hpq
      exact le_trans ((hy p.2).monotone hpq.1) ((hx q.1).monotone hpq.2)
    refine (isScottContinuous_iff_le_sup hfmono).mpr fun I α h ↦ ?_
    let α₁ : I → D₁ := Prod.fst ∘ α
    let α₂ : I → D₂ := Prod.snd ∘ α
    have h₁ : IsDirected α₁ := IsDirected.fst h
    have h₂ : IsDirected α₂ := IsDirected.snd h
    change f (D₁.sup α₁ h₁, D₂.sup α₂ h₂) ≤ E.sup (f ∘ α) (h.image hfmono)
    rw [(hy (D₂.sup α₂ h₂)).map_sup α₁ h₁]
    refine E.sup_le _ _ _ fun i ↦ ?_
    change f (α₁ i, D₂.sup α₂ h₂) ≤ E.sup (f ∘ α) (h.image hfmono)
    rw [(hx (α₁ i)).map_sup α₂ h₂]
    refine E.sup_le _ _ _ fun j ↦ ?_
    rcases h.2 i j with ⟨k, hik, hjk⟩
    have hle : (α₁ i, α₂ j) ≤ α k := ⟨hik.1, hjk.2⟩
    exact le_trans (hfmono hle) (E.le_sup (f ∘ α) (h.image hfmono) k)

/-! ### Exponentials of (Pointed) dcpos -/

/-- Pointwise evaluation of a directed family of Scott continuous functions is directed. -/
theorem isDirected_eval_aux {I : Type v} {D : DCPO.{v, u₁, t₁}}
    {E : DCPO.{v, u₂, t₂}} (α : I → DCPOHom D E)
    (h : Nonempty I ∧ ∀ i j : I, ∃ k : I,
      (∀ x : D, α i x ≤ α k x) ∧ (∀ x : D, α j x ≤ α k x))
    (x : D) :
    IsDirected (fun i ↦ α i x) :=
  ⟨h.1, fun i j ↦ let ⟨k, hik, hjk⟩ := h.2 i j; ⟨k, hik x, hjk x⟩⟩

/-- Pointwise supremum of a directed family of Scott continuous functions is Scott continuous. -/
theorem isScottContinuous_expSup {I : Type v} {D : DCPO.{v, u₁, t₁}}
    {E : DCPO.{v, u₂, t₂}} (α : I → DCPOHom D E)
    (h : Nonempty I ∧ ∀ i j : I, ∃ k : I,
      (∀ x : D, α i x ≤ α k x) ∧ (∀ x : D, α j x ≤ α k x)) :
    IsScottContinuous D E (fun x ↦ E.sup (fun i ↦ α i x) (isDirected_eval_aux α h x)) := by
  have hmono : Monotone (fun x ↦ E.sup (fun i ↦ α i x) (isDirected_eval_aux α h x)) := by
    intro x y hxy
    exact E.sup_mono (isDirected_eval_aux α h x) (isDirected_eval_aux α h y)
      fun i ↦ (α i).monotone hxy
  refine (isScottContinuous_iff_le_sup hmono).mpr fun J β hβ ↦ ?_
  refine E.sup_le _ _ _ fun i ↦ ?_
  rw [(α i).map_sup β hβ]
  refine E.sup_le _ _ _ fun j ↦ ?_
  have h1 : α i (β j) ≤ E.sup (fun i' ↦ α i' (β j)) (isDirected_eval_aux α h (β j)) :=
    E.le_sup (fun i' ↦ α i' (β j)) (isDirected_eval_aux α h (β j)) i
  have h2 : E.sup (fun i' ↦ α i' (β j)) (isDirected_eval_aux α h (β j)) ≤
      E.sup (fun j' ↦ E.sup (fun i' ↦ α i' (β j')) (isDirected_eval_aux α h (β j')))
        (hβ.image hmono) :=
    E.le_sup (fun j' ↦ E.sup (fun i' ↦ α i' (β j')) (isDirected_eval_aux α h (β j')))
      (hβ.image hmono) j
  exact le_trans h1 h2

/-- The exponential `E^D` of two `v`-dcpos `D` and `E`, whose carrier is `DCPOHom D E`
with pointwise order and pointwise directed suprema. -/
def DCPO.exp (D : DCPO.{v, u₁, t₁}) (E : DCPO.{v, u₂, t₂}) :
    DCPO.{v, max u₁ u₂, max u₁ t₂} where
  Carrier := DCPOHom D E
  le f g := ⟨∀ x : D, f x ≤ g x⟩
  le_refl _ _ := le_rfl
  le_trans hfg hgh x := le_trans (hfg x) (hgh x)
  le_antisymm hfg hgf := DCPOHom.ext fun x ↦ le_antisymm (hfg x) (hgf x)
  sup α h :=
    { toFun := fun x ↦ E.sup (fun i ↦ α i x) (isDirected_eval_aux α h x)
      continuous := isScottContinuous_expSup α h }
  le_sup α h i x := E.le_sup (fun i' ↦ α i' x) (isDirected_eval_aux α h x) i
  sup_le α h g hg x :=
    E.sup_le (fun i' ↦ α i' x) (isDirected_eval_aux α h x) (g x) (fun i ↦ hg i x)

instance {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}} :
    CoeFun (DCPO.exp D E) (fun _ ↦ D → E) :=
  ⟨fun f ↦ f.toFun⟩

/-- Extensionality for elements of `DCPO.exp D E`. -/
@[ext]
theorem DCPO.exp_ext {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}}
    {f g : DCPO.exp D E} (h : ∀ x : D, f x = g x) : f = g :=
  DCPOHom.ext h

/-- Pointwise evaluation of a directed family in `DCPO.exp D E` is directed in `E`. -/
theorem IsDirected.eval {I : Type v} {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}}
    {α : I → DCPO.exp D E} (h : IsDirected α) (x : D) :
    IsDirected (fun i ↦ α i x) :=
  isDirected_eval_aux α h x

@[simp]
theorem DCPO.exp_le_iff {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}}
    (f g : DCPO.exp D E) :
    f ≤ g ↔ ∀ x : D, f x ≤ g x :=
  Iff.rfl

@[simp]
theorem DCPO.exp_sup_apply {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}}
    {I : Type v} (α : I → DCPO.exp D E) (h : IsDirected α) (x : D) :
    (DCPO.exp D E).sup α h x = E.sup (fun i ↦ α i x) (IsDirected.eval h x) :=
  rfl

@[simp]
theorem DCPO.exp_chainSup_apply {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}}
    (f : ℕ → DCPO.exp D E) (hf : IsChain f) (x : D) :
    (DCPO.exp D E).chainSup f hf x =
      E.chainSup (fun n ↦ f n x) (fun n ↦ hf n x) :=
  rfl

/-- The exponential `E^D` of a `v`-dcpo `D` and a pointed `v`-dcpo `E` is a pointed `v`-dcpo
with least element given by the constant function at `E.bot`. -/
def PointedDCPO.exp (D : DCPO.{v, u₁, t₁}) (E : PointedDCPO.{v, u₂, t₂}) :
    PointedDCPO.{v, max u₁ u₂, max u₁ t₂} where
  toDCPO := DCPO.exp D E.toDCPO
  bot := DCPOHom.const D E.bot
  bot_le f x := E.bot_le (f x)

instance {D : DCPO.{v, u₁, t₁}} {E : PointedDCPO.{v, u₂, t₂}} :
    CoeFun (PointedDCPO.exp D E) (fun _ ↦ D → E) :=
  ⟨fun f ↦ f.toFun⟩

@[simp]
theorem PointedDCPO.exp_bot_apply {D : DCPO.{v, u₁, t₁}} {E : PointedDCPO.{v, u₂, t₂}}
    (x : D) :
    (PointedDCPO.exp D E).bot x = E.bot :=
  rfl

@[simp]
theorem PointedDCPO.exp_sup_apply {D : DCPO.{v, u₁, t₁}} {E : PointedDCPO.{v, u₂, t₂}}
    {I : Type v} (α : I → PointedDCPO.exp D E) (h : IsDirected α) (x : D) :
    (PointedDCPO.exp D E).sup α h x =
      E.sup (fun i ↦ α i x) (IsDirected.eval (E := E.toDCPO) h x) :=
  rfl

@[simp]
theorem PointedDCPO.exp_chainSup_apply {D : DCPO.{v, u₁, t₁}} {E : PointedDCPO.{v, u₂, t₂}}
    (f : ℕ → PointedDCPO.exp D E) (hf : IsChain f) (x : D) :
    (PointedDCPO.exp D E).chainSup f hf x =
      E.chainSup (fun n ↦ f n x) (fun n ↦ hf n x) :=
  rfl

/-- Post-composition with a Scott continuous map `g : E → F` defines a Scott continuous map
`E^D → F^D`. -/
def DCPOHom.postcompHom (D : DCPO.{v, u₁, t₁}) {E : DCPO.{v, u₂, t₂}}
    {F : DCPO.{v, u₃, t₃}} (g : DCPOHom E F) :
    DCPOHom (DCPO.exp D E) (DCPO.exp D F) where
  toFun f := g.comp f
  continuous _ α h := by
    refine ⟨fun i x ↦ g.monotone ((DCPO.exp D E).le_sup α h i x), fun k hk x ↦ ?_⟩
    change g ((DCPO.exp D E).sup α h x) ≤ k x
    rw [DCPO.exp_sup_apply, g.map_sup (fun i ↦ α i x) (IsDirected.eval h x)]
    exact F.sup_le _ _ (k x) (fun i ↦ hk i x)

@[simp]
theorem DCPOHom.postcompHom_apply (D : DCPO.{v, u₁, t₁}) {E : DCPO.{v, u₂, t₂}}
    {F : DCPO.{v, u₃, t₃}} (g : DCPOHom E F) (f : DCPO.exp D E) :
    DCPOHom.postcompHom D g f = g.comp f :=
  rfl

@[simp]
theorem DCPOHom.postcompHom_id (D : DCPO.{v, u₁, t₁}) (E : DCPO.{v, u₂, t₂}) :
    DCPOHom.postcompHom D (DCPOHom.id E) = DCPOHom.id (DCPO.exp D E) :=
  DCPOHom.ext fun f ↦ DCPOHom.id_comp f

theorem DCPOHom.postcompHom_comp (D : DCPO.{v, u₁, t₁}) {E : DCPO.{v, u₂, t₂}}
    {F : DCPO.{v, u₃, t₃}} {G : DCPO.{v, u₄, t₄}}
    (h : DCPOHom F G) (g : DCPOHom E F) :
    DCPOHom.postcompHom D (h.comp g) =
      (DCPOHom.postcompHom D h).comp (DCPOHom.postcompHom D g) :=
  DCPOHom.ext fun _ ↦ rfl

/-- Pre-composition with a Scott continuous map `f : D₁ → D₂` defines a Scott continuous map
`E^{D₂} → E^{D₁}`. -/
def DCPOHom.precompHom (E : DCPO.{v, u₃, t₃}) {D₁ : DCPO.{v, u₁, t₁}}
    {D₂ : DCPO.{v, u₂, t₂}} (f : DCPOHom D₁ D₂) :
    DCPOHom (DCPO.exp D₂ E) (DCPO.exp D₁ E) where
  toFun g := g.comp f
  continuous _ α h := by
    refine ⟨fun i x ↦ (DCPO.exp D₂ E).le_sup α h i (f x), fun k hk x ↦ ?_⟩
    exact E.sup_le _ _ (k x) (fun i ↦ hk i x)

@[simp]
theorem DCPOHom.precompHom_apply (E : DCPO.{v, u₃, t₃}) {D₁ : DCPO.{v, u₁, t₁}}
    {D₂ : DCPO.{v, u₂, t₂}} (f : DCPOHom D₁ D₂) (g : DCPO.exp D₂ E) :
    DCPOHom.precompHom E f g = g.comp f :=
  rfl

@[simp]
theorem DCPOHom.precompHom_id (E : DCPO.{v, u₂, t₂}) (D : DCPO.{v, u₁, t₁}) :
    DCPOHom.precompHom E (DCPOHom.id D) = DCPOHom.id (DCPO.exp D E) :=
  DCPOHom.ext fun g ↦ DCPOHom.comp_id g

theorem DCPOHom.precompHom_comp (E : DCPO.{v, u₄, t₄}) {D₁ : DCPO.{v, u₁, t₁}}
    {D₂ : DCPO.{v, u₂, t₂}} {D₃ : DCPO.{v, u₃, t₃}}
    (g : DCPOHom D₂ D₃) (f : DCPOHom D₁ D₂) :
    DCPOHom.precompHom E (g.comp f) =
      (DCPOHom.precompHom E f).comp (DCPOHom.precompHom E g) :=
  DCPOHom.ext fun _ ↦ rfl

/-- Post-composition distributes over directed suprema in `DCPO.exp`. -/
theorem DCPOHom.comp_exp_sup {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}}
    {F : DCPO.{v, u₃, t₃}} (g : DCPOHom E F)
    {I : Type v} (α : I → DCPO.exp D E) (h : IsDirected α) :
    g.comp ((DCPO.exp D E).sup α h) =
      (DCPO.exp D F).sup (fun i ↦ g.comp (α i))
        (h.image (DCPOHom.postcompHom D g).monotone) :=
  (DCPOHom.postcompHom D g).map_sup α h

/-- Pre-composition distributes over directed suprema in `DCPO.exp`. -/
theorem DCPOHom.exp_sup_comp {D₁ : DCPO.{v, u₁, t₁}} {D₂ : DCPO.{v, u₂, t₂}}
    {E : DCPO.{v, u₃, t₃}} {I : Type v} (β : I → DCPO.exp D₂ E) (h : IsDirected β)
    (f : DCPOHom D₁ D₂) :
    ((DCPO.exp D₂ E).sup β h).comp f =
      (DCPO.exp D₁ E).sup (fun i ↦ (β i).comp f)
        (h.image (DCPOHom.precompHom E f).monotone) :=
  (DCPOHom.precompHom E f).map_sup β h

/-! ### Universal Property of Exponentials -/

/-- The evaluation map `E^D × D → E`, `(g, x) ↦ g x`, is Scott continuous. -/
def DCPO.evalHom (D : DCPO.{v, u₁, t₁}) (E : DCPO.{v, u₂, t₂}) :
    DCPOHom (DCPO.prod (DCPO.exp D E) D) E where
  toFun p := p.1 p.2
  continuous := by
    refine (isScottContinuous_prod_iff (DCPO.exp D E) D E (fun p ↦ p.1 p.2)).mpr ⟨?_, ?_⟩
    · exact fun g ↦ g.continuous
    · exact fun x _ α h ↦ E.isSupremum_sup (fun i ↦ α i x) (IsDirected.eval h x)

@[simp]
theorem DCPO.evalHom_apply (D : DCPO.{v, u₁, t₁}) (E : DCPO.{v, u₂, t₂})
    (p : (DCPO.exp D E) × D) :
    DCPO.evalHom D E p = p.1 p.2 :=
  rfl

/-- Currying `D' × D → E` into `D' → E^D` as a Scott continuous map. -/
def DCPO.curryHom {D' : DCPO.{v, u₃, t₃}} {D : DCPO.{v, u₁, t₁}} {E : DCPO.{v, u₂, t₂}}
    (f : DCPOHom (DCPO.prod D' D) E) :
    DCPOHom D' (DCPO.exp D E) where
  toFun z :=
    { toFun := fun x ↦ f (z, x)
      continuous := ((isScottContinuous_prod_iff D' D E f).mp f.continuous).1 z }
  continuous := by
    have hleft := ((isScottContinuous_prod_iff D' D E f).mp f.continuous).2
    intro I α h
    refine ⟨fun i x ↦ (hleft x).monotone (D'.le_sup α h i), fun g hg x ↦ ?_⟩
    change f (D'.sup α h, x) ≤ g x
    rw [(hleft x).map_sup α h]
    exact E.sup_le _ _ (g x) (fun i ↦ hg i x)

@[simp]
theorem DCPO.curryHom_apply {D' : DCPO.{v, u₃, t₃}} {D : DCPO.{v, u₁, t₁}}
    {E : DCPO.{v, u₂, t₂}} (f : DCPOHom (DCPO.prod D' D) E) (z : D') (x : D) :
    DCPO.curryHom f z x = f (z, x) :=
  rfl

/-- Evaluation after currying recovers the original map `f : D' × D → E`. -/
@[simp]
theorem DCPO.evalHom_curryHom {D' : DCPO.{v, u₃, t₃}} {D : DCPO.{v, u₁, t₁}}
    {E : DCPO.{v, u₂, t₂}} (f : DCPOHom (DCPO.prod D' D) E) :
    (DCPO.evalHom D E).comp (DCPO.prodMapHom (DCPO.curryHom f) (DCPOHom.id D)) = f :=
  DCPOHom.ext fun _ ↦ rfl

/-- Uniqueness in the universal property of the exponential of dcpos. -/
theorem DCPO.curryHom_unique {D' : DCPO.{v, u₃, t₃}} {D : DCPO.{v, u₁, t₁}}
    {E : DCPO.{v, u₂, t₂}} (f : DCPOHom (DCPO.prod D' D) E)
    (k : DCPOHom D' (DCPO.exp D E))
    (hk : (DCPO.evalHom D E).comp (DCPO.prodMapHom k (DCPOHom.id D)) = f) :
    k = DCPO.curryHom f := by
  ext z x
  exact congrArg (fun φ ↦ φ (z, x)) hk

@[simp]
theorem DCPO.curryHom_evalHom (D : DCPO.{v, u₁, t₁}) (E : DCPO.{v, u₂, t₂}) :
    DCPO.curryHom (DCPO.evalHom D E) = DCPOHom.id (DCPO.exp D E) := by
  ext f x
  rfl

/-! ### Least Fixed Point Theorem -/

/-- Iterating a Scott continuous endomap `f : D → D` starting from `D.bot` yields an
$\omega$-chain `n ↦ f^[n] D.bot`. -/
theorem isChain_iterate_bot {D : PointedDCPO.{v, u, t}}
    (f : DCPOHom D.toDCPO D.toDCPO) :
    IsChain (fun n : ℕ ↦ f^[n] D.bot) := by
  intro n
  induction n with
  | zero => exact D.bot_le (f D.bot)
  | succ n ih =>
    change f^[n + 1] D.bot ≤ f^[n + 2] D.bot
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact f.monotone ih

/-- Least fixed point `μ(f) = ⨆_{n : ℕ} f^[n] D.bot` of a Scott continuous endomap `f` on a
pointed `v`-dcpo `D`. -/
def PointedDCPO.lfp (D : PointedDCPO.{v, u, t}) (f : DCPOHom D.toDCPO D.toDCPO) : D :=
  D.toDCPO.chainSup (fun n : ℕ ↦ f^[n] D.bot) (isChain_iterate_bot f)

/-- `D.lfp f` is a fixed point of `f`: `f (D.lfp f) = D.lfp f`. -/
theorem PointedDCPO.lfp_fixed (D : PointedDCPO.{v, u, t})
    (f : DCPOHom D.toDCPO D.toDCPO) :
    f (D.lfp f) = D.lfp f := by
  let c : ℕ → D := fun n ↦ f^[n] D.bot
  have hc : IsChain c := isChain_iterate_bot f
  change f (D.toDCPO.chainSup c hc) = D.toDCPO.chainSup c hc
  rw [f.map_chainSup c hc]
  apply le_antisymm
  · refine D.toDCPO.chainSup_le _ _ _ fun n ↦ ?_
    change f (f^[n] D.bot) ≤ D.toDCPO.chainSup c hc
    rw [← Function.iterate_succ_apply' f n D.bot]
    exact D.toDCPO.le_chainSup c hc (n + 1)
  · refine D.toDCPO.chainSup_le c hc _ fun n ↦ ?_
    cases n with
    | zero => exact D.bot_le _
    | succ m =>
      change f^[m + 1] D.bot ≤ _
      rw [Function.iterate_succ_apply' f m D.bot]
      exact D.toDCPO.le_chainSup (f ∘ c) _ m

/-- `D.lfp f` is below every pre-fixed point of `f`: if `f x ≤ x`, then `D.lfp f ≤ x`. -/
theorem PointedDCPO.lfp_least (D : PointedDCPO.{v, u, t})
    (f : DCPOHom D.toDCPO D.toDCPO) {x : D} (hx : f x ≤ x) :
    D.lfp f ≤ x := by
  refine D.toDCPO.chainSup_le _ _ x fun n ↦ ?_
  induction n with
  | zero => exact D.bot_le x
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (f.monotone ih) hx

/-- Monotonicity of the least fixed point operator `D.lfp`. -/
theorem PointedDCPO.lfp_mono (D : PointedDCPO.{v, u, t}) :
    Monotone (fun f : DCPO.exp D.toDCPO D.toDCPO ↦ D.lfp f) := by
  intro f g hfg
  refine D.toDCPO.chainSup_mono _ _ fun n ↦ ?_
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact le_trans (f.monotone ih) (hfg (g^[n] D.bot))

/-- The least fixed point assignment `f ↦ D.lfp f` is a Scott continuous map `D^D → D`. -/
def PointedDCPO.lfpHom (D : PointedDCPO.{v, u, t}) :
    DCPOHom (DCPO.exp D.toDCPO D.toDCPO) D.toDCPO where
  toFun f := D.lfp f
  continuous := by
    refine (isScottContinuous_iff_le_sup (PointedDCPO.lfp_mono D)).mpr fun I α h ↦ ?_
    let s : D := D.toDCPO.sup (fun i ↦ D.lfp (α i)) (h.image (PointedDCPO.lfp_mono D))
    refine D.lfp_least ((DCPO.exp D.toDCPO D.toDCPO).sup α h) ?_
    rw [DCPO.exp_sup_apply]
    refine D.toDCPO.sup_le _ _ s fun i ↦ ?_
    rw [(α i).map_sup _ (h.image (PointedDCPO.lfp_mono D))]
    refine D.toDCPO.sup_le _ _ s fun j ↦ ?_
    rcases h.2 i j with ⟨k, hik, hjk⟩
    exact le_trans (hik (D.lfp (α j)))
      (le_trans ((α k).monotone (PointedDCPO.lfp_mono D hjk))
        (le_trans (le_of_eq (D.lfp_fixed (α k)))
          (D.toDCPO.le_sup (fun m ↦ D.lfp (α m)) (h.image (PointedDCPO.lfp_mono D)) k)))

@[simp]
theorem PointedDCPO.lfpHom_apply (D : PointedDCPO.{v, u, t})
    (f : DCPO.exp D.toDCPO D.toDCPO) :
    D.lfpHom f = D.lfp f :=
  rfl

end Papers.arxiv_2407_06952
