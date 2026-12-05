module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Abbadini, Dirk Hofmann,
   "Barr-coexactness for metric compact Hausdorff spaces", arXiv:2408.07039,
   https://arxiv.org/abs/2408.07039, DOI: https://doi.org/10.70930/tac/9suljz7r. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Category.CompHaus.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Basic

/-!
# Foundations for Metric Compact Hausdorff Spaces

This module defines the basic topological, metric, and categorical structures from Section 2 of
Abbadini–Hofmann (*Barr-coexactness for metric compact Hausdorff spaces*, arXiv:2408.07039):

* Equivalence between continuity into `Topology.WithUpper ENNReal`, `LowerSemicontinuous`, and
  closedness of sublevel sets `{x | f x ≤ u}`.
* Compactness attainment and parametric infimum preservation for lower semicontinuous
  `ENNReal`-valued functions.
* Quotients of compact Hausdorff spaces by closed equivalence relations are compact Hausdorff.
* The categories `MetCH` (metric compact Hausdorff spaces), `MetCHSep` (separated metric compact
  Hausdorff spaces), `SymMetCHSep` (symmetric separated metric compact Hausdorff spaces), and
  `PosComp` (compact ordered spaces).
* Embeddings, surjective morphisms, and the separation-reflection quotient `MetCH.sepQuot`.
-/

public section

namespace Papers.arxiv_2408_07039

open CategoryTheory Topology Set Filter
open scoped ENNReal

universe u v

/-! ### Upper and lower topology characterizations on `[0, ∞]` -/

/-- Continuity into `Topology.WithUpper ENNReal` is equivalent to `LowerSemicontinuous`. -/
theorem continuous_toUpper_iff_lowerSemicontinuous {α : Type*} [TopologicalSpace α]
    {f : α → ℝ≥0∞} :
    Continuous (fun x => WithUpper.toUpper (f x)) ↔ LowerSemicontinuous f := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  constructor
  · intro hf u
    have hopen : IsOpen ((Iic (WithUpper.toUpper u))ᶜ : Set (WithUpper ℝ≥0∞)) :=
      isClosed_Iic.isOpen_compl
    convert hopen.preimage hf using 1
    ext x
    simp
  · intro hf
    refine continuous_generateFrom_iff.mpr ?_
    rintro s ⟨a, rfl⟩
    convert hf (WithUpper.ofUpper a) using 1
    ext x
    simp only [compl_Iic, mem_preimage, mem_Ioi]
    exact Iff.rfl

/-- `LowerSemicontinuous f` for `f : α → ℝ≥0∞` is equivalent to closedness of all sublevel sets
`{x | f x ≤ u}`. -/
theorem lowerSemicontinuous_iff_isClosed_sublevel {α : Type*} [TopologicalSpace α]
    {f : α → ℝ≥0∞} :
    LowerSemicontinuous f ↔ ∀ u : ℝ≥0∞, IsClosed {x : α | f x ≤ u} := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  constructor
  · intro hf u
    rw [← isOpen_compl_iff]
    convert hf u using 1
    ext x
    simp
  · intro hf u
    have h := (hf u).isOpen_compl
    convert h using 1
    ext x
    simp

/-- Continuity into `Topology.WithUpper ENNReal` is equivalent to closedness of all sublevel sets
`{x | f x ≤ u}`. -/
theorem continuous_toUpper_iff_isClosed_sublevel {α : Type*} [TopologicalSpace α]
    {f : α → ℝ≥0∞} :
    Continuous (fun x => WithUpper.toUpper (f x)) ↔ ∀ u : ℝ≥0∞, IsClosed {x : α | f x ≤ u} :=
  continuous_toUpper_iff_lowerSemicontinuous.trans lowerSemicontinuous_iff_isClosed_sublevel

/-- Continuity into `Topology.WithLower ENNReal` is equivalent to openness of all strict sublevel
sets `{x | f x < u}`. -/
theorem continuous_toLower_iff_isOpen_lt {α : Type*} [TopologicalSpace α] {f : α → ℝ≥0∞} :
    Continuous (fun x => WithLower.toLower (f x)) ↔ ∀ u : ℝ≥0∞, IsOpen {x : α | f x < u} := by
  constructor
  · intro hf u
    have hopen : IsOpen ((Ici (WithLower.toLower u))ᶜ : Set (WithLower ℝ≥0∞)) :=
      isClosed_Ici.isOpen_compl
    convert hopen.preimage hf using 1
    ext x
    simp
  · intro hf
    refine continuous_generateFrom_iff.mpr ?_
    rintro s ⟨a, rfl⟩
    convert hf (WithLower.ofLower a) using 1
    ext x
    simp only [compl_Ici, mem_preimage, mem_Iio, mem_ofPred_eq]
    exact Iff.rfl

/-- A lower semicontinuous function `f : α → ℝ≥0∞` on a nonempty compact space attains its
infimum. -/
theorem exists_eq_iInf_of_lowerSemicontinuous {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [Nonempty α] {f : α → ℝ≥0∞} (hf : LowerSemicontinuous f) :
    ∃ x : α, f x = ⨅ y : α, f y := by
  set m := ⨅ y : α, f y
  by_cases hm : m = ⊤
  · obtain ⟨x⟩ := ‹Nonempty α›
    refine ⟨x, le_antisymm ?_ (iInf_le f x)⟩
    rw [hm]
    exact le_top
  · have : Nonempty {u : ℝ≥0∞ // m < u} := ⟨⟨⊤, lt_top_iff_ne_top.mpr hm⟩⟩
    let S : {u : ℝ≥0∞ // m < u} → Set α := fun u => {x : α | f x ≤ u.1}
    have hclosed : ∀ u, IsClosed (S u) := fun u =>
      lowerSemicontinuous_iff_isClosed_sublevel.mp hf u.1
    have hnonempty : ∀ u, (S u).Nonempty := by
      intro u
      obtain ⟨x, hx⟩ := iInf_lt_iff.mp u.2
      exact ⟨x, le_of_lt hx⟩
    have hdir : Directed (· ⊇ ·) S := by
      intro u v
      refine ⟨⟨min u.1 v.1, lt_min u.2 v.2⟩, ?_, ?_⟩
      · intro x hx; exact le_trans (show f x ≤ min u.1 v.1 from hx) (min_le_left _ _)
      · intro x hx; exact le_trans (show f x ≤ min u.1 v.1 from hx) (min_le_right _ _)
    have hne : (⋂ u, S u).Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hdir hnonempty
        (fun u => (hclosed u).isCompact) hclosed
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, le_antisymm ?_ (iInf_le f x)⟩
    refine le_of_forall_gt fun u hu => ?_
    obtain ⟨v, hv1, hv2⟩ := exists_between hu
    exact lt_of_le_of_lt (show f x ≤ v from Set.mem_iInter.mp hx ⟨v, hv1⟩) hv2

/-- Lower semicontinuity of `a + b` for two lower semicontinuous `ℝ≥0∞`-valued functions. -/
theorem lowerSemicontinuous_add_ennreal {α : Type*} [TopologicalSpace α] {f g : α → ℝ≥0∞}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) :
    LowerSemicontinuous (fun x => f x + g x) :=
  hf.add hg

/-- For a compact space `A` and a jointly lower semicontinuous function `g : A → Y → ℝ≥0∞`,
the parametric infimum `y ↦ ⨅ a : A, g a y` is lower semicontinuous. -/
theorem lowerSemicontinuous_iInf_compact {A Y : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace Y] {g : A → Y → ℝ≥0∞}
    (hg : LowerSemicontinuous (fun p : A × Y => g p.1 p.2)) :
    LowerSemicontinuous (fun y : Y => ⨅ a : A, g a y) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage] at hg ⊢
  intro u
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  change u < ⨅ a : A, g a y at hy
  by_cases hA : IsEmpty A
  · refine ⟨Set.univ, fun y' _ => ?_, isOpen_univ, trivial⟩
    simpa [iInf_of_empty] using lt_of_lt_of_le hy le_top
  · rw [not_isEmpty_iff] at hA
    have hg_y : LowerSemicontinuous (fun a : A => g a y) := by
      rw [lowerSemicontinuous_iff_isOpen_preimage]
      intro v
      exact (hg v).preimage (Continuous.prodMk_left y)
    obtain ⟨a₀, ha₀⟩ := exists_eq_iInf_of_lowerSemicontinuous hg_y
    rw [← ha₀] at hy
    obtain ⟨v, hv1, hv2⟩ := exists_between hy
    have hU : IsOpen {p : A × Y | v < g p.1 p.2} := hg v
    have hsub : (Set.univ : Set A) ×ˢ ({y} : Set Y) ⊆ {p : A × Y | v < g p.1 p.2} := by
      rintro ⟨a, y'⟩ ⟨_, hy'⟩
      have hy'' : y' = y := Set.mem_singleton_iff.mp hy'
      rw [hy'']
      exact lt_of_lt_of_le hv2 (ha₀.symm ▸ iInf_le (fun a => g a y) a)
    obtain ⟨_, W, _, hW_open, hA_sub, hyW, hAW⟩ :=
      generalized_tube_lemma isCompact_univ isCompact_singleton hU hsub
    refine ⟨W, fun y' hy' => ?_, hW_open, hyW (Set.mem_singleton y)⟩
    have hle : v ≤ ⨅ a : A, g a y' := le_iInf fun a =>
      le_of_lt (show v < g a y' from hAW (Set.mk_mem_prod (hA_sub (Set.mem_univ a)) hy'))
    exact lt_of_lt_of_le hv1 hle

/-! ### Quotients of compact Hausdorff spaces by closed equivalence relations -/

/-- If `s` is an equivalence relation on a compact Hausdorff space `X` whose graph is closed in
`X × X`, then the quotient `Quotient s` is Hausdorff (and hence compact Hausdorff). -/
theorem t2Space_quotient_of_isClosed_rel {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (s : Setoid X) (hs : IsClosed {p : X × X | s.r p.1 p.2}) :
    T2Space (Quotient s) := by
  have hclass_closed : ∀ x : X, IsClosed {y : X | s.r x y} := fun x =>
    hs.preimage (Continuous.prodMk_right x)
  have hsat_open : ∀ U : Set X, IsOpen U →
      IsOpen {x : X | ∀ y : X, s.r x y → y ∈ U} := by
    intro U hU
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    have hU_open : IsOpen ({p : X × X | ¬ s.r p.1 p.2} ∪ (Set.univ ×ˢ U)) :=
      hs.isOpen_compl.union (isOpen_univ.prod hU)
    have hsub : ({x} : Set X) ×ˢ (Set.univ : Set X) ⊆
        {p : X × X | ¬ s.r p.1 p.2} ∪ (Set.univ ×ˢ U) := by
      rintro ⟨x', y⟩ ⟨hxeq, _⟩
      have hxeq' : x' = x := Set.mem_singleton_iff.mp hxeq
      subst hxeq'
      by_cases hr : s.r x' y
      · exact Or.inr ⟨trivial, hx y hr⟩
      · exact Or.inl hr
    obtain ⟨V, _, hV_open, _, hxV, hY_sub, hVU⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hU_open hsub
    refine ⟨V, fun x' hx' y hry => ?_, hV_open, hxV (Set.mem_singleton x)⟩
    rcases hVU (Set.mk_mem_prod hx' (hY_sub (Set.mem_univ y))) with hnr | ⟨_, hyU⟩
    · exact absurd hry hnr
    · exact hyU
  rw [t2Space_iff_disjoint_nhds]
  intro q₁ q₂ hne
  induction q₁ using Quotient.ind with | _ x₁ =>
  induction q₂ using Quotient.ind with | _ x₂ =>
  have hnr : ¬ s.r x₁ x₂ := fun h => hne (Quotient.sound h)
  have hdisj : Disjoint {y : X | s.r x₁ y} {y : X | s.r x₂ y} := by
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    exact hnr (s.trans hy₁ (s.symm hy₂))
  obtain ⟨U₁, U₂, hU₁, hU₂, hsub₁, hsub₂, hUdisj⟩ :=
    normal_separation (hclass_closed x₁) (hclass_closed x₂) hdisj
  let W₁ : Set (Quotient s) := {q | ∀ y : X, Quotient.mk s y = q → y ∈ U₁}
  let W₂ : Set (Quotient s) := {q | ∀ y : X, Quotient.mk s y = q → y ∈ U₂}
  have hW₁_open : IsOpen W₁ := by
    rw [isOpen_coinduced]
    convert hsat_open U₁ hU₁ using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, W₁]
    constructor
    · intro h y hxy; exact h y (Quotient.sound (s.symm hxy))
    · intro h y hy; exact h y (s.symm (Quotient.exact hy))
  have hW₂_open : IsOpen W₂ := by
    rw [isOpen_coinduced]
    convert hsat_open U₂ hU₂ using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, W₂]
    constructor
    · intro h y hxy; exact h y (Quotient.sound (s.symm hxy))
    · intro h y hy; exact h y (s.symm (Quotient.exact hy))
  have hx₁W₁ : Quotient.mk s x₁ ∈ W₁ := by
    intro y hy; exact hsub₁ (s.symm (Quotient.exact hy))
  have hx₂W₂ : Quotient.mk s x₂ ∈ W₂ := by
    intro y hy; exact hsub₂ (s.symm (Quotient.exact hy))
  have hWdisj : Disjoint W₁ W₂ := by
    rw [Set.disjoint_left]
    intro q hq₁ hq₂
    induction q using Quotient.ind with | _ y =>
    exact Set.disjoint_left.mp hUdisj (hq₁ y rfl) (hq₂ y rfl)
  exact Filter.disjoint_of_disjoint_of_mem hWdisj
    (hW₁_open.mem_nhds hx₁W₁) (hW₂_open.mem_nhds hx₂W₂)

/-! ### The category `MetCH` of metric compact Hausdorff spaces -/

/-- A metric compact Hausdorff space (Definition 2.1, `d:def:1`): a compact Hausdorff space
equipped with a Lawvere metric `dist : X → X → ℝ≥0∞` that is continuous with respect to the
upper topology of `[0, ∞]`. -/
structure MetCH where
  /-- The underlying compact Hausdorff space. -/
  toCompHaus : CompHaus.{u}
  /-- The Lawvere metric `d : X × X → [0, ∞]`. -/
  dist : toCompHaus → toCompHaus → ℝ≥0∞
  /-- Zero self-distance `d(x, x) = 0`. -/
  dist_self : ∀ x, dist x x = 0
  /-- Triangle inequality `d(x, z) ≤ d(x, y) + d(y, z)`. -/
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  /-- Compatibility: `d` is continuous with respect to the upper topology on `[0, ∞]`. -/
  continuous_dist : Continuous (fun p : toCompHaus × toCompHaus =>
    WithUpper.toUpper (dist p.1 p.2))

namespace MetCH

/-- Coercion from a `MetCH` object to its underlying type. -/
instance : CoeSort MetCH.{u} (Type u) := ⟨fun X => X.toCompHaus⟩

/-- The underlying `TopologicalSpace` of a `MetCH` object. -/
instance (X : MetCH.{u}) : TopologicalSpace X :=
  inferInstanceAs (TopologicalSpace X.toCompHaus)

/-- The underlying space of a `MetCH` object is compact. -/
instance (X : MetCH.{u}) : CompactSpace X := X.toCompHaus.is_compact

/-- The underlying space of a `MetCH` object is Hausdorff. -/
instance (X : MetCH.{u}) : T2Space X := X.toCompHaus.is_hausdorff

/-- Extensionality for `MetCH` objects. -/
theorem ext {X Y : MetCH.{u}} (hCH : X.toCompHaus = Y.toCompHaus)
    (hdist : HEq X.dist Y.dist) : X = Y := by
  cases X; cases Y; cases hCH; cases hdist; rfl

/-- The distance function on `X : MetCH` is lower semicontinuous. -/
theorem lowerSemicontinuous_dist (X : MetCH.{u}) :
    LowerSemicontinuous (fun p : X × X => X.dist p.1 p.2) :=
  continuous_toUpper_iff_lowerSemicontinuous.mp X.continuous_dist

/-- Sublevel sets of the distance function on `X : MetCH` are closed in `X × X`. -/
theorem isClosed_dist_le (X : MetCH.{u}) (u : ℝ≥0∞) :
    IsClosed {p : X × X | X.dist p.1 p.2 ≤ u} :=
  continuous_toUpper_iff_isClosed_sublevel.mp X.continuous_dist u

/-- A morphism in `MetCH`: a continuous non-expansive map (Definition 2.4). -/
structure Hom (X Y : MetCH.{u}) where
  /-- The underlying function. -/
  toFun : X → Y
  /-- Continuity with respect to the compact Hausdorff topologies. -/
  continuous_toFun : Continuous toFun
  /-- Non-expansiveness: `d_Y(f x, f y) ≤ d_X(x, y)`. -/
  nonexpansive : ∀ x y : X, Y.dist (toFun x) (toFun y) ≤ X.dist x y

/-- `FunLike` instance for morphisms in `MetCH`. -/
instance (X Y : MetCH.{u}) : FunLike (Hom X Y) X Y where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

/-- Extensionality for morphisms in `MetCH`. -/
@[ext]
theorem Hom.ext {X Y : MetCH.{u}} {f g : Hom X Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- `Category` instance on `MetCH`. -/
instance : Category.{u, u + 1} MetCH.{u} where
  Hom := Hom
  id _ := ⟨id, continuous_id, fun _ _ => le_rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.continuous_toFun.comp f.continuous_toFun,
    fun x y => le_trans (g.nonexpansive (f x) (f y)) (f.nonexpansive x y)⟩
  id_comp _ := Hom.ext fun _ => rfl
  comp_id _ := Hom.ext fun _ => rfl
  assoc _ _ _ := Hom.ext fun _ => rfl

/-- `FunLike` for categorical morphisms `X ⟶ Y` in `MetCH`. -/
instance (X Y : MetCH.{u}) : FunLike (X ⟶ Y) X Y :=
  inferInstanceAs (FunLike (Hom X Y) X Y)

/-- Application of the identity morphism in `MetCH`. -/
@[simp]
theorem id_apply (X : MetCH.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl

/-- Application of composite morphisms in `MetCH`. -/
@[simp]
theorem comp_apply {X Y Z : MetCH.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

/-- Continuity of a morphism in `MetCH`. -/
theorem Hom.continuous {X Y : MetCH.{u}} (f : X ⟶ Y) : Continuous f :=
  f.continuous_toFun

/-- Non-expansiveness of a morphism in `MetCH`. -/
theorem Hom.dist_le {X Y : MetCH.{u}} (f : X ⟶ Y) (x y : X) :
    Y.dist (f x) (f y) ≤ X.dist x y :=
  f.nonexpansive x y

/-- The canonical forgetful functor `MetCH ⥤ CompHaus`. -/
@[expose] def toCompHausFunctor : MetCH.{u} ⥤ CompHaus.{u} where
  obj X := X.toCompHaus
  map f := CompHausLike.ofHom _ ⟨f.toFun, f.continuous_toFun⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object action of `MetCH.toCompHausFunctor`. -/
@[simp]
theorem toCompHausFunctor_obj (X : MetCH.{u}) :
    toCompHausFunctor.obj X = X.toCompHaus := rfl

/-- Morphism action of `MetCH.toCompHausFunctor`. -/
theorem toCompHausFunctor_map_apply {X Y : MetCH.{u}} (f : X ⟶ Y) (x : X) :
    (toCompHausFunctor.map f) x = f x := rfl

/-- `MetCH.toCompHausFunctor` is faithful. -/
instance : toCompHausFunctor.{u}.Faithful where
  map_injective h := Hom.ext fun x => ConcreteCategory.congr_hom h x

/-- The equivalence relation `x ~ y ↔ d(x, y) = 0 ∧ d(y, x) = 0` on `X : MetCH`. -/
def sepSetoid (X : MetCH.{u}) : Setoid X where
  r x y := X.dist x y = 0 ∧ X.dist y x = 0
  iseqv :=
    ⟨fun x => ⟨X.dist_self x, X.dist_self x⟩,
     fun h => ⟨h.2, h.1⟩,
     fun h₁ h₂ =>
      ⟨le_antisymm (le_trans (X.dist_triangle _ _ _) (by rw [h₁.1, h₂.1, add_zero])) bot_le,
       le_antisymm (le_trans (X.dist_triangle _ _ _) (by rw [h₂.2, h₁.2, add_zero])) bot_le⟩⟩

/-- Characterisation of `MetCH.sepSetoid`. -/
@[simp]
theorem sepSetoid_r_iff (X : MetCH.{u}) (x y : X) :
    (X.sepSetoid).r x y ↔ X.dist x y = 0 ∧ X.dist y x = 0 := Iff.rfl

/-- The graph of `MetCH.sepSetoid` is closed in `X × X`. -/
theorem isClosed_sepSetoid (X : MetCH.{u}) :
    IsClosed {p : X × X | (X.sepSetoid).r p.1 p.2} := by
  have h1 : IsClosed {p : X × X | X.dist p.1 p.2 ≤ 0} := X.isClosed_dist_le 0
  have h2 : IsClosed {p : X × X | X.dist p.2 p.1 ≤ 0} :=
    (X.isClosed_dist_le 0).preimage continuous_swap
  convert h1.inter h2 using 1
  ext ⟨x, y⟩
  simp

end MetCH

/-! ### The category `MetCHSep` of separated metric compact Hausdorff spaces -/

/-- A separated metric compact Hausdorff space (Definition 2.1, `d:def:1`): a `MetCH` space whose
metric satisfies `d(x, y) = 0 ∧ d(y, x) = 0 → x = y`. -/
structure MetCHSep extends MetCH.{u} where
  /-- Separation axiom: `d(x, y) = 0` and `d(y, x) = 0` imply `x = y`. -/
  separated : ∀ x y : toCompHaus, dist x y = 0 → dist y x = 0 → x = y

namespace MetCHSep

/-- Coercion from a `MetCHSep` object to its underlying type. -/
instance : CoeSort MetCHSep.{u} (Type u) := ⟨fun X => X.toCompHaus⟩

/-- The underlying `TopologicalSpace` of a `MetCHSep` object. -/
instance (X : MetCHSep.{u}) : TopologicalSpace X :=
  inferInstanceAs (TopologicalSpace X.toCompHaus)

/-- The underlying space of a `MetCHSep` object is compact. -/
instance (X : MetCHSep.{u}) : CompactSpace X := X.toCompHaus.is_compact

/-- The underlying space of a `MetCHSep` object is Hausdorff. -/
instance (X : MetCHSep.{u}) : T2Space X := X.toCompHaus.is_hausdorff

/-- Extensionality for `MetCHSep` objects. -/
theorem ext {X Y : MetCHSep.{u}} (h : X.toMetCH = Y.toMetCH) : X = Y := by
  cases X; cases Y; cases h; rfl

/-- A morphism in `MetCHSep`: a continuous non-expansive map (Definition 2.4). -/
structure Hom (X Y : MetCHSep.{u}) where
  /-- The underlying function. -/
  toFun : X → Y
  /-- Continuity with respect to the compact Hausdorff topologies. -/
  continuous_toFun : Continuous toFun
  /-- Non-expansiveness: `d_Y(f x, f y) ≤ d_X(x, y)`. -/
  nonexpansive : ∀ x y : X, Y.dist (toFun x) (toFun y) ≤ X.dist x y

/-- `FunLike` instance for morphisms in `MetCHSep`. -/
instance (X Y : MetCHSep.{u}) : FunLike (Hom X Y) X Y where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

/-- Extensionality for morphisms in `MetCHSep`. -/
@[ext]
theorem Hom.ext {X Y : MetCHSep.{u}} {f g : Hom X Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- `Category` instance on `MetCHSep`. -/
instance : Category.{u, u + 1} MetCHSep.{u} where
  Hom := Hom
  id _ := ⟨id, continuous_id, fun _ _ => le_rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.continuous_toFun.comp f.continuous_toFun,
    fun x y => le_trans (g.nonexpansive (f x) (f y)) (f.nonexpansive x y)⟩
  id_comp _ := Hom.ext fun _ => rfl
  comp_id _ := Hom.ext fun _ => rfl
  assoc _ _ _ := Hom.ext fun _ => rfl

/-- `FunLike` for categorical morphisms `X ⟶ Y` in `MetCHSep`. -/
instance (X Y : MetCHSep.{u}) : FunLike (X ⟶ Y) X Y :=
  inferInstanceAs (FunLike (Hom X Y) X Y)

/-- Application of the identity morphism in `MetCHSep`. -/
@[simp]
theorem id_apply (X : MetCHSep.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl

/-- Application of composite morphisms in `MetCHSep`. -/
@[simp]
theorem comp_apply {X Y Z : MetCHSep.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

/-- Continuity of a morphism in `MetCHSep`. -/
theorem Hom.continuous {X Y : MetCHSep.{u}} (f : X ⟶ Y) : Continuous f :=
  f.continuous_toFun

/-- Non-expansiveness of a morphism in `MetCHSep`. -/
theorem Hom.dist_le {X Y : MetCHSep.{u}} (f : X ⟶ Y) (x y : X) :
    Y.dist (f x) (f y) ≤ X.dist x y :=
  f.nonexpansive x y

/-- The distance function on `X : MetCHSep` is lower semicontinuous. -/
theorem lowerSemicontinuous_dist (X : MetCHSep.{u}) :
    LowerSemicontinuous (fun p : X × X => X.dist p.1 p.2) :=
  X.toMetCH.lowerSemicontinuous_dist

/-- Sublevel sets of the distance function on `X : MetCHSep` are closed in `X × X`. -/
theorem isClosed_dist_le (X : MetCHSep.{u}) (u : ℝ≥0∞) :
    IsClosed {p : X × X | X.dist p.1 p.2 ≤ u} :=
  X.toMetCH.isClosed_dist_le u

/-- The full inclusion functor `MetCHSep ⥤ MetCH`. -/
@[expose] def toMetCHFunctor : MetCHSep.{u} ⥤ MetCH.{u} where
  obj X := X.toMetCH
  map f := ⟨f.toFun, f.continuous_toFun, f.nonexpansive⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object action of `MetCHSep.toMetCHFunctor`. -/
@[simp]
theorem toMetCHFunctor_obj (X : MetCHSep.{u}) : toMetCHFunctor.obj X = X.toMetCH := rfl

/-- Morphism action of `MetCHSep.toMetCHFunctor`. -/
theorem toMetCHFunctor_map_apply {X Y : MetCHSep.{u}} (f : X ⟶ Y) (x : X) :
    (toMetCHFunctor.map f) x = f x := rfl

/-- `MetCHSep.toMetCHFunctor` is full and faithful. -/
def toMetCHFunctorFullyFaithful : toMetCHFunctor.{u}.FullyFaithful where
  preimage f := ⟨f.toFun, f.continuous_toFun, f.nonexpansive⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- `MetCHSep.toMetCHFunctor` is faithful. -/
instance : toMetCHFunctor.{u}.Faithful := toMetCHFunctorFullyFaithful.faithful

/-- `MetCHSep.toMetCHFunctor` is full. -/
instance : toMetCHFunctor.{u}.Full := toMetCHFunctorFullyFaithful.full

/-- The forgetful functor `MetCHSep ⥤ CompHaus`. -/
@[expose] def toCompHausFunctor : MetCHSep.{u} ⥤ CompHaus.{u} :=
  toMetCHFunctor ⋙ MetCH.toCompHausFunctor

/-- Object action of `MetCHSep.toCompHausFunctor`. -/
@[simp]
theorem toCompHausFunctor_obj (X : MetCHSep.{u}) :
    toCompHausFunctor.obj X = X.toCompHaus := rfl

/-- Morphism action of `MetCHSep.toCompHausFunctor`. -/
theorem toCompHausFunctor_map_apply {X Y : MetCHSep.{u}} (f : X ⟶ Y) (x : X) :
    (toCompHausFunctor.map f) x = f x := rfl

/-- A morphism in `MetCHSep` is an embedding if it is injective and preserves distances
(Section 2, before Theorem 2.6). Note: by separation, preserving distances implies injectivity. -/
def IsEmbedding {X Y : MetCHSep.{u}} (f : X ⟶ Y) : Prop :=
  Function.Injective f ∧ ∀ x y : X, Y.dist (f x) (f y) = X.dist x y

/-- Distance preservation alone implies `IsEmbedding` in `MetCHSep`. -/
theorem isEmbedding_of_dist_eq {X Y : MetCHSep.{u}} {f : X ⟶ Y}
    (h : ∀ x y : X, Y.dist (f x) (f y) = X.dist x y) : IsEmbedding f :=
  ⟨fun x y hxy => X.separated x y
    (by rw [← h x y, hxy, Y.dist_self]) (by rw [← h y x, hxy, Y.dist_self]), h⟩

/-- Characterization of `IsEmbedding` as distance preservation. -/
theorem isEmbedding_iff_dist_eq {X Y : MetCHSep.{u}} {f : X ⟶ Y} :
    IsEmbedding f ↔ ∀ x y : X, Y.dist (f x) (f y) = X.dist x y :=
  ⟨fun h => h.2, isEmbedding_of_dist_eq⟩

/-- A morphism in `MetCHSep` is surjective if its underlying map is surjective. -/
def IsSurjective {X Y : MetCHSep.{u}} (f : X ⟶ Y) : Prop :=
  Function.Surjective f

/-- The `MorphismProperty` of surjective morphisms in `MetCHSep`. -/
def surjectiveMorphism : MorphismProperty MetCHSep.{u} :=
  fun _ _ f => IsSurjective f

/-- The `MorphismProperty` of embeddings in `MetCHSep`. -/
def embeddingMorphism : MorphismProperty MetCHSep.{u} :=
  fun _ _ f => IsEmbedding f

/-- Characterization of `surjectiveMorphism`. -/
@[simp]
theorem surjectiveMorphism_iff {X Y : MetCHSep.{u}} (f : X ⟶ Y) :
    surjectiveMorphism f ↔ Function.Surjective f := Iff.rfl

/-- Characterization of `embeddingMorphism`. -/
@[simp]
theorem embeddingMorphism_iff {X Y : MetCHSep.{u}} (f : X ⟶ Y) :
    embeddingMorphism f ↔ IsEmbedding f := Iff.rfl

/-- An isomorphism in `MetCHSep` is characterized by being a surjective embedding. -/
theorem isIso_iff_isSurjective_and_isEmbedding {X Y : MetCHSep.{u}} (f : X ⟶ Y) :
    IsIso f ↔ IsSurjective f ∧ IsEmbedding f := by
  constructor
  · intro hf
    have hlinv : ∀ x : X, (inv f) (f x) = x := fun x => by
      have h := congrArg (fun k : X ⟶ X => k x) (IsIso.hom_inv_id f)
      simp only [comp_apply, id_apply] at h
      exact h
    have hrinv : ∀ y : Y, f ((inv f) y) = y := fun y => by
      have h := congrArg (fun k : Y ⟶ Y => k y) (IsIso.inv_hom_id f)
      simp only [comp_apply, id_apply] at h
      exact h
    refine ⟨fun y => ⟨inv f y, hrinv y⟩,
      ⟨fun x y h => by rw [← hlinv x, ← hlinv y, h],
       fun x y => le_antisymm (f.dist_le x y) ?_⟩⟩
    have h1 := (inv f).dist_le (f x) (f y)
    rwa [hlinv x, hlinv y] at h1
  · rintro ⟨hsurj, ⟨hinj, hdist⟩⟩
    let e : X ≃ Y := Equiv.ofBijective f ⟨hinj, hsurj⟩
    have hcont_inv : Continuous e.symm :=
      (f.continuous.homeoOfEquivCompactToT2 (f := e)).continuous_invFun
    let g : Y ⟶ X := ⟨e.symm, hcont_inv, fun y₁ y₂ => by
      have h1 := hdist (e.symm y₁) (e.symm y₂)
      have he1 : f (e.symm y₁) = y₁ := e.apply_symm_apply y₁
      have he2 : f (e.symm y₂) = y₂ := e.apply_symm_apply y₂
      rw [he1, he2] at h1
      exact le_of_eq h1.symm⟩
    exact ⟨⟨g, Hom.ext fun x => e.symm_apply_apply x, Hom.ext fun y => e.apply_symm_apply y⟩⟩

end MetCHSep

/-! ### Separation-reflection quotient `MetCH.sepQuot` -/

namespace MetCH

/-- The separation-reflection quotient `X / ~` of a `MetCH` space (Remark 3.6 / Theorem 2.5). -/
@[expose] def sepQuot (X : MetCH.{u}) : MetCHSep.{u} :=
  let _ : Setoid X := X.sepSetoid
  let _ : CompactSpace (Quotient X.sepSetoid) := Quotient.compactSpace
  let _ : T2Space (Quotient X.sepSetoid) :=
    t2Space_quotient_of_isClosed_rel X.sepSetoid X.isClosed_sepSetoid
  let dQ : Quotient X.sepSetoid → Quotient X.sepSetoid → ℝ≥0∞ :=
    Quotient.lift₂ X.dist fun x₁ y₁ x₂ y₂ hx hy => by
      have hx' : X.dist x₁ x₂ = 0 ∧ X.dist x₂ x₁ = 0 := hx
      have hy' : X.dist y₁ y₂ = 0 ∧ X.dist y₂ y₁ = 0 := hy
      refine le_antisymm ?_ ?_
      · calc X.dist x₁ y₁ ≤ X.dist x₁ x₂ + X.dist x₂ y₁ := X.dist_triangle _ _ _
          _ = X.dist x₂ y₁ := by rw [hx'.1, zero_add]
          _ ≤ X.dist x₂ y₂ + X.dist y₂ y₁ := X.dist_triangle _ _ _
          _ = X.dist x₂ y₂ := by rw [hy'.2, add_zero]
      · calc X.dist x₂ y₂ ≤ X.dist x₂ x₁ + X.dist x₁ y₂ := X.dist_triangle _ _ _
          _ = X.dist x₁ y₂ := by rw [hx'.2, zero_add]
          _ ≤ X.dist x₁ y₁ + X.dist y₁ y₂ := X.dist_triangle _ _ _
          _ = X.dist x₁ y₁ := by rw [hy'.1, add_zero]
  { toCompHaus := CompHaus.of (Quotient X.sepSetoid)
    dist := dQ
    dist_self := fun q => Quotient.inductionOn q fun x => X.dist_self x
    dist_triangle := fun q₁ q₂ q₃ =>
      Quotient.inductionOn₃ q₁ q₂ q₃ fun x y z => X.dist_triangle x y z
    continuous_dist := by
      rw [continuous_toUpper_iff_isClosed_sublevel]
      intro u
      let π : X × X → Quotient X.sepSetoid × Quotient X.sepSetoid :=
        Prod.map (Quotient.mk X.sepSetoid) (Quotient.mk X.sepSetoid)
      have hπ_cont : Continuous π :=
        continuous_quotient_mk'.prodMap continuous_quotient_mk'
      have hclosed_pre : IsClosed {p : X × X | X.dist p.1 p.2 ≤ u} := X.isClosed_dist_le u
      have himg : π '' {p : X × X | X.dist p.1 p.2 ≤ u} =
          {q : Quotient X.sepSetoid × Quotient X.sepSetoid | dQ q.1 q.2 ≤ u} := by
        ext ⟨q₁, q₂⟩
        constructor
        · rintro ⟨⟨x, y⟩, hxy, hEq⟩
          have h1 : Quotient.mk X.sepSetoid x = q₁ := congrArg Prod.fst hEq
          have h2 : Quotient.mk X.sepSetoid y = q₂ := congrArg Prod.snd hEq
          rw [← h1, ← h2]
          exact hxy
        · intro hq
          induction q₁ using Quotient.ind with | _ x =>
          induction q₂ using Quotient.ind with | _ y =>
          exact ⟨(x, y), hq, rfl⟩
      rw [← himg]
      exact (hclosed_pre.isCompact.image hπ_cont).isClosed
    separated := fun q₁ q₂ h1 h2 =>
      Quotient.inductionOn₂ q₁ q₂ (fun x y h1 h2 =>
        Quotient.sound ((X.sepSetoid_r_iff x y).mpr ⟨h1, h2⟩)) h1 h2 }

/-- The canonical quotient projection `X ⟶ X.sepQuot` in `MetCH`. -/
def sepQuotProj (X : MetCH.{u}) : X ⟶ X.sepQuot.toMetCH where
  toFun := Quotient.mk X.sepSetoid
  continuous_toFun := continuous_quotient_mk'
  nonexpansive _ _ := le_rfl

/-- Distance on `X.sepQuot` agrees with distance on `X` along `sepQuotProj`. -/
@[simp]
theorem sepQuot_dist_proj (X : MetCH.{u}) (x y : X) :
    X.sepQuot.dist (X.sepQuotProj x) (X.sepQuotProj y) = X.dist x y := by rfl

/-- `sepQuotProj` is surjective. -/
theorem sepQuotProj_surjective (X : MetCH.{u}) : Function.Surjective X.sepQuotProj :=
  fun q => Quotient.inductionOn q fun x => ⟨x, rfl⟩

/-- Universal property of `MetCH.sepQuot`: any morphism `f : X ⟶ Y` into a separated space
factors through `sepQuotProj`. -/
def sepQuotLift {X : MetCH.{u}} {Y : MetCHSep.{u}} (f : X ⟶ Y.toMetCH) :
    X.sepQuot ⟶ Y where
  toFun := Quotient.lift f fun x y hxy =>
    Y.separated (f x) (f y)
      (le_antisymm (le_trans (f.dist_le x y) (le_of_eq hxy.1)) bot_le)
      (le_antisymm (le_trans (f.dist_le y x) (le_of_eq hxy.2)) bot_le)
  continuous_toFun := continuous_quot_lift _ f.continuous
  nonexpansive q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun x y => f.dist_le x y

/-- Computation of `sepQuotLift` on `sepQuotProj x`. -/
@[simp]
theorem sepQuotLift_proj {X : MetCH.{u}} {Y : MetCHSep.{u}} (f : X ⟶ Y.toMetCH) (x : X) :
    sepQuotLift f (X.sepQuotProj x) = f x := by rfl

/-- Uniqueness for `sepQuotLift`. -/
theorem sepQuotLift_unique {X : MetCH.{u}} {Y : MetCHSep.{u}} (f : X ⟶ Y.toMetCH)
    (g : X.sepQuot ⟶ Y) (hg : ∀ x : X, g (X.sepQuotProj x) = f x) :
    g = sepQuotLift f :=
  MetCHSep.Hom.ext fun q => Quotient.inductionOn q fun x => hg x

end MetCH

/-! ### The full subcategories `SymMetCHSep` and `PosComp` -/

/-- A symmetric separated metric compact Hausdorff space (Remark 2.8 / Section 6). -/
structure SymMetCHSep extends MetCHSep.{u} where
  /-- Symmetry of the metric: `d(x, y) = d(y, x)`. -/
  dist_comm : ∀ x y : toCompHaus, dist x y = dist y x

namespace SymMetCHSep

/-- Coercion from a `SymMetCHSep` object to its underlying type. -/
instance : CoeSort SymMetCHSep.{u} (Type u) := ⟨fun X => X.toCompHaus⟩

/-- The underlying `TopologicalSpace` of a `SymMetCHSep` object. -/
instance (X : SymMetCHSep.{u}) : TopologicalSpace X :=
  inferInstanceAs (TopologicalSpace X.toCompHaus)

/-- The underlying space of a `SymMetCHSep` object is compact. -/
instance (X : SymMetCHSep.{u}) : CompactSpace X := X.toCompHaus.is_compact

/-- The underlying space of a `SymMetCHSep` object is Hausdorff. -/
instance (X : SymMetCHSep.{u}) : T2Space X := X.toCompHaus.is_hausdorff

/-- Extensionality for `SymMetCHSep` objects. -/
theorem ext {X Y : SymMetCHSep.{u}} (h : X.toMetCHSep = Y.toMetCHSep) : X = Y := by
  cases X; cases Y; cases h; rfl

/-- Morphisms in `SymMetCHSep`: continuous non-expansive maps. -/
structure Hom (X Y : SymMetCHSep.{u}) where
  /-- The underlying function. -/
  toFun : X → Y
  /-- Continuity. -/
  continuous_toFun : Continuous toFun
  /-- Non-expansiveness. -/
  nonexpansive : ∀ x y : X, Y.dist (toFun x) (toFun y) ≤ X.dist x y

/-- `FunLike` instance for morphisms in `SymMetCHSep`. -/
instance (X Y : SymMetCHSep.{u}) : FunLike (Hom X Y) X Y where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

/-- Extensionality for morphisms in `SymMetCHSep`. -/
@[ext]
theorem Hom.ext {X Y : SymMetCHSep.{u}} {f g : Hom X Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- `Category` instance on `SymMetCHSep`. -/
instance : Category.{u, u + 1} SymMetCHSep.{u} where
  Hom := Hom
  id _ := ⟨id, continuous_id, fun _ _ => le_rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.continuous_toFun.comp f.continuous_toFun,
    fun x y => le_trans (g.nonexpansive (f x) (f y)) (f.nonexpansive x y)⟩
  id_comp _ := Hom.ext fun _ => rfl
  comp_id _ := Hom.ext fun _ => rfl
  assoc _ _ _ := Hom.ext fun _ => rfl

/-- `FunLike` for categorical morphisms in `SymMetCHSep`. -/
instance (X Y : SymMetCHSep.{u}) : FunLike (X ⟶ Y) X Y :=
  inferInstanceAs (FunLike (Hom X Y) X Y)

/-- Application of identity in `SymMetCHSep`. -/
@[simp]
theorem id_apply (X : SymMetCHSep.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl

/-- Application of composition in `SymMetCHSep`. -/
@[simp]
theorem comp_apply {X Y Z : SymMetCHSep.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

/-- Continuity of a morphism in `SymMetCHSep`. -/
theorem Hom.continuous {X Y : SymMetCHSep.{u}} (f : X ⟶ Y) : Continuous f := f.continuous_toFun

/-- Non-expansiveness of a morphism in `SymMetCHSep`. -/
theorem Hom.dist_le {X Y : SymMetCHSep.{u}} (f : X ⟶ Y) (x y : X) :
    Y.dist (f x) (f y) ≤ X.dist x y := f.nonexpansive x y

/-- The full inclusion functor `SymMetCHSep ⥤ MetCHSep`. -/
@[expose] def toMetCHSepFunctor : SymMetCHSep.{u} ⥤ MetCHSep.{u} where
  obj X := X.toMetCHSep
  map f := ⟨f.toFun, f.continuous_toFun, f.nonexpansive⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Object action of `SymMetCHSep.toMetCHSepFunctor`. -/
@[simp]
theorem toMetCHSepFunctor_obj (X : SymMetCHSep.{u}) :
    toMetCHSepFunctor.obj X = X.toMetCHSep := rfl

/-- Morphism action of `SymMetCHSep.toMetCHSepFunctor`. -/
theorem toMetCHSepFunctor_map_apply {X Y : SymMetCHSep.{u}} (f : X ⟶ Y) (x : X) :
    (toMetCHSepFunctor.map f) x = f x := rfl

/-- `SymMetCHSep.toMetCHSepFunctor` is fully faithful. -/
def toMetCHSepFunctorFullyFaithful : toMetCHSepFunctor.{u}.FullyFaithful where
  preimage f := ⟨f.toFun, f.continuous_toFun, f.nonexpansive⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- `SymMetCHSep.toMetCHSepFunctor` is faithful. -/
instance : toMetCHSepFunctor.{u}.Faithful := toMetCHSepFunctorFullyFaithful.faithful

/-- `SymMetCHSep.toMetCHSepFunctor` is full. -/
instance : toMetCHSepFunctor.{u}.Full := toMetCHSepFunctorFullyFaithful.full

end SymMetCHSep

/-- A compact ordered space (Nachbin space, Remark 2.7 / Section 6): a compact Hausdorff space
equipped with a closed partial order. -/
structure PosComp where
  /-- The underlying compact Hausdorff space. -/
  toCompHaus : CompHaus.{u}
  /-- The partial order on the space. -/
  [partialOrder : PartialOrder toCompHaus]
  /-- Closedness of the partial order relation `{(x, y) | x ≤ y}` in `X × X`. -/
  [orderClosed : OrderClosedTopology toCompHaus]

namespace PosComp

/-- Coercion from a `PosComp` object to its underlying type. -/
instance : CoeSort PosComp.{u} (Type u) := ⟨fun X => X.toCompHaus⟩

/-- The underlying `TopologicalSpace` of a `PosComp` object. -/
instance (X : PosComp.{u}) : TopologicalSpace X :=
  inferInstanceAs (TopologicalSpace X.toCompHaus)

/-- The underlying space of a `PosComp` object is compact. -/
instance (X : PosComp.{u}) : CompactSpace X := X.toCompHaus.is_compact

/-- The underlying space of a `PosComp` object is Hausdorff. -/
instance (X : PosComp.{u}) : T2Space X := X.toCompHaus.is_hausdorff

/-- The `PartialOrder` on a `PosComp` object. -/
instance (X : PosComp.{u}) : PartialOrder X := X.partialOrder

/-- The `OrderClosedTopology` on a `PosComp` object. -/
instance (X : PosComp.{u}) : OrderClosedTopology X := X.orderClosed

/-- A morphism in `PosComp`: a continuous monotone map. -/
structure Hom (X Y : PosComp.{u}) where
  /-- The underlying function. -/
  toFun : X → Y
  /-- Continuity. -/
  continuous_toFun : Continuous toFun
  /-- Monotonicity. -/
  monotone_toFun : Monotone toFun

/-- `FunLike` instance for morphisms in `PosComp`. -/
instance (X Y : PosComp.{u}) : FunLike (Hom X Y) X Y where
  coe := Hom.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

/-- Extensionality for morphisms in `PosComp`. -/
@[ext]
theorem Hom.ext {X Y : PosComp.{u}} {f g : Hom X Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- `Category` instance on `PosComp`. -/
instance : Category.{u, u + 1} PosComp.{u} where
  Hom := Hom
  id _ := ⟨id, continuous_id, monotone_id⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.continuous_toFun.comp f.continuous_toFun,
    g.monotone_toFun.comp f.monotone_toFun⟩
  id_comp _ := Hom.ext fun _ => rfl
  comp_id _ := Hom.ext fun _ => rfl
  assoc _ _ _ := Hom.ext fun _ => rfl

/-- `FunLike` for categorical morphisms in `PosComp`. -/
instance (X Y : PosComp.{u}) : FunLike (X ⟶ Y) X Y :=
  inferInstanceAs (FunLike (Hom X Y) X Y)

/-- Application of identity in `PosComp`. -/
@[simp]
theorem id_apply (X : PosComp.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x := rfl

/-- Application of composition in `PosComp`. -/
@[simp]
theorem comp_apply {X Y Z : PosComp.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) := rfl

/-- Continuity of a morphism in `PosComp`. -/
theorem Hom.continuous {X Y : PosComp.{u}} (f : X ⟶ Y) : Continuous f := f.continuous_toFun

/-- Monotonicity of a morphism in `PosComp`. -/
theorem Hom.monotone {X Y : PosComp.{u}} (f : X ⟶ Y) : Monotone f := f.monotone_toFun

/-- The `{0, ∞}`-valued metric associated to a compact ordered space (Remark 2.7). -/
noncomputable def orderDist (X : PosComp.{u}) (x y : X) : ℝ≥0∞ :=
  by classical exact if x ≤ y then 0 else ⊤

/-- Value of `orderDist` when `x ≤ y`. -/
@[simp]
theorem orderDist_eq_zero_iff (X : PosComp.{u}) (x y : X) :
    X.orderDist x y = 0 ↔ x ≤ y := by
  classical
  simp [orderDist]

/-- Value of `orderDist` when `¬ x ≤ y`. -/
@[simp]
theorem orderDist_eq_top_iff (X : PosComp.{u}) (x y : X) :
    X.orderDist x y = ⊤ ↔ ¬ x ≤ y := by
  classical
  simp [orderDist]

/-- The full embedding `PosComp ⥤ MetCHSep` sending `≤` to its `{0, ∞}`-valued metric
(Remark 2.7). -/
@[expose] noncomputable def toMetCHSepFunctor : PosComp.{u} ⥤ MetCHSep.{u} where
  obj X :=
    { toCompHaus := X.toCompHaus
      dist := X.orderDist
      dist_self := fun x => (X.orderDist_eq_zero_iff x x).mpr le_rfl
      dist_triangle := fun x y z => by
        classical
        by_cases h1 : x ≤ y
        · by_cases h2 : y ≤ z
          · simp [orderDist, h1, h2, le_trans h1 h2]
          · simp [orderDist, h2]
        · simp [orderDist, h1]
      continuous_dist := by
        rw [continuous_toUpper_iff_isClosed_sublevel]
        intro u
        by_cases hu : u = ⊤
        · subst hu; simp [isClosed_univ]
        · have heq : {p : X × X | X.orderDist p.1 p.2 ≤ u} = {p : X × X | p.1 ≤ p.2} := by
            ext ⟨x, y⟩
            classical
            by_cases h : x ≤ y <;> simp [orderDist, h, hu]
          rw [heq]
          exact isClosed_le_prod
      separated := fun x y h1 h2 =>
        le_antisymm ((X.orderDist_eq_zero_iff x y).mp h1) ((X.orderDist_eq_zero_iff y x).mp h2) }
  map f :=
    { toFun := f.toFun
      continuous_toFun := f.continuous_toFun
      nonexpansive := fun x y => by
        classical
        by_cases h : x ≤ y
        · have hfy : f.toFun x ≤ f.toFun y := f.monotone h
          simp [orderDist, h, hfy]
        · simp [orderDist, h] }
  map_id _ := MetCHSep.Hom.ext fun _ => rfl
  map_comp _ _ := MetCHSep.Hom.ext fun _ => rfl

/-- Object distance under `PosComp.toMetCHSepFunctor`. -/
@[simp]
theorem toMetCHSepFunctor_obj_dist (X : PosComp.{u}) (x y : X) :
    (toMetCHSepFunctor.obj X).dist x y = X.orderDist x y := rfl

/-- Morphism action of `PosComp.toMetCHSepFunctor`. -/
@[simp]
theorem toMetCHSepFunctor_map_apply {X Y : PosComp.{u}} (f : X ⟶ Y) (x : X) :
    (toMetCHSepFunctor.map f) x = f x := rfl

/-- `PosComp.toMetCHSepFunctor` is fully faithful. -/
noncomputable def toMetCHSepFunctorFullyFaithful : toMetCHSepFunctor.{u}.FullyFaithful where
  preimage {X Y} f :=
    { toFun := f.toFun
      continuous_toFun := f.continuous_toFun
      monotone_toFun := fun x y hxy => by
        have hle : Y.orderDist (f.toFun x) (f.toFun y) ≤ X.orderDist x y := f.nonexpansive x y
        rw [(X.orderDist_eq_zero_iff x y).mpr hxy, le_zero_iff] at hle
        exact (Y.orderDist_eq_zero_iff (f.toFun x) (f.toFun y)).mp hle }
  map_preimage _ := MetCHSep.Hom.ext fun _ => rfl
  preimage_map _ := Hom.ext fun _ => rfl

/-- `PosComp.toMetCHSepFunctor` is faithful. -/
instance : toMetCHSepFunctor.{u}.Faithful := toMetCHSepFunctorFullyFaithful.faithful

/-- `PosComp.toMetCHSepFunctor` is full. -/
instance : toMetCHSepFunctor.{u}.Full := toMetCHSepFunctorFullyFaithful.full

end PosComp

end Papers.arxiv_2408_07039
