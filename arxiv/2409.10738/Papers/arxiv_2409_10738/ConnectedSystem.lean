module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Herrmann, Dale R. Worley,
   "S-Glued sums of lattices", arXiv:2409.10738, https://arxiv.org/abs/2409.10738. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10738.Defs
public import PaperLib.Order.Lattice.SemimodularLattice.Basic

/-!
# Section 4: $S$-Connected Systems and Locally $S$-Connected Systems

This module formalizes Section 4 of Christian Herrmann, *S-Glued sums of lattices*
(`arXiv:2409.10738`, translated by Dale R. Worley), together with the Section 4 update from
Translator's Note 2, using standard Lean axioms:

1. **Partial order isomorphisms (`PartialOrderIso`)**: partial bijective order isomorphisms
   between subsets `dom : Set A` and `im : Set B`, with identity, inverse, composition,
   extensionality, and relational `MapsTo` API.
2. **$S$-connected systems (`SConnectedSystem`)**: families of bounded lattices $L_x\ (x \in S)$
   with partial order isomorphisms $\phi_{yx}\ (x \le y)$ satisfying (17), (18), (19), (20), and
   $(20^\delta)$.
3. **Connected sum quotient (`ConnRel`, Proposition 4.1, `(21)`, Theorem 4.2)**: the four
   equivalent characterizations of identification on $\bigsqcup_{x \in S} L_x$, proof that $\sim$
   is an equivalence relation, construction of the induced $S$-glued system `toSGluedSystem` and
   fiber order isomorphisms `projOrderIso`, and Translator's Note 2 strong monotonicity criterion
   `toSGluedSystem_isStronglyMonotone_iff`.
4. **Locally $S$-connected systems and Theorem 4.3 (`LocallySConnectedSystem`)**: systems over a
   finite-length modular lattice $S$ with covering-step isomorphisms $\phi_{yx}\ (x \prec y)$
   satisfying (22), (23), (24), and $(24^\delta)$, proof of chain-independence of composition along
   maximal covering chains, and construction of the associated $S$-connected system
   `toSConnectedSystem`.

## Main declarations

- `Papers.«arxiv-2409.10738».PartialOrderIso`: partial order isomorphism `dom ≃o im`.
- `Papers.«arxiv-2409.10738».SConnectedSystem`: $S$-connected system satisfying (17)–$(20^\delta)$.
- `Papers.«arxiv-2409.10738».SConnectedSystem.ConnRel`,
  `Papers.«arxiv-2409.10738».SConnectedSystem.connRel_tfae`,
  `Papers.«arxiv-2409.10738».SConnectedSystem.connRel_equivalence`: Proposition 4.1 and (21).
- `Papers.«arxiv-2409.10738».SConnectedSystem.proj_injective`,
  `Papers.«arxiv-2409.10738».SConnectedSystem.projOrderIso`,
  `Papers.«arxiv-2409.10738».SConnectedSystem.toSGluedSystem`,
  `Papers.«arxiv-2409.10738».SConnectedSystem.toSGluedSystem_isStronglyMonotone_iff`: Theorem 4.2
  and Translator's Note 2.
- `Papers.«arxiv-2409.10738».LocallySConnectedSystem`,
  `Papers.«arxiv-2409.10738».LocallySConnectedSystem.chainIsoEndpoints_eq`,
  `Papers.«arxiv-2409.10738».LocallySConnectedSystem.toSConnectedSystem`,
  `Papers.«arxiv-2409.10738».LocallySConnectedSystem.toSGluedSystem_isStronglyMonotone_iff`:
  Theorem 4.3 and Translator's Note 2.

## Source correspondence

- `Herr1973a-en.v3.tex`, Section 4 (pp. 9–12): axioms (17)–$(20^\delta)$, Proposition 4.1,
  statement (21), Theorem 4.2, axioms (22)–$(24^\delta)$, and Theorem 4.3.
- `Herr1973a-en.v3.tex`, Translator's Note 2 (p. 22) and Theorem 4.2/4.3 footnotes.

## Formalization notes

See `Papers/arxiv-2409.10738/README.md` (`## Formalization Notes`) for Translator's Note 2
(`toSGluedSystem_isStronglyMonotone_iff`); in the proof of Theorem 4.3, `x ∧ (z ∨ y) = x ∧ y`
is formalized as `x ⊓ (z ⊓ y) = x ⊓ y`.
-/

public section

namespace Papers.arxiv_2409_10738

section PartialOrderIsoSection

/-- A partial order isomorphism from a subset `dom : Set A` to a subset `im : Set B`, allowing
the empty partial map (`dom = ∅`, `im = ∅`). -/
structure PartialOrderIso (A : Type*) (B : Type*) [PartialOrder A] [PartialOrder B] where
  /-- Domain subset of `A`. -/
  dom : Set A
  /-- Image (range) subset of `B`. -/
  im : Set B
  /-- Order isomorphism between the subtypes `dom` and `im`. -/
  equiv : dom ≃o im

namespace PartialOrderIso

/-- The identity partial order isomorphism on `A`. -/
@[expose] def id (A : Type*) [PartialOrder A] : PartialOrderIso A A where
  dom := Set.univ
  im := Set.univ
  equiv := OrderIso.refl _

section Basic

variable {A B C D : Type*} [PartialOrder A] [PartialOrder B] [PartialOrder C] [PartialOrder D]

/-- Extensionality for `PartialOrderIso`: equality of `dom` and pointwise agreement on `dom`. -/
@[ext]
theorem ext {f g : PartialOrderIso A B} (hdom : f.dom = g.dom)
    (heq : ∀ (a : A) (h₁ : a ∈ f.dom) (h₂ : a ∈ g.dom),
      (f.equiv ⟨a, h₁⟩).1 = (g.equiv ⟨a, h₂⟩).1) : f = g := by
  rcases f with ⟨dom₁, im₁, e₁⟩
  rcases g with ⟨dom₂, im₂, e₂⟩
  dsimp only at hdom heq
  subst hdom
  have him : im₁ = im₂ := by
    ext b
    refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
    · let a := e₁.symm ⟨b, hb⟩
      have h : b = (e₂ ⟨a.1, a.2⟩).1 := by simpa [a] using heq a.1 a.2 a.2
      exact h ▸ (e₂ ⟨a.1, a.2⟩).2
    · let a := e₂.symm ⟨b, hb⟩
      have h : (e₁ ⟨a.1, a.2⟩).1 = b := by simpa [a] using heq a.1 a.2 a.2
      exact h ▸ (e₁ ⟨a.1, a.2⟩).2
  subst him
  congr 1
  ext ⟨a, ha⟩
  exact heq a ha ha

/-- Definitional formula for `(PartialOrderIso.id A).dom`. -/
theorem id_dom : (PartialOrderIso.id A).dom = Set.univ := rfl

/-- Definitional formula for `(PartialOrderIso.id A).im`. -/
theorem id_im : (PartialOrderIso.id A).im = Set.univ := rfl

/-- Membership characterization for `(PartialOrderIso.id A).dom`. -/
@[simp] theorem mem_id_dom (a : A) : a ∈ (PartialOrderIso.id A).dom ↔ True := by simp [id_dom]

/-- Membership characterization for `(PartialOrderIso.id A).im`. -/
@[simp] theorem mem_id_im (a : A) : a ∈ (PartialOrderIso.id A).im ↔ True := by simp [id_im]

/-- Evaluation of `(PartialOrderIso.id A).equiv`. -/
@[simp] theorem coe_id_equiv (a : (PartialOrderIso.id A).dom) :
    ((PartialOrderIso.id A).equiv a : A) = a.1 := rfl

/-- Inverse partial order isomorphism `f.symm : PartialOrderIso B A`. -/
@[expose] def symm (f : PartialOrderIso A B) : PartialOrderIso B A where
  dom := f.im
  im := f.dom
  equiv := f.equiv.symm

/-- Domain of `f.symm`. -/
theorem symm_dom (f : PartialOrderIso A B) : f.symm.dom = f.im := rfl

/-- Image of `f.symm`. -/
theorem symm_im (f : PartialOrderIso A B) : f.symm.im = f.dom := rfl

/-- Membership characterization for `f.symm.dom`. -/
@[simp] theorem mem_symm_dom (f : PartialOrderIso A B) (b : B) :
    b ∈ f.symm.dom ↔ b ∈ f.im := Iff.rfl

/-- Membership characterization for `f.symm.im`. -/
@[simp] theorem mem_symm_im (f : PartialOrderIso A B) (a : A) :
    a ∈ f.symm.im ↔ a ∈ f.dom := Iff.rfl

/-- Evaluation of `f.symm.equiv`. -/
@[simp] theorem coe_symm_equiv (f : PartialOrderIso A B) (b : f.symm.dom) :
    (f.symm.equiv b : A) = (f.equiv.symm b : A) := rfl

/-- Involution law for `PartialOrderIso.symm`. -/
@[simp] theorem symm_symm (f : PartialOrderIso A B) : f.symm.symm = f := by
  rcases f with ⟨dom, im, e⟩; rfl

/-- Composition `g.comp f` of partial order isomorphisms, defined where `f` maps into `g.dom`. -/
@[expose] def comp (g : PartialOrderIso B C) (f : PartialOrderIso A B) : PartialOrderIso A C where
  dom := {a : A | ∃ h : a ∈ f.dom, (f.equiv ⟨a, h⟩).1 ∈ g.dom}
  im := {c : C | ∃ h : c ∈ g.im, (g.equiv.symm ⟨c, h⟩).1 ∈ f.im}
  equiv :=
    { toFun := fun a ↦
        ⟨(g.equiv ⟨(f.equiv ⟨a.1, a.2.1⟩).1, a.2.2⟩).1,
          (g.equiv ⟨(f.equiv ⟨a.1, a.2.1⟩).1, a.2.2⟩).2, by simp [(f.equiv ⟨a.1, a.2.1⟩).2]⟩
      invFun := fun c ↦
        ⟨(f.equiv.symm ⟨(g.equiv.symm ⟨c.1, c.2.1⟩).1, c.2.2⟩).1,
          (f.equiv.symm ⟨(g.equiv.symm ⟨c.1, c.2.1⟩).1, c.2.2⟩).2,
          by simp [(g.equiv.symm ⟨c.1, c.2.1⟩).2]⟩
      left_inv := fun a ↦ Subtype.ext (by simp)
      right_inv := fun c ↦ Subtype.ext (by simp)
      map_rel_iff' := fun {a₁ a₂} ↦ by
        change (g.equiv ⟨(f.equiv ⟨a₁.1, a₁.2.1⟩).1, a₁.2.2⟩) ≤
            g.equiv ⟨(f.equiv ⟨a₂.1, a₂.2.1⟩).1, a₂.2.2⟩ ↔
          (⟨a₁.1, a₁.2.1⟩ : f.dom) ≤ ⟨a₂.1, a₂.2.1⟩
        exact g.equiv.map_rel_iff.trans f.equiv.map_rel_iff }

/-- Domain membership for `g.comp f`. -/
@[simp] theorem mem_comp_dom (g : PartialOrderIso B C) (f : PartialOrderIso A B) (a : A) :
    a ∈ (g.comp f).dom ↔ ∃ h : a ∈ f.dom, (f.equiv ⟨a, h⟩).1 ∈ g.dom := Iff.rfl

/-- Image membership for `g.comp f`. -/
@[simp] theorem mem_comp_im (g : PartialOrderIso B C) (f : PartialOrderIso A B) (c : C) :
    c ∈ (g.comp f).im ↔ ∃ h : c ∈ g.im, (g.equiv.symm ⟨c, h⟩).1 ∈ f.im := Iff.rfl

/-- Evaluation of `(g.comp f).equiv`. -/
@[simp] theorem coe_comp_equiv (g : PartialOrderIso B C) (f : PartialOrderIso A B)
    (a : (g.comp f).dom) :
    ((g.comp f).equiv a : C) = (g.equiv ⟨(f.equiv ⟨a.1, a.2.1⟩).1, a.2.2⟩ : C) := rfl

/-- Left identity law for `PartialOrderIso.comp`. -/
@[simp] theorem id_comp (f : PartialOrderIso A B) : (PartialOrderIso.id B).comp f = f := by
  ext a h₁ h₂ <;> simp

/-- Right identity law for `PartialOrderIso.comp`. -/
@[simp] theorem comp_id (f : PartialOrderIso A B) : f.comp (PartialOrderIso.id A) = f := by
  ext a h₁ h₂ <;> simp

/-- Associativity of `PartialOrderIso.comp`. -/
theorem comp_assoc (h : PartialOrderIso C D) (g : PartialOrderIso B C) (f : PartialOrderIso A B) :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext a h₁ h₂
  · simp only [mem_comp_dom]
    exact ⟨fun ⟨ha, hb, hc⟩ ↦ ⟨⟨ha, hb⟩, hc⟩, fun ⟨⟨ha, hb⟩, hc⟩ ↦ ⟨ha, hb, hc⟩⟩
  · rfl

/-- Contravariance of `PartialOrderIso.symm` under `comp`. -/
@[simp] theorem comp_symm (g : PartialOrderIso B C) (f : PartialOrderIso A B) :
    (g.comp f).symm = f.symm.comp g.symm := by
  ext c h₁ h₂ <;> rfl

/-- Relational graph predicate `f.MapsTo a b` meaning `a ∈ f.dom` and `f(a) = b`. -/
def MapsTo (f : PartialOrderIso A B) (a : A) (b : B) : Prop :=
  ∃ ha : a ∈ f.dom, (f.equiv ⟨a, ha⟩).1 = b

/-- Definitional characterization of `MapsTo`. -/
lemma mapsTo_def (f : PartialOrderIso A B) (a : A) (b : B) :
    f.MapsTo a b ↔ ∃ ha : a ∈ f.dom, (f.equiv ⟨a, ha⟩).1 = b := by rfl

/-- `f.MapsTo a b` is equivalent to `f.symm.MapsTo b a`. -/
lemma mapsTo_iff_symm (f : PartialOrderIso A B) {a : A} {b : B} :
    f.MapsTo a b ↔ f.symm.MapsTo b a := by
  refine ⟨fun ⟨ha, hab⟩ ↦ ?_, fun ⟨hb, hba⟩ ↦ ?_⟩
  · subst hab
    exact ⟨(f.equiv ⟨a, ha⟩).2, congrArg Subtype.val (f.equiv.symm_apply_apply ⟨a, ha⟩)⟩
  · subst hba
    exact ⟨(f.equiv.symm ⟨b, hb⟩).2, congrArg Subtype.val (f.equiv.apply_symm_apply ⟨b, hb⟩)⟩

/-- Identity relation for `(PartialOrderIso.id A).MapsTo`. -/
@[simp] lemma mapsTo_id (a b : A) : (PartialOrderIso.id A).MapsTo a b ↔ a = b := by
  simp [MapsTo]

/-- Composition characterization for `(g.comp f).MapsTo`. -/
@[simp] lemma mapsTo_comp (g : PartialOrderIso B C) (f : PartialOrderIso A B) (a : A) (c : C) :
    (g.comp f).MapsTo a c ↔ ∃ b : B, f.MapsTo a b ∧ g.MapsTo b c := by
  refine ⟨fun ⟨ha, hac⟩ ↦ ⟨(f.equiv ⟨a, ha.1⟩).1, ⟨ha.1, rfl⟩, ⟨ha.2, hac⟩⟩, ?_⟩
  rintro ⟨b, ⟨ha, rfl⟩, ⟨hb, hbc⟩⟩
  exact ⟨⟨ha, hb⟩, hbc⟩

/-- Injectivity of `f.MapsTo` in its first argument. -/
lemma mapsTo_injective {f : PartialOrderIso A B} {a₁ a₂ : A} {b : B}
    (h₁ : f.MapsTo a₁ b) (h₂ : f.MapsTo a₂ b) : a₁ = a₂ := by
  rcases h₁ with ⟨ha₁, hab₁⟩
  rcases h₂ with ⟨ha₂, hab₂⟩
  exact congrArg Subtype.val (f.equiv.injective (Subtype.ext (hab₁.trans hab₂.symm)))

/-- Functionality (uniqueness of output) of `f.MapsTo`. -/
lemma mapsTo_unique {f : PartialOrderIso A B} {a : A} {b₁ b₂ : B}
    (h₁ : f.MapsTo a b₁) (h₂ : f.MapsTo a b₂) : b₁ = b₂ := by
  rcases h₁ with ⟨_, rfl⟩; rcases h₂ with ⟨_, rfl⟩; rfl

/-- Order-preservation equivalence along `MapsTo`. -/
lemma mapsTo_monotone {f : PartialOrderIso A B} {a₁ a₂ : A} {b₁ b₂ : B}
    (h₁ : f.MapsTo a₁ b₁) (h₂ : f.MapsTo a₂ b₂) : a₁ ≤ a₂ ↔ b₁ ≤ b₂ := by
  rcases h₁ with ⟨ha₁, rfl⟩; rcases h₂ with ⟨ha₂, rfl⟩
  exact (f.equiv.map_rel_iff (a := ⟨a₁, ha₁⟩) (b := ⟨a₂, ha₂⟩)).symm

/-- Domain membership expressed via `MapsTo`. -/
lemma mem_dom_iff_exists_mapsTo (f : PartialOrderIso A B) (a : A) :
    a ∈ f.dom ↔ ∃ b : B, f.MapsTo a b :=
  ⟨fun ha ↦ ⟨(f.equiv ⟨a, ha⟩).1, ha, rfl⟩, fun ⟨_, ha, _⟩ ↦ ha⟩

/-- Image membership expressed via `MapsTo`. -/
lemma mem_im_iff_exists_mapsTo (f : PartialOrderIso A B) (b : B) :
    b ∈ f.im ↔ ∃ a : A, f.MapsTo a b := by
  refine ⟨fun hb ↦ ⟨(f.equiv.symm ⟨b, hb⟩).1, (f.equiv.symm ⟨b, hb⟩).2, by simp⟩,
    fun ⟨a, ha, hab⟩ ↦ hab ▸ (f.equiv ⟨a, ha⟩).2⟩

end Basic

section LatticeFilterIdeal

variable {A B C : Type*} [Lattice A] [Lattice B] [Lattice C]

/-- `PartialOrderIso.id` maps `Set.univ` to `Set.univ`, which is both a filter and an ideal. -/
lemma id_filter_ideal [Nonempty A] :
    (PartialOrderIso.id A).dom.Nonempty →
      _root_.Order.IsPFilter (PartialOrderIso.id A).dom ∧
      _root_.Order.IsIdeal (PartialOrderIso.id A).im := fun _ ↦
  ⟨Order.isPFilter_of_forall_inf Set.univ_nonempty (fun _ _ _ _ ↦ trivial)
      (fun _ _ _ _ ↦ trivial),
   Order.isIdeal_of_forall_sup Set.univ_nonempty (fun _ _ _ _ ↦ trivial)
      (fun _ _ _ _ ↦ trivial)⟩

/-- If `f : PartialOrderIso A B` and `g : PartialOrderIso B C` each send a filter to an ideal when
nonempty, then so does their composition `g.comp f`. -/
lemma comp_filter_ideal {g : PartialOrderIso B C} {f : PartialOrderIso A B}
    (hf : f.dom.Nonempty → _root_.Order.IsPFilter f.dom ∧ _root_.Order.IsIdeal f.im)
    (hg : g.dom.Nonempty → _root_.Order.IsPFilter g.dom ∧ _root_.Order.IsIdeal g.im)
    (hne : (g.comp f).dom.Nonempty) :
    _root_.Order.IsPFilter (g.comp f).dom ∧ _root_.Order.IsIdeal (g.comp f).im := by
  obtain ⟨a₀, ha₀f, ha₀g⟩ := hne
  obtain ⟨hf_filt, hf_id⟩ := hf ⟨a₀, ha₀f⟩
  obtain ⟨hg_filt, hg_id⟩ := hg ⟨(f.equiv ⟨a₀, ha₀f⟩).1, ha₀g⟩
  refine ⟨Order.isPFilter_of_forall_inf ⟨a₀, ha₀f, ha₀g⟩ ?_ ?_,
      Order.isIdeal_of_forall_sup ⟨((g.comp f).equiv ⟨a₀, ha₀f, ha₀g⟩).1,
        ((g.comp f).equiv ⟨a₀, ha₀f, ha₀g⟩).2⟩ ?_ ?_⟩
  · intro a₁ a₂ ha₁ ha₁₂
    have ha₂f : a₂ ∈ f.dom := hf_filt.toPFilter.mem_of_le ha₁₂ ha₁.1
    exact ⟨ha₂f, hg_filt.toPFilter.mem_of_le (f.equiv.monotone ha₁₂) ha₁.2⟩
  · intro a₁ a₂ ha₁ ha₂
    have hinf_f : a₁ ⊓ a₂ ∈ f.dom := hf_filt.toPFilter.inf_mem ha₁.1 ha₂.1
    let b₁ := (f.equiv ⟨a₁, ha₁.1⟩).1
    let b₂ := (f.equiv ⟨a₂, ha₂.1⟩).1
    have hb12 : b₁ ⊓ b₂ ∈ f.im :=
      hf_id.toIdeal.lower (inf_le_left : b₁ ⊓ b₂ ≤ b₁) (f.equiv ⟨a₁, ha₁.1⟩).2
    have hle_a : (f.equiv.symm ⟨b₁ ⊓ b₂, hb12⟩).1 ≤ a₁ ⊓ a₂ := le_inf
      ((Subtype.coe_le_coe.mpr (f.equiv.symm.monotone
        (show (⟨b₁ ⊓ b₂, hb12⟩ : f.im) ≤ f.equiv ⟨a₁, ha₁.1⟩ from inf_le_left))).trans_eq
          (congrArg Subtype.val (f.equiv.symm_apply_apply _)))
      ((Subtype.coe_le_coe.mpr (f.equiv.symm.monotone
        (show (⟨b₁ ⊓ b₂, hb12⟩ : f.im) ≤ f.equiv ⟨a₂, ha₂.1⟩ from inf_le_right))).trans_eq
          (congrArg Subtype.val (f.equiv.symm_apply_apply _)))
    have hb_eq : (f.equiv ⟨a₁ ⊓ a₂, hinf_f⟩).1 = b₁ ⊓ b₂ := le_antisymm
      (le_inf (f.equiv.monotone (show (⟨a₁ ⊓ a₂, hinf_f⟩ : f.dom) ≤ ⟨a₁, ha₁.1⟩ from inf_le_left))
        (f.equiv.monotone (show (⟨a₁ ⊓ a₂, hinf_f⟩ : f.dom) ≤ ⟨a₂, ha₂.1⟩ from inf_le_right)))
      ((congrArg Subtype.val (f.equiv.apply_symm_apply ⟨b₁ ⊓ b₂, hb12⟩)).symm.le.trans
        (Subtype.coe_le_coe.mpr (f.equiv.monotone
          (show f.equiv.symm ⟨b₁ ⊓ b₂, hb12⟩ ≤ ⟨a₁ ⊓ a₂, hinf_f⟩ from hle_a))))
    exact ⟨hinf_f, hb_eq ▸ hg_filt.toPFilter.inf_mem ha₁.2 ha₂.2⟩
  · intro c₁ c₂ hc₁₂ hc₂
    have hc₁g : c₁ ∈ g.im := hg_id.toIdeal.lower hc₁₂ hc₂.1
    exact ⟨hc₁g, hf_id.toIdeal.lower (g.equiv.symm.monotone hc₁₂) hc₂.2⟩
  · intro c₁ c₂ hc₁ hc₂
    have hsup_g : c₁ ⊔ c₂ ∈ g.im := hg_id.toIdeal.sup_mem hc₁.1 hc₂.1
    let b₁ := (g.equiv.symm ⟨c₁, hc₁.1⟩).1
    let b₂ := (g.equiv.symm ⟨c₂, hc₂.1⟩).1
    have hb12 : b₁ ⊔ b₂ ∈ g.dom :=
      hg_filt.toPFilter.mem_of_le (le_sup_left : b₁ ≤ b₁ ⊔ b₂) (g.equiv.symm ⟨c₁, hc₁.1⟩).2
    have hsup_le_c : c₁ ⊔ c₂ ≤ (g.equiv ⟨b₁ ⊔ b₂, hb12⟩).1 := sup_le
      ((congrArg Subtype.val (g.equiv.apply_symm_apply _)).symm.le.trans
        (g.equiv.monotone (show g.equiv.symm ⟨c₁, hc₁.1⟩ ≤ ⟨b₁ ⊔ b₂, hb12⟩ from le_sup_left)))
      ((congrArg Subtype.val (g.equiv.apply_symm_apply _)).symm.le.trans
        (g.equiv.monotone (show g.equiv.symm ⟨c₂, hc₂.1⟩ ≤ ⟨b₁ ⊔ b₂, hb12⟩ from le_sup_right)))
    have hb_eq : (g.equiv.symm ⟨c₁ ⊔ c₂, hsup_g⟩).1 = b₁ ⊔ b₂ := le_antisymm
      ((Subtype.coe_le_coe.mpr (g.equiv.symm.monotone
        (show (⟨c₁ ⊔ c₂, hsup_g⟩ : g.im) ≤ g.equiv ⟨b₁ ⊔ b₂, hb12⟩ from hsup_le_c))).trans_eq
          (congrArg Subtype.val (g.equiv.symm_apply_apply ⟨b₁ ⊔ b₂, hb12⟩)))
      (sup_le (Subtype.coe_le_coe.mpr (g.equiv.symm.monotone
        (show (⟨c₁, hc₁.1⟩ : g.im) ≤ ⟨c₁ ⊔ c₂, hsup_g⟩ from le_sup_left)))
        (Subtype.coe_le_coe.mpr (g.equiv.symm.monotone
          (show (⟨c₂, hc₂.1⟩ : g.im) ≤ ⟨c₁ ⊔ c₂, hsup_g⟩ from le_sup_right))))
    exact ⟨hsup_g, hb_eq ▸ hf_id.toIdeal.sup_mem hc₁.2 hc₂.2⟩

end LatticeFilterIdeal

end PartialOrderIso

end PartialOrderIsoSection

section SConnectedSystemSection

/-- An **$S$-connected system** of bounded lattices $L_x\ (x \in S)$ and partial order
isomorphisms $\phi_{yx}\ (x \le y)$, satisfying Herrmann's axioms (17), (18), (19), (20), and
$(20^\delta)$. -/
structure SConnectedSystem.{u, v} (S : Type v) [Lattice S] where
  /-- Fiber lattice type $L_x$ at each $x \in S$. -/
  fiber : S → Type u
  /-- Lattice structure on each fiber $L_x$. -/
  instLattice : ∀ x : S, Lattice (fiber x)
  /-- Bounded order structure on each fiber $L_x$. -/
  instBoundedOrder : ∀ x : S, BoundedOrder (fiber x)
  /-- Transition partial order isomorphism $\phi_{yx}$ for $x \le y$. -/
  phi : ∀ {x y : S}, x ≤ y →
    @PartialOrderIso (fiber x) (fiber y)
      (instLattice x).toPartialOrder (instLattice y).toPartialOrder
  /-- Axiom (17), diagonal: $\phi_{xx} = \mathrm{id}_{L_x}$. -/
  phi_self_eq_id : ∀ x : S, phi (le_refl x) =
    @PartialOrderIso.id (fiber x) (instLattice x).toPartialOrder
  /-- Axiom (17), filter-ideal: if $\phi_{yx} \neq \emptyset$, then $\mathrm{dom}\,\phi_{yx}$
  is a filter of $L_x$ and $\mathrm{im}\,\phi_{yx}$ is an ideal of $L_y$. -/
  filter_ideal : ∀ {x y : S} (hxy : x ≤ y), (phi hxy).dom.Nonempty →
    @_root_.Order.IsPFilter (fiber x) (instLattice x).toPreorder (phi hxy).dom ∧
    @_root_.Order.IsIdeal (fiber y) (instLattice y).toLE (phi hxy).im
  /-- Axiom (18): if $x \prec y$, then $\phi_{yx} \neq \emptyset$. -/
  covBy_nonempty : ∀ {x y : S} (hxy : x ⋖ y), (phi hxy.le).dom.Nonempty
  /-- Axiom (19): $\phi_{yx} = \phi_{yz} \circ \phi_{zx}$ whenever $x \le z \le y$. -/
  phi_comp : ∀ {x z y : S} (hxz : x ≤ z) (hzy : z ≤ y),
    phi (hxz.trans hzy) =
      @PartialOrderIso.comp (fiber x) (fiber z) (fiber y)
        (instLattice x).toPartialOrder (instLattice z).toPartialOrder
        (instLattice y).toPartialOrder (phi hzy) (phi hxz)
  /-- Axiom (20): $\mathrm{im}\,\phi_{(x \vee y)x} \cap \mathrm{im}\,\phi_{(x \vee y)y} \subseteq
  \mathrm{im}\,\phi_{(x \vee y)(x \wedge y)}$. -/
  im_inter_subset : ∀ x y : S,
    (phi (le_sup_left : x ≤ x ⊔ y)).im ∩ (phi (le_sup_right : y ≤ x ⊔ y)).im ⊆
      (phi (inf_le_sup (a := x) (b := y))).im
  /-- Axiom $(20^\delta)$: $\mathrm{dom}\,\phi_{x(x \wedge y)} \cap
  \mathrm{dom}\,\phi_{y(x \wedge y)} \subseteq \mathrm{dom}\,\phi_{(x \vee y)(x \wedge y)}$. -/
  dom_inter_subset : ∀ x y : S,
    (phi (inf_le_left : x ⊓ y ≤ x)).dom ∩ (phi (inf_le_right : x ⊓ y ≤ y)).dom ⊆
      (phi (inf_le_sup (a := x) (b := y))).dom

namespace SConnectedSystem

variable {S : Type*} [Lattice S] (sys : SConnectedSystem S)

/-- Scoped `Lattice` instance on each fiber `sys.fiber x`. -/
scoped instance instFiberLattice (x : S) : Lattice (sys.fiber x) := sys.instLattice x

/-- Scoped `BoundedOrder` instance on each fiber `sys.fiber x`. -/
scoped instance instFiberBoundedOrder (x : S) : BoundedOrder (sys.fiber x) :=
  sys.instBoundedOrder x

/-- The connectedness equivalence relation $\sim$ on the disjoint union $\bigsqcup_{x \in S} L_x$:
`⟨x, a⟩ ~ ⟨y, b⟩` iff there exists `z ≥ x, y` with `φ_{zx}(a) = φ_{zy}(b)`. -/
def ConnRel (p q : Sigma sys.fiber) : Prop :=
  ∃ (z : S) (hxz : p.1 ≤ z) (hyz : q.1 ≤ z) (c : sys.fiber z),
    (sys.phi hxz).MapsTo p.2 c ∧ (sys.phi hyz).MapsTo q.2 c

/-- Definitional characterization of `SConnectedSystem.ConnRel`. -/
lemma connRel_def (p q : Sigma sys.fiber) :
    sys.ConnRel p q ↔
      ∃ (z : S) (hxz : p.1 ≤ z) (hyz : q.1 ≤ z) (c : sys.fiber z),
        (sys.phi hxz).MapsTo p.2 c ∧ (sys.phi hyz).MapsTo q.2 c := by rfl

/-- Explicit-subtype characterization of `SConnectedSystem.ConnRel`. -/
lemma connRel_iff_exists_subtype (p q : Sigma sys.fiber) :
    sys.ConnRel p q ↔
      ∃ (z : S) (hxz : p.1 ≤ z) (hyz : q.1 ≤ z)
        (hp : p.2 ∈ (sys.phi hxz).dom) (hq : q.2 ∈ (sys.phi hyz).dom),
        ((sys.phi hxz).equiv ⟨p.2, hp⟩).1 = ((sys.phi hyz).equiv ⟨q.2, hq⟩).1 := by
  rw [connRel_def]
  refine ⟨fun ⟨z, hxz, hyz, _, ⟨hp, hpc⟩, ⟨hq, hqc⟩⟩ ↦ ⟨z, hxz, hyz, hp, hq, hpc.trans hqc.symm⟩,
    fun ⟨z, hxz, hyz, hp, hq, heq⟩ ↦
      ⟨z, hxz, hyz, ((sys.phi hxz).equiv ⟨p.2, hp⟩).1, ⟨hp, rfl⟩, ⟨hq, heq.symm⟩⟩⟩

/-- **Proposition 4.1**: The four characterizations (i), (ii), (iii), and (iv) of `ConnRel`
on $\bigsqcup_{x \in S} L_x$ are equivalent. -/
theorem connRel_tfae (p q : Sigma sys.fiber) :
    List.TFAE
      [ sys.ConnRel p q,
        ∃ c : sys.fiber (p.1 ⊔ q.1),
          (sys.phi le_sup_left).MapsTo p.2 c ∧ (sys.phi le_sup_right).MapsTo q.2 c,
        ∃ (z : S) (hzx : z ≤ p.1) (hzy : z ≤ q.1) (c : sys.fiber z),
          (sys.phi hzx).MapsTo c p.2 ∧ (sys.phi hzy).MapsTo c q.2,
        ∃ c : sys.fiber (p.1 ⊓ q.1),
          (sys.phi inf_le_left).MapsTo c p.2 ∧ (sys.phi inf_le_right).MapsTo c q.2 ] := by
  rcases p with ⟨x, a⟩; rcases q with ⟨y, b⟩
  tfae_have 1 → 2 := by
    rw [connRel_def]
    rintro ⟨z, hxz, hyz, c, hpa, hqb⟩
    have hpx : ((sys.phi (sup_le hxz hyz)).comp (sys.phi le_sup_left)).MapsTo a c := by
      simpa [← sys.phi_comp] using hpa
    have hpy : ((sys.phi (sup_le hxz hyz)).comp (sys.phi le_sup_right)).MapsTo b c := by
      simpa [← sys.phi_comp] using hqb
    rcases (PartialOrderIso.mapsTo_comp _ _ _ _).mp hpx with ⟨c₁, ha₁, hc₁⟩
    rcases (PartialOrderIso.mapsTo_comp _ _ _ _).mp hpy with ⟨c₂, hb₂, hc₂⟩
    obtain rfl := PartialOrderIso.mapsTo_injective hc₁ hc₂
    exact ⟨c₁, ha₁, hb₂⟩
  tfae_have 2 → 4 := by
    rintro ⟨c, ha, hb⟩
    obtain ⟨d, hd⟩ := (PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mp
      (sys.im_inter_subset x y ⟨(PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mpr ⟨a, ha⟩,
        (PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mpr ⟨b, hb⟩⟩)
    have hleft : ((sys.phi le_sup_left).comp (sys.phi inf_le_left)).MapsTo d c := by
      simpa [← sys.phi_comp] using hd
    have hright : ((sys.phi le_sup_right).comp (sys.phi inf_le_right)).MapsTo d c := by
      simpa [← sys.phi_comp] using hd
    rcases (PartialOrderIso.mapsTo_comp _ _ _ _).mp hleft with ⟨a', hda', ha'c⟩
    rcases (PartialOrderIso.mapsTo_comp _ _ _ _).mp hright with ⟨b', hdb', hb'c⟩
    obtain rfl := PartialOrderIso.mapsTo_injective ha'c ha
    obtain rfl := PartialOrderIso.mapsTo_injective hb'c hb
    exact ⟨d, hda', hdb'⟩
  tfae_have 4 → 3 := fun ⟨d, hda, hdb⟩ ↦ ⟨x ⊓ y, inf_le_left, inf_le_right, d, hda, hdb⟩
  tfae_have 3 → 4 := by
    rintro ⟨z, hzx, hzy, c, hca, hcb⟩
    have hpx : ((sys.phi inf_le_left).comp (sys.phi (le_inf hzx hzy))).MapsTo c a := by
      simpa [← sys.phi_comp] using hca
    have hpy : ((sys.phi inf_le_right).comp (sys.phi (le_inf hzx hzy))).MapsTo c b := by
      simpa [← sys.phi_comp] using hcb
    rcases (PartialOrderIso.mapsTo_comp _ _ _ _).mp hpx with ⟨d₁, hcd₁, hd₁a⟩
    rcases (PartialOrderIso.mapsTo_comp _ _ _ _).mp hpy with ⟨d₂, hcd₂, hd₂b⟩
    obtain rfl := PartialOrderIso.mapsTo_unique hcd₁ hcd₂
    exact ⟨d₁, hd₁a, hd₂b⟩
  tfae_have 4 → 2 := by
    rintro ⟨d, hda, hdb⟩
    obtain ⟨c, hc⟩ := (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mp
      (sys.dom_inter_subset x y ⟨(PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mpr ⟨a, hda⟩,
        (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mpr ⟨b, hdb⟩⟩)
    have hleft : ((sys.phi le_sup_left).comp (sys.phi inf_le_left)).MapsTo d c := by
      simpa [← sys.phi_comp] using hc
    have hright : ((sys.phi le_sup_right).comp (sys.phi inf_le_right)).MapsTo d c := by
      simpa [← sys.phi_comp] using hc
    rcases (PartialOrderIso.mapsTo_comp _ _ _ _).mp hleft with ⟨a', hda', ha'c⟩
    rcases (PartialOrderIso.mapsTo_comp _ _ _ _).mp hright with ⟨b', hdb', hb'c⟩
    obtain rfl := PartialOrderIso.mapsTo_unique hda hda'
    obtain rfl := PartialOrderIso.mapsTo_unique hdb hdb'
    exact ⟨c, ha'c, hb'c⟩
  tfae_have 2 → 1 := fun ⟨c, ha, hb⟩ ↦
    (sys.connRel_def ⟨x, a⟩ ⟨y, b⟩).mpr ⟨x ⊔ y, le_sup_left, le_sup_right, c, ha, hb⟩
  tfae_finish

/-- Proposition 4.1(ii): join characterization of `ConnRel`. -/
lemma connRel_iff_sup {p q : Sigma sys.fiber} :
    sys.ConnRel p q ↔
      ∃ c : sys.fiber (p.1 ⊔ q.1),
        (sys.phi le_sup_left).MapsTo p.2 c ∧ (sys.phi le_sup_right).MapsTo q.2 c :=
  (sys.connRel_tfae p q).out 1 2

/-- Proposition 4.1(iii): common-lower-bound characterization of `ConnRel`. -/
lemma connRel_iff_exists_le {p q : Sigma sys.fiber} :
    sys.ConnRel p q ↔
      ∃ (z : S) (hzx : z ≤ p.1) (hzy : z ≤ q.1) (c : sys.fiber z),
        (sys.phi hzx).MapsTo c p.2 ∧ (sys.phi hzy).MapsTo c q.2 :=
  (sys.connRel_tfae p q).out 1 3

/-- Proposition 4.1(iv): meet characterization of `ConnRel`. -/
lemma connRel_iff_inf {p q : Sigma sys.fiber} :
    sys.ConnRel p q ↔
      ∃ c : sys.fiber (p.1 ⊓ q.1),
        (sys.phi inf_le_left).MapsTo c p.2 ∧ (sys.phi inf_le_right).MapsTo c q.2 :=
  (sys.connRel_tfae p q).out 1 4

/-- **Statement (21)**: `ConnRel` is an equivalence relation on `Sigma sys.fiber`. -/
theorem connRel_equivalence : Equivalence sys.ConnRel where
  refl p := (sys.connRel_def p p).mpr
    ⟨p.1, le_rfl, le_rfl, p.2, by simp [sys.phi_self_eq_id], by simp [sys.phi_self_eq_id]⟩
  symm h := by
    rw [connRel_def] at h ⊢
    rcases h with ⟨z, hxz, hyz, c, h1, h2⟩; exact ⟨z, hyz, hxz, c, h2, h1⟩
  trans := by
    rintro ⟨x₀, a₀⟩ ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ h01 h12
    obtain ⟨c01, ha0, ha1⟩ := sys.connRel_iff_sup.mp h01
    obtain ⟨c12, ha1', ha2⟩ := sys.connRel_iff_sup.mp h12
    dsimp only at c01 ha0 ha1 c12 ha1' ha2
    let u := x₀ ⊔ x₁; let v := x₁ ⊔ x₂
    have hx1_uv : x₁ ≤ u ⊓ v := le_inf le_sup_right le_sup_left
    have h_u1 : ((sys.phi inf_le_left).comp (sys.phi hx1_uv)).MapsTo a₁ c01 := by
      simpa [← sys.phi_comp] using ha1
    have h_v1 : ((sys.phi inf_le_right).comp (sys.phi hx1_uv)).MapsTo a₁ c12 := by
      simpa [← sys.phi_comp] using ha1'
    rcases (PartialOrderIso.mapsTo_comp _ _ _ _).mp h_u1 with ⟨d₁, had₁, hdc01⟩
    rcases (PartialOrderIso.mapsTo_comp _ _ _ _).mp h_v1 with ⟨d₂, had₂, hdc12⟩
    obtain rfl := PartialOrderIso.mapsTo_unique had₁ had₂
    obtain ⟨e, he⟩ := (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mp
      (sys.dom_inter_subset u v ⟨(PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mpr ⟨c01, hdc01⟩,
        (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mpr ⟨c12, hdc12⟩⟩)
    have hleft : ((sys.phi le_sup_left).comp (sys.phi inf_le_left)).MapsTo d₁ e := by
      simpa [← sys.phi_comp] using he
    have hright : ((sys.phi le_sup_right).comp (sys.phi inf_le_right)).MapsTo d₁ e := by
      simpa [← sys.phi_comp] using he
    rcases (PartialOrderIso.mapsTo_comp _ _ _ _).mp hleft with ⟨c01', hdc01', hc01'e⟩
    rcases (PartialOrderIso.mapsTo_comp _ _ _ _).mp hright with ⟨c12', hdc12', hc12'e⟩
    obtain rfl := PartialOrderIso.mapsTo_unique hdc01 hdc01'
    obtain rfl := PartialOrderIso.mapsTo_unique hdc12 hdc12'
    have h0e : (sys.phi (le_sup_left.trans le_sup_left : x₀ ≤ u ⊔ v)).MapsTo a₀ e := by
      rw [sys.phi_comp (le_sup_left : x₀ ≤ u) (le_sup_left : u ≤ u ⊔ v)]
      exact (PartialOrderIso.mapsTo_comp _ _ _ _).mpr ⟨c01, ha0, hc01'e⟩
    have h2e : (sys.phi (le_sup_right.trans le_sup_right : x₂ ≤ u ⊔ v)).MapsTo a₂ e := by
      rw [sys.phi_comp (le_sup_right : x₂ ≤ v) (le_sup_right : v ≤ u ⊔ v)]
      exact (PartialOrderIso.mapsTo_comp _ _ _ _).mpr ⟨c12, ha2, hc12'e⟩
    exact (sys.connRel_def _ _).mpr
      ⟨u ⊔ v, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_right, e, h0e, h2e⟩

/-- The setoid on `Sigma sys.fiber` associated to `ConnRel`. -/
def connSetoid : Setoid (Sigma sys.fiber) where
  r := sys.ConnRel
  iseqv := sys.connRel_equivalence

/-- The quotient lattice carrier $L^\pi = (\bigsqcup_{x \in S} L_x) / {\sim}$. -/
@[expose] def QuotientCarrier : Type _ := Quotient sys.connSetoid

/-- Canonical projection $\pi_x : L_x \to L^\pi$ sending $a \in L_x$ to $[⟨x, a⟩]_\sim$. -/
def proj (x : S) (a : sys.fiber x) : sys.QuotientCarrier :=
  Quotient.mk sys.connSetoid ⟨x, a⟩

/-- Definitional formula for `SConnectedSystem.proj`. -/
lemma proj_def (x : S) (a : sys.fiber x) :
    sys.proj x a = Quotient.mk sys.connSetoid ⟨x, a⟩ := by rfl

/-- Equality of projections `sys.proj x a = sys.proj y b` characterized via `ConnRel`. -/
@[simp] lemma proj_eq_iff {x y : S} {a : sys.fiber x} {b : sys.fiber y} :
    sys.proj x a = sys.proj y b ↔ sys.ConnRel ⟨x, a⟩ ⟨y, b⟩ := by
  rw [proj_def, proj_def]; exact Quotient.eq (r := sys.connSetoid)

/-- **Theorem 4.2 (injectivity part)**: for every $x \in S$, $\pi_x : L_x \to L^\pi$ is
injective. -/
theorem proj_injective (x : S) : Function.Injective (sys.proj x) := by
  intro a b hab
  have hrel := sys.proj_eq_iff.mp hab
  rw [connRel_def] at hrel
  obtain ⟨z, _, _, c, ha, hb⟩ := hrel
  exact PartialOrderIso.mapsTo_injective ha hb

/-- For $x \le y$, $\pi_x(a) = \pi_y(b)$ if and only if $\phi_{yx}$ maps $a$ to $b$. -/
lemma proj_eq_proj_iff_mapsTo_of_le {x y : S} (hxy : x ≤ y) (a : sys.fiber x) (b : sys.fiber y) :
    sys.proj x a = sys.proj y b ↔ (sys.phi hxy).MapsTo a b := by
  refine ⟨fun h ↦ ?_, fun h ↦ sys.proj_eq_iff.mpr
    ((sys.connRel_def _ _).mpr ⟨y, hxy, le_rfl, b, h, by simp [sys.phi_self_eq_id]⟩)⟩
  obtain ⟨c, ha, hb⟩ := sys.connRel_iff_sup.mp (sys.proj_eq_iff.mp h)
  have hsup : x ⊔ y ≤ y := sup_le hxy le_rfl
  have hid : ((sys.phi hsup).comp (sys.phi le_sup_right)).MapsTo b b := by
    rw [← sys.phi_comp, sys.phi_self_eq_id]; simp
  rcases (PartialOrderIso.mapsTo_comp _ _ _ _).mp hid with ⟨c', hbc', hc'b⟩
  obtain rfl := PartialOrderIso.mapsTo_unique hb hbc'
  have hres : ((sys.phi hsup).comp (sys.phi le_sup_left)).MapsTo a b :=
    (PartialOrderIso.mapsTo_comp _ _ _ _).mpr ⟨c, ha, hc'b⟩
  rwa [← sys.phi_comp] at hres

/-- Embedded fiber subset $L_x^\pi = \pi_x(L_x) \subseteq L^\pi$. -/
def quotCarrier (x : S) : Set sys.QuotientCarrier := Set.range (sys.proj x)

/-- Definitional formula for `SConnectedSystem.quotCarrier`. -/
lemma quotCarrier_def (x : S) : sys.quotCarrier x = Set.range (sys.proj x) := by rfl

/-- Membership characterization for `SConnectedSystem.quotCarrier`. -/
@[simp] lemma mem_quotCarrier {x : S} {p : sys.QuotientCarrier} :
    p ∈ sys.quotCarrier x ↔ ∃ a : sys.fiber x, sys.proj x a = p := by rfl

/-- Canonical bijection $L_x \simeq L_x^\pi$. -/
noncomputable def projEquiv (x : S) : sys.fiber x ≃ sys.quotCarrier x :=
  Equiv.ofInjective (sys.proj x) (sys.proj_injective x)

/-- Forward evaluation of `projEquiv`. -/
@[simp] lemma coe_projEquiv_apply (x : S) (a : sys.fiber x) :
    (sys.projEquiv x a : sys.QuotientCarrier) = sys.proj x a := by rfl

/-- Induced lattice structure on $L_x^\pi$ transported along `projEquiv x`. -/
@[instance_reducible]
noncomputable def quotLattice (x : S) : Lattice (sys.quotCarrier x) :=
  (sys.projEquiv x).symm.lattice

/-- Scoped lattice instance on `sys.quotCarrier x`. -/
noncomputable scoped instance instQuotLattice (x : S) : Lattice (sys.quotCarrier x) :=
  sys.quotLattice x

/-- Induced bounded order structure on $L_x^\pi$ transported along `projEquiv x`. -/
@[instance_reducible]
noncomputable def quotBoundedOrder (x : S) : BoundedOrder (sys.quotCarrier x) :=
  let _ : Lattice (sys.quotCarrier x) := sys.quotLattice x
  { top := sys.projEquiv x ⊤
    le_top := fun q ↦ show (sys.projEquiv x).symm q ≤ (sys.projEquiv x).symm (sys.projEquiv x ⊤) by
      rw [Equiv.symm_apply_apply]; exact le_top
    bot := sys.projEquiv x ⊥
    bot_le := fun q ↦ show (sys.projEquiv x).symm (sys.projEquiv x ⊥) ≤ (sys.projEquiv x).symm q by
      rw [Equiv.symm_apply_apply]; exact bot_le }

/-- Scoped bounded order instance on `sys.quotCarrier x`. -/
noncomputable scoped instance instQuotBoundedOrder (x : S) : BoundedOrder (sys.quotCarrier x) :=
  sys.quotBoundedOrder x

/-- **Theorem 4.2 (isomorphism part)**: $\pi_x : L_x \simeq_o L_x^\pi$ is an order (and hence
lattice) isomorphism for every $x \in S$. -/
noncomputable def projOrderIso (x : S) : sys.fiber x ≃o sys.quotCarrier x where
  toEquiv := sys.projEquiv x
  map_rel_iff' {a b} := by
    change (sys.projEquiv x).symm (sys.projEquiv x a) ≤
      (sys.projEquiv x).symm (sys.projEquiv x b) ↔ a ≤ b
    simp

/-- Underlying quotient element of `sys.projOrderIso x a`. -/
@[simp] lemma coe_projOrderIso_apply (x : S) (a : sys.fiber x) :
    (sys.projOrderIso x a : sys.QuotientCarrier) = sys.proj x a := by rfl

private lemma mem_quotCarrier_inter_iff_of_le_left {x y : S} (hxy : x ≤ y) (a : sys.fiber x) :
    sys.proj x a ∈ sys.quotCarrier y ↔ a ∈ (sys.phi hxy).dom := by
  simp only [mem_quotCarrier, PartialOrderIso.mem_dom_iff_exists_mapsTo]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, (sys.proj_eq_proj_iff_mapsTo_of_le hxy a b).mp hb.symm⟩,
    fun ⟨b, hb⟩ ↦ ⟨b, ((sys.proj_eq_proj_iff_mapsTo_of_le hxy a b).mpr hb).symm⟩⟩

private lemma mem_quotCarrier_inter_iff_of_le_right {x y : S} (hxy : x ≤ y) (b : sys.fiber y) :
    sys.proj y b ∈ sys.quotCarrier x ↔ b ∈ (sys.phi hxy).im := by
  simp only [mem_quotCarrier, PartialOrderIso.mem_im_iff_exists_mapsTo]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, (sys.proj_eq_proj_iff_mapsTo_of_le hxy a b).mp ha⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, (sys.proj_eq_proj_iff_mapsTo_of_le hxy a b).mpr ha⟩⟩

/-- **Theorem 4.2 ($S$-glued system part)**: the quotient carriers $L_x^\pi\ (x \in S)$ form an
$S$-glued system inside $L^\pi$. -/
noncomputable def toSGluedSystem : SGluedSystem S sys.QuotientCarrier where
  carrier := sys.quotCarrier
  instLattice := sys.quotLattice
  instBoundedOrder := sys.quotBoundedOrder
  glued_filter_ideal := by
    intro x y hxy ⟨p, hp_x, hp_y⟩
    obtain ⟨a₀, rfl⟩ := sys.mem_quotCarrier.mp hp_x
    have ha₀_dom := (sys.mem_quotCarrier_inter_iff_of_le_left hxy a₀).mp hp_y
    obtain ⟨hfilt, hid⟩ := sys.filter_ideal hxy ⟨a₀, ha₀_dom⟩
    obtain ⟨b₀, hb₀⟩ := (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mp ha₀_dom
    have hb₀_im := (PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mpr ⟨a₀, hb₀⟩
    refine ⟨Order.isPFilter_of_forall_inf ⟨sys.projOrderIso x a₀, hp_y⟩ ?_ ?_,
        Order.isIdeal_of_forall_sup
          ⟨sys.projOrderIso y b₀, (sys.mem_quotCarrier_inter_iff_of_le_right hxy b₀).mpr hb₀_im⟩
          ?_ ?_⟩
    · intro q₁ q₂ hq₁ hle
      obtain ⟨a₁, rfl⟩ := (sys.projOrderIso x).surjective q₁
      obtain ⟨a₂, rfl⟩ := (sys.projOrderIso x).surjective q₂
      exact (sys.mem_quotCarrier_inter_iff_of_le_left hxy a₂).mpr
        (hfilt.toPFilter.mem_of_le ((sys.projOrderIso x).map_rel_iff.mp hle)
          ((sys.mem_quotCarrier_inter_iff_of_le_left hxy a₁).mp hq₁))
    · intro q₁ q₂ hq₁ hq₂
      obtain ⟨a₁, rfl⟩ := (sys.projOrderIso x).surjective q₁
      obtain ⟨a₂, rfl⟩ := (sys.projOrderIso x).surjective q₂
      change (sys.projOrderIso x a₁ ⊓ sys.projOrderIso x a₂).1 ∈ sys.quotCarrier y
      rw [← OrderIso.map_inf (sys.projOrderIso x) a₁ a₂, coe_projOrderIso_apply]
      exact (sys.mem_quotCarrier_inter_iff_of_le_left hxy (a₁ ⊓ a₂)).mpr
        (hfilt.toPFilter.inf_mem ((sys.mem_quotCarrier_inter_iff_of_le_left hxy a₁).mp hq₁)
          ((sys.mem_quotCarrier_inter_iff_of_le_left hxy a₂).mp hq₂))
    · intro q₁ q₂ hle hq₂
      obtain ⟨b₁, rfl⟩ := (sys.projOrderIso y).surjective q₁
      obtain ⟨b₂, rfl⟩ := (sys.projOrderIso y).surjective q₂
      exact (sys.mem_quotCarrier_inter_iff_of_le_right hxy b₁).mpr
        (hid.toIdeal.lower ((sys.projOrderIso y).map_rel_iff.mp hle)
          ((sys.mem_quotCarrier_inter_iff_of_le_right hxy b₂).mp hq₂))
    · intro q₁ q₂ hq₁ hq₂
      obtain ⟨b₁, rfl⟩ := (sys.projOrderIso y).surjective q₁
      obtain ⟨b₂, rfl⟩ := (sys.projOrderIso y).surjective q₂
      change (sys.projOrderIso y b₁ ⊔ sys.projOrderIso y b₂).1 ∈ sys.quotCarrier x
      rw [← OrderIso.map_sup (sys.projOrderIso y) b₁ b₂, coe_projOrderIso_apply]
      exact (sys.mem_quotCarrier_inter_iff_of_le_right hxy (b₁ ⊔ b₂)).mpr
        (hid.toIdeal.sup_mem ((sys.mem_quotCarrier_inter_iff_of_le_right hxy b₁).mp hq₁)
          ((sys.mem_quotCarrier_inter_iff_of_le_right hxy b₂).mp hq₂))
  glued_order_compat := by
    intro x y hxy p q hpx hpy hqx hqy
    obtain ⟨a₁, ha₁⟩ := sys.mem_quotCarrier.mp hpx
    obtain ⟨b₁, hb₁⟩ := sys.mem_quotCarrier.mp hpy
    obtain ⟨a₂, ha₂⟩ := sys.mem_quotCarrier.mp hqx
    obtain ⟨b₂, hb₂⟩ := sys.mem_quotCarrier.mp hqy
    have hm₁ := (sys.proj_eq_proj_iff_mapsTo_of_le hxy a₁ b₁).mp (ha₁.trans hb₁.symm)
    have hm₂ := (sys.proj_eq_proj_iff_mapsTo_of_le hxy a₂ b₂).mp (ha₂.trans hb₂.symm)
    have hx₁ : (⟨p, hpx⟩ : sys.quotCarrier x) = sys.projOrderIso x a₁ := Subtype.ext ha₁.symm
    have hx₂ : (⟨q, hqx⟩ : sys.quotCarrier x) = sys.projOrderIso x a₂ := Subtype.ext ha₂.symm
    have hy₁ : (⟨p, hpy⟩ : sys.quotCarrier y) = sys.projOrderIso y b₁ := Subtype.ext hb₁.symm
    have hy₂ : (⟨q, hqy⟩ : sys.quotCarrier y) = sys.projOrderIso y b₂ := Subtype.ext hb₂.symm
    rw [hx₁, hx₂, hy₁, hy₂, (sys.projOrderIso x).map_rel_iff, (sys.projOrderIso y).map_rel_iff]
    exact PartialOrderIso.mapsTo_monotone hm₁ hm₂
  glued_covBy_nonempty := fun x y hxy ↦
    let ⟨a, ha⟩ := sys.covBy_nonempty hxy
    ⟨sys.proj x a, ⟨a, rfl⟩, (sys.mem_quotCarrier_inter_iff_of_le_left hxy.le a).mpr ha⟩
  glued_inter_subset := by
    intro x y p ⟨hpx, hpy⟩
    obtain ⟨a, rfl⟩ := sys.mem_quotCarrier.mp hpx
    obtain ⟨b, hb⟩ := sys.mem_quotCarrier.mp hpy
    have hconn : sys.ConnRel ⟨x, a⟩ ⟨y, b⟩ := sys.proj_eq_iff.mp hb.symm
    obtain ⟨c, hac, _⟩ := sys.connRel_iff_sup.mp hconn
    obtain ⟨d, hda, _⟩ := sys.connRel_iff_inf.mp hconn
    dsimp only at c hac d hda
    exact ⟨⟨d, (sys.proj_eq_iff.mpr ((sys.connRel_def _ _).mpr
        ⟨x, le_rfl, inf_le_left, a, by simp [sys.phi_self_eq_id], hda⟩)).symm⟩,
      ⟨c, (sys.proj_eq_iff.mpr ((sys.connRel_def _ _).mpr
        ⟨x ⊔ y, le_sup_left, le_rfl, c, hac, by simp [sys.phi_self_eq_id]⟩)).symm⟩⟩

/-- Underlying carrier of `sys.toSGluedSystem`. -/
lemma toSGluedSystem_carrier (x : S) :
    sys.toSGluedSystem.carrier x = sys.quotCarrier x := by rfl

/-- Membership of `sys.proj x a` in `sys.toSGluedSystem.carrier x`. -/
@[simp] lemma proj_mem_toSGluedSystem_carrier (x : S) (a : sys.fiber x) :
    sys.proj x a ∈ sys.toSGluedSystem.carrier x := ⟨a, rfl⟩

/-- Order inside `sys.toSGluedSystem.carrier x` coincides with order in `sys.fiber x`. -/
@[simp] lemma toSGluedSystem_fiberLe_proj_iff (x : S) (a b : sys.fiber x) :
    sys.toSGluedSystem.fiberLe x (sys.proj x a) (sys.proj x b) ↔ a ≤ b := by
  rw [SGluedSystem.fiberLe_def]
  refine ⟨fun ⟨ha, hb, hle⟩ ↦ ?_, fun hab ↦ ⟨⟨a, rfl⟩, ⟨b, rfl⟩, (sys.projOrderIso x).monotone hab⟩⟩
  change (⟨sys.proj x a, ha⟩ : sys.quotCarrier x) ≤ ⟨sys.proj x b, hb⟩ at hle
  exact (sys.projOrderIso x).map_rel_iff.mp hle

/-- Original one-sided monotonicity characterization for `toSGluedSystem` (Theorem 4.2):
`IsWeaklyMonotone ↔ ∀ x ⋖ y, (phi hxy.le).im ≠ Set.univ`. -/
theorem toSGluedSystem_isWeaklyMonotone_iff :
    sys.toSGluedSystem.IsWeaklyMonotone ↔
      ∀ ⦃x y : S⦄ (hxy : x ⋖ y), (sys.phi hxy.le).im ≠ Set.univ := by
  rw [SGluedSystem.isWeaklyMonotone_iff]
  refine ⟨fun hw x y hxy him ↦ hw hxy fun p ⟨b, hb⟩ ↦
      hb ▸ (sys.mem_quotCarrier_inter_iff_of_le_right hxy.le b).mpr (him ▸ trivial),
    fun h x y hxy hsub ↦ h hxy (Set.eq_univ_of_forall fun b ↦
      (sys.mem_quotCarrier_inter_iff_of_le_right hxy.le b).mp (hsub ⟨b, rfl⟩))⟩

/-- **Translator's Note 2 (corrected Theorem 4.2 monotonicity)**: `sys.toSGluedSystem` is
strongly (self-dually) monotone if and only if for every $x \prec y$, both
$\mathrm{im}\,\phi_{yx} \neq L_y$ and $\mathrm{dom}\,\phi_{yx} \neq L_x$. -/
theorem toSGluedSystem_isStronglyMonotone_iff :
    sys.toSGluedSystem.IsStronglyMonotone ↔
      ∀ ⦃x y : S⦄ (hxy : x ⋖ y),
        (sys.phi hxy.le).im ≠ Set.univ ∧ (sys.phi hxy.le).dom ≠ Set.univ := by
  rw [SGluedSystem.isStronglyMonotone_iff]
  refine ⟨fun hs x y hxy ↦ ⟨fun him ↦ (hs hxy).1 fun p ⟨b, hb⟩ ↦
        hb ▸ (sys.mem_quotCarrier_inter_iff_of_le_right hxy.le b).mpr (him ▸ trivial),
      fun hdom ↦ (hs hxy).2 fun p ⟨a, ha⟩ ↦
        ha ▸ (sys.mem_quotCarrier_inter_iff_of_le_left hxy.le a).mpr (hdom ▸ trivial)⟩,
    fun h x y hxy ↦ ⟨fun hsub ↦ (h hxy).1 (Set.eq_univ_of_forall fun b ↦
        (sys.mem_quotCarrier_inter_iff_of_le_right hxy.le b).mp (hsub ⟨b, rfl⟩)),
      fun hsub ↦ (h hxy).2 (Set.eq_univ_of_forall fun a ↦
        (sys.mem_quotCarrier_inter_iff_of_le_left hxy.le a).mp (hsub ⟨a, rfl⟩))⟩⟩

end SConnectedSystem

end SConnectedSystemSection

section LocallySConnectedSystemSection

/-- A **locally $S$-connected system** over a finite-length modular lattice $S$, specified by
covering-step partial order isomorphisms $\phi_{yx}\ (x \prec y)$ satisfying Herrmann's axioms
(22), (23), (24), and $(24^\delta)$. -/
structure LocallySConnectedSystem.{u, v} (S : Type v)
    [Lattice S] [IsModularLattice S] [FiniteDimensionalOrder S] where
  /-- Fiber lattice type $L_x$ at each $x \in S$. -/
  fiber : S → Type u
  /-- Lattice structure on each fiber $L_x$. -/
  instLattice : ∀ x : S, Lattice (fiber x)
  /-- Bounded order structure on each fiber $L_x$. -/
  instBoundedOrder : ∀ x : S, BoundedOrder (fiber x)
  /-- Covering-step partial order isomorphism $\phi_{yx}$ for $x \prec y$. -/
  covPhi : ∀ {x y : S}, x ⋖ y →
    @PartialOrderIso (fiber x) (fiber y)
      (instLattice x).toPartialOrder (instLattice y).toPartialOrder
  /-- Axiom (22): for $u \prec v$, $\phi_{vu}$ is a nonempty isomorphism from a filter of $L_u$
  to an ideal of $L_v$. -/
  filter_ideal : ∀ {u v : S} (huv : u ⋖ v),
    (covPhi huv).dom.Nonempty ∧
    @_root_.Order.IsPFilter (fiber u) (instLattice u).toPreorder (covPhi huv).dom ∧
    @_root_.Order.IsIdeal (fiber v) (instLattice v).toLE (covPhi huv).im
  /-- Axiom (23): diamond commutativity $\phi_{(x \vee y)x} \circ \phi_{x(x \wedge y)} =
  \phi_{(x \vee y)y} \circ \phi_{y(x \wedge y)}$. -/
  diamond_comm : ∀ {x y : S} (hx : x ⊓ y ⋖ x) (hy : x ⊓ y ⋖ y)
      (hx' : x ⋖ x ⊔ y) (hy' : y ⋖ x ⊔ y),
    @PartialOrderIso.comp (fiber (x ⊓ y)) (fiber x) (fiber (x ⊔ y))
      (instLattice (x ⊓ y)).toPartialOrder (instLattice x).toPartialOrder
      (instLattice (x ⊔ y)).toPartialOrder (covPhi hx') (covPhi hx) =
    @PartialOrderIso.comp (fiber (x ⊓ y)) (fiber y) (fiber (x ⊔ y))
      (instLattice (x ⊓ y)).toPartialOrder (instLattice y).toPartialOrder
      (instLattice (x ⊔ y)).toPartialOrder (covPhi hy') (covPhi hy)
  /-- Axiom (24): $\mathrm{im}\,\phi_{(x \vee y)x} \cap \mathrm{im}\,\phi_{(x \vee y)y} \subseteq
  \mathrm{im}\,(\phi_{(x \vee y)x} \circ \phi_{x(x \wedge y)})$. -/
  im_inter_subset : ∀ {x y : S} (hx : x ⊓ y ⋖ x), x ⊓ y ⋖ y →
      ∀ (hx' : x ⋖ x ⊔ y) (hy' : y ⋖ x ⊔ y),
    (covPhi hx').im ∩ (covPhi hy').im ⊆
      (@PartialOrderIso.comp (fiber (x ⊓ y)) (fiber x) (fiber (x ⊔ y))
        (instLattice (x ⊓ y)).toPartialOrder (instLattice x).toPartialOrder
        (instLattice (x ⊔ y)).toPartialOrder (covPhi hx') (covPhi hx)).im
  /-- Axiom $(24^\delta)$: $\mathrm{dom}\,\phi_{x(x \wedge y)} \cap
  \mathrm{dom}\,\phi_{y(x \wedge y)} \subseteq
  \mathrm{dom}\,(\phi_{(x \vee y)x} \circ \phi_{x(x \wedge y)})$. -/
  dom_inter_subset : ∀ {x y : S} (hx : x ⊓ y ⋖ x) (hy : x ⊓ y ⋖ y)
      (hx' : x ⋖ x ⊔ y), y ⋖ x ⊔ y →
    (covPhi hx).dom ∩ (covPhi hy).dom ⊆
      (@PartialOrderIso.comp (fiber (x ⊓ y)) (fiber x) (fiber (x ⊔ y))
        (instLattice (x ⊓ y)).toPartialOrder (instLattice x).toPartialOrder
        (instLattice (x ⊔ y)).toPartialOrder (covPhi hx') (covPhi hx)).dom

namespace LocallySConnectedSystem

variable {S : Type*} [Lattice S] [IsModularLattice S] [FiniteDimensionalOrder S]
  (sys : LocallySConnectedSystem S)

/-- Scoped `Lattice` instance on each fiber `sys.fiber x`. -/
scoped instance instFiberLattice (x : S) : Lattice (sys.fiber x) := sys.instLattice x

/-- Scoped `BoundedOrder` instance on each fiber `sys.fiber x`. -/
scoped instance instFiberBoundedOrder (x : S) : BoundedOrder (sys.fiber x) :=
  sys.instBoundedOrder x

private def chainIsoOfFn : ∀ (n : ℕ) (f : Fin (n + 1) → S),
    (∀ i : Fin n, f i.castSucc ⋖ f i.succ) →
    PartialOrderIso (sys.fiber (f 0)) (sys.fiber (f (Fin.last n)))
  | 0, f, _ => PartialOrderIso.id (sys.fiber (f 0))
  | n + 1, f, hf =>
    (chainIsoOfFn n (fun i ↦ f i.succ) (fun i ↦ hf i.succ)).comp (sys.covPhi (hf 0))

/-- Composition of covering-step partial order isomorphisms along a saturated covering chain
`s : RelSeries {(a, b) : S × S | a ⋖ b}`, coerced to given endpoints `x = s.head` and
`y = s.last`. -/
def chainIsoEndpoints {x y : S} (s : RelSeries {(a, b) : S × S | a ⋖ b})
    (hx : s.head = x) (hy : s.last = y) :
    PartialOrderIso (sys.fiber x) (sys.fiber y) :=
  hx ▸ hy ▸ sys.chainIsoOfFn s.length s s.step

private lemma chainIsoOfFn_congr {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    {f₁ : Fin (n₁ + 1) → S} {f₂ : Fin (n₂ + 1) → S}
    (hf₁ : ∀ i : Fin n₁, f₁ i.castSucc ⋖ f₁ i.succ)
    (hf₂ : ∀ i : Fin n₂, f₂ i.castSucc ⋖ f₂ i.succ)
    {x y : S} (hx₁ : f₁ 0 = x) (hy₁ : f₁ (Fin.last n₁) = y)
    (hx₂ : f₂ 0 = x) (hy₂ : f₂ (Fin.last n₂) = y)
    (hfg : ∀ i : Fin (n₁ + 1), f₁ i = f₂ (i.cast (congrArg (· + 1) hn))) :
    (hx₁ ▸ hy₁ ▸ sys.chainIsoOfFn n₁ f₁ hf₁) = (hx₂ ▸ hy₂ ▸ sys.chainIsoOfFn n₂ f₂ hf₂) := by
  subst hn; have hfun : f₁ = f₂ := funext hfg; subst hfun; rfl

private lemma chainIsoOfFn_filter_ideal : ∀ (n : ℕ) (f : Fin (n + 1) → S)
    (hf : ∀ i : Fin n, f i.castSucc ⋖ f i.succ),
    (sys.chainIsoOfFn n f hf).dom.Nonempty →
      _root_.Order.IsPFilter (sys.chainIsoOfFn n f hf).dom ∧
      _root_.Order.IsIdeal (sys.chainIsoOfFn n f hf).im
  | 0, f, _, hne => PartialOrderIso.id_filter_ideal (A := sys.fiber (f 0)) hne
  | n + 1, f, hf, hne => by
    dsimp [chainIsoOfFn] at hne ⊢
    exact PartialOrderIso.comp_filter_ideal
      (fun _ ↦ ⟨(sys.filter_ideal (hf 0)).2.1, (sys.filter_ideal (hf 0)).2.2⟩)
      (chainIsoOfFn_filter_ideal n (fun i ↦ f i.succ) (fun i ↦ hf i.succ)) hne

private lemma chainIsoEndpoints_filter_ideal {x y : S}
    (s : RelSeries {(a, b) : S × S | a ⋖ b}) (hx : s.head = x) (hy : s.last = y)
    (hne : (sys.chainIsoEndpoints s hx hy).dom.Nonempty) :
    _root_.Order.IsPFilter (sys.chainIsoEndpoints s hx hy).dom ∧
    _root_.Order.IsIdeal (sys.chainIsoEndpoints s hx hy).im := by
  subst hx; subst hy; exact sys.chainIsoOfFn_filter_ideal s.length s s.step hne

/-- Evaluating `chainIsoEndpoints` on a singleton chain gives `PartialOrderIso.id`. -/
@[simp] lemma chainIsoEndpoints_singleton (x : S) :
    sys.chainIsoEndpoints (RelSeries.singleton _ x) rfl rfl =
      PartialOrderIso.id (sys.fiber x) := by rfl

private lemma chainIsoEndpoints_of_length_zero {x : S}
    (s : RelSeries {(a, b) : S × S | a ⋖ b}) (hs : s.length = 0)
    (hx : s.head = x) (hy : s.last = x) :
    sys.chainIsoEndpoints s hx hy = PartialOrderIso.id (sys.fiber x) := by
  dsimp [chainIsoEndpoints]
  refine sys.chainIsoOfFn_congr hs s.step (f₂ := fun _ : Fin 1 ↦ x)
    (fun i ↦ Fin.elim0 i) hx hy rfl rfl ?_
  intro i
  have hi0 : i = 0 := Fin.ext (by omega)
  simpa [hi0, RelSeries.apply_zero] using hx

private lemma chainIsoOfFn_succ_congr {n : ℕ} {f : Fin (n + 2) → S}
    (hf : ∀ i : Fin (n + 1), f i.castSucc ⋖ f i.succ)
    {x z y : S} (hx : f 0 = x) (hz : f (Fin.succ 0) = z) (hy : f (Fin.last (n + 1)) = y) :
    (hx ▸ hy ▸ sys.chainIsoOfFn (n + 1) f hf) =
      (hz ▸ hy ▸ sys.chainIsoOfFn n (fun i ↦ f i.succ) (fun i ↦ hf i.succ)).comp
        (sys.covPhi (hx ▸ hz ▸ hf 0)) := by
  subst hx; subst hz; subst hy; rfl

/-- Evaluating `chainIsoEndpoints` on a prepended step `p.cons x hx`. -/
lemma chainIsoEndpoints_cons {x z y : S} (p : RelSeries {(a, b) : S × S | a ⋖ b})
    (hxz : x ⋖ z) (hz : p.head = z) (hy : p.last = y) :
    sys.chainIsoEndpoints (p.cons x (hz ▸ hxz))
        (RelSeries.head_cons _ _ _) ((RelSeries.last_cons _ _ _).trans hy) =
      (sys.chainIsoEndpoints p hz hy).comp (sys.covPhi hxz) := by
  subst hz; subst hy
  dsimp [chainIsoEndpoints]
  let f₂ : Fin (p.length + 1 + 1) → S := Fin.cons x (p : Fin (p.length + 1) → S)
  have hf₂ : ∀ i : Fin (p.length + 1), f₂ i.castSucc ⋖ f₂ i.succ := fun i ↦
    Fin.cases (by simpa [f₂, RelSeries.apply_zero] using hxz)
      (fun j ↦ by simpa [f₂] using p.step j) i
  have hlen : (p.cons x hxz).length = p.length + 1 := RelSeries.cons_length _ _ _
  have hfg : ∀ i : Fin ((p.cons x hxz).length + 1),
      (p.cons x hxz) i = f₂ (i.cast (congrArg (· + 1) hlen)) := by
    intro i
    have hi := Fin.cases (motive := fun j : Fin (p.length + 1 + 1) ↦
        (p.cons x hxz) (j.cast (congrArg (· + 1) hlen.symm)) = f₂ j)
      (by simp [f₂, RelSeries.apply_zero, RelSeries.head_cons])
      (fun j ↦ by simpa [f₂] using RelSeries.cons_cast_succ p x hxz j)
      (i.cast (congrArg (· + 1) hlen))
    simpa using hi
  have hf₂_succ0 : f₂ (Fin.succ 0) = p.head := by
    simp [f₂, RelSeries.apply_zero]
  have hf₂_last : f₂ (Fin.last (p.length + 1)) = p.last := by
    dsimp [f₂]; rw [← Fin.succ_last, Fin.cons_succ]; rfl
  refine (sys.chainIsoOfFn_congr hlen (p.cons x hxz).step hf₂
    (RelSeries.head_cons _ _ _) (RelSeries.last_cons _ _ _) rfl hf₂_last hfg).trans ?_
  refine (sys.chainIsoOfFn_succ_congr hf₂ rfl hf₂_succ0 hf₂_last).trans ?_
  congr 1

private lemma chainIsoEndpoints_of_eq {x y : S}
    {s₁ s₂ : RelSeries {(a, b) : S × S | a ⋖ b}} (h : s₁ = s₂)
    (hs₁ : s₁.head = x) (hs₂ : s₁.last = y) (ht₁ : s₂.head = x) (ht₂ : s₂.last = y) :
    sys.chainIsoEndpoints s₁ hs₁ hs₂ = sys.chainIsoEndpoints s₂ ht₁ ht₂ := by
  subst h; rfl

private lemma chainIsoEndpoints_cast_head {x₁ x₂ y : S} (h : x₁ = x₂)
    (s : RelSeries {(a, b) : S × S | a ⋖ b}) (hs₁ : s.head = x₁) (hs₂ : s.last = y) :
    (h ▸ sys.chainIsoEndpoints s hs₁ hs₂) = sys.chainIsoEndpoints s (hs₁.trans h) hs₂ := by
  subst h; rfl

private lemma chainIsoEndpoints_tail {a b : S} (s : RelSeries {(u, v) : S × S | u ⋖ v})
    (hs0 : s.length ≠ 0) (hs₁ : s.head = a) (hs₂ : s.last = b)
    (hstep : a ⋖ (s.tail hs0).head) :
    sys.chainIsoEndpoints s hs₁ hs₂ =
      (sys.chainIsoEndpoints (s.tail hs0) rfl ((RelSeries.last_tail s hs0).trans hs₂)).comp
        (sys.covPhi hstep) := by
  subst hs₁; subst hs₂
  have he := sys.chainIsoEndpoints_of_eq (RelSeries.cons_self_tail (p := s) hs0).symm rfl rfl
    (RelSeries.head_cons (s.tail hs0) s.head (s.step ⟨0, Nat.zero_lt_of_ne_zero hs0⟩))
    ((RelSeries.last_cons (s.tail hs0) s.head (s.step ⟨0, Nat.zero_lt_of_ne_zero hs0⟩)).trans
      (RelSeries.last_tail s hs0))
  exact he.trans (sys.chainIsoEndpoints_cons (s.tail hs0) hstep rfl (RelSeries.last_tail s hs0))

private lemma comp_covPhi_eq_of_eq {a x₁ y₁ b : S} (h : x₁ = y₁)
    (f₁ : PartialOrderIso (sys.fiber x₁) (sys.fiber b))
    (f₂ : PartialOrderIso (sys.fiber y₁) (sys.fiber b)) (hf : (h ▸ f₁) = f₂)
    (hx : a ⋖ x₁) (hy : a ⋖ y₁) :
    f₁.comp (sys.covPhi hx) = f₂.comp (sys.covPhi hy) := by
  subst h; subst hf; rfl

private lemma diamond_comm_of_inf_eq {x x₁ y₁ : S} (hinf : x₁ ⊓ y₁ = x)
    (hx : x ⋖ x₁) (hy : x ⋖ y₁) (hx' : x₁ ⋖ x₁ ⊔ y₁) (hy' : y₁ ⋖ x₁ ⊔ y₁) :
    (sys.covPhi hx').comp (sys.covPhi hx) = (sys.covPhi hy').comp (sys.covPhi hy) := by
  subst hinf; exact sys.diamond_comm hx hy hx' hy'

omit [IsModularLattice S] [FiniteDimensionalOrder S] in
private lemma covBy_series_length_eq_zero_iff (u : RelSeries {(a, b) : S × S | a ⋖ b}) :
    u.length = 0 ↔ u.head = u.last := by
  let toLT : LTSeries S := u.map ⟨id, fun h ↦ h.lt⟩
  refine ⟨fun h ↦ congrArg u (Fin.ext (by simp [h])), fun h ↦ ?_⟩
  simpa [Fin.ext_iff, eq_comm] using congrArg Fin.val (toLT.strictMono.injective h)

omit [IsModularLattice S] [FiniteDimensionalOrder S] in
private lemma covBy_series_head_le_last (u : RelSeries {(a, b) : S × S | a ⋖ b}) :
    u.head ≤ u.last :=
  LTSeries.head_le_last (u.map ⟨id, fun h ↦ h.lt⟩)

private lemma toNat_intervalLength_add {u v w : S} (huv : u ≤ v) (hvw : v ≤ w) :
    (Order.intervalLength u w).toNat =
      (Order.intervalLength u v).toNat + (Order.intervalLength v w).toNat := by
  have h := PaperLib.IsUpperModularLattice.intervalLength_eq_add huv hvw
  have h1 : Order.intervalLength u w ≠ ⊤ :=
    (PaperLib.IsUpperModularLattice.intervalLength_lt_top u w).ne
  have h2 : Order.intervalLength u v ≠ ⊤ :=
    (PaperLib.IsUpperModularLattice.intervalLength_lt_top u v).ne
  have h3 : Order.intervalLength v w ≠ ⊤ :=
    (PaperLib.IsUpperModularLattice.intervalLength_lt_top v w).ne
  rw [← ENat.natCast_toNat h1, ← ENat.natCast_toNat h2, ← ENat.natCast_toNat h3] at h
  exact_mod_cast h

private lemma one_le_toNat_intervalLength_of_lt {u v : S} (huv : u < v) :
    1 ≤ (Order.intervalLength u v).toNat := by
  obtain ⟨w, huw, hwv⟩ := exists_covBy_le_of_lt huv
  have h1 := (PaperLib.IsUpperModularLattice.covBy_iff_intervalLength_eq_one.mp huw).2
  have hadd := toNat_intervalLength_add huw.le hwv
  have h1' : (Order.intervalLength u w).toNat = 1 := by simp [h1]
  omega

private lemma toNat_intervalLength_eq_one_iff {u v : S} (huv : u ≤ v) :
    (Order.intervalLength u v).toNat = 1 ↔ u ⋖ v := by
  rw [PaperLib.IsUpperModularLattice.covBy_iff_intervalLength_eq_one]
  refine ⟨fun h ↦ ⟨huv, ?_⟩, fun ⟨_, h⟩ ↦ by simp [h]⟩
  have hne : Order.intervalLength u v ≠ ⊤ :=
    (PaperLib.IsUpperModularLattice.intervalLength_lt_top u v).ne
  rw [← ENat.natCast_toNat hne, h, Nat.cast_one]

/-- **Theorem 4.3 (chain independence)**: any two saturated covering chains between the same
endpoints `x, y : S` induce the exact same composite `PartialOrderIso`. -/
theorem chainIsoEndpoints_eq {x y : S} (s t : RelSeries {(a, b) : S × S | a ⋖ b})
    (hs₁ : s.head = x) (hs₂ : s.last = y) (ht₁ : t.head = x) (ht₂ : t.last = y) :
    sys.chainIsoEndpoints s hs₁ hs₂ = sys.chainIsoEndpoints t ht₁ ht₂ := by
  suffices hmain : ∀ n : ℕ, ∀ (a b : S) (s t : RelSeries {(u, v) : S × S | u ⋖ v}),
      ∀ (hs₁ : s.head = a) (hs₂ : s.last = b) (ht₁ : t.head = a) (ht₂ : t.last = b),
      (Order.intervalLength a b).toNat = n →
      sys.chainIsoEndpoints s hs₁ hs₂ = sys.chainIsoEndpoints t ht₁ ht₂ from
    hmain _ x y s t hs₁ hs₂ ht₁ ht₂ rfl
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro a b s t hs₁ hs₂ ht₁ ht₂ hlen
  by_cases hs0 : s.length = 0
  · have hab : a = b := hs₁.symm.trans (((covBy_series_length_eq_zero_iff s).mp hs0).trans hs₂)
    subst hab
    have ht0 : t.length = 0 := (covBy_series_length_eq_zero_iff t).mpr (ht₁.trans ht₂.symm)
    exact (sys.chainIsoEndpoints_of_length_zero s hs0 hs₁ hs₂).trans
      (sys.chainIsoEndpoints_of_length_zero t ht0 ht₁ ht₂).symm
  · by_cases ht0 : t.length = 0
    · have hab : a = b := ht₁.symm.trans (((covBy_series_length_eq_zero_iff t).mp ht0).trans ht₂)
      subst hab
      have hs0' : s.length = 0 := (covBy_series_length_eq_zero_iff s).mpr (hs₁.trans hs₂.symm)
      exact (sys.chainIsoEndpoints_of_length_zero s hs0' hs₁ hs₂).trans
        (sys.chainIsoEndpoints_of_length_zero t ht0 ht₁ ht₂).symm
    · let s' := s.tail hs0; let t' := t.tail ht0
      let x₁ := s'.head; let y₁ := t'.head
      have hax₁ : a ⋖ x₁ := by
        have hstep := s.step ⟨0, Nat.zero_lt_of_ne_zero hs0⟩
        have h1 : (⟨0, Nat.zero_lt_of_ne_zero hs0⟩ : Fin s.length).succ = 1 :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (show 1 < s.length + 1 by omega)])
        rw [h1] at hstep
        simpa [hs₁, x₁, s', RelSeries.head_tail, RelSeries.apply_zero] using hstep
      have hay₁ : a ⋖ y₁ := by
        have hstep := t.step ⟨0, Nat.zero_lt_of_ne_zero ht0⟩
        have h1 : (⟨0, Nat.zero_lt_of_ne_zero ht0⟩ : Fin t.length).succ = 1 :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (show 1 < t.length + 1 by omega)])
        rw [h1] at hstep
        simpa [ht₁, y₁, t', RelSeries.head_tail, RelSeries.apply_zero] using hstep
      have hx₁b : x₁ ≤ b := hs₂ ▸ (RelSeries.last_tail s hs0 ▸ covBy_series_head_le_last s')
      have hy₁b : y₁ ≤ b := ht₂ ▸ (RelSeries.last_tail t ht0 ▸ covBy_series_head_le_last t')
      have hs_last : s'.last = b := (RelSeries.last_tail s hs0).trans hs₂
      have ht_last : t'.last = b := (RelSeries.last_tail t ht0).trans ht₂
      have hxlt : (Order.intervalLength x₁ b).toNat < n := by
        have hadd := toNat_intervalLength_add hax₁.le hx₁b
        have h1 := (toNat_intervalLength_eq_one_iff hax₁.le).mpr hax₁
        omega
      have hylt : (Order.intervalLength y₁ b).toNat < n := by
        have hadd := toNat_intervalLength_add hay₁.le hy₁b
        have h1 := (toNat_intervalLength_eq_one_iff hay₁.le).mpr hay₁
        omega
      rw [sys.chainIsoEndpoints_tail s hs0 hs₁ hs₂ hax₁,
        sys.chainIsoEndpoints_tail t ht0 ht₁ ht₂ hay₁]
      by_cases hxy : x₁ = y₁
      · exact sys.comp_covPhi_eq_of_eq hxy _ _
          ((sys.chainIsoEndpoints_cast_head hxy s' rfl hs_last).trans
            (ih _ hxlt y₁ b s' t' hxy hs_last rfl ht_last (hxy ▸ rfl))) hax₁ hay₁
      · have hinf : x₁ ⊓ y₁ = a := by
          rcases hax₁.eq_or_eq (le_inf hax₁.le hay₁.le) inf_le_left with h | h
          · exact h
          · exfalso; rcases hay₁.eq_or_eq hax₁.le (inf_eq_left.mp h) with h' | h'
            · exact hax₁.ne h'.symm
            · exact hxy h'
        have hx₁_cov : x₁ ⋖ x₁ ⊔ y₁ := covBy_sup_of_inf_covBy_right (hinf.symm ▸ hay₁)
        have hy₁_cov : y₁ ⋖ x₁ ⊔ y₁ := covBy_sup_of_inf_covBy_left (hinf.symm ▸ hax₁)
        obtain ⟨u, hu_head, hu_last⟩ :=
          PaperLib.IsUpperModularLattice.exists_covBy_series (sup_le hx₁b hy₁b)
        let u₁ := u.cons x₁ (hu_head ▸ hx₁_cov); let u₂ := u.cons y₁ (hu_head ▸ hy₁_cov)
        have hs'u₁ := ih _ hxlt x₁ b s' u₁ rfl hs_last
          (RelSeries.head_cons _ _ _) ((RelSeries.last_cons _ _ _).trans hu_last) rfl
        have ht'u₂ := ih _ hylt y₁ b t' u₂ rfl ht_last
          (RelSeries.head_cons _ _ _) ((RelSeries.last_cons _ _ _).trans hu_last) rfl
        rw [hs'u₁, ht'u₂, sys.chainIsoEndpoints_cons u hx₁_cov hu_head hu_last,
          sys.chainIsoEndpoints_cons u hy₁_cov hu_head hu_last,
          PartialOrderIso.comp_assoc, PartialOrderIso.comp_assoc,
          sys.diamond_comm_of_inf_eq hinf hax₁ hay₁ hx₁_cov hy₁_cov]

/-- Induced partial order isomorphism $\phi_{yx}$ for arbitrary $x \le y$ in $S$, defined along
any maximal covering chain from $x$ to $y$. -/
noncomputable def phi {x y : S} (hxy : x ≤ y) :
    PartialOrderIso (sys.fiber x) (sys.fiber y) :=
  let h := PaperLib.IsUpperModularLattice.exists_covBy_series hxy
  sys.chainIsoEndpoints h.choose h.choose_spec.1 h.choose_spec.2

/-- Every covering chain from `x` to `y` computes `sys.phi hxy`. -/
lemma phi_eq_chainIsoEndpoints {x y : S} (hxy : x ≤ y)
    (s : RelSeries {(a, b) : S × S | a ⋖ b}) (hx : s.head = x) (hy : s.last = y) :
    sys.phi hxy = sys.chainIsoEndpoints s hx hy := by
  dsimp [phi]; exact sys.chainIsoEndpoints_eq _ s _ _ hx hy

/-- Diagonal identity (17): $\phi_{xx} = \mathrm{id}_{L_x}$. -/
@[simp] lemma phi_self (x : S) : sys.phi (le_refl x) = PartialOrderIso.id (sys.fiber x) :=
  (sys.phi_eq_chainIsoEndpoints (le_refl x) (RelSeries.singleton _ x) rfl rfl).trans
    (sys.chainIsoEndpoints_singleton x)

/-- Covering-step agreement: for $x \prec y$, $\phi_{yx}$ equals the given $\mathrm{covPhi}$. -/
@[simp] lemma phi_covBy {x y : S} (hxy : x ⋖ y) : sys.phi hxy.le = sys.covPhi hxy := by
  let s := RelSeries.singleton {(a, b) : S × S | a ⋖ b} y
  have h1 := sys.phi_eq_chainIsoEndpoints hxy.le (s.cons x ((rfl : s.head = y) ▸ hxy))
    (RelSeries.head_cons _ _ _) ((RelSeries.last_cons _ _ _).trans rfl)
  have h2 := sys.chainIsoEndpoints_cons s hxy rfl rfl
  have h3 : (sys.chainIsoEndpoints s rfl rfl).comp (sys.covPhi hxy) = sys.covPhi hxy :=
    PartialOrderIso.id_comp (sys.covPhi hxy)
  exact (h1.trans h2).trans h3

/-- Axiom (17), filter-ideal part for `sys.phi`. -/
lemma phi_filter_ideal {x y : S} (hxy : x ≤ y) (hne : (sys.phi hxy).dom.Nonempty) :
    _root_.Order.IsPFilter (sys.phi hxy).dom ∧ _root_.Order.IsIdeal (sys.phi hxy).im := by
  dsimp [phi] at hne ⊢; exact sys.chainIsoEndpoints_filter_ideal _ _ _ hne

/-- Axiom (18) for `sys.phi`. -/
lemma phi_covBy_nonempty {x y : S} (hxy : x ⋖ y) : (sys.phi hxy.le).dom.Nonempty := by
  rw [sys.phi_covBy hxy]; exact (sys.filter_ideal hxy).1

private lemma phi_trans_covBy {u v y : S} (huv : u ⋖ v) (hvy : v ≤ y) :
    sys.phi (huv.le.trans hvy) = (sys.phi hvy).comp (sys.covPhi huv) := by
  obtain ⟨r, hr₁, hr₂⟩ := PaperLib.IsUpperModularLattice.exists_covBy_series hvy
  rw [sys.phi_eq_chainIsoEndpoints (huv.le.trans hvy) (r.cons u (hr₁ ▸ huv))
      (RelSeries.head_cons _ _ _) ((RelSeries.last_cons _ _ _).trans hr₂),
    sys.chainIsoEndpoints_cons r huv hr₁ hr₂, ← sys.phi_eq_chainIsoEndpoints hvy r hr₁ hr₂]

/-- Axiom (19) for `sys.phi`: $\phi_{yx} = \phi_{yz} \circ \phi_{zx}$ for $x \le z \le y$. -/
lemma phi_comp {x z y : S} (hxz : x ≤ z) (hzy : z ≤ y) :
    sys.phi (hxz.trans hzy) = (sys.phi hzy).comp (sys.phi hxz) := by
  refine covBy_induction_left (x := x) (y := z)
    (P := fun u ↦ ∀ huz : u ≤ z,
      sys.phi (huz.trans hzy) = (sys.phi hzy).comp (sys.phi huz))
    (fun _ ↦ by rw [sys.phi_self, PartialOrderIso.comp_id]) ?_ hxz hxz
  intro u v _ huv hvz ih huz
  rw [sys.phi_trans_covBy huv (hvz.trans hzy), sys.phi_trans_covBy huv hvz, ih hvz,
    PartialOrderIso.comp_assoc]

private lemma phi_mapsTo_congr {x₁ x₂ y₁ y₂ : S} (hx : x₁ = x₂) (hy : y₁ = y₂)
    {h₁ : x₁ ≤ y₁} {h₂ : x₂ ≤ y₂} {a : sys.fiber x₁} {b : sys.fiber y₁} :
    (sys.phi h₁).MapsTo a b → (sys.phi h₂).MapsTo (hx ▸ a) (hy ▸ b) := by
  subst hx; subst hy; exact id

private lemma phi_mapsTo_congr_left {x₁ x₂ y : S} (hx : x₁ = x₂)
    {h₁ : x₁ ≤ y} {h₂ : x₂ ≤ y} {a : sys.fiber x₁} {b : sys.fiber y} :
    (sys.phi h₁).MapsTo a b → (sys.phi h₂).MapsTo (hx ▸ a) b := by
  subst hx; exact id

private lemma phi_mapsTo_congr_right {x y₁ y₂ : S} (hy : y₁ = y₂)
    {h₁ : x ≤ y₁} {h₂ : x ≤ y₂} {a : sys.fiber x} {b : sys.fiber y₁} :
    (sys.phi h₁).MapsTo a b → (sys.phi h₂).MapsTo a (hy ▸ b) := by
  subst hy; exact id

private lemma eqRec_symm_eqRec {x y : S} (h : x = y) (a : sys.fiber x) :
    h.symm ▸ (h ▸ a) = a := by
  subst h; rfl

private lemma phi_im_inter_subset_of_not_covBy {n : ℕ}
    (ih : ∀ m < n, ∀ u v : S, (Order.intervalLength (u ⊓ v) (u ⊔ v)).toNat = m →
      (sys.phi (le_sup_left : u ≤ u ⊔ v)).im ∩ (sys.phi (le_sup_right : v ≤ u ⊔ v)).im ⊆
        (sys.phi (inf_le_sup (a := u) (b := v))).im)
    {x y : S} (hlen : (Order.intervalLength (x ⊓ y) (x ⊔ y)).toNat = n)
    (hxlt : x < x ⊔ y) (hx_not_cov : ¬ x ⋖ x ⊔ y) :
    (sys.phi (le_sup_left : x ≤ x ⊔ y)).im ∩ (sys.phi (le_sup_right : y ≤ x ⊔ y)).im ⊆
      (sys.phi (inf_le_sup (a := x) (b := y))).im := by
  intro w ⟨hwx, hwy⟩
  obtain ⟨z, hxz, hz_sup⟩ : ∃ z : S, x < z ∧ z < x ⊔ y := by
    by_contra! hno; exact hx_not_cov ⟨hxlt, fun c hxc hcsup ↦ hno c hxc hcsup⟩
  have hzy_sup : z ⊔ y = x ⊔ y :=
    le_antisymm (sup_le hz_sup.le le_sup_right) (sup_le_sup_right hxz.le y)
  have hxz_inf_sup : x ⊔ (z ⊓ y) = z := by
    rw [inf_comm, ← sup_inf_assoc_of_le y hxz.le, inf_eq_right.mpr hz_sup.le]
  have hx_inf_eq : x ⊓ (z ⊓ y) = x ⊓ y := by rw [← inf_assoc, inf_eq_left.mpr hxz.le]
  have hx_inf_lt_zy : x ⊓ y < z ⊓ y := (inf_le_inf_right y hxz.le).lt_of_ne fun heq ↦
    hxz.ne (by calc x = x ⊔ (x ⊓ y) := sup_inf_self.symm
      _ = x ⊔ (z ⊓ y) := by rw [heq]
      _ = z := hxz_inf_sup)
  have hlen_zy : (Order.intervalLength (z ⊓ y) (z ⊔ y)).toNat < n := by
    have hadd := toNat_intervalLength_add hx_inf_lt_zy.le (hzy_sup ▸ (inf_le_sup : z ⊓ y ≤ z ⊔ y))
    have h1 := one_le_toNat_intervalLength_of_lt hx_inf_lt_zy
    rw [hzy_sup]; omega
  have hlen_xzy : (Order.intervalLength (x ⊓ (z ⊓ y)) (x ⊔ (z ⊓ y))).toNat < n := by
    have hadd := toNat_intervalLength_add ((inf_le_left : x ⊓ y ≤ x).trans hxz.le) hz_sup.le
    have h1 := one_le_toNat_intervalLength_of_lt hz_sup
    rw [hx_inf_eq, hxz_inf_sup]; omega
  obtain ⟨a, ha⟩ := (PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mp hwx
  obtain ⟨b, hb⟩ := (PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mp hwy
  have ha_comp : ((sys.phi hz_sup.le).comp (sys.phi hxz.le)).MapsTo a w := by
    simpa [← sys.phi_comp] using ha
  rcases (PartialOrderIso.mapsTo_comp _ _ _ _).mp ha_comp with ⟨a', haa', ha'w⟩
  let w' : sys.fiber (z ⊔ y) := hzy_sup.symm ▸ w
  obtain ⟨c, hc⟩ := (PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mp
    (ih _ hlen_zy z y rfl ⟨(PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mpr
        ⟨a', sys.phi_mapsTo_congr_right hzy_sup.symm ha'w⟩,
      (PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mpr
        ⟨b, sys.phi_mapsTo_congr_right hzy_sup.symm hb⟩⟩)
  have hc' : (sys.phi (inf_le_left.trans hz_sup.le : z ⊓ y ≤ x ⊔ y)).MapsTo c w := by
    simpa [w', sys.eqRec_symm_eqRec] using sys.phi_mapsTo_congr_right hzy_sup hc
  have hc_comp : ((sys.phi hz_sup.le).comp (sys.phi inf_le_left)).MapsTo c w := by
    simpa [← sys.phi_comp] using hc'
  rcases (PartialOrderIso.mapsTo_comp _ _ _ _).mp hc_comp with ⟨a'', hca'', ha''w⟩
  obtain rfl := PartialOrderIso.mapsTo_injective ha'w ha''w
  let a'_cast : sys.fiber (x ⊔ (z ⊓ y)) := hxz_inf_sup.symm ▸ a'
  obtain ⟨d, hd⟩ := (PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mp
    (ih _ hlen_xzy x (z ⊓ y) rfl ⟨(PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mpr
        ⟨a, sys.phi_mapsTo_congr_right hxz_inf_sup.symm haa'⟩,
      (PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mpr
        ⟨c, sys.phi_mapsTo_congr_right hxz_inf_sup.symm hca''⟩⟩)
  have hd_z : (sys.phi (inf_le_left.trans hxz.le : x ⊓ y ≤ z)).MapsTo (hx_inf_eq ▸ d) a' := by
    simpa [a'_cast, sys.eqRec_symm_eqRec] using sys.phi_mapsTo_congr hx_inf_eq hxz_inf_sup hd
  have hd_w : (sys.phi (inf_le_sup (a := x) (b := y))).MapsTo (hx_inf_eq ▸ d) w := by
    have hcomp : ((sys.phi hz_sup.le).comp (sys.phi (inf_le_left.trans hxz.le))).MapsTo
        (hx_inf_eq ▸ d) w := (PartialOrderIso.mapsTo_comp _ _ _ _).mpr ⟨a', hd_z, ha'w⟩
    simpa [← sys.phi_comp] using hcomp
  exact (PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mpr ⟨hx_inf_eq ▸ d, hd_w⟩

/-- Axiom (20) for `sys.phi` (proof of Theorem 4.3). -/
lemma phi_im_inter_subset (x y : S) :
    (sys.phi (le_sup_left : x ≤ x ⊔ y)).im ∩ (sys.phi (le_sup_right : y ≤ x ⊔ y)).im ⊆
      (sys.phi (inf_le_sup (a := x) (b := y))).im := by
  suffices hmain : ∀ n : ℕ, ∀ u v : S, (Order.intervalLength (u ⊓ v) (u ⊔ v)).toNat = n →
      (sys.phi (le_sup_left : u ≤ u ⊔ v)).im ∩ (sys.phi (le_sup_right : v ≤ u ⊔ v)).im ⊆
        (sys.phi (inf_le_sup (a := u) (b := v))).im from hmain _ x y rfl
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro u v hlen
  by_cases huv : u ≤ v
  · intro w ⟨hwu, _⟩
    obtain ⟨a, ha⟩ := (PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mp hwu
    exact (PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mpr
      ⟨(inf_eq_left.mpr huv).symm ▸ a, sys.phi_mapsTo_congr_left (inf_eq_left.mpr huv).symm ha⟩
  · by_cases hvu : v ≤ u
    · intro w ⟨_, hwv⟩
      obtain ⟨b, hb⟩ := (PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mp hwv
      exact (PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mpr
        ⟨(inf_eq_right.mpr hvu).symm ▸ b, sys.phi_mapsTo_congr_left (inf_eq_right.mpr hvu).symm hb⟩
    · have hu_inf : u ⊓ v < u := inf_le_left.lt_of_ne (fun h ↦ huv (inf_eq_left.mp h))
      have hv_inf : u ⊓ v < v := inf_le_right.lt_of_ne (fun h ↦ hvu (inf_eq_right.mp h))
      have hu_sup : u < u ⊔ v := le_sup_left.lt_of_ne (fun h ↦ hvu (sup_eq_left.mp h.symm))
      have hv_sup : v < u ⊔ v := le_sup_right.lt_of_ne (fun h ↦ huv (sup_eq_right.mp h.symm))
      have hadd_u := toNat_intervalLength_add hu_inf.le hu_sup.le
      have hadd_v := toNat_intervalLength_add hv_inf.le hv_sup.le
      have h1 := one_le_toNat_intervalLength_of_lt hu_inf
      have h2 := one_le_toNat_intervalLength_of_lt hu_sup
      have hn2 : 2 ≤ n := by omega
      rcases eq_or_lt_of_le hn2 with rfl | hn3
      · have hcu : u ⊓ v ⋖ u := (toNat_intervalLength_eq_one_iff hu_inf.le).mp (by omega)
        have hcu' : u ⋖ u ⊔ v := (toNat_intervalLength_eq_one_iff hu_sup.le).mp (by omega)
        have h3 := one_le_toNat_intervalLength_of_lt hv_inf
        have h4 := one_le_toNat_intervalLength_of_lt hv_sup
        have hcv : u ⊓ v ⋖ v := (toNat_intervalLength_eq_one_iff hv_inf.le).mp (by omega)
        have hcv' : v ⋖ u ⊔ v := (toNat_intervalLength_eq_one_iff hv_sup.le).mp (by omega)
        rw [sys.phi_covBy hcu', sys.phi_covBy hcv', sys.phi_comp hcu.le hcu'.le,
          sys.phi_covBy hcu, sys.phi_covBy hcu']
        exact sys.im_inter_subset hcu hcv hcu' hcv'
      · by_cases hcu' : u ⋖ u ⊔ v
        · have hcv'_not : ¬ v ⋖ u ⊔ v := fun hcv' ↦ by
            have hcu := inf_covBy_of_covBy_sup_right hcv'
            have hlen_u1 := (toNat_intervalLength_eq_one_iff hu_inf.le).mpr hcu
            have hlen_u2 := (toNat_intervalLength_eq_one_iff hu_sup.le).mpr hcu'
            omega
          have hswap := sys.phi_im_inter_subset_of_not_covBy ih
            (show (Order.intervalLength (v ⊓ u) (v ⊔ u)).toNat = n by rw [inf_comm, sup_comm, hlen])
            (sup_comm u v ▸ hv_sup) (sup_comm u v ▸ hcv'_not)
          intro w ⟨hwu, hwv⟩
          let w' : sys.fiber (v ⊔ u) := sup_comm u v ▸ w
          obtain ⟨b, hb⟩ := (PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mp hwv
          obtain ⟨a, ha⟩ := (PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mp hwu
          obtain ⟨d, hd⟩ := (PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mp (hswap
            ⟨(PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mpr
                ⟨b, sys.phi_mapsTo_congr_right (sup_comm u v) hb⟩,
              (PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mpr
                ⟨a, sys.phi_mapsTo_congr_right (sup_comm u v) ha⟩⟩)
          exact (PartialOrderIso.mem_im_iff_exists_mapsTo _ _).mpr ⟨inf_comm v u ▸ d, by
            simpa [w', sys.eqRec_symm_eqRec] using
              sys.phi_mapsTo_congr (inf_comm v u) (sup_comm u v).symm hd⟩
        · exact sys.phi_im_inter_subset_of_not_covBy ih hlen hu_sup hcu'

private lemma phi_dom_inter_subset_of_not_covBy {n : ℕ}
    (ih : ∀ m < n, ∀ u v : S, (Order.intervalLength (u ⊓ v) (u ⊔ v)).toNat = m →
      (sys.phi (inf_le_left : u ⊓ v ≤ u)).dom ∩ (sys.phi (inf_le_right : u ⊓ v ≤ v)).dom ⊆
        (sys.phi (inf_le_sup (a := u) (b := v))).dom)
    {x y : S} (hlen : (Order.intervalLength (x ⊓ y) (x ⊔ y)).toNat = n)
    (hxlt : x ⊓ y < x) (hx_not_cov : ¬ x ⊓ y ⋖ x) :
    (sys.phi (inf_le_left : x ⊓ y ≤ x)).dom ∩ (sys.phi (inf_le_right : x ⊓ y ≤ y)).dom ⊆
      (sys.phi (inf_le_sup (a := x) (b := y))).dom := by
  intro d ⟨hdx, hdy⟩
  obtain ⟨z, hx_inf_z, hzx⟩ : ∃ z : S, x ⊓ y < z ∧ z < x := by
    by_contra! hno; exact hx_not_cov ⟨hxlt, fun c hinfc hcx ↦ hno c hinfc hcx⟩
  have hzy_inf : z ⊓ y = x ⊓ y :=
    le_antisymm (inf_le_inf_right y hzx.le) (le_inf hx_inf_z.le inf_le_right)
  have hx_inf_sup : x ⊓ (z ⊔ y) = z := by
    calc x ⊓ (z ⊔ y) = x ⊓ (y ⊔ z) := by rw [sup_comm]
      _ = x ⊓ y ⊔ z := (inf_sup_assoc_of_le y hzx.le).symm
      _ = z := sup_eq_right.mpr hx_inf_z.le
  have hzy_lt_sup : z ⊔ y < x ⊔ y := (sup_le_sup_right hzx.le y).lt_of_ne fun heq ↦
    hzx.ne (by calc z = x ⊓ (z ⊔ y) := hx_inf_sup.symm
      _ = x ⊓ (x ⊔ y) := by rw [heq]
      _ = x := inf_sup_self)
  have hsup_eq : x ⊔ (z ⊔ y) = x ⊔ y := by rw [← sup_assoc, sup_eq_left.mpr hzx.le]
  have hlen_zy : (Order.intervalLength (z ⊓ y) (z ⊔ y)).toNat < n := by
    have hadd := toNat_intervalLength_add (hzy_inf ▸ (inf_le_sup : z ⊓ y ≤ z ⊔ y)) hzy_lt_sup.le
    have h1 := one_le_toNat_intervalLength_of_lt hzy_lt_sup
    rw [hzy_inf]; omega
  have hlen_xzy : (Order.intervalLength (x ⊓ (z ⊔ y)) (x ⊔ (z ⊔ y))).toNat < n := by
    have hadd := toNat_intervalLength_add hx_inf_z.le (hzx.le.trans (le_sup_left : x ≤ x ⊔ y))
    have h1 := one_le_toNat_intervalLength_of_lt hx_inf_z
    rw [hx_inf_sup, hsup_eq]; omega
  obtain ⟨a, ha⟩ := (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mp hdx
  obtain ⟨b, hb⟩ := (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mp hdy
  have ha_comp : ((sys.phi hzx.le).comp (sys.phi hx_inf_z.le)).MapsTo d a := by
    simpa [← sys.phi_comp] using ha
  rcases (PartialOrderIso.mapsTo_comp _ _ _ _).mp ha_comp with ⟨a₁, hda₁, ha₁a⟩
  let d' : sys.fiber (z ⊓ y) := hzy_inf.symm ▸ d
  obtain ⟨w', hw'⟩ := (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mp
    (ih _ hlen_zy z y rfl ⟨(PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mpr
        ⟨a₁, sys.phi_mapsTo_congr_left hzy_inf.symm hda₁⟩,
      (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mpr
        ⟨b, sys.phi_mapsTo_congr_left hzy_inf.symm hb⟩⟩)
  have hw'_xy : (sys.phi (hx_inf_z.le.trans le_sup_left : x ⊓ y ≤ z ⊔ y)).MapsTo d w' := by
    simpa [d', sys.eqRec_symm_eqRec] using sys.phi_mapsTo_congr_left hzy_inf hw'
  have hw'_comp : ((sys.phi le_sup_left).comp (sys.phi hx_inf_z.le)).MapsTo d w' := by
    simpa [← sys.phi_comp] using hw'_xy
  rcases (PartialOrderIso.mapsTo_comp _ _ _ _).mp hw'_comp with ⟨a₁', hda₁', ha₁'w'⟩
  obtain rfl := PartialOrderIso.mapsTo_unique hda₁ hda₁'
  let a₁_cast : sys.fiber (x ⊓ (z ⊔ y)) := hx_inf_sup.symm ▸ a₁
  obtain ⟨w, hw⟩ := (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mp
    (ih _ hlen_xzy x (z ⊔ y) rfl ⟨(PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mpr
        ⟨a, sys.phi_mapsTo_congr_left hx_inf_sup.symm ha₁a⟩,
      (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mpr
        ⟨w', sys.phi_mapsTo_congr_left hx_inf_sup.symm ha₁'w'⟩⟩)
  have ha₁w : (sys.phi (hzx.le.trans le_sup_left : z ≤ x ⊔ y)).MapsTo a₁ (hsup_eq ▸ w) := by
    simpa [a₁_cast, sys.eqRec_symm_eqRec] using sys.phi_mapsTo_congr hx_inf_sup hsup_eq hw
  have hdw : (sys.phi (inf_le_sup (a := x) (b := y))).MapsTo d (hsup_eq ▸ w) := by
    have hcomp : ((sys.phi (hzx.le.trans le_sup_left)).comp (sys.phi hx_inf_z.le)).MapsTo
        d (hsup_eq ▸ w) := (PartialOrderIso.mapsTo_comp _ _ _ _).mpr ⟨a₁, hda₁, ha₁w⟩
    simpa [← sys.phi_comp] using hcomp
  exact (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mpr ⟨hsup_eq ▸ w, hdw⟩

/-- Axiom $(20^\delta)$ for `sys.phi` (proof of Theorem 4.3). -/
lemma phi_dom_inter_subset (x y : S) :
    (sys.phi (inf_le_left : x ⊓ y ≤ x)).dom ∩ (sys.phi (inf_le_right : x ⊓ y ≤ y)).dom ⊆
      (sys.phi (inf_le_sup (a := x) (b := y))).dom := by
  suffices hmain : ∀ n : ℕ, ∀ u v : S, (Order.intervalLength (u ⊓ v) (u ⊔ v)).toNat = n →
      (sys.phi (inf_le_left : u ⊓ v ≤ u)).dom ∩ (sys.phi (inf_le_right : u ⊓ v ≤ v)).dom ⊆
        (sys.phi (inf_le_sup (a := u) (b := v))).dom from hmain _ x y rfl
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro u v hlen
  by_cases huv : u ≤ v
  · intro d ⟨_, hdv⟩
    obtain ⟨b, hb⟩ := (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mp hdv
    exact (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mpr
      ⟨(sup_eq_right.mpr huv).symm ▸ b, sys.phi_mapsTo_congr_right (sup_eq_right.mpr huv).symm hb⟩
  · by_cases hvu : v ≤ u
    · intro d ⟨hdu, _⟩
      obtain ⟨a, ha⟩ := (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mp hdu
      exact (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mpr
        ⟨(sup_eq_left.mpr hvu).symm ▸ a, sys.phi_mapsTo_congr_right (sup_eq_left.mpr hvu).symm ha⟩
    · have hu_inf : u ⊓ v < u := inf_le_left.lt_of_ne (fun h ↦ huv (inf_eq_left.mp h))
      have hv_inf : u ⊓ v < v := inf_le_right.lt_of_ne (fun h ↦ hvu (inf_eq_right.mp h))
      have hu_sup : u < u ⊔ v := le_sup_left.lt_of_ne (fun h ↦ hvu (sup_eq_left.mp h.symm))
      have hv_sup : v < u ⊔ v := le_sup_right.lt_of_ne (fun h ↦ huv (sup_eq_right.mp h.symm))
      have hadd_u := toNat_intervalLength_add hu_inf.le hu_sup.le
      have hadd_v := toNat_intervalLength_add hv_inf.le hv_sup.le
      have h1 := one_le_toNat_intervalLength_of_lt hu_inf
      have h2 := one_le_toNat_intervalLength_of_lt hu_sup
      have hn2 : 2 ≤ n := by omega
      rcases eq_or_lt_of_le hn2 with rfl | hn3
      · have hcu : u ⊓ v ⋖ u := (toNat_intervalLength_eq_one_iff hu_inf.le).mp (by omega)
        have hcu' : u ⋖ u ⊔ v := (toNat_intervalLength_eq_one_iff hu_sup.le).mp (by omega)
        have h3 := one_le_toNat_intervalLength_of_lt hv_inf
        have h4 := one_le_toNat_intervalLength_of_lt hv_sup
        have hcv : u ⊓ v ⋖ v := (toNat_intervalLength_eq_one_iff hv_inf.le).mp (by omega)
        have hcv' : v ⋖ u ⊔ v := (toNat_intervalLength_eq_one_iff hv_sup.le).mp (by omega)
        rw [sys.phi_covBy hcu, sys.phi_covBy hcv, sys.phi_comp hcu.le hcu'.le,
          sys.phi_covBy hcu, sys.phi_covBy hcu']
        exact sys.dom_inter_subset hcu hcv hcu' hcv'
      · by_cases hcu : u ⊓ v ⋖ u
        · have hcv_not : ¬ u ⊓ v ⋖ v := fun hcv ↦ by
            have hcu' := covBy_sup_of_inf_covBy_right hcv
            have hlen_u1 := (toNat_intervalLength_eq_one_iff hu_inf.le).mpr hcu
            have hlen_u2 := (toNat_intervalLength_eq_one_iff hu_sup.le).mpr hcu'
            omega
          have hswap := sys.phi_dom_inter_subset_of_not_covBy ih
            (show (Order.intervalLength (v ⊓ u) (v ⊔ u)).toNat = n by rw [inf_comm, sup_comm, hlen])
            (inf_comm u v ▸ hv_inf) (inf_comm u v ▸ hcv_not)
          intro d ⟨hdu, hdv⟩
          let d' : sys.fiber (v ⊓ u) := inf_comm u v ▸ d
          obtain ⟨b, hb⟩ := (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mp hdv
          obtain ⟨a, ha⟩ := (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mp hdu
          obtain ⟨w, hw⟩ := (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mp (hswap
            ⟨(PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mpr
                ⟨b, sys.phi_mapsTo_congr_left (inf_comm u v) hb⟩,
              (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mpr
                ⟨a, sys.phi_mapsTo_congr_left (inf_comm u v) ha⟩⟩)
          exact (PartialOrderIso.mem_dom_iff_exists_mapsTo _ _).mpr ⟨sup_comm v u ▸ w, by
            simpa [d', sys.eqRec_symm_eqRec] using
              sys.phi_mapsTo_congr (inf_comm u v).symm (sup_comm v u) hw⟩
        · exact sys.phi_dom_inter_subset_of_not_covBy ih hlen hu_inf hcu

/-- **Theorem 4.3 ($S$-connected system part)**: extending `covPhi` to arbitrary comparable pairs
$x \le y$ via maximal covering chains yields an $S$-connected system. -/
@[expose] noncomputable def toSConnectedSystem : SConnectedSystem S where
  fiber := sys.fiber
  instLattice := sys.instLattice
  instBoundedOrder := sys.instBoundedOrder
  phi := sys.phi
  phi_self_eq_id := sys.phi_self
  filter_ideal := sys.phi_filter_ideal
  covBy_nonempty := sys.phi_covBy_nonempty
  phi_comp := sys.phi_comp
  im_inter_subset := sys.phi_im_inter_subset
  dom_inter_subset := sys.phi_dom_inter_subset

/-- The locally $S$-connected sum $S$-glued system associated to `sys`. -/
noncomputable abbrev toSGluedSystem : SGluedSystem S sys.toSConnectedSystem.QuotientCarrier :=
  sys.toSConnectedSystem.toSGluedSystem

/-- Original one-sided monotonicity characterization for `LocallySConnectedSystem.toSGluedSystem`
(Theorem 4.3). -/
theorem toSGluedSystem_isWeaklyMonotone_iff :
    sys.toSGluedSystem.IsWeaklyMonotone ↔
      ∀ ⦃x y : S⦄ (hxy : x ⋖ y), (sys.covPhi hxy).im ≠ Set.univ := by
  rw [SConnectedSystem.toSGluedSystem_isWeaklyMonotone_iff]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩ <;>
    simpa [toSConnectedSystem, sys.phi_covBy hxy] using h hxy

/-- **Translator's Note 2 (corrected Theorem 4.3 monotonicity)**: the locally $S$-connected sum
is strongly (self-dually) monotone if and only if for every $x \prec y$, both
$\mathrm{im}\,\phi_{yx} \neq L_y$ and $\mathrm{dom}\,\phi_{yx} \neq L_x$. -/
theorem toSGluedSystem_isStronglyMonotone_iff :
    sys.toSGluedSystem.IsStronglyMonotone ↔
      ∀ ⦃x y : S⦄ (hxy : x ⋖ y),
        (sys.covPhi hxy).im ≠ Set.univ ∧ (sys.covPhi hxy).dom ≠ Set.univ := by
  rw [SConnectedSystem.toSGluedSystem_isStronglyMonotone_iff]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩ <;>
    simpa [toSConnectedSystem, sys.phi_covBy hxy] using h hxy

end LocallySConnectedSystem

end LocallySConnectedSystemSection

end Papers.arxiv_2409_10738
