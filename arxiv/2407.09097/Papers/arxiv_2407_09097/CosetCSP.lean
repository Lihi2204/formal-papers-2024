module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases

/-!
# Bounded Color Class Size Structure Isomorphism, CFI Graphs, and `OR^ISO` (Sections 6.1–6.2)

This module formalizes the constructions and structural equivalences of Sections 6.1 and 6.2:
- Colored relational structures `ColoredStruct`, color-preserving isomorphisms `ColorIso`,
  color class sizes `colorClassSize` / `HasColorClassSizeLe`, and induced substructures
  `ColoredStruct.induce`.
- CFI graphs `cfiStructA` and `cfiStructB` of a `Γ`-coset-CSP instance and **Lemma 6.4
  (`lem_cfi_basics`)**: color class size bound and `CFIA ≃ CFIB ↔ B ∈ CSP(Γ^[r])`.
- The `Sym_d`-coset-CSP encoding `isoCosetSystem` (`BI(A; B)`) of bounded color class size
  structure isomorphism, the canonical bijection `isoCosetPartialHomEquiv` between partial
  homomorphisms and partial color-preserving isomorphisms, and **Lemma 6.5
  (`lem_iso_system_correct`)**.
- Sequence encoding `seqEncode`, the isomorphism OR-construction `isoORStruct` (`OR^ISO`), and
  **Lemma 6.6 (`lem_or_construction_basics`)**.
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset

/-! ### Colored Relational Structures and Color-Preserving Isomorphisms -/

/-- A colored relational `L`-structure with color set `C`. -/
structure ColoredStruct (L : Language.{0, 0}) (C : Type*) where
  /-- Underlying domain of the structure. -/
  carrier : Type
  /-- Relational `L`-structure on `carrier`. -/
  str : L.Structure carrier
  /-- Vertex coloring assigning each element a color in `C`. -/
  color : carrier → C

/-- A color-preserving isomorphism between two colored `L`-structures over the same color set. -/
@[ext]
structure ColorIso {L : Language.{0, 0}} {C : Type*} (A B : ColoredStruct L C) where
  /-- Underlying bijection between domains. -/
  toEquiv : A.carrier ≃ B.carrier
  /-- Preservation of vertex colors. -/
  map_color : ∀ x, B.color (toEquiv x) = A.color x
  /-- Preservation and reflection of all relations in `L`. -/
  map_rel : ∀ {n : ℕ} (R : L.Relations n) (xs : Fin n → A.carrier),
    B.str.RelMap R (toEquiv ∘ xs) ↔ A.str.RelMap R xs

/-- Identity color-preserving isomorphism. -/
@[expose]
def ColorIso.refl {L : Language.{0, 0}} {C : Type*} (A : ColoredStruct L C) : ColorIso A A where
  toEquiv := Equiv.refl _
  map_color _ := rfl
  map_rel _ _ := Iff.rfl

/-- Inverse of a color-preserving isomorphism. -/
@[expose]
def ColorIso.symm {L : Language.{0, 0}} {C : Type*} {A B : ColoredStruct L C}
    (φ : ColorIso A B) : ColorIso B A where
  toEquiv := φ.toEquiv.symm
  map_color y := by
    have h := φ.map_color (φ.toEquiv.symm y)
    simpa using h.symm
  map_rel R ys := by
    have h := φ.map_rel R (φ.toEquiv.symm ∘ ys)
    have hcomp : (φ.toEquiv ∘ (φ.toEquiv.symm ∘ ys)) = ys := by funext i; simp
    rw [hcomp] at h
    exact h.symm

/-- Underlying equivalence of `ColorIso.symm`. -/
@[simp]
theorem ColorIso.symm_toEquiv {L : Language.{0, 0}} {C : Type*} {A B : ColoredStruct L C}
    (φ : ColorIso A B) : φ.symm.toEquiv = φ.toEquiv.symm := rfl

/-- Composition of color-preserving isomorphisms. -/
@[expose]
def ColorIso.trans {L : Language.{0, 0}} {C : Type*} {A B D : ColoredStruct L C}
    (φ : ColorIso A B) (ψ : ColorIso B D) : ColorIso A D where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_color x := by simp [ψ.map_color, φ.map_color]
  map_rel R xs := (ψ.map_rel R (φ.toEquiv ∘ xs)).trans (φ.map_rel R xs)

/-- Size of the color class of `c` in a colored structure `A`. -/
@[expose]
noncomputable def colorClassSize {L : Language.{0, 0}} {C : Type*}
    (A : ColoredStruct L C) (c : C) : ℕ :=
  Nat.card {x : A.carrier // A.color x = c}

/-- Formula for `colorClassSize`. -/
theorem colorClassSize_eq {L : Language.{0, 0}} {C : Type*}
    (A : ColoredStruct L C) (c : C) :
    colorClassSize A c = Nat.card {x : A.carrier // A.color x = c} := rfl

/-- Every color class of `A` has size at most `d`. -/
@[expose]
def HasColorClassSizeLe {L : Language.{0, 0}} {C : Type*}
    (A : ColoredStruct L C) (d : ℕ) : Prop :=
  ∀ c : C, colorClassSize A c ≤ d

/-- Two colored structures have matching color class sizes on every color `c`. -/
@[expose]
def SameColorSizes {L : Language.{0, 0}} {C : Type*} (A B : ColoredStruct L C) : Prop :=
  ∀ c : C, colorClassSize A c = colorClassSize B c

/-- A color-preserving isomorphism forces matching color class sizes. -/
theorem ColorIso.sameColorSizes {L : Language.{0, 0}} {C : Type*} {A B : ColoredStruct L C}
    (φ : ColorIso A B) : SameColorSizes A B := fun c ↦ by
  unfold colorClassSize
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨φ.toEquiv x.1, (φ.map_color x.1).trans x.2⟩
      invFun := fun y ↦ ⟨φ.toEquiv.symm y.1, (φ.symm.map_color y.1).trans y.2⟩
      left_inv := fun x ↦ Subtype.ext (φ.toEquiv.left_inv x.1)
      right_inv := fun y ↦ Subtype.ext (φ.toEquiv.right_inv y.1) }

/-- Induced substructure `A[Y]` on all elements whose color lies in `Y ⊆ C`. -/
@[expose]
def ColoredStruct.induce {L : Language.{0, 0}} [L.IsRelational] {C : Type*}
    (A : ColoredStruct L C) (Y : Set C) : ColoredStruct L C where
  carrier := {x : A.carrier // A.color x ∈ Y}
  str :=
    { funMap := fun fn ↦ isEmptyElim fn
      RelMap := fun R xs ↦ A.str.RelMap R (fun i ↦ (xs i).1) }
  color x := A.color x.1

instance instFiniteColoredInduce {L : Language.{0, 0}} [L.IsRelational] {C : Type*}
    (A : ColoredStruct L C) [Finite A.carrier] (Y : Set C) : Finite (A.induce Y).carrier :=
  Subtype.finite

/-- Restriction of a partial color-preserving isomorphism from `Y` to `Y' ⊆ Y`. -/
@[expose] def ColorIso.restrict {L : Language.{0, 0}} [L.IsRelational] {C : Type*}
    {A B : ColoredStruct L C} {Y' Y : Set C} (h : Y' ⊆ Y)
    (φ : ColorIso (A.induce Y) (B.induce Y)) :
    ColorIso (A.induce Y') (B.induce Y') where
  toEquiv :=
    { toFun := fun x ↦
        ⟨(φ.toEquiv ⟨x.1, h x.2⟩).1, by
          have hc := φ.map_color ⟨x.1, h x.2⟩
          change B.color (φ.toEquiv ⟨x.1, h x.2⟩).1 = A.color x.1 at hc
          rw [hc]; exact x.2⟩
      invFun := fun y ↦
        ⟨(φ.toEquiv.symm ⟨y.1, h y.2⟩).1, by
          have hc := φ.symm.map_color ⟨y.1, h y.2⟩
          change A.color (φ.toEquiv.symm ⟨y.1, h y.2⟩).1 = B.color y.1 at hc
          rw [hc]; exact y.2⟩
      left_inv := fun x ↦ Subtype.ext <| by
        have := congrArg Subtype.val (φ.toEquiv.left_inv ⟨x.1, h x.2⟩)
        exact this
      right_inv := fun y ↦ Subtype.ext <| by
        have := congrArg Subtype.val (φ.toEquiv.right_inv ⟨y.1, h y.2⟩)
        exact this }
  map_color x := φ.map_color ⟨x.1, h x.2⟩
  map_rel R xs := by
    have := φ.map_rel R (fun i ↦ ⟨(xs i).1, h (xs i).2⟩)
    exact this

/-- Equivalence between `ColorIso A B` and `ColorIso (A.induce Set.univ) (B.induce Set.univ)`. -/
def colorIsoUnivEquiv {L : Language.{0, 0}} [L.IsRelational] {C : Type*}
    (A B : ColoredStruct L C) :
    ColorIso A B ≃ ColorIso (A.induce Set.univ) (B.induce Set.univ) where
  toFun φ :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨φ.toEquiv x.1, trivial⟩
          invFun := fun y ↦ ⟨φ.toEquiv.symm y.1, trivial⟩
          left_inv := fun x ↦ Subtype.ext (φ.toEquiv.left_inv x.1)
          right_inv := fun y ↦ Subtype.ext (φ.toEquiv.right_inv y.1) }
      map_color x := φ.map_color x.1
      map_rel R xs := φ.map_rel R (fun i ↦ (xs i).1) }
  invFun ψ :=
    { toEquiv :=
        { toFun := fun x ↦ (ψ.toEquiv ⟨x, trivial⟩).1
          invFun := fun y ↦ (ψ.toEquiv.symm ⟨y, trivial⟩).1
          left_inv := fun x ↦ congrArg Subtype.val (ψ.toEquiv.left_inv ⟨x, trivial⟩)
          right_inv := fun y ↦ congrArg Subtype.val (ψ.toEquiv.right_inv ⟨y, trivial⟩) }
      map_color x := ψ.map_color ⟨x, trivial⟩
      map_rel R xs := ψ.map_rel R (fun i ↦ ⟨xs i, trivial⟩) }
  left_inv φ := by ext x; rfl
  right_inv ψ := by ext x; rfl

/-! ### CFI Graphs of a Group Coset-CSP (Section 6.1, Lemma 6.4) -/

/-- Binary edge-colored graph language for CFI graphs of `r`-ary coset-CSPs (`r` binary
relations, arity always `2`). -/
abbrev CFILang (r : ℕ) : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => Fin r
    | _ => Empty

instance instIsRelationalCFILang (r : ℕ) : (CFILang r).IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

instance instIsEmptyCFILangZero (r : ℕ) : IsEmpty ((CFILang r).Relations 0) :=
  inferInstanceAs (IsEmpty Empty)

instance instIsEmptyCFILangGtTwo (r n : ℕ) : IsEmpty ((CFILang r).Relations (n + 3)) :=
  inferInstanceAs (IsEmpty Empty)

/-- Chosen subgroup `Δ ≤ Γ^k` for a `CosetLang Γ r` relation `R = Δ * δ`. -/
noncomputable def cfiCosetSubgroup {Γ : Type} [Group Γ] {r k : ℕ}
    (R : (CosetLang Γ r).Relations k) : Subgroup (Fin k → Γ) :=
  (isRightCoset_iff.mp R.2.2.2).choose

/-- Chosen coset representative `δ : Fin k → Γ` for a `CosetLang Γ r` relation `R = Δ * δ`. -/
noncomputable def cfiCosetRep {Γ : Type} [Group Γ] {r k : ℕ}
    (R : (CosetLang Γ r).Relations k) : Fin k → Γ :=
  (isRightCoset_iff.mp R.2.2.2).choose_spec.choose

/-- Right-coset decomposition `R.1 = (· * δ) '' Δ`. -/
theorem cfiCoset_eq {Γ : Type} [Group Γ] {r k : ℕ} (R : (CosetLang Γ r).Relations k) :
    R.1 = (fun d ↦ d * cfiCosetRep R) '' (cfiCosetSubgroup R : Set (Fin k → Γ)) :=
  (isRightCoset_iff.mp R.2.2.2).choose_spec.choose_spec

/-- Active constraints `C : (x_1, ..., x_k) ∈ Δ δ` of a `Γ`-coset-CSP instance `B`. -/
abbrev CosetConstraint (Γ : Type) [Group Γ] (r : ℕ) (B : Type) [(CosetLang Γ r).Structure B] :
    Type :=
  Σ (k : ℕ) (R : (CosetLang Γ r).Relations k), {t : Fin k → B // RelMap (L := CosetLang Γ r) R t}

/-- Color set of the CFI graphs of `B`: one color per variable `x ∈ B` and one color per
constraint `C`. -/
abbrev CFIColor (Γ : Type) [Group Γ] (r : ℕ) (B : Type) [(CosetLang Γ r).Structure B] : Type :=
  B ⊕ CosetConstraint Γ r B

/-- Vertex type of the inhomogeneous CFI graph `CFI_A(Γ, B)`. -/
abbrev CFIVertA (Γ : Type) [Group Γ] (r : ℕ) (B : Type) [(CosetLang Γ r).Structure B] : Type :=
  (B × Γ) ⊕ (Σ C : CosetConstraint Γ r B, {g : Fin C.1 → Γ // g ∈ C.2.1.1})

/-- Vertex type of the homogeneous CFI graph `CFI_B(Γ, B)`. -/
abbrev CFIVertB (Γ : Type) [Group Γ] (r : ℕ) (B : Type) [(CosetLang Γ r).Structure B] : Type :=
  (B × Γ) ⊕ (Σ C : CosetConstraint Γ r B, {g : Fin C.1 → Γ // g ∈ cfiCosetSubgroup C.2.1})

/-- Undirected `i`-colored edge predicate between a variable vertex and a constraint vertex. -/
@[expose] def cfiEdgePred {Γ : Type} [Group Γ] {r : ℕ} {B : Type} [(CosetLang Γ r).Structure B]
    {P : ∀ C : CosetConstraint Γ r B, Set (Fin C.1 → Γ)} (i : Fin r)
    (u v : (B × Γ) ⊕ (Σ C : CosetConstraint Γ r B, {g : Fin C.1 → Γ // g ∈ P C})) : Prop :=
  match u, v with
  | .inl (x, γ), .inr ⟨C, g, _⟩ => ∃ hi : i.1 < C.1, C.2.2.1 ⟨i.1, hi⟩ = x ∧ g ⟨i.1, hi⟩ = γ
  | .inr ⟨C, g, _⟩, .inl (x, γ) => ∃ hi : i.1 < C.1, C.2.2.1 ⟨i.1, hi⟩ = x ∧ g ⟨i.1, hi⟩ = γ
  | _, _ => False

/-- Inhomogeneous CFI graph `CFI_A(Γ, B)` as a colored `(CFILang r)`-structure. -/
@[expose] def cfiStructA (Γ : Type) [Group Γ] (r : ℕ) (B : Type) [(CosetLang Γ r).Structure B] :
    ColoredStruct (CFILang r) (CFIColor Γ r B) where
  carrier := CFIVertA Γ r B
  str :=
    { funMap := fun fn ↦ isEmptyElim fn
      RelMap := fun {n} R xs ↦
        match n, R with
        | 2, i => cfiEdgePred (P := fun C ↦ C.2.1.1) i (xs 0) (xs 1) }
  color
    | .inl (x, _) => .inl x
    | .inr ⟨C, _⟩ => .inr C

/-- Homogeneous CFI graph `CFI_B(Γ, B)` as a colored `(CFILang r)`-structure. -/
@[expose] noncomputable def cfiStructB (Γ : Type) [Group Γ] (r : ℕ) (B : Type)
    [(CosetLang Γ r).Structure B] :
    ColoredStruct (CFILang r) (CFIColor Γ r B) where
  carrier := CFIVertB Γ r B
  str :=
    { funMap := fun fn ↦ isEmptyElim fn
      RelMap := fun {n} R xs ↦
        match n, R with
        | 2, i => cfiEdgePred (P := fun C ↦ (cfiCosetSubgroup C.2.1 : Set _)) i (xs 0) (xs 1) }
  color
    | .inl (x, _) => .inl x
    | .inr ⟨C, _⟩ => .inr C

instance instFiniteCFIColor (Γ : Type) [Group Γ] [Finite Γ] (r : ℕ) (B : Type) [Finite B]
    [(CosetLang Γ r).Structure B] : Finite (CFIColor Γ r B) := by
  classical
  have hfinR : Finite (Σ k, (CosetLang Γ r).Relations k) := by
    let f : (Σ k, (CosetLang Γ r).Relations k) → (Σ k : Fin (r + 1), Set (Fin k.1 → Γ)) :=
      fun ⟨k, R⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le R.2.2.1⟩, R.1⟩
    exact Finite.of_injective f fun ⟨k₁, R₁⟩ ⟨k₂, R₂⟩ h ↦ by
      have hk : k₁ = k₂ := congrArg (fun s ↦ s.1.1) h
      subst hk
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2)))
  have hfinC : Finite (CosetConstraint Γ r B) := by
    let g : CosetConstraint Γ r B →
        Σ p : (Σ k, (CosetLang Γ r).Relations k), (Fin p.1 → B) :=
      fun ⟨k, R, t, _⟩ ↦ ⟨⟨k, R⟩, t⟩
    exact Finite.of_injective g fun ⟨k₁, R₁, t₁, _⟩ ⟨k₂, R₂, t₂, _⟩ h ↦ by
      have hp : (⟨k₁, R₁⟩ : Σ k, (CosetLang Γ r).Relations k) = ⟨k₂, R₂⟩ :=
        congrArg Sigma.fst h
      have hk : k₁ = k₂ := congrArg Sigma.fst hp
      subst hk
      have hR : R₁ = R₂ := eq_of_heq (Sigma.mk.inj_iff.mp hp).2
      subst hR
      have ht : t₁ = t₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      subst ht
      rfl
  infer_instance

instance instFiniteCFIVertA (Γ : Type) [Group Γ] [Finite Γ] (r : ℕ) (B : Type) [Finite B]
    [(CosetLang Γ r).Structure B] : Finite (cfiStructA Γ r B).carrier := by
  have : Finite (CosetConstraint Γ r B) :=
    Finite.of_injective (Sum.inr : CosetConstraint Γ r B → CFIColor Γ r B) Sum.inr_injective
  change Finite ((B × Γ) ⊕ (Σ C : CosetConstraint Γ r B, {g : Fin C.1 → Γ // g ∈ C.2.1.1}))
  infer_instance

instance instFiniteCFIVertB (Γ : Type) [Group Γ] [Finite Γ] (r : ℕ) (B : Type) [Finite B]
    [(CosetLang Γ r).Structure B] : Finite (cfiStructB Γ r B).carrier := by
  have : Finite (CosetConstraint Γ r B) :=
    Finite.of_injective (Sum.inr : CosetConstraint Γ r B → CFIColor Γ r B) Sum.inr_injective
  change Finite ((B × Γ) ⊕
    (Σ C : CosetConstraint Γ r B, {g : Fin C.1 → Γ // g ∈ cfiCosetSubgroup C.2.1}))
  infer_instance

/-- Color class sizes of `cfiStructA` and `cfiStructB` match on every color. -/
theorem cfiStruct_colorClassSize (Γ : Type) [Group Γ] (r : ℕ) (B : Type)
    [(CosetLang Γ r).Structure B] :
    (∀ x : B, colorClassSize (cfiStructA Γ r B) (.inl x) = Nat.card Γ ∧
      colorClassSize (cfiStructB Γ r B) (.inl x) = Nat.card Γ) ∧
    (∀ C : CosetConstraint Γ r B,
      colorClassSize (cfiStructA Γ r B) (.inr C) = Nat.card (cfiCosetSubgroup C.2.1) ∧
      colorClassSize (cfiStructB Γ r B) (.inr C) = Nat.card (cfiCosetSubgroup C.2.1)) := by
  constructor
  · intro x
    constructor
    · unfold colorClassSize
      refine Nat.card_congr
        { toFun := fun v ↦ match v with
            | ⟨.inl (_, γ), _⟩ => γ
            | ⟨.inr _, h⟩ => by simp [cfiStructA] at h
          invFun := fun γ ↦ ⟨.inl (x, γ), rfl⟩
          left_inv := fun v ↦ by
            rcases v with ⟨⟨x', γ⟩ | _, h⟩
            · simp only [cfiStructA, Sum.inl.injEq] at h; subst h; rfl
            · simp [cfiStructA] at h
          right_inv := fun _ ↦ rfl }
    · unfold colorClassSize
      refine Nat.card_congr
        { toFun := fun v ↦ match v with
            | ⟨.inl (_, γ), _⟩ => γ
            | ⟨.inr _, h⟩ => by simp [cfiStructB] at h
          invFun := fun γ ↦ ⟨.inl (x, γ), rfl⟩
          left_inv := fun v ↦ by
            rcases v with ⟨⟨x', γ⟩ | _, h⟩
            · simp only [cfiStructB, Sum.inl.injEq] at h; subst h; rfl
            · simp [cfiStructB] at h
          right_inv := fun _ ↦ rfl }
  · intro C
    have hcos := cfiCoset_eq C.2.1
    constructor
    · unfold colorClassSize
      refine Nat.card_congr
        { toFun := fun v ↦ match v with
            | ⟨.inl _, h⟩ => by simp [cfiStructA] at h
            | ⟨.inr ⟨C', g, hg⟩, h⟩ => by
              have hC : C' = C := by simpa [cfiStructA] using h
              rcases hC with rfl
              refine ⟨g * (cfiCosetRep C'.2.1)⁻¹, ?_⟩
              rw [hcos] at hg
              obtain ⟨d, hd, rfl⟩ := hg
              simpa [mul_assoc] using hd
          invFun := fun d ↦ ⟨.inr ⟨C, d.1 * cfiCosetRep C.2.1, by
              rw [hcos]; exact ⟨d.1, d.2, rfl⟩⟩, rfl⟩
          left_inv := fun v ↦ by
            rcases v with ⟨_ | ⟨C', g, hg⟩, h⟩
            · simp [cfiStructA] at h
            · have hC : C' = C := by simpa [cfiStructA] using h
              rcases hC with rfl
              apply Subtype.ext
              dsimp only
              congr 1
              exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j ↦ by simp)))
          right_inv := fun d ↦ by
            apply Subtype.ext
            simp [mul_assoc] }
    · unfold colorClassSize
      refine Nat.card_congr
        { toFun := fun v ↦ match v with
            | ⟨.inl _, h⟩ => by simp [cfiStructB] at h
            | ⟨.inr ⟨C', g, hg⟩, h⟩ => by
              have hC : C' = C := by simpa [cfiStructB] using h
              rcases hC with rfl
              exact ⟨g, hg⟩
          invFun := fun d ↦ ⟨.inr ⟨C, d.1, d.2⟩, rfl⟩
          left_inv := fun v ↦ by
            rcases v with ⟨_ | ⟨C', g, hg⟩, h⟩
            · simp [cfiStructB] at h
            · have hC : C' = C := by simpa [cfiStructB] using h
              rcases hC with rfl; rfl
          right_inv := fun _ ↦ rfl }

/-- `cfiStructA` and `cfiStructB` always have matching color class sizes. -/
theorem cfiStruct_sameColorSizes (Γ : Type) [Group Γ] (r : ℕ) (B : Type)
    [(CosetLang Γ r).Structure B] :
    SameColorSizes (cfiStructA Γ r B) (cfiStructB Γ r B) := by
  intro c
  rcases c with x | C
  · exact (cfiStruct_colorClassSize Γ r B).1 x |>.1.trans
      ((cfiStruct_colorClassSize Γ r B).1 x |>.2.symm)
  · exact (cfiStruct_colorClassSize Γ r B).2 C |>.1.trans
      ((cfiStruct_colorClassSize Γ r B).2 C |>.2.symm)

/-- **Lemma 6.4 (`lem:cfi-basics`)**:
1. For any upper bound `d` with `|Γ| ≤ d` and `|Δ| ≤ d` for every constraint `C` of `B`
   (in particular `d = |Γ|^r` when `1 ≤ r`), both `cfiStructA Γ r B` and `cfiStructB Γ r B` have
   color class size at most `d`.
2. `cfiStructA Γ r B` and `cfiStructB Γ r B` are color-preservingly isomorphic if and only if
   `B ∈ CSP(Γ^[r])`. -/
theorem lem_cfi_basics (Γ : Type) [Group Γ] [Finite Γ] (r : ℕ) (B : Type)
    [(CosetLang Γ r).Structure B] :
    let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
    (∀ d : ℕ, Nat.card Γ ≤ d →
      (∀ C : CosetConstraint Γ r B, Nat.card (cfiCosetSubgroup C.2.1) ≤ d) →
      HasColorClassSizeLe (cfiStructA Γ r B) d ∧ HasColorClassSizeLe (cfiStructB Γ r B) d) ∧
    (1 ≤ r → HasColorClassSizeLe (cfiStructA Γ r B) (Nat.card Γ ^ r) ∧
      HasColorClassSizeLe (cfiStructB Γ r B) (Nat.card Γ ^ r)) ∧
    (Nonempty (ColorIso (cfiStructA Γ r B) (cfiStructB Γ r B)) ↔
      InCSP (CosetLang Γ r) Γ B) := by
  dsimp only
  let _ : (CosetLang Γ r).Structure Γ := cosetTemplate Γ r
  have hsz := cfiStruct_colorClassSize Γ r B
  have hbound : ∀ d : ℕ, Nat.card Γ ≤ d →
      (∀ C : CosetConstraint Γ r B, Nat.card (cfiCosetSubgroup C.2.1) ≤ d) →
      HasColorClassSizeLe (cfiStructA Γ r B) d ∧ HasColorClassSizeLe (cfiStructB Γ r B) d := by
    intro d hΓ hΔ
    refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
    · rcases c with x | C
      · rw [(hsz.1 x).1]; exact hΓ
      · rw [(hsz.2 C).1]; exact hΔ C
    · rcases c with x | C
      · rw [(hsz.1 x).2]; exact hΓ
      · rw [(hsz.2 C).2]; exact hΔ C
  refine ⟨hbound, fun hr ↦ hbound (Nat.card Γ ^ r) ?_ ?_, ?_⟩
  · have hpos : 1 ≤ Nat.card Γ := Nat.card_pos
    calc Nat.card Γ = Nat.card Γ ^ 1 := (pow_one _).symm
      _ ≤ Nat.card Γ ^ r := Nat.pow_le_pow_right hpos hr
  · intro C
    let _ : Fintype Γ := Fintype.ofFinite Γ
    have hle1 : Nat.card (cfiCosetSubgroup C.2.1) ≤ Nat.card (Fin C.1 → Γ) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hcard : Nat.card (Fin C.1 → Γ) = Nat.card Γ ^ C.1 := by
      simp [Nat.card_eq_fintype_card]
    have hpos : 1 ≤ Nat.card Γ := Nat.card_pos
    calc Nat.card (cfiCosetSubgroup C.2.1) ≤ Nat.card Γ ^ C.1 := hcard ▸ hle1
      _ ≤ Nat.card Γ ^ r := Nat.pow_le_pow_right hpos C.2.1.2.2.1
  · rw [inCSP_iff]
    constructor
    · rintro ⟨φ⟩
      have hvar : ∀ x : B, ∃ a : Γ, φ.toEquiv.symm (.inl (x, 1)) = .inl (x, a) := fun x ↦ by
        have hc := φ.symm.map_color (.inl (x, 1))
        dsimp only [ColorIso.symm] at hc
        cases h : φ.toEquiv.symm (.inl (x, 1)) with
        | inl p =>
          rcases p with ⟨x', a⟩
          rw [h] at hc
          have hx : x' = x := by simpa [cfiStructA, cfiStructB] using hc
          subst hx
          exact ⟨a, rfl⟩
        | inr q =>
          rw [h] at hc
          simp [cfiStructA, cfiStructB] at hc
      choose f hf using hvar
      refine ⟨{ toFun := f
                map_fun' := fun fn ↦ isEmptyElim fn
                map_rel' := fun {k} R t ht ↦ ?_ }⟩
      let C : CosetConstraint Γ r B := ⟨k, R, t, ht⟩
      let u₀ : CFIVertB Γ r B := .inr ⟨C, 1, (cfiCosetSubgroup R).one_mem⟩
      have hc0 := φ.symm.map_color u₀
      dsimp only [ColorIso.symm] at hc0
      cases hu : φ.toEquiv.symm u₀ with
      | inl p =>
        rw [hu] at hc0
        simp [u₀, cfiStructA, cfiStructB] at hc0
      | inr q =>
        rcases q with ⟨C', g, hg⟩
        rw [hu] at hc0
        have hC : C' = C := by simpa [u₀, cfiStructA, cfiStructB] using hc0
        rcases hC with rfl
        have heq : (f ∘ t) = g := by
          funext j
          have hjr : j.1 < r := lt_of_lt_of_le j.2 R.2.2.1
          let i : Fin r := ⟨j.1, hjr⟩
          have hedgeB : (cfiStructB Γ r B).str.RelMap (n := 2) i ![.inl (t j, 1), u₀] :=
            ⟨j.2, rfl, rfl⟩
          have hedgeA := (φ.symm.map_rel (n := 2) i ![.inl (t j, 1), u₀]).mpr hedgeB
          dsimp only [ColorIso.symm] at hedgeA
          have hcomp : φ.toEquiv.symm ∘ ![.inl (t j, 1), u₀] =
              ![.inl (t j, f (t j)), .inr ⟨C, g, hg⟩] := by
            funext m; fin_cases m
            · exact hf (t j)
            · exact hu
          rw [hcomp] at hedgeA
          obtain ⟨_, _, hgj⟩ := hedgeA
          exact hgj.symm
        change f ∘ t ∈ R.1
        rw [heq]
        exact hg
    · rintro ⟨f⟩
      have hshift_mem : ∀ (C : CosetConstraint Γ r B) (g : Fin C.1 → Γ), g ∈ C.2.1.1 →
          (fun j ↦ g j * (f (C.2.2.1 j))⁻¹) ∈ cfiCosetSubgroup C.2.1 := by
        intro C g hg
        have hfC : (f ∘ C.2.2.1) ∈ C.2.1.1 := f.map_rel' C.2.1 C.2.2.1 C.2.2.2
        rw [cfiCoset_eq C.2.1] at hg hfC
        obtain ⟨d₁, hd₁, rfl⟩ := hg
        obtain ⟨d₂, hd₂, h2⟩ := hfC
        have heq : (fun j ↦ (d₁ * cfiCosetRep C.2.1) j * (f (C.2.2.1 j))⁻¹) = d₁ * d₂⁻¹ := by
          funext j
          have hj : f (C.2.2.1 j) = d₂ j * cfiCosetRep C.2.1 j := (congrFun h2 j).symm
          rw [hj, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, mul_inv_rev, ← mul_assoc,
            mul_assoc (d₁ j), mul_inv_cancel, mul_one]
        rw [heq]
        exact (cfiCosetSubgroup C.2.1).mul_mem hd₁ ((cfiCosetSubgroup C.2.1).inv_mem hd₂)
      have hunshift_mem : ∀ (C : CosetConstraint Γ r B) (h : Fin C.1 → Γ),
          h ∈ cfiCosetSubgroup C.2.1 →
          (fun j ↦ h j * f (C.2.2.1 j)) ∈ C.2.1.1 := by
        intro C h hh
        have hfC : (f ∘ C.2.2.1) ∈ C.2.1.1 := f.map_rel' C.2.1 C.2.2.1 C.2.2.2
        rw [cfiCoset_eq C.2.1] at hfC ⊢
        obtain ⟨d₂, hd₂, h2⟩ := hfC
        refine ⟨h * d₂, (cfiCosetSubgroup C.2.1).mul_mem hh hd₂, funext fun j ↦ ?_⟩
        have hj : f (C.2.2.1 j) = d₂ j * cfiCosetRep C.2.1 j := (congrFun h2 j).symm
        simp [hj, mul_assoc]
      refine ⟨{
        toEquiv :=
          { toFun := fun
              | .inl (x, γ) => .inl (x, γ * (f x)⁻¹)
              | .inr ⟨C, g, hg⟩ => .inr ⟨C, fun j ↦ g j * (f (C.2.2.1 j))⁻¹, hshift_mem C g hg⟩
            invFun := fun
              | .inl (x, γ) => .inl (x, γ * f x)
              | .inr ⟨C, h, hh⟩ => .inr ⟨C, fun j ↦ h j * f (C.2.2.1 j), hunshift_mem C h hh⟩
            left_inv := fun v ↦ by
              rcases v with ⟨x, γ⟩ | ⟨C, g, hg⟩
              · exact congrArg Sum.inl (Prod.ext rfl (inv_mul_cancel_right γ (f x)))
              · exact congrArg Sum.inr
                  (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j ↦
                    inv_mul_cancel_right (g j) (f (C.2.2.1 j))))))
            right_inv := fun v ↦ by
              rcases v with ⟨x, γ⟩ | ⟨C, h, hh⟩
              · exact congrArg Sum.inl (Prod.ext rfl (mul_inv_cancel_right γ (f x)))
              · exact congrArg Sum.inr
                  (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j ↦
                    mul_inv_cancel_right (h j) (f (C.2.2.1 j)))))) }
        map_color := fun v ↦ by rcases v with ⟨x, γ⟩ | ⟨C, g, hg⟩ <;> rfl
        map_rel := fun {n} R xs ↦ by
          match n, R with
          | 2, i =>
            change cfiEdgePred i _ _ ↔ cfiEdgePred i (xs 0) (xs 1)
            rcases h0 : xs 0 with ⟨x, γ⟩ | ⟨C, g, hg⟩ <;>
              rcases h1 : xs 1 with ⟨x', γ'⟩ | ⟨C', g', hg'⟩ <;>
              simp only [Function.comp_apply, Equiv.coe_fn_mk, h0, h1, cfiEdgePred]
            · refine exists_congr fun hi ↦ and_congr_right fun hx ↦ ?_
              rw [hx]
              exact ⟨fun heq ↦ mul_right_cancel heq, fun heq ↦ by rw [heq]⟩
            · refine exists_congr fun hi ↦ and_congr_right fun hx ↦ ?_
              rw [hx]
              exact ⟨fun heq ↦ mul_right_cancel heq, fun heq ↦ by rw [heq]⟩ }⟩

/-! ### Bounded Color Class Size Isomorphism to `Sym_d`-Coset-CSP (Section 6.1, Lemma 6.5) -/

/-- A permutation `π ∈ Sym_d` respects color class `c` of `A` if it fixes all indices
`j ≥ colorClassSize A c`. -/
def RespectsColor {L : Language.{0, 0}} {C : Type*} (d : ℕ) (A : ColoredStruct L C)
    (c : C) (π : Equiv.Perm (Fin d)) : Prop :=
  ∀ j : Fin d, colorClassSize A c ≤ j.1 → π j = j

/-- Subgroup of `Equiv.Perm (Fin d)` fixing all indices `≥ colorClassSize A c`. -/
def respectsColorSubgroup {L : Language.{0, 0}} {C : Type*} (d : ℕ) (A : ColoredStruct L C)
    (c : C) : Subgroup (Equiv.Perm (Fin d)) where
  carrier := {π | RespectsColor d A c π}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb j hj := by simp [hb j hj, ha j hj]
  inv_mem' {a} ha j hj := by
    have := ha j hj
    exact a.symm_apply_eq.mpr this.symm

/-- Fixed enumeration of the color class of `c` in `A` (`Fin (colorClassSize A c) ≃ A[c]`). -/
noncomputable def colorClassEnum {L : Language.{0, 0}} {C : Type*} (A : ColoredStruct L C)
    [Finite A.carrier] (c : C) : Fin (colorClassSize A c) ≃ {x : A.carrier // A.color x = c} :=
  (Finite.equivFinOfCardEq (rfl : Nat.card {x : A.carrier // A.color x = c} =
    colorClassSize A c)).symm

/-- Bijection `A[c] ≃ B[c]` induced by a permutation `π ∈ Equiv.Perm (Fin d)` satisfying
`RespectsColor d A c π` (when `colorClassSize A c = colorClassSize B c ≤ d`). -/
noncomputable def permToColorBijection {L : Language.{0, 0}} {C : Type*}
    (A B : ColoredStruct L C) [Finite A.carrier] [Finite B.carrier]
    (d : ℕ) (hsz : SameColorSizes A B) (hd : HasColorClassSizeLe A d)
    (c : C) (π : Equiv.Perm (Fin d)) (hπ : RespectsColor d A c π) :
    {x : A.carrier // A.color x = c} ≃ {y : B.carrier // B.color y = c} :=
  have hlt : ∀ j : Fin (colorClassSize A c), (π ⟨j.1, lt_of_lt_of_le j.2 (hd c)⟩).1 <
      colorClassSize A c := fun j ↦ by
    by_contra hge
    push Not at hge
    have hfix := hπ (π ⟨j.1, lt_of_lt_of_le j.2 (hd c)⟩) hge
    have hinj := π.injective hfix
    have hlt_j : (⟨j.1, lt_of_lt_of_le j.2 (hd c)⟩ : Fin d).1 < colorClassSize A c := j.2
    rw [hinj] at hge
    omega
  have hlt_inv : ∀ j : Fin (colorClassSize A c), (π⁻¹ ⟨j.1, lt_of_lt_of_le j.2 (hd c)⟩).1 <
      colorClassSize A c := fun j ↦ by
    by_contra hge
    push Not at hge
    have hfix := (respectsColorSubgroup d A c).inv_mem hπ
      (π⁻¹ ⟨j.1, lt_of_lt_of_le j.2 (hd c)⟩) hge
    have hinj := π⁻¹.injective hfix
    have hlt_j : (⟨j.1, lt_of_lt_of_le j.2 (hd c)⟩ : Fin d).1 < colorClassSize A c := j.2
    rw [hinj] at hge
    omega
  let eFin : Equiv.Perm (Fin (colorClassSize A c)) :=
    { toFun := fun j ↦ ⟨(π ⟨j.1, lt_of_lt_of_le j.2 (hd c)⟩).1, hlt j⟩
      invFun := fun j ↦ ⟨(π⁻¹ ⟨j.1, lt_of_lt_of_le j.2 (hd c)⟩).1, hlt_inv j⟩
      left_inv := fun j ↦ Fin.ext <| by
        have := congrArg Fin.val (π.symm_apply_apply ⟨j.1, lt_of_lt_of_le j.2 (hd c)⟩)
        exact this
      right_inv := fun j ↦ Fin.ext <| by
        have := congrArg Fin.val (π.apply_symm_apply ⟨j.1, lt_of_lt_of_le j.2 (hd c)⟩)
        exact this }
  let eCast : Fin (colorClassSize A c) ≃ Fin (colorClassSize B c) := finCongr (hsz c)
  ((colorClassEnum A c).symm.trans eFin).trans (eCast.trans (colorClassEnum B c))

/-- Permutation `π ∈ Equiv.Perm (Fin d)` encoding a color-class bijection `e : A[c] ≃ B[c]`. -/
noncomputable def colorBijectionToPerm {L : Language.{0, 0}} {C : Type*}
    (A B : ColoredStruct L C) [Finite A.carrier] [Finite B.carrier]
    (d : ℕ) (hsz : SameColorSizes A B) (hd : HasColorClassSizeLe A d)
    (c : C) (e : {x : A.carrier // A.color x = c} ≃ {y : B.carrier // B.color y = c}) :
    Equiv.Perm (Fin d) :=
  let eFin : Equiv.Perm (Fin (colorClassSize A c)) :=
    ((colorClassEnum A c).trans e).trans ((colorClassEnum B c).symm.trans (finCongr (hsz c).symm))
  { toFun := fun j ↦
      if h : j.1 < colorClassSize A c then
        ⟨(eFin ⟨j.1, h⟩).1, lt_of_lt_of_le (eFin ⟨j.1, h⟩).2 (hd c)⟩
      else j
    invFun := fun j ↦
      if h : j.1 < colorClassSize A c then
        ⟨(eFin.symm ⟨j.1, h⟩).1, lt_of_lt_of_le (eFin.symm ⟨j.1, h⟩).2 (hd c)⟩
      else j
    left_inv := fun j ↦ by
      by_cases h : j.1 < colorClassSize A c
      · simp only [h, ↓reduceDIte, (eFin ⟨j.1, h⟩).2]
        exact Fin.ext (by simp)
      · simp only [h, ↓reduceDIte]
    right_inv := fun j ↦ by
      by_cases h : j.1 < colorClassSize A c
      · simp only [h, ↓reduceDIte, (eFin.symm ⟨j.1, h⟩).2]
        exact Fin.ext (by simp)
      · simp only [h, ↓reduceDIte] }

private theorem colorBijectionToPerm_respects {L : Language.{0, 0}} {C : Type*}
    (A B : ColoredStruct L C) [Finite A.carrier] [Finite B.carrier]
    (d : ℕ) (hsz : SameColorSizes A B) (hd : HasColorClassSizeLe A d)
    (c : C) (e : {x : A.carrier // A.color x = c} ≃ {y : B.carrier // B.color y = c}) :
    RespectsColor d A c (colorBijectionToPerm A B d hsz hd c e) := fun j hj ↦ by
  have hnot : ¬ j.1 < colorClassSize A c := by omega
  simp [colorBijectionToPerm, hnot]

private theorem permToColorBijection_colorBijectionToPerm {L : Language.{0, 0}} {C : Type*}
    (A B : ColoredStruct L C) [Finite A.carrier] [Finite B.carrier]
    (d : ℕ) (hsz : SameColorSizes A B) (hd : HasColorClassSizeLe A d)
    (c : C) (e : {x : A.carrier // A.color x = c} ≃ {y : B.carrier // B.color y = c}) :
    permToColorBijection A B d hsz hd c (colorBijectionToPerm A B d hsz hd c e)
      (colorBijectionToPerm_respects A B d hsz hd c e) = e := by
  ext x
  simp [permToColorBijection, colorBijectionToPerm]

private theorem colorBijectionToPerm_permToColorBijection {L : Language.{0, 0}} {C : Type*}
    (A B : ColoredStruct L C) [Finite A.carrier] [Finite B.carrier]
    (d : ℕ) (hsz : SameColorSizes A B) (hd : HasColorClassSizeLe A d)
    (c : C) (π : Equiv.Perm (Fin d)) (hπ : RespectsColor d A c π) :
    colorBijectionToPerm A B d hsz hd c (permToColorBijection A B d hsz hd c π hπ) = π := by
  ext j
  by_cases h : j.1 < colorClassSize A c
  · simp [colorBijectionToPerm, permToColorBijection, h]
  · have hge : colorClassSize A c ≤ j.1 := by omega
    simp [colorBijectionToPerm, h, hπ j hge]

private theorem colorBijectionToPerm_trans {L : Language.{0, 0}} {C : Type*}
    (A B : ColoredStruct L C) [Finite A.carrier] [Finite B.carrier]
    (d : ℕ) (hsz : SameColorSizes A B) (hd : HasColorClassSizeLe A d)
    (c : C) (e : {x : A.carrier // A.color x = c} ≃ {y : B.carrier // B.color y = c})
    (α : {y : B.carrier // B.color y = c} ≃ {y : B.carrier // B.color y = c}) :
    colorBijectionToPerm B B d (fun _ ↦ rfl) (fun c' ↦ (hsz c') ▸ hd c') c α *
      colorBijectionToPerm A B d hsz hd c e =
    colorBijectionToPerm A B d hsz hd c (e.trans α) := by
  ext j
  by_cases h : j.1 < colorClassSize A c
  · simp [Equiv.Perm.mul_apply, colorBijectionToPerm, h]
  · have hB : ¬ j.1 < colorClassSize B c := fun h' ↦ h (hsz c ▸ h')
    simp [Equiv.Perm.mul_apply, colorBijectionToPerm, h, hB]

private theorem colorBijectionToPerm_refl {L : Language.{0, 0}} {C : Type*}
    (B : ColoredStruct L C) [Finite B.carrier] (d : ℕ) (hd : HasColorClassSizeLe B d) (c : C) :
    colorBijectionToPerm B B d (fun _ ↦ rfl) hd c (Equiv.refl _) = 1 := by
  ext j
  by_cases h : j.1 < colorClassSize B c <;> simp [colorBijectionToPerm]

private theorem colorBijectionToPerm_symm {L : Language.{0, 0}} {C : Type*}
    (B : ColoredStruct L C) [Finite B.carrier] (d : ℕ) (hd : HasColorClassSizeLe B d) (c : C)
    (α : {y : B.carrier // B.color y = c} ≃ {y : B.carrier // B.color y = c}) :
    (colorBijectionToPerm B B d (fun _ ↦ rfl) hd c α)⁻¹ =
      colorBijectionToPerm B B d (fun _ ↦ rfl) hd c α.symm := by
  apply inv_eq_of_mul_eq_one_left
  rw [colorBijectionToPerm_trans B B d (fun _ ↦ rfl) hd c α α.symm, Equiv.self_trans_symm,
    colorBijectionToPerm_refl]

/-- Color-class bijection `A[c] ≃ B[c]` extracted from a partial `ColorIso` on `Y` with `c ∈ Y`. -/
def ColorIso.onColor {L : Language.{0, 0}} [L.IsRelational] {C : Type*}
    {A B : ColoredStruct L C} {Y : Set C} (φ : ColorIso (A.induce Y) (B.induce Y))
    {c : C} (hc : c ∈ Y) :
    {x : A.carrier // A.color x = c} ≃ {y : B.carrier // B.color y = c} where
  toFun x := ⟨(φ.toEquiv ⟨x.1, x.2.symm ▸ hc⟩).1,
    (φ.map_color ⟨x.1, x.2.symm ▸ hc⟩).trans x.2⟩
  invFun y := ⟨(φ.toEquiv.symm ⟨y.1, y.2.symm ▸ hc⟩).1,
    (φ.symm.map_color ⟨y.1, y.2.symm ▸ hc⟩).trans y.2⟩
  left_inv x := Subtype.ext <| by
    have hsub : (⟨(φ.toEquiv ⟨x.1, x.2.symm ▸ hc⟩).1,
        ((φ.map_color ⟨x.1, x.2.symm ▸ hc⟩).trans x.2).symm ▸ hc⟩ : (B.induce Y).carrier) =
        φ.toEquiv ⟨x.1, x.2.symm ▸ hc⟩ := Subtype.ext rfl
    change (φ.toEquiv.symm _).1 = x.1
    rw [hsub]
    exact congrArg Subtype.val (φ.toEquiv.left_inv ⟨x.1, x.2.symm ▸ hc⟩)
  right_inv y := Subtype.ext <| by
    have hsub : (⟨(φ.toEquiv.symm ⟨y.1, y.2.symm ▸ hc⟩).1,
        ((φ.symm.map_color ⟨y.1, y.2.symm ▸ hc⟩).trans y.2).symm ▸ hc⟩ : (A.induce Y).carrier) =
        φ.toEquiv.symm ⟨y.1, y.2.symm ▸ hc⟩ := Subtype.ext rfl
    change (φ.toEquiv _).1 = y.1
    rw [hsub]
    exact congrArg Subtype.val (φ.toEquiv.right_inv ⟨y.1, y.2.symm ▸ hc⟩)

private theorem ColorIso.onColor_trans {L : Language.{0, 0}} [L.IsRelational] {C : Type*}
    {A B D : ColoredStruct L C} {Y : Set C}
    (φ : ColorIso (A.induce Y) (B.induce Y)) (ψ : ColorIso (B.induce Y) (D.induce Y))
    {c : C} (hc : c ∈ Y) :
    (φ.trans ψ).onColor hc = (φ.onColor hc).trans (ψ.onColor hc) := by
  ext x; rfl

private theorem ColorIso.onColor_symm {L : Language.{0, 0}} [L.IsRelational] {C : Type*}
    {A B : ColoredStruct L C} {Y : Set C}
    (φ : ColorIso (A.induce Y) (B.induce Y)) {c : C} (hc : c ∈ Y) :
    φ.symm.onColor hc = (φ.onColor hc).symm := by
  ext y; rfl

/-- The set of `k`-tuples of permutations in `(Sym_d)^k` that represent a color-preserving
isomorphism `A[range cs] ≃ B[range cs]`. -/
def isoTupleSet {L : Language.{0, 0}} [L.IsRelational] {C : Type*}
    (A B : ColoredStruct L C) [Finite A.carrier] [Finite B.carrier]
    (d : ℕ) (hsz : SameColorSizes A B) (hd : HasColorClassSizeLe A d)
    {k : ℕ} (cs : Fin k → C) : Set (Fin k → Equiv.Perm (Fin d)) :=
  {y | ∃ φ : ColorIso (A.induce (Set.range cs)) (B.induce (Set.range cs)),
    ∀ i : Fin k, y i = colorBijectionToPerm A B d hsz hd (cs i) (φ.onColor (Set.mem_range_self i))}

/-- Whenever `isoTupleSet A B d hsz hd cs` is nonempty, it is a right coset in `(Sym_d)^k`. -/
theorem isRightCoset_isoTupleSet {L : Language.{0, 0}} [L.IsRelational] {C : Type*}
    (A B : ColoredStruct L C) [Finite A.carrier] [Finite B.carrier]
    (d : ℕ) (hsz : SameColorSizes A B) (hd : HasColorClassSizeLe A d)
    {k : ℕ} (cs : Fin k → C)
    (hne : (isoTupleSet A B d hsz hd cs).Nonempty) :
    IsRightCoset (isoTupleSet A B d hsz hd cs) := by
  obtain ⟨y₀, φ₀, hy₀⟩ := hne
  have hdB : HasColorClassSizeLe B d := fun c ↦ hsz c ▸ hd c
  let hszB : SameColorSizes B B := fun _ ↦ rfl
  let Δ : Subgroup (Fin k → Equiv.Perm (Fin d)) :=
    { carrier := isoTupleSet B B d hszB hdB cs
      one_mem' := ⟨ColorIso.refl _, fun i ↦ by
        have hon : (ColorIso.refl (B.induce (Set.range cs))).onColor (Set.mem_range_self i) =
            Equiv.refl _ := by ext x; rfl
        rw [hon, colorBijectionToPerm_refl]; rfl⟩
      mul_mem' := by
        rintro a b ⟨α, hα⟩ ⟨β, hβ⟩
        refine ⟨β.trans α, fun i ↦ ?_⟩
        rw [Pi.mul_apply, hα i, hβ i]
        have htr := colorBijectionToPerm_trans B B d hszB hdB (cs i)
          (β.onColor (Set.mem_range_self i)) (α.onColor (Set.mem_range_self i))
        rw [htr, ← ColorIso.onColor_trans]
      inv_mem' := by
        rintro a ⟨α, hα⟩
        refine ⟨α.symm, fun i ↦ ?_⟩
        rw [Pi.inv_apply, hα i, colorBijectionToPerm_symm]
        rfl }
  refine isRightCoset_iff.mpr ⟨Δ, y₀, ?_⟩
  ext y
  simp only [Set.mem_image, SetLike.mem_coe, Δ]
  constructor
  · rintro ⟨φ, hy⟩
    refine ⟨fun i ↦ colorBijectionToPerm B B d hszB hdB (cs i)
        ((φ₀.symm.trans φ).onColor (Set.mem_range_self i)),
      ⟨φ₀.symm.trans φ, fun _ ↦ rfl⟩, funext fun i ↦ ?_⟩
    rw [Pi.mul_apply, hy₀ i]
    have htr := colorBijectionToPerm_trans A B d hsz hd (cs i)
      (φ₀.onColor (Set.mem_range_self i)) ((φ₀.symm.trans φ).onColor (Set.mem_range_self i))
    rw [htr, hy i, ColorIso.onColor_trans, ColorIso.onColor_symm,
      ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
  · rintro ⟨g, ⟨α, hα⟩, rfl⟩
    refine ⟨φ₀.trans α, fun i ↦ ?_⟩
    rw [Pi.mul_apply, hα i, hy₀ i]
    have htr := colorBijectionToPerm_trans A B d hsz hd (cs i)
      (φ₀.onColor (Set.mem_range_self i)) (α.onColor (Set.mem_range_self i))
    rw [htr, ← ColorIso.onColor_trans]

private theorem isRightCoset_singleton {Γ : Type*} [Group Γ] {k : ℕ} (δ : Fin k → Γ) :
    IsRightCoset ({δ} : Set (Fin k → Γ)) := by
  refine isRightCoset_iff.mpr ⟨⊥, δ, ?_⟩
  ext x
  simp [eq_comm]

/-- The `r`-ary `Sym_d`-coset-CSP `BI(A; B)` encoding color-preserving isomorphisms between `A`
and `B` (Section 6.1). If `¬ SameColorSizes A B` or some small color tuple `cs` has no local
isomorphism, two conflicting singleton cosets `{1}` and `{swap 0 1}` are placed on the relevant
colors so that the coset-CSP is unsatisfiable. -/
@[instance_reducible]
noncomputable def isoCosetSystem {L : Language.{0, 0}} [L.IsRelational] {C : Type}
    (A B : ColoredStruct L C) [Finite A.carrier] [Finite B.carrier]
    (d r : ℕ) (hd2 : 2 ≤ d) (_hr : 1 ≤ r)
    (hdA : HasColorClassSizeLe A d) :
    (CosetLang (Equiv.Perm (Fin d)) r).Structure C where
  funMap fn := isEmptyElim fn
  RelMap {k} R cs :=
    let _ : Decidable (SameColorSizes A B) := Classical.dec _
    let σ : Equiv.Perm (Fin d) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    if hsz : SameColorSizes A B then
      (∃ _ : (isoTupleSet A B d hsz hdA cs).Nonempty, R.1 = isoTupleSet A B d hsz hdA cs) ∨
      (¬ (isoTupleSet A B d hsz hdA cs).Nonempty ∧
        (R.1 = {(fun _ ↦ (1 : Equiv.Perm (Fin d)))} ∨ R.1 = {(fun _ ↦ σ)}))
    else
      k = 1 ∧ (R.1 = {(fun _ ↦ (1 : Equiv.Perm (Fin d)))} ∨ R.1 = {(fun _ ↦ σ)})

private theorem isoCosetSystem_relMap_pos {L : Language.{0, 0}} [L.IsRelational] {C : Type}
    (A B : ColoredStruct L C) [Finite A.carrier] [Finite B.carrier]
    (d r : ℕ) (hd2 : 2 ≤ d) (hr : 1 ≤ r) (hdA : HasColorClassSizeLe A d)
    (hsz : SameColorSizes A B) {k : ℕ}
    (R : (CosetLang (Equiv.Perm (Fin d)) r).Relations k) (cs : Fin k → C) :
    (isoCosetSystem A B d r hd2 hr hdA).RelMap R cs ↔
      (∃ _ : (isoTupleSet A B d hsz hdA cs).Nonempty, R.1 = isoTupleSet A B d hsz hdA cs) ∨
      (¬ (isoTupleSet A B d hsz hdA cs).Nonempty ∧
        (R.1 = {(fun _ ↦ (1 : Equiv.Perm (Fin d)))} ∨
          R.1 = {(fun _ ↦ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)})) := by
  change (let _ : Decidable (SameColorSizes A B) := Classical.dec _;
    let σ : Equiv.Perm (Fin d) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩;
    if hsz' : SameColorSizes A B then _ else _) ↔ _
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hsz)]

private theorem isoCosetSystem_relMap_neg {L : Language.{0, 0}} [L.IsRelational] {C : Type}
    (A B : ColoredStruct L C) [Finite A.carrier] [Finite B.carrier]
    (d r : ℕ) (hd2 : 2 ≤ d) (hr : 1 ≤ r) (hdA : HasColorClassSizeLe A d)
    (hsz : ¬ SameColorSizes A B) {k : ℕ}
    (R : (CosetLang (Equiv.Perm (Fin d)) r).Relations k) (cs : Fin k → C) :
    (isoCosetSystem A B d r hd2 hr hdA).RelMap R cs ↔
      k = 1 ∧ (R.1 = {(fun _ ↦ (1 : Equiv.Perm (Fin d)))} ∨
        R.1 = {(fun _ ↦ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)}) := by
  change (let _ : Decidable (SameColorSizes A B) := Classical.dec _;
    let σ : Equiv.Perm (Fin d) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩;
    if hsz' : SameColorSizes A B then _ else _) ↔ _
  dsimp only
  rw [dite_eq_right_of_eq_false (eq_false hsz)]

/-- Canonical bijection between partial homomorphisms `BI(A; B)[Y] → Sym_d^[r]` and partial
color-preserving isomorphisms `A[Y] ≃ B[Y]`, when `L` has relations of arity `1..r`. -/
noncomputable def isoCosetPartialHomEquiv {L : Language.{0, 0}} [L.IsRelational]
    [IsEmpty (L.Relations 0)] {C : Type}
    (A B : ColoredStruct L C) [Finite A.carrier] [Finite B.carrier]
    (d r : ℕ) (hd2 : 2 ≤ d) (hr : 1 ≤ r) (har : ∀ n, r < n → IsEmpty (L.Relations n))
    (hdA : HasColorClassSizeLe A d) (hsz : SameColorSizes A B) (Y : Finset C) :
    let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure C := isoCosetSystem A B d r hd2 hr hdA
    let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Equiv.Perm (Fin d)) :=
      cosetTemplate (Equiv.Perm (Fin d)) r
    PartialHom (CosetLang (Equiv.Perm (Fin d)) r) (B := C) (A := Equiv.Perm (Fin d)) Y ≃
      ColorIso (A.induce (Y : Set C)) (B.induce (Y : Set C)) := by
  classical
  let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure C := isoCosetSystem A B d r hd2 hr hdA
  let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Equiv.Perm (Fin d)) :=
    cosetTemplate (Equiv.Perm (Fin d)) r
  have hσ_ne : Equiv.swap (⟨0, by omega⟩ : Fin d) ⟨1, by omega⟩ ≠ 1 := by
    intro h
    have h0 := congrFun (congrArg Equiv.toFun h) ⟨0, by omega⟩
    simp at h0
  have hnonempty_cs : ∀ (f : PartialHom (CosetLang (Equiv.Perm (Fin d)) r) (B := C)
      (A := Equiv.Perm (Fin d)) Y) {n : ℕ} (hn1 : 1 ≤ n) (hnr : n ≤ r) (cs : Fin n → Y),
      (isoTupleSet A B d hsz hdA (fun i ↦ (cs i).1)).Nonempty := fun f {n} hn1 hnr cs ↦ by
    by_contra hnot
    let R1 : (CosetLang (Equiv.Perm (Fin d)) r).Relations n :=
      ⟨{fun _ ↦ (1 : Equiv.Perm (Fin d))}, hn1, hnr, isRightCoset_singleton _⟩
    let R2 : (CosetLang (Equiv.Perm (Fin d)) r).Relations n :=
      ⟨{fun _ ↦ Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩}, hn1, hnr,
        isRightCoset_singleton _⟩
    have h1 : RelMap (L := CosetLang (Equiv.Perm (Fin d)) r) R1 (fun i ↦ (cs i).1) :=
      (isoCosetSystem_relMap_pos A B d r hd2 hr hdA hsz R1 _).mpr (Or.inr ⟨hnot, Or.inl rfl⟩)
    have h2 : RelMap (L := CosetLang (Equiv.Perm (Fin d)) r) R2 (fun i ↦ (cs i).1) :=
      (isoCosetSystem_relMap_pos A B d r hd2 hr hdA hsz R2 _).mpr (Or.inr ⟨hnot, Or.inr rfl⟩)
    have hs1 : f (cs ⟨0, hn1⟩) = 1 :=
      congrFun (Set.mem_singleton_iff.mp (f.map_rel' R1 cs h1)) ⟨0, hn1⟩
    have hs2 : f (cs ⟨0, hn1⟩) = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      congrFun (Set.mem_singleton_iff.mp (f.map_rel' R2 cs h2)) ⟨0, hn1⟩
    exact hσ_ne (hs2.symm.trans hs1)
  have hresp : ∀ (f : PartialHom (CosetLang (Equiv.Perm (Fin d)) r) (B := C)
      (A := Equiv.Perm (Fin d)) Y) (c : Y), RespectsColor d A c.1 (f c) := fun f c ↦ by
    have hne1 := hnonempty_cs f le_rfl hr (fun _ : Fin 1 ↦ c)
    let R : (CosetLang (Equiv.Perm (Fin d)) r).Relations 1 :=
      ⟨isoTupleSet A B d hsz hdA (fun _ ↦ c.1), le_rfl, hr,
        isRightCoset_isoTupleSet A B d hsz hdA _ hne1⟩
    have hrel : RelMap (L := CosetLang (Equiv.Perm (Fin d)) r) R (fun _ ↦ c.1) :=
      (isoCosetSystem_relMap_pos A B d r hd2 hr hdA hsz R _).mpr (Or.inl ⟨hne1, rfl⟩)
    obtain ⟨φ, hφ⟩ := f.map_rel' R (fun _ ↦ c) hrel
    have h0 : f c = colorBijectionToPerm A B d hsz hdA c.1 (φ.onColor (Set.mem_range_self 0)) :=
      hφ 0
    rw [h0]
    exact colorBijectionToPerm_respects A B d hsz hdA c.1 _
  let toIso : PartialHom (CosetLang (Equiv.Perm (Fin d)) r) (B := C)
      (A := Equiv.Perm (Fin d)) Y → ColorIso (A.induce (Y : Set C)) (B.induce (Y : Set C)) :=
    fun f ↦
      let bij : ∀ c : Y, {x : A.carrier // A.color x = c.1} ≃ {y : B.carrier // B.color y = c.1} :=
        fun c ↦ permToColorBijection A B d hsz hdA c.1 (f c) (hresp f c)
      have hbij_left : ∀ {c₁ c₂ : Y} (hc : c₁ = c₂)
          (y : {y : B.carrier // B.color y = c₁.1})
          (x : {x : A.carrier // A.color x = c₂.1}),
          y.1 = (bij c₂ x).1 → ((bij c₁).symm y).1 = x.1 := by
        intro c₁ c₂ hc y x hy
        subst hc
        have : y = bij c₁ x := Subtype.ext hy
        rw [this, Equiv.symm_apply_apply]
      have hbij_right : ∀ {c₁ c₂ : Y} (hc : c₁ = c₂)
          (x : {x : A.carrier // A.color x = c₁.1})
          (y : {y : B.carrier // B.color y = c₂.1}),
          x.1 = ((bij c₂).symm y).1 → (bij c₁ x).1 = y.1 := by
        intro c₁ c₂ hc x y hx
        subst hc
        have : x = (bij c₁).symm y := Subtype.ext hx
        rw [this, Equiv.apply_symm_apply]
      { toEquiv :=
          { toFun := fun x ↦
              let y := bij ⟨A.color x.1, x.2⟩ ⟨x.1, rfl⟩
              ⟨y.1, y.2.symm ▸ x.2⟩
            invFun := fun y ↦
              let x := (bij ⟨B.color y.1, y.2⟩).symm ⟨y.1, rfl⟩
              ⟨x.1, x.2.symm ▸ y.2⟩
            left_inv := fun x ↦ Subtype.ext <|
              hbij_left (Subtype.ext (bij ⟨A.color x.1, x.2⟩ ⟨x.1, rfl⟩).2) _ ⟨x.1, rfl⟩ rfl
            right_inv := fun y ↦ Subtype.ext <|
              hbij_right (Subtype.ext ((bij ⟨B.color y.1, y.2⟩).symm ⟨y.1, rfl⟩).2)
                _ ⟨y.1, rfl⟩ rfl }
        map_color := fun x ↦ (bij ⟨A.color x.1, x.2⟩ ⟨x.1, rfl⟩).2
        map_rel := fun {n} R xs ↦ by
          by_cases hn0 : n = 0
          · subst hn0; exact isEmptyElim R
          · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
            have hnr : n ≤ r := by
              by_contra hgt; push Not at hgt; exact (har n hgt).elim R
            let cs : Fin n → Y := fun i ↦ ⟨A.color (xs i).1, (xs i).2⟩
            have hne := hnonempty_cs f hn1 hnr cs
            let Rcos : (CosetLang (Equiv.Perm (Fin d)) r).Relations n :=
              ⟨isoTupleSet A B d hsz hdA (fun i ↦ (cs i).1), hn1, hnr,
                isRightCoset_isoTupleSet A B d hsz hdA _ hne⟩
            have hrel : RelMap (L := CosetLang (Equiv.Perm (Fin d)) r) Rcos
                (fun i ↦ (cs i).1) :=
              (isoCosetSystem_relMap_pos A B d r hd2 hr hdA hsz Rcos _).mpr (Or.inl ⟨hne, rfl⟩)
            obtain ⟨φ, hφ⟩ := f.map_rel' Rcos cs hrel
            have hagree : ∀ i : Fin n,
                (bij (cs i) ⟨(xs i).1, rfl⟩).1 =
                  (φ.toEquiv ⟨(xs i).1, Set.mem_range_self i⟩).1 := fun i ↦ by
              have hfi : f (cs i) = colorBijectionToPerm A B d hsz hdA (cs i).1
                  (φ.onColor (Set.mem_range_self i)) := hφ i
              have hbij : bij (cs i) = φ.onColor (Set.mem_range_self i) := by
                dsimp only [bij]
                have h1 := permToColorBijection_colorBijectionToPerm A B d hsz hdA (cs i).1
                  (φ.onColor (Set.mem_range_self i))
                convert h1
              exact congrArg (fun e ↦ (e ⟨(xs i).1, rfl⟩).1) hbij
            have hrelφ := φ.map_rel R (fun i ↦ ⟨(xs i).1, Set.mem_range_self i⟩)
            change B.str.RelMap R (fun i ↦ (bij (cs i) ⟨(xs i).1, rfl⟩).1) ↔
              A.str.RelMap R (fun i ↦ (xs i).1)
            have hfun : (fun i ↦ (bij (cs i) ⟨(xs i).1, rfl⟩).1) =
                (fun i ↦ (φ.toEquiv ⟨(xs i).1, Set.mem_range_self i⟩).1) := funext hagree
            rw [hfun]
            exact hrelφ }
  let ofIso : ColorIso (A.induce (Y : Set C)) (B.induce (Y : Set C)) →
      PartialHom (CosetLang (Equiv.Perm (Fin d)) r) (B := C) (A := Equiv.Perm (Fin d)) Y :=
    fun φ ↦
      { toFun := fun c ↦ colorBijectionToPerm A B d hsz hdA c.1 (φ.onColor c.2)
        map_rel' := fun {k} R cs hrel ↦ by
          have hrel' := (isoCosetSystem_relMap_pos A B d r hd2 hr hdA hsz R _).mp hrel
          have hsub : Set.range (fun i : Fin k ↦ (cs i).1) ⊆ (Y : Set C) := by
            rintro _ ⟨i, rfl⟩; exact (cs i).2
          have hmem : (fun i : Fin k ↦ colorBijectionToPerm A B d hsz hdA (cs i).1
              (φ.onColor (cs i).2)) ∈ isoTupleSet A B d hsz hdA (fun i ↦ (cs i).1) :=
            ⟨φ.restrict hsub, fun i ↦ by rfl⟩
          rcases hrel' with ⟨_, hEq⟩ | ⟨hnot, _⟩
          · change _ ∈ R.1; rw [hEq]; exact hmem
          · exact absurd ⟨_, hmem⟩ hnot }
  refine
    { toFun := toIso
      invFun := ofIso
      left_inv := fun f ↦ by
        apply PartialHom.ext
        funext c
        change colorBijectionToPerm A B d hsz hdA c.1 ((toIso f).onColor c.2) = f c
        have hon : (toIso f).onColor c.2 =
            permToColorBijection A B d hsz hdA c.1 (f c) (hresp f c) := by
          ext x
          rcases x with ⟨x, hx⟩
          rcases c with ⟨c, hc⟩
          dsimp only at hx
          subst hx
          rfl
        rw [hon]
        exact colorBijectionToPerm_permToColorBijection A B d hsz hdA c.1 (f c) (hresp f c)
      right_inv := fun φ ↦ by
        apply ColorIso.ext
        ext x
        apply Subtype.ext
        change (permToColorBijection A B d hsz hdA (A.color x.1)
          (colorBijectionToPerm A B d hsz hdA (A.color x.1) (φ.onColor x.2)) _ ⟨x.1, rfl⟩).1 =
          (φ.toEquiv x).1
        rw [permToColorBijection_colorBijectionToPerm]
        rfl }

/-- Naturality of `isoCosetPartialHomEquiv` with respect to restriction `Y' ⊆ Y`. -/
theorem isoCosetPartialHomEquiv_restrict {L : Language.{0, 0}} [L.IsRelational]
    [IsEmpty (L.Relations 0)] {C : Type}
    (A B : ColoredStruct L C) [Finite A.carrier] [Finite B.carrier]
    (d r : ℕ) (hd2 : 2 ≤ d) (hr : 1 ≤ r) (har : ∀ n, r < n → IsEmpty (L.Relations n))
    (hdA : HasColorClassSizeLe A d) (hsz : SameColorSizes A B) {Y' Y : Finset C} (hY : Y' ⊆ Y)
    (φ : ColorIso (A.induce (Y : Set C)) (B.induce (Y : Set C))) :
    let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure C := isoCosetSystem A B d r hd2 hr hdA
    let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Equiv.Perm (Fin d)) :=
      cosetTemplate (Equiv.Perm (Fin d)) r
    ((isoCosetPartialHomEquiv A B d r hd2 hr har hdA hsz Y).symm φ).restrict hY =
      (isoCosetPartialHomEquiv A B d r hd2 hr har hdA hsz Y').symm
        (φ.restrict (Finset.coe_subset.mpr hY)) := by
  ext c
  rfl

/-- **Lemma 6.5 (`lem:iso-system-correct`)**: For colored `L`-structures `A, B` of arity at most
`r` (`1 ≤ r`) and color class size at most `d` (`2 ≤ d`), the `r`-ary `Sym_d`-coset-CSP
`BI(A; B) = isoCosetSystem A B d r` satisfies `BI(A; B) ∈ CSP(Sym_d^[r]) ↔ A ≃ B`. -/
theorem lem_iso_system_correct {L : Language.{0, 0}} [L.IsRelational] [IsEmpty (L.Relations 0)]
    {C : Type} [Finite C] (A B : ColoredStruct L C) [Finite A.carrier] [Finite B.carrier]
    (d r : ℕ) (hd2 : 2 ≤ d) (hr : 1 ≤ r) (har : ∀ n, r < n → IsEmpty (L.Relations n))
    (hdA : HasColorClassSizeLe A d) :
    let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure C := isoCosetSystem A B d r hd2 hr hdA
    let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Equiv.Perm (Fin d)) :=
      cosetTemplate (Equiv.Perm (Fin d)) r
    InCSP (CosetLang (Equiv.Perm (Fin d)) r) (Equiv.Perm (Fin d)) C ↔
      Nonempty (ColorIso A B) := by
  classical
  dsimp only
  let _ : Fintype C := Fintype.ofFinite C
  let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure C := isoCosetSystem A B d r hd2 hr hdA
  let _ : (CosetLang (Equiv.Perm (Fin d)) r).Structure (Equiv.Perm (Fin d)) :=
    cosetTemplate (Equiv.Perm (Fin d)) r
  by_cases hsz : SameColorSizes A B
  · rw [inCSP_iff]
    let eUniv : (C →[CosetLang (Equiv.Perm (Fin d)) r] Equiv.Perm (Fin d)) ≃
        PartialHom (CosetLang (Equiv.Perm (Fin d)) r) (B := C) (A := Equiv.Perm (Fin d))
          Finset.univ :=
      { toFun := fun f ↦
          { toFun := fun c ↦ f c.1
            map_rel' := fun R cs hrel ↦ f.map_rel' R (fun i ↦ (cs i).1) hrel }
        invFun := fun g ↦
          { toFun := fun c ↦ g ⟨c, Finset.mem_univ c⟩
            map_fun' := fun fn ↦ isEmptyElim fn
            map_rel' := fun R cs hrel ↦ g.map_rel' R (fun i ↦ ⟨cs i, Finset.mem_univ _⟩) hrel }
        left_inv := fun _ ↦ by ext c; rfl
        right_inv := fun _ ↦ by apply PartialHom.ext; funext c; rfl }
    have hcoe : ((Finset.univ : Finset C) : Set C) = Set.univ := Finset.coe_univ
    let eIso := isoCosetPartialHomEquiv A B d r hd2 hr har hdA hsz Finset.univ
    constructor
    · rintro ⟨f⟩
      have φ := eIso (eUniv f)
      exact ⟨(colorIsoUnivEquiv A B).symm (hcoe ▸ φ)⟩
    · rintro ⟨φ⟩
      exact ⟨eUniv.symm (eIso.symm (hcoe.symm ▸ (colorIsoUnivEquiv A B φ)))⟩
  · constructor
    · intro hcsp
      exfalso
      rw [inCSP_iff] at hcsp
      obtain ⟨f⟩ := hcsp
      have hex : ∃ c : C, colorClassSize A c ≠ colorClassSize B c := by
        unfold SameColorSizes at hsz; push Not at hsz; exact hsz
      obtain ⟨c, _⟩ := hex
      let σ : Equiv.Perm (Fin d) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      have hσ_ne : σ ≠ 1 := by
        intro h; have h0 := congrFun (congrArg Equiv.toFun h) ⟨0, by omega⟩; simp [σ] at h0
      let R1 : (CosetLang (Equiv.Perm (Fin d)) r).Relations 1 :=
        ⟨{fun _ ↦ (1 : Equiv.Perm (Fin d))}, le_rfl, hr, isRightCoset_singleton _⟩
      let R2 : (CosetLang (Equiv.Perm (Fin d)) r).Relations 1 :=
        ⟨{fun _ ↦ σ}, le_rfl, hr, isRightCoset_singleton _⟩
      have h1 : RelMap (L := CosetLang (Equiv.Perm (Fin d)) r) R1 (fun _ ↦ c) :=
        (isoCosetSystem_relMap_neg A B d r hd2 hr hdA hsz R1 _).mpr ⟨rfl, Or.inl rfl⟩
      have h2 : RelMap (L := CosetLang (Equiv.Perm (Fin d)) r) R2 (fun _ ↦ c) :=
        (isoCosetSystem_relMap_neg A B d r hd2 hr hdA hsz R2 _).mpr ⟨rfl, Or.inr rfl⟩
      have hs1 : f c = 1 := congrFun (Set.mem_singleton_iff.mp (f.map_rel' R1 (fun _ ↦ c) h1)) 0
      have hs2 : f c = σ := congrFun (Set.mem_singleton_iff.mp (f.map_rel' R2 (fun _ ↦ c) h2)) 0
      exact hσ_ne (hs2.symm.trans hs1)
    · rintro ⟨φ⟩
      exact absurd φ.sameColorSizes hsz

end Papers.arxiv_2407_09097
