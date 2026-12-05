module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Celani, Rafał Gruszczyński, Paula
   Menchón, "Conditional algebras", arXiv:2404.13480, https://arxiv.org/abs/2404.13480.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.ModalAlgebra
public import Papers.arxiv_2404_13480.Basic
public import Papers.arxiv_2404_13480.StoneExtensions
import Papers.arxiv_2404_13480.UltrafilterFrame

/-!
# Multi-Modal Antitone Algebras, Definitional Equivalence, and Ultrafilter Frames

This module formalizes multi-modal antitone algebras, their definitional equivalence with
conditional algebras in the full case, and their ultrafilter frames:

1. **Multi-modal antitone algebras**: `MultiModalAntitoneAlgebra` (`(M1)`–`(M3)` and `(M3*)`),
   equivalence of `(M3)` with antitonicity (`sup_box_le_iff_antitone`),
   `mkMultiModalAntitoneAlgebraOfAntitone`, `modalAlgebraAt`, `IsFull`, and
   `FullMultiModalAntitoneAlgebra`.
2. **Definitional equivalence**: `ConditionalAlgebra.toFullMMA`,
   `FullMultiModalAntitoneAlgebra.toConditionalAlgebra`, and `conditionalAlgebraEquivFullMMA`.
3. **Ultrafilter frames**: `mmaPreimageFilter`, `mmaRel`, `mmaRel_mono`, `boxRel_mmaRel_anti`,
   `boxRel_mmaRel_ne`, `mem_box_iff_forall_mmaRel`, and `basicSet_box`.

Canonical extensions (`ComplexMMA`) and their comparison with canonical extensions of conditional
algebras are formalized in `Papers.arxiv_2404_13480.MultiModalExtension`.

## Main declarations

- `Papers.arxiv_2404_13480.MultiModalAntitoneAlgebra`,
  `MultiModalAntitoneAlgebra.sup_box_le_iff_antitone`, `MultiModalAntitoneAlgebra.box_anti`,
  `MultiModalAntitoneAlgebra.box_mono`, `mkMultiModalAntitoneAlgebraOfAntitone`,
  `MultiModalAntitoneAlgebra.modalAlgebraAt`, `MultiModalAntitoneAlgebra.IsFull`,
  `FullMultiModalAntitoneAlgebra`
- `ConditionalAlgebra.toFullMMA`, `FullMultiModalAntitoneAlgebra.toConditionalAlgebra`,
  `conditionalAlgebraEquivFullMMA`
- `MultiModalAntitoneAlgebra.mmaPreimageFilter`, `MultiModalAntitoneAlgebra.mmaRel`,
  `MultiModalAntitoneAlgebra.mmaRel_mono`, `MultiModalAntitoneAlgebra.mmaSection_subset_of_le`,
  `MultiModalAntitoneAlgebra.boxRel_mmaRel_anti`, `MultiModalAntitoneAlgebra.boxRel_mmaRel_ne`,
  `MultiModalAntitoneAlgebra.mem_box_iff_forall_mmaRel`,
  `MultiModalAntitoneAlgebra.basicSet_box`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2404.13480`, 2025-02-27),
Section 3 (lines 705–811):

- Definition 3.1 (lines 709–726): `MultiModalAntitoneAlgebra`, `sup_box_le_iff_antitone`,
  `box_anti`, `box_mono`, `IsFull`, `FullMultiModalAntitoneAlgebra`.
- Theorem 3.2 (`\label{th:CA-MMA-terme-equivalent}`, lines 729–746):
  `ConditionalAlgebra.toFullMMA`, `FullMultiModalAntitoneAlgebra.toConditionalAlgebra`,
  `conditionalAlgebraEquivFullMMA`.
- Lemma 3.4 (`\label{lem:order-on-Qb}`, lines 767–775): `mmaRel_mono`, `mmaSection_subset_of_le`,
  `boxRel_mmaRel_anti`.
- Lemma 3.5 (`\label{lem:Box-to-Q-injection}`, lines 790–799): `boxRel_mmaRel_ne`.
- Lemma 3.6 (`\label{lem:MMA-embedding}`, lines 801–811): `mem_box_iff_forall_mmaRel`,
  `basicSet_box`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_13480

/-! ### Multi-modal antitone algebras and full MMAs -/

/-- A multi-modal antitone algebra is a Boolean algebra `A` equipped with a Boolean subalgebra
`indexSubalg` and a family of unary necessity operators `box b : A → A` (`b ∈ indexSubalg`)
satisfying `(M1)` (`box b ⊤ = ⊤`), `(M2)` (`box b (a ⊓ c) = box b a ⊓ box b c`), and `(M3)`
(`box (b₁ ⊔ b₂) a ≤ box b₁ a ⊓ box b₂ a`). -/
class MultiModalAntitoneAlgebra (A : Type*) extends BooleanAlgebra A where
  /-- The indexing Boolean subalgebra $B \subseteq A$. -/
  indexSubalg : BooleanSubalgebra A
  /-- The indexed unary necessity operators $\Box_b : A \to A$ for $b \in B$. -/
  box : indexSubalg → A → A
  /-- Condition `(M1)`: each necessity operator preserves the top element. -/
  box_top (b : indexSubalg) : box b ⊤ = ⊤
  /-- Condition `(M2)`: each necessity operator distributes over binary meets. -/
  box_inf (b : indexSubalg) (a c : A) : box b (a ⊓ c) = box b a ⊓ box b c
  /-- Condition `(M3)`: join of indices is bounded above by the meet of the boxes. -/
  sup_box_le (b₁ b₂ : indexSubalg) (a : A) : box (b₁ ⊔ b₂) a ≤ box b₁ a ⊓ box b₂ a

namespace MultiModalAntitoneAlgebra

attribute [simp, grind =] box_top box_inf

section OrderLaws

variable {A : Type*} [MultiModalAntitoneAlgebra A]

/-- Each necessity operator `box b` is monotone on `A`. -/
theorem box_mono {b : indexSubalg (A := A)} {a c : A} (h : a ≤ c) : box b a ≤ box b c := by
  have hinf : box b a = box b a ⊓ box b c := by rw [← box_inf, inf_eq_left.mpr h]
  exact inf_eq_left.mp hinf.symm

/-- Condition `(M3*)`: `box` is antitone in its subalgebra index
(`b₁ ≤ b₂ → box b₂ a ≤ box b₁ a`). -/
theorem box_anti {b₁ b₂ : indexSubalg (A := A)} {a : A} (h : b₁ ≤ b₂) :
    box b₂ a ≤ box b₁ a := by
  have hsup : box b₂ a ≤ box b₁ a ⊓ box b₂ a := by
    simpa [sup_eq_right.mpr h] using sup_box_le b₁ b₂ a
  exact hsup.trans inf_le_left

/-- Congruence monotonicity lemma for `box`: antitone in the index and monotone in the argument. -/
@[gcongr]
lemma box_le_box {b₁ b₂ : indexSubalg (A := A)} {a c : A} (hb : b₂ ≤ b₁) (ha : a ≤ c) :
    box b₁ a ≤ box b₂ c :=
  (box_anti hb).trans (box_mono ha)

/-- For every index `b`, `box b` is monotone on `A`. -/
lemma monotone_box (b : indexSubalg (A := A)) : Monotone (box b) := fun _ _ h ↦ box_mono h

/-- For every `a : A`, `fun b ↦ box b a` is antitone on `indexSubalg`. -/
lemma antitone_box (a : A) : Antitone (fun b : indexSubalg (A := A) ↦ box b a) :=
  fun _ _ h ↦ box_anti h

/-- Over a Boolean subalgebra `B`, `(M3)` is equivalent to `(M3*)` (index antitonicity). -/
theorem sup_box_le_iff_antitone {A : Type*} [BooleanAlgebra A] (B : BooleanSubalgebra A)
    (box : B → A → A) :
    (∀ b₁ b₂ : B, ∀ a : A, box (b₁ ⊔ b₂) a ≤ box b₁ a ⊓ box b₂ a) ↔
      ∀ a : A, Antitone (fun b : B ↦ box b a) := by
  refine ⟨fun h a b₁ b₂ hb ↦ ?_, fun h b₁ b₂ a ↦ le_inf (h a le_sup_left) (h a le_sup_right)⟩
  have hsup : box b₂ a ≤ box b₁ a ⊓ box b₂ a := by
    simpa [sup_eq_right.mpr hb] using h b₁ b₂ a
  exact hsup.trans inf_le_left

/-- Each fiber `box b` equips `A` with a unimodal `ModalAlgebra` structure. -/
@[instance_reducible]
def modalAlgebraAt (b : indexSubalg (A := A)) : ModalAlgebra A where
  box := box b
  box_top := box_top b
  box_inf := box_inf b

/-- Evaluating `ModalAlgebra.box` under `modalAlgebraAt b` recovers `box b`. -/
lemma modalAlgebraAt_box (b : indexSubalg (A := A)) (a : A) :
    @ModalAlgebra.box A (modalAlgebraAt b) a = box b a := rfl

end OrderLaws

/-- A multi-modal antitone algebra is full when its indexing subalgebra equals `⊤`. -/
def IsFull (A : Type*) [MultiModalAntitoneAlgebra A] : Prop :=
  indexSubalg (A := A) = ⊤

/-- Definitional unfolding of `MultiModalAntitoneAlgebra.IsFull`. -/
lemma isFull_def (A : Type*) [MultiModalAntitoneAlgebra A] :
    IsFull A = (indexSubalg (A := A) = ⊤) := rfl

/-- Characterization of `MultiModalAntitoneAlgebra.IsFull`. -/
@[simp, grind =]
lemma isFull_iff {A : Type*} [MultiModalAntitoneAlgebra A] :
    IsFull A ↔ indexSubalg (A := A) = ⊤ := Iff.rfl

/-- `IsFull A` holds iff every element of `A` belongs to `indexSubalg`. -/
lemma isFull_iff_forall_mem {A : Type*} [MultiModalAntitoneAlgebra A] :
    IsFull A ↔ ∀ a : A, a ∈ indexSubalg (A := A) := by
  rw [isFull_iff, ← BooleanSubalgebra.coe_eq_univ, Set.eq_univ_iff_forall]
  rfl

end MultiModalAntitoneAlgebra

/-- Construct a `MultiModalAntitoneAlgebra` from a subalgebra `B` and an indexed family satisfying
`(M1)`, `(M2)`, and `(M3*)` (index antitonicity). -/
@[instance_reducible]
def mkMultiModalAntitoneAlgebraOfAntitone {A : Type*} [BooleanAlgebra A]
    (B : BooleanSubalgebra A) (box : B → A → A)
    (box_top : ∀ b : B, box b ⊤ = ⊤)
    (box_inf : ∀ b : B, ∀ a c : A, box b (a ⊓ c) = box b a ⊓ box b c)
    (box_anti : ∀ a : A, Antitone (fun b : B ↦ box b a)) : MultiModalAntitoneAlgebra A where
  indexSubalg := B
  box := box
  box_top := box_top
  box_inf := box_inf
  sup_box_le _ _ a := le_inf (box_anti a le_sup_left) (box_anti a le_sup_right)

/-- Evaluating `indexSubalg` on `mkMultiModalAntitoneAlgebraOfAntitone` recovers `B`. -/
lemma mkMultiModalAntitoneAlgebraOfAntitone_indexSubalg {A : Type*} [BooleanAlgebra A]
    (B : BooleanSubalgebra A) (box : B → A → A)
    (box_top : ∀ b : B, box b ⊤ = ⊤)
    (box_inf : ∀ b : B, ∀ a c : A, box b (a ⊓ c) = box b a ⊓ box b c)
    (box_anti : ∀ a : A, Antitone (fun b : B ↦ box b a)) :
    @MultiModalAntitoneAlgebra.indexSubalg A
        (mkMultiModalAntitoneAlgebraOfAntitone B box box_top box_inf box_anti) = B := rfl

/-- Evaluating `box` on `mkMultiModalAntitoneAlgebraOfAntitone` recovers `box`. -/
lemma mkMultiModalAntitoneAlgebraOfAntitone_box {A : Type*} [BooleanAlgebra A]
    (B : BooleanSubalgebra A) (box : B → A → A)
    (box_top : ∀ b : B, box b ⊤ = ⊤)
    (box_inf : ∀ b : B, ∀ a c : A, box b (a ⊓ c) = box b a ⊓ box b c)
    (box_anti : ∀ a : A, Antitone (fun b : B ↦ box b a)) (b : B) (a : A) :
    @MultiModalAntitoneAlgebra.box A
        (mkMultiModalAntitoneAlgebraOfAntitone B box box_top box_inf box_anti) b a = box b a := rfl

/-- A full multi-modal antitone algebra is a `MultiModalAntitoneAlgebra` whose indexing subalgebra
`indexSubalg` equals `⊤`. -/
class FullMultiModalAntitoneAlgebra (A : Type*) extends MultiModalAntitoneAlgebra A where
  /-- Fullness condition: `indexSubalg` covers all of `A`. -/
  indexSubalg_eq_top : indexSubalg = ⊤

namespace FullMultiModalAntitoneAlgebra

/-- Every `FullMultiModalAntitoneAlgebra` satisfies `MultiModalAntitoneAlgebra.IsFull`. -/
lemma isFull (A : Type*) [M : FullMultiModalAntitoneAlgebra A] :
    MultiModalAntitoneAlgebra.IsFull A :=
  M.indexSubalg_eq_top

/-- Full modal operator `fullBox a b` defined for arbitrary `a, b : A` on a
`FullMultiModalAntitoneAlgebra A`. -/
def fullBox {A : Type*} [M : FullMultiModalAntitoneAlgebra A] (a b : A) : A :=
  MultiModalAntitoneAlgebra.box
    ⟨a, M.indexSubalg_eq_top.symm ▸ BooleanSubalgebra.mem_top⟩ b

/-- Definitional unfolding of `FullMultiModalAntitoneAlgebra.fullBox`. -/
lemma fullBox_def {A : Type*} [M : FullMultiModalAntitoneAlgebra A] (a b : A) :
    fullBox a b =
      MultiModalAntitoneAlgebra.box
        ⟨a, M.indexSubalg_eq_top.symm ▸ BooleanSubalgebra.mem_top⟩ b := rfl

/-- On a full MMA, `MultiModalAntitoneAlgebra.box b a` agrees with `fullBox b.1 a`. -/
lemma box_eq_fullBox {A : Type*} [M : FullMultiModalAntitoneAlgebra A]
    (b : MultiModalAntitoneAlgebra.indexSubalg (A := A)) (a : A) :
    MultiModalAntitoneAlgebra.box b a = fullBox b.1 a := rfl

end FullMultiModalAntitoneAlgebra

/-! ### Definitional equivalence between conditional algebras and full MMAs -/

section DefinitionalEquivalence

open scoped ConditionalAlgebra

/-- Every conditional algebra `A` becomes a `FullMultiModalAntitoneAlgebra A` with
`indexSubalg = ⊤` and `box b a = b.1 ▷ a`. -/
@[instance_reducible]
def ConditionalAlgebra.toFullMMA (A : Type*) [C : ConditionalAlgebra A] :
    FullMultiModalAntitoneAlgebra A where
  toBooleanAlgebra := C.toBooleanAlgebra
  indexSubalg := ⊤
  box a b := a.1 ▷ b
  box_top a := C.condi_top a.1
  box_inf a b c := (C.condi_inf a.1 b c).symm
  sup_box_le a b c := C.sup_condi_le a.1 b.1 c
  indexSubalg_eq_top := rfl

/-- The indexing subalgebra of `ConditionalAlgebra.toFullMMA A` is `⊤`. -/
lemma ConditionalAlgebra.toFullMMA_indexSubalg (A : Type*) [C : ConditionalAlgebra A] :
    @MultiModalAntitoneAlgebra.indexSubalg A
      (ConditionalAlgebra.toFullMMA A).toMultiModalAntitoneAlgebra = ⊤ := rfl

/-- Evaluating `box` on `ConditionalAlgebra.toFullMMA A` recovers `b.1 ▷ a`. -/
lemma ConditionalAlgebra.toFullMMA_box (A : Type*) [C : ConditionalAlgebra A]
    (b : @MultiModalAntitoneAlgebra.indexSubalg A
      (ConditionalAlgebra.toFullMMA A).toMultiModalAntitoneAlgebra) (a : A) :
    @MultiModalAntitoneAlgebra.box A
      (ConditionalAlgebra.toFullMMA A).toMultiModalAntitoneAlgebra b a = b.1 ▷ a := rfl

/-- Evaluating `fullBox` on `ConditionalAlgebra.toFullMMA A` recovers `a ▷ b`. -/
lemma ConditionalAlgebra.toFullMMA_fullBox (A : Type*) [C : ConditionalAlgebra A] (a b : A) :
    @FullMultiModalAntitoneAlgebra.fullBox A (ConditionalAlgebra.toFullMMA A) a b = a ▷ b := rfl

/-- Every full complex conditional algebra `TFrame.ComplexAlgebra T` carries its canonical
`FullMultiModalAntitoneAlgebra` structure induced by `ConditionalAlgebra.toFullMMA`. -/
instance TFrame.ComplexAlgebra.instFullMultiModalAntitoneAlgebra {X : Type*}
    (T : X → Set X → X → Prop) : FullMultiModalAntitoneAlgebra (TFrame.ComplexAlgebra T) :=
  ConditionalAlgebra.toFullMMA (TFrame.ComplexAlgebra T)

/-- Every `FullMultiModalAntitoneAlgebra A` becomes a `ConditionalAlgebra A` via
`a ▷ b = fullBox a b`. -/
@[instance_reducible]
def FullMultiModalAntitoneAlgebra.toConditionalAlgebra (A : Type*)
    [M : FullMultiModalAntitoneAlgebra A] : ConditionalAlgebra A where
  toBooleanAlgebra := M.toBooleanAlgebra
  condi a b := FullMultiModalAntitoneAlgebra.fullBox a b
  condi_top a := M.box_top ⟨a, M.indexSubalg_eq_top.symm ▸ BooleanSubalgebra.mem_top⟩
  condi_inf a b c :=
    (M.box_inf ⟨a, M.indexSubalg_eq_top.symm ▸ BooleanSubalgebra.mem_top⟩ b c).symm
  sup_condi_le a b c := M.sup_box_le
    ⟨a, M.indexSubalg_eq_top.symm ▸ BooleanSubalgebra.mem_top⟩
    ⟨b, M.indexSubalg_eq_top.symm ▸ BooleanSubalgebra.mem_top⟩ c

/-- Evaluating `condi` on `FullMultiModalAntitoneAlgebra.toConditionalAlgebra A` gives `fullBox`. -/
lemma FullMultiModalAntitoneAlgebra.toConditionalAlgebra_condi (A : Type*)
    [M : FullMultiModalAntitoneAlgebra A] (a b : A) :
    @ConditionalAlgebra.condi A (FullMultiModalAntitoneAlgebra.toConditionalAlgebra A) a b =
      FullMultiModalAntitoneAlgebra.fullBox a b := rfl

private lemma fullMMA_eq_of_eq {A : Type*} {M₁ M₂ : FullMultiModalAntitoneAlgebra A}
    (hB : M₁.toBooleanAlgebra = M₂.toBooleanAlgebra)
    (hbox : ∀ a b : A,
      @FullMultiModalAntitoneAlgebra.fullBox A M₁ a b =
        @FullMultiModalAntitoneAlgebra.fullBox A M₂ a b) :
    M₁ = M₂ := by
  obtain @⟨@⟨B₁, idx₁, box₁, bt₁, bi₁, sb₁⟩, h₁⟩ := M₁
  obtain @⟨@⟨B₂, idx₂, box₂, bt₂, bi₂, sb₂⟩, h₂⟩ := M₂
  change B₁ = B₂ at hB
  subst hB
  have hidx : idx₁ = idx₂ := h₁.trans h₂.symm
  subst hidx
  have hbox_fun : box₁ = box₂ := by
    funext ⟨a, ha⟩ b
    exact hbox a b
  subst hbox_fun
  rfl

/-- Over any fixed Boolean algebra `(A, B)`, conditional algebra expansions and full multi-modal
antitone algebra expansions are in exact canonical bijection. -/
def conditionalAlgebraEquivFullMMA (A : Type*) [B : BooleanAlgebra A] :
    {C : ConditionalAlgebra A // C.toBooleanAlgebra = B} ≃
      {M : FullMultiModalAntitoneAlgebra A // M.toBooleanAlgebra = B} where
  toFun C := ⟨@ConditionalAlgebra.toFullMMA A C.1, C.2⟩
  invFun M := ⟨@FullMultiModalAntitoneAlgebra.toConditionalAlgebra A M.1, M.2⟩
  left_inv C := by
    rcases C with ⟨c, hc⟩
    cases c
    rfl
  right_inv M := by
    apply Subtype.ext
    exact fullMMA_eq_of_eq rfl fun _ _ ↦ rfl

/-- Applying `conditionalAlgebraEquivFullMMA` sends `C` to `ConditionalAlgebra.toFullMMA A`. -/
@[simp, grind =]
lemma conditionalAlgebraEquivFullMMA_apply_coe (A : Type*) [B : BooleanAlgebra A]
    (C : {C : ConditionalAlgebra A // C.toBooleanAlgebra = B}) :
    (conditionalAlgebraEquivFullMMA A C).1 = @ConditionalAlgebra.toFullMMA A C.1 := rfl

/-- Applying `(conditionalAlgebraEquivFullMMA A).symm` sends `M` to
`FullMultiModalAntitoneAlgebra.toConditionalAlgebra A`. -/
@[simp, grind =]
lemma conditionalAlgebraEquivFullMMA_symm_apply_coe (A : Type*) [B : BooleanAlgebra A]
    (M : {M : FullMultiModalAntitoneAlgebra A // M.toBooleanAlgebra = B}) :
    ((conditionalAlgebraEquivFullMMA A).symm M).1 =
      @FullMultiModalAntitoneAlgebra.toConditionalAlgebra A M.1 := rfl

end DefinitionalEquivalence

/-! ### Ultrafilter frame and canonical extension of an MMA -/

namespace MultiModalAntitoneAlgebra

section UltrafilterFrame

variable {A : Type*} [MultiModalAntitoneAlgebra A]

/-- Preimage filter $\Box_b^{-1}[H] = \{d \in A \mid \Box_b(d) \in H\}$ of an order filter `H`
along `box b`. -/
def mmaPreimageFilter (b : indexSubalg (A := A)) (H : Order.PFilter A) : Order.PFilter A :=
  Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {d : A | box b d ∈ H})
      ⟨⊤, by rw [Set.mem_ofPred_eq, box_top]; exact H.top_mem⟩
      (fun x hx y hy ↦ ⟨x ⊓ y, by
        rw [Set.mem_ofPred_eq, box_inf]; exact H.inf_mem hx hy, inf_le_left, inf_le_right⟩)
      (fun {x y} hxy hx ↦ H.mem_of_le (box_mono hxy) hx)

/-- Definitional unfolding of `MultiModalAntitoneAlgebra.mmaPreimageFilter`. -/
lemma mmaPreimageFilter_def (b : indexSubalg (A := A)) (H : Order.PFilter A) :
    (mmaPreimageFilter b H : Set A) = {d : A | box b d ∈ H} := rfl

/-- Carrier of `mmaPreimageFilter b H`. -/
@[simp, norm_cast]
lemma coe_mmaPreimageFilter (b : indexSubalg (A := A)) (H : Order.PFilter A) :
    (mmaPreimageFilter b H : Set A) = {d : A | box b d ∈ H} := rfl

/-- Membership characterization for `mmaPreimageFilter b H`. -/
@[simp, grind =]
lemma mem_mmaPreimageFilter_iff {b : indexSubalg (A := A)} {H : Order.PFilter A} {d : A} :
    d ∈ mmaPreimageFilter b H ↔ box b d ∈ H := Iff.rfl

/-- Ultrafilter accessibility relation $Q_b(u, v) \iff \Box_b^{-1}[u] \subseteq v$ associated with
index `b : indexSubalg`. -/
def mmaRel (b : indexSubalg (A := A)) (u v : StoneSpectrum A) : Prop :=
  mmaPreimageFilter b u.toPFilter ≤ v.toPFilter

/-- Definitional unfolding of `MultiModalAntitoneAlgebra.mmaRel`. -/
lemma mmaRel_def (b : indexSubalg (A := A)) (u v : StoneSpectrum A) :
    mmaRel b u v = (mmaPreimageFilter b u.toPFilter ≤ v.toPFilter) := rfl

/-- Pointwise membership characterization of `mmaRel b u v`. -/
@[simp, grind =]
lemma mmaRel_iff {b : indexSubalg (A := A)} {u v : StoneSpectrum A} :
    mmaRel b u v ↔ ∀ d : A, box b d ∈ u → d ∈ v := Iff.rfl

/-- Equivalence of `mmaRel b` with `ModalAlgebra.ultrafilterRel` of `modalAlgebraAt b`. -/
lemma mmaRel_iff_modalAlgebra_ultrafilterRel (b : indexSubalg (A := A)) (u v : StoneSpectrum A) :
    mmaRel b u v ↔
      @ModalAlgebra.ultrafilterRel A (modalAlgebraAt b) (StoneSpectrum.equivSubtype A u)
        (StoneSpectrum.equivSubtype A v) := Iff.rfl

/-- The accessibility relation `mmaRel` is monotone in its index (`b ≤ c` implies
`mmaRel b u v → mmaRel c u v`). -/
theorem mmaRel_mono {b c : indexSubalg (A := A)} (hbc : b ≤ c) {u v : StoneSpectrum A}
    (h : mmaRel b u v) : mmaRel c u v :=
  fun _ hd ↦ h (u.mem_of_le (box_anti hbc) hd)

/-- Section inclusion for `mmaRel`: `b ≤ c → {v | mmaRel b u v} ⊆ {v | mmaRel c u v}`. -/
theorem mmaSection_subset_of_le {b c : indexSubalg (A := A)} (hbc : b ≤ c)
    (u : StoneSpectrum A) :
    {v : StoneSpectrum A | mmaRel b u v} ⊆ {v : StoneSpectrum A | mmaRel c u v} :=
  fun _ hv ↦ mmaRel_mono hbc hv

/-- Relational necessity operators `[Q_b]` are antitone in the index: `b ≤ c` implies
`KripkeFrame.boxRel (mmaRel c) X ⊆ KripkeFrame.boxRel (mmaRel b) X`. -/
theorem boxRel_mmaRel_anti {b c : indexSubalg (A := A)} (hbc : b ≤ c)
    (X : Set (StoneSpectrum A)) :
    KripkeFrame.boxRel (mmaRel c) X ⊆ KripkeFrame.boxRel (mmaRel b) X :=
  fun _ hu _ huv ↦ hu _ (mmaRel_mono hbc huv)

private lemma boxRel_mmaRel_ne_of_not_le {b c : indexSubalg (A := A)} {x : A}
    (hnot : ¬ box b x ≤ box c x) :
    KripkeFrame.boxRel (mmaRel b) ≠ KripkeFrame.boxRel (mmaRel c) := by
  obtain ⟨P, hP, hbx, hcx⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnot
  let u : StoneSpectrum A := ⟨P, hP⟩
  let X : Set (StoneSpectrum A) := closedOfPFilter (mmaPreimageFilter b u.toPFilter)
  have hu_b : u ∈ KripkeFrame.boxRel (mmaRel b) X := fun _ hv ↦ hv
  have hdisj :
      Disjoint (mmaPreimageFilter c u.toPFilter : Set A) (Order.Ideal.principal x : Set A) := by
    rw [Set.disjoint_left]
    intro d hd hdx
    exact hcx (u.mem_of_le (box_mono (Order.Ideal.mem_principal.mp hdx)) hd)
  obtain ⟨Q, hQ, hle, hQdisj⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  have hu_c : u ∉ KripkeFrame.boxRel (mmaRel c) X := fun hmem ↦
    Set.disjoint_right.mp hQdisj Order.Ideal.mem_principal_self
      (hmem ⟨Q, hQ⟩ hle (show box b x ∈ u from hbx))
  intro heq
  exact hu_c (heq ▸ hu_b)

/-- Distinct modal operators `box b ≠ box c` induce distinct relational necessity operators
`KripkeFrame.boxRel (mmaRel b) ≠ KripkeFrame.boxRel (mmaRel c)`. -/
theorem boxRel_mmaRel_ne {b c : indexSubalg (A := A)} (h : box b ≠ box c) :
    KripkeFrame.boxRel (mmaRel b) ≠ KripkeFrame.boxRel (mmaRel c) := by
  have hex : ∃ x : A, box b x ≠ box c x := by
    by_contra hno
    push Not at hno
    exact h (funext hno)
  obtain ⟨x, hx⟩ := hex
  by_cases hbc : box b x ≤ box c x
  · have hcb : ¬ box c x ≤ box b x := fun hle ↦ hx (le_antisymm hbc hle)
    exact (boxRel_mmaRel_ne_of_not_le hcb).symm
  · exact boxRel_mmaRel_ne_of_not_le hbc

/-- Existence of an accessible successor ultrafilter witnessing `box b a ∉ u`. -/
theorem exists_mmaRel_notMem_of_box_notMem {b : indexSubalg (A := A)} {u : StoneSpectrum A} {a : A}
    (ha : box b a ∉ u) : ∃ v : StoneSpectrum A, mmaRel b u v ∧ a ∉ v := by
  have hdisj :
      Disjoint (mmaPreimageFilter b u.toPFilter : Set A) (Order.Ideal.principal a : Set A) := by
    rw [Set.disjoint_left]
    intro d hd hda
    exact ha (u.mem_of_le (box_mono (Order.Ideal.mem_principal.mp hda)) hd)
  obtain ⟨Q, hQ, hle, hQdisj⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  exact ⟨⟨Q, hQ⟩, hle, Set.disjoint_right.mp hQdisj Order.Ideal.mem_principal_self⟩

/-- Ultrafilter characterization of `box b a ∈ u`: `box b a ∈ u` iff `a ∈ v` for every
`v` satisfying `mmaRel b u v`. -/
theorem mem_box_iff_forall_mmaRel {b : indexSubalg (A := A)} {a : A} {u : StoneSpectrum A} :
    box b a ∈ u ↔ ∀ v : StoneSpectrum A, mmaRel b u v → a ∈ v := by
  refine ⟨fun ha v huv ↦ huv ha, fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨v, huv, hav⟩ := exists_mmaRel_notMem_of_box_notMem hnot
  exact hav (h v huv)

/-- Stone's basic-set map sends `box b a` to
`KripkeFrame.boxRel (mmaRel b) (StoneSpectrum.basicSet a)`. -/
theorem basicSet_box (b : indexSubalg (A := A)) (a : A) :
    StoneSpectrum.basicSet (box b a) =
      KripkeFrame.boxRel (mmaRel b) (StoneSpectrum.basicSet a) := by
  ext u
  exact mem_box_iff_forall_mmaRel

end UltrafilterFrame

end MultiModalAntitoneAlgebra

end Papers.arxiv_2404_13480
