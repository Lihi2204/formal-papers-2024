module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Linckelmann, "The operad of Latin
   hypercubes", arXiv:2402.19077 (v2), https://arxiv.org/abs/2402.19077v2, DOI:
   https://doi.org/10.1017/S0017089525000047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Operad.Algebra
public import Mathlib.Algebra.Category.Grp.Limits
public import Papers.arxiv_2402_19077.GraphsAndSections
public import Papers.arxiv_2402_19077.SetOperad

import Mathlib.Algebra.Category.Grp.Preadditive

/-!
# Categorical Operad of Latin Hypercubes

Formalizes the coordinate-replacement characterization of categorical Latin hypercube morphisms,
the positive-arity Latin suboperad `cartesianLatinSuboperad` of the Cartesian endomorphism operad
in any category with finite products (`Theorem \ref{thm2}`, `arXiv:2402.19077v2`,
`main.tex`), the canonical operad isomorphism identifying
`cartesianLatinSuboperad` with `setLatinSuboperad` on `Type v`, and non-vacuity and separation
witnesses on `AddCommGrpCat.of ℤ`, using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_19077.replaceSlotGen`, `Papers.arxiv_2402_19077.replaceSlot`,
  `Papers.arxiv_2402_19077.isLatinHypercube_prodGraph_iff_forall_isIso_replaceSlot`,
  `Papers.arxiv_2402_19077.IsCategoricalLatinOp`,
  `Papers.arxiv_2402_19077.isCategoricalLatinOp_fin_iff_mem_latinHomSet`: coordinate-replacement
  endomorphisms on finite powers and equivalence with `latinHomSet`.
- `Papers.arxiv_2402_19077.graftProdHom`, `Papers.arxiv_2402_19077.cartesianPartialCompFin`,
  `Papers.arxiv_2402_19077.cartesianPartialCompFin_eq_reindex_partialComp`,
  `Papers.arxiv_2402_19077.cartesianPartialCompFin_type_apply`,
  `Papers.arxiv_2402_19077.mem_latinHomSet_type_iff_isLatinMap`: finite-arity categorical
  partial composition, comparison with coordinate-free `Operad.partialComp`, and compatibility
  with `Type v`.
- `Papers.arxiv_2402_19077.isCategoricalLatinOp_unit`,
  `Papers.arxiv_2402_19077.IsCategoricalLatinOp.reindex`,
  `Papers.arxiv_2402_19077.IsCategoricalLatinOp.partialComp`,
  `Papers.arxiv_2402_19077.cartesianLatinSuboperad`,
  `Papers.arxiv_2402_19077.cartesianLatinSuboperad_arity_pos`,
  `Papers.arxiv_2402_19077.cartesianLatinSuboperad_arity_zero`,
  `Papers.arxiv_2402_19077.cartesianPartialCompFin_mem_latinHomSet`,
  `Papers.arxiv_2402_19077.cartesianEndTypeIso`,
  `Papers.arxiv_2402_19077.cartesianLatinSuboperadTypeIso`: categorical suboperad of Latin
  hypercube morphisms in any category with finite products and operad isomorphism with
  `setLatinSuboperad` on `Type v`.
- `Papers.arxiv_2402_19077.intSubHom`,
  `Papers.arxiv_2402_19077.intSubHom_mem_cartesianLatinSuboperad`,
  `Papers.arxiv_2402_19077.cartesianPartialCompFin_intSubHom_zero_ne_one`: witnesses on
  `AddCommGrpCat.of ℤ`.

## Source correspondence

Corresponds to `main.tex` v2:

- Remarks `\label{rem1}` and `\label{rem2}` (`lines 352–368`):
  `Papers.arxiv_2402_19077.replaceSlotGen`, `Papers.arxiv_2402_19077.replaceSlot`,
  `Papers.arxiv_2402_19077.isLatinHypercube_prodGraph_iff_forall_isIso_replaceSlot`,
  `Papers.arxiv_2402_19077.IsCategoricalLatinOp`,
  `Papers.arxiv_2402_19077.isCategoricalLatinOp_fin_iff_mem_latinHomSet`.
- Section 3 partial composition and Theorem `\label{thm2}` (`lines 444–548`):
  `Papers.arxiv_2402_19077.graftProdHom`, `Papers.arxiv_2402_19077.cartesianPartialCompFin`,
  `Papers.arxiv_2402_19077.cartesianPartialCompFin_eq_reindex_partialComp`,
  `Papers.arxiv_2402_19077.cartesianPartialCompFin_type_apply`,
  `Papers.arxiv_2402_19077.mem_latinHomSet_type_iff_isLatinMap`,
  `Papers.arxiv_2402_19077.isCategoricalLatinOp_unit`,
  `Papers.arxiv_2402_19077.IsCategoricalLatinOp.reindex`,
  `Papers.arxiv_2402_19077.IsCategoricalLatinOp.partialComp`,
  `Papers.arxiv_2402_19077.cartesianLatinSuboperad`,
  `Papers.arxiv_2402_19077.cartesianLatinSuboperad_arity_pos`,
  `Papers.arxiv_2402_19077.cartesianLatinSuboperad_arity_zero`,
  `Papers.arxiv_2402_19077.cartesianPartialCompFin_mem_latinHomSet`,
  `Papers.arxiv_2402_19077.cartesianEndTypeIso`,
  `Papers.arxiv_2402_19077.cartesianLatinSuboperadTypeIso`.
-/

public section

namespace Papers.arxiv_2402_19077

open CategoryTheory CategoryTheory.Limits

universe v u

/-! ### 1. Coordinate-replacement characterization -/

section ReplaceSlot

variable {C : Type u} [Category.{v, u} C] [HasFiniteProducts C]

/-- Coordinate-free endomorphism of `∏ᶜ fun _ : I ↦ X` replacing coordinate `s : I` by `f` while
acting as the canonical projection `Pi.π _ j` at every `j ≠ s`. -/
noncomputable def replaceSlotGen {I : Type} [Finite I] (X : C)
    (f : (∏ᶜ fun _ : I ↦ X) ⟶ X) (s : I) :
    (∏ᶜ fun _ : I ↦ X) ⟶ ∏ᶜ fun _ : I ↦ X :=
  Pi.lift fun j : I ↦ by classical exact if j = s then f else Pi.π (fun _ : I ↦ X) j

/-- Unfolding characterization of `replaceSlotGen`. -/
lemma replaceSlotGen_def {I : Type} [Finite I] (X : C) (f : (∏ᶜ fun _ : I ↦ X) ⟶ X) (s : I) :
    replaceSlotGen X f s =
      Pi.lift fun j : I ↦ by classical exact if j = s then f else Pi.π (fun _ : I ↦ X) j := by
  rfl

/-- Projecting `replaceSlotGen X f s` at the replaced slot `s` recovers `f`. -/
@[reassoc (attr := simp)]
lemma replaceSlotGen_comp_π_self {I : Type} [Finite I] (X : C)
    (f : (∏ᶜ fun _ : I ↦ X) ⟶ X) (s : I) :
    replaceSlotGen X f s ≫ Pi.π (fun _ : I ↦ X) s = f := by
  classical rw [replaceSlotGen_def, Pi.lift_comp_π]; simp

/-- Projecting `replaceSlotGen X f s` at any slot `j ≠ s` recovers `Pi.π _ j`. -/
@[reassoc]
lemma replaceSlotGen_comp_π_of_ne {I : Type} [Finite I] (X : C)
    (f : (∏ᶜ fun _ : I ↦ X) ⟶ X) {j s : I} (h : j ≠ s) :
    replaceSlotGen X f s ≫ Pi.π (fun _ : I ↦ X) j = Pi.π (fun _ : I ↦ X) j := by
  classical rw [replaceSlotGen_def, Pi.lift_comp_π]; simp [h]

/-- Standard finite-arity coordinate-replacement endomorphism on `∏ᶜ fun _ : Fin d ↦ X`. -/
noncomputable def replaceSlot (X : C) {d : ℕ}
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) (s : Fin d) :
    (∏ᶜ fun _ : Fin d ↦ X) ⟶ ∏ᶜ fun _ : Fin d ↦ X :=
  replaceSlotGen X f s

/-- Unfolding characterization of `replaceSlot`. -/
lemma replaceSlot_def (X : C) {d : ℕ} (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) (s : Fin d) :
    replaceSlot X f s = replaceSlotGen X f s := by rfl

/-- Projecting `replaceSlot X f s` at `s` recovers `f`. -/
@[reassoc (attr := simp)]
lemma replaceSlot_comp_π_self (X : C) {d : ℕ} (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) (s : Fin d) :
    replaceSlot X f s ≫ Pi.π (fun _ : Fin d ↦ X) s = f :=
  replaceSlotGen_comp_π_self X f s

/-- Projecting `replaceSlot X f s` at `j ≠ s` recovers `Pi.π _ j`. -/
@[reassoc]
lemma replaceSlot_comp_π_of_ne (X : C) {d : ℕ}
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) {j s : Fin d} (h : j ≠ s) :
    replaceSlot X f s ≫ Pi.π (fun _ : Fin d ↦ X) j = Pi.π (fun _ : Fin d ↦ X) j :=
  replaceSlotGen_comp_π_of_ne X f h

private def dropCastSuccEquiv {m : ℕ} (s : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.lastCases s s.succAbove
  invFun j := if hj : j = s then Fin.last m else ((finSuccAboveEquiv s).symm ⟨j, hj⟩).castSucc
  left_inv k := by
    cases k using Fin.lastCases with
    | last => simp
    | cast i =>
      have hne : s.succAbove i ≠ s := Fin.succAbove_ne s i
      simp only [Fin.lastCases_castSucc, hne, ↓reduceDIte]
      exact congrArg Fin.castSucc ((finSuccAboveEquiv s).symm_apply_apply i)
  right_inv j := by
    by_cases hj : j = s
    · subst hj; simp
    · simp only [hj, ↓reduceDIte, Fin.lastCases_castSucc]
      exact congrArg Subtype.val ((finSuccAboveEquiv s).apply_symm_apply ⟨j, hj⟩)

private lemma prodGraph_comp_dropProj_castSucc_eq_replaceSlot (X : C) {m : ℕ}
    (f : (∏ᶜ fun _ : Fin (m + 1) ↦ X) ⟶ X) (s : Fin (m + 1)) :
    prodGraph X f ≫ dropProj X (m + 1) s.castSucc =
      replaceSlot X f s ≫
        CartesianMulticat.piReindex (fun _ : Fin (m + 1) ↦ X) (dropCastSuccEquiv s).symm := by
  ext k
  have hpi : CartesianMulticat.piReindex (fun _ : Fin (m + 1) ↦ X) (dropCastSuccEquiv s).symm ≫
      Pi.π (fun _ : Fin (m + 1) ↦ X) k =
      Pi.π (fun _ : Fin (m + 1) ↦ X) (dropCastSuccEquiv s k) := by
    simpa using CartesianMulticat.piReindex_π_apply (fun _ : Fin (m + 1) ↦ X)
      (dropCastSuccEquiv s).symm (dropCastSuccEquiv s k)
  rw [Category.assoc, dropProj_comp_π, Category.assoc, hpi]
  cases k using Fin.lastCases with
  | last =>
    have hle : s.castSucc ≤ (Fin.last m).castSucc := by
      rw [Fin.le_def, Fin.val_castSucc, Fin.val_castSucc, Fin.val_last]
      exact Nat.le_of_lt_succ s.isLt
    have hlast : s.castSucc.succAbove (Fin.last m) = Fin.last (m + 1) := by
      rw [Fin.succAbove_of_le_castSucc s.castSucc (Fin.last m) hle]; exact Fin.ext rfl
    have hev : dropCastSuccEquiv s (Fin.last m) = s := by simp [dropCastSuccEquiv]
    rw [hlast, prodGraph_comp_π_last, hev, replaceSlot_comp_π_self]
  | cast i =>
    have hev : dropCastSuccEquiv s i.castSucc = s.succAbove i := by simp [dropCastSuccEquiv]
    rw [Fin.castSucc_succAbove_castSucc, prodGraph_comp_π_castSucc, hev,
      replaceSlot_comp_π_of_ne X f (Fin.succAbove_ne s i)]

/-- Coordinate-replacement characterization of `latinHomSet`: `f ∈ latinHomSet X d` iff `0 < d`
and every `replaceSlot X f s` is an isomorphism. -/
theorem isLatinHypercube_prodGraph_iff_forall_isIso_replaceSlot (X : C) {d : ℕ}
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) :
    f ∈ latinHomSet X d ↔ 0 < d ∧ ∀ s : Fin d, IsIso (replaceSlot X f s) := by
  rw [mem_latinHomSet_iff, isLatinHypercube_iff]
  refine and_congr_right fun hd ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hisoPerm : ∀ e : Equiv.Perm (Fin (m + 1)),
      IsIso (CartesianMulticat.piReindex (fun _ : Fin (m + 1) ↦ X) e) := fun e ↦ by
    rw [← hatPerm_hom_eq_piReindex]; infer_instance
  refine ⟨fun h s ↦ ?_, fun h t ↦ ?_⟩
  · have hs : IsIso (prodGraph X f ≫ dropProj X (m + 1) s.castSucc) := h s.castSucc
    rw [prodGraph_comp_dropProj_castSucc_eq_replaceSlot] at hs
    have := hisoPerm (dropCastSuccEquiv s).symm
    exact IsIso.of_isIso_comp_right (replaceSlot X f s)
      (CartesianMulticat.piReindex (fun _ : Fin (m + 1) ↦ X) (dropCastSuccEquiv s).symm)
  · cases t using Fin.lastCases with
    | last => rw [prodGraph_comp_dropProj_last]; infer_instance
    | cast s =>
      rw [prodGraph_comp_dropProj_castSucc_eq_replaceSlot]
      have := h s; have := hisoPerm (dropCastSuccEquiv s).symm; infer_instance

/-- Coordinate-free categorical Latin predicate on `I`-ary endomorphisms `(∏ᶜ fun _ : I ↦ X) ⟶ X`,
requiring `I` to be nonempty and every `replaceSlotGen X f s` to be an isomorphism. -/
def IsCategoricalLatinOp {I : Type} [Finite I] (X : C) (f : (∏ᶜ fun _ : I ↦ X) ⟶ X) : Prop :=
  Nonempty I ∧ ∀ s : I, IsIso (replaceSlotGen X f s)

/-- Unfolding characterization of `IsCategoricalLatinOp`. -/
lemma isCategoricalLatinOp_def {I : Type} [Finite I] (X : C) (f : (∏ᶜ fun _ : I ↦ X) ⟶ X) :
    IsCategoricalLatinOp X f = (Nonempty I ∧ ∀ s : I, IsIso (replaceSlotGen X f s)) := by rfl

/-- Equivalence characterization of `IsCategoricalLatinOp`. -/
@[grind =]
theorem isCategoricalLatinOp_iff {I : Type} [Finite I] (X : C) (f : (∏ᶜ fun _ : I ↦ X) ⟶ X) :
    IsCategoricalLatinOp X f ↔ Nonempty I ∧ ∀ s : I, IsIso (replaceSlotGen X f s) := by rfl

/-- On `Fin d`, `IsCategoricalLatinOp X f` is equivalent to `f ∈ latinHomSet X d`. -/
theorem isCategoricalLatinOp_fin_iff_mem_latinHomSet (X : C) {d : ℕ}
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) :
    IsCategoricalLatinOp X f ↔ f ∈ latinHomSet X d := by
  rw [isCategoricalLatinOp_iff, isLatinHypercube_prodGraph_iff_forall_isIso_replaceSlot,
    Fin.pos_iff_nonempty]; rfl

end ReplaceSlot

/-! ### 2. Categorical partial composition, `Type v` compatibility, and `cartesianLatinSuboperad` -/

section CategoricalPartialComp

variable {C : Type u} [Category.{v, u} C] [HasFiniteProducts C]

private noncomputable def graftGenHom {I J : Type} [Finite I] [Finite J] (X : C) (i₀ : I)
    (g : (∏ᶜ fun _ : J ↦ X) ⟶ X) :
    (∏ᶜ fun _ : Operad.GraftIndex I i₀ J ↦ X) ⟶ ∏ᶜ fun _ : I ↦ X :=
  Pi.lift fun i : I ↦ by
    classical
    exact if h : i = i₀ then
      Pi.lift (fun j : J ↦ Pi.π (fun _ : Operad.GraftIndex I i₀ J ↦ X) (.inr j)) ≫ g
    else Pi.π (fun _ : Operad.GraftIndex I i₀ J ↦ X) (.inl ⟨i, h⟩)

private lemma graftGenHom_comp_π_self {I J : Type} [Finite I] [Finite J] (X : C) (i₀ : I)
    (g : (∏ᶜ fun _ : J ↦ X) ⟶ X) :
    graftGenHom X i₀ g ≫ Pi.π (fun _ : I ↦ X) i₀ =
      Pi.lift (fun j : J ↦ Pi.π (fun _ : Operad.GraftIndex I i₀ J ↦ X) (.inr j)) ≫ g := by
  classical dsimp only [graftGenHom]; rw [Pi.lift_comp_π]; simp

private lemma graftGenHom_comp_π_of_ne {I J : Type} [Finite I] [Finite J] (X : C) (i₀ : I)
    (g : (∏ᶜ fun _ : J ↦ X) ⟶ X) {i : I} (h : i ≠ i₀) :
    graftGenHom X i₀ g ≫ Pi.π (fun _ : I ↦ X) i =
      Pi.π (fun _ : Operad.GraftIndex I i₀ J ↦ X) (.inl ⟨i, h⟩) := by
  classical dsimp only [graftGenHom]; rw [Pi.lift_comp_π]; simp [h]

private lemma ofMulticategoryEnd_partialComp_eq_graftGenHom {I J : Type} [Finite I] [Finite J]
    (X : C) (f : (∏ᶜ fun _ : I ↦ X) ⟶ X) (i₀ : I) (g : (∏ᶜ fun _ : J ↦ X) ⟶ X) :
    ((Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat C)).partialComp f i₀ g :
        (∏ᶜ fun _ : Operad.GraftIndex I i₀ J ↦ X) ⟶ X) =
      graftGenHom X i₀ g ≫ f := by
  let O := Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat C)
  let f' : O.Op I := f
  let g' : O.Op J := g
  change CartesianMulticat.piReindex (fun _ ↦ X) (Operad.graftSigmaEquiv I i₀ J) ≫
    (Pi.lift (fun i : I ↦ Pi.lift (fun j : Operad.partialCompSlot I i₀ J i ↦
      Pi.π (fun _ : Σ k, Operad.partialCompSlot I i₀ J k ↦ X) ⟨i, j⟩) ≫
      Operad.partialCompFamily O i₀ g' i) ≫ f) = graftGenHom X i₀ g ≫ f
  rw [← Category.assoc]
  congr 1; apply Pi.hom_ext; intro i; classical
  by_cases h : i = i₀
  · subst h
    rw [graftGenHom_comp_π_self, Category.assoc, Pi.lift_comp_π, Operad.partialCompFamily_self]
    change _ ≫ _ ≫ (CartesianMulticat.piReindex (fun _ : J ↦ X)
      (Operad.partialCompSlotEquivOfEq (rfl : i = i) J) ≫ g) = _
    rw [← Category.assoc, ← Category.assoc]
    congr 1; apply Pi.hom_ext; intro j
    rw [Category.assoc, Category.assoc, Pi.lift_comp_π]
    have hslot := CartesianMulticat.piReindex_π_apply (fun _ : J ↦ X)
      (Operad.partialCompSlotEquivOfEq (rfl : i = i) J)
      ((Operad.partialCompSlotEquivOfEq (rfl : i = i) J).symm j)
    rw [Equiv.apply_symm_apply] at hslot
    rw [hslot, Pi.lift_comp_π]
    simpa [Operad.graftSigmaEquiv_inr] using CartesianMulticat.piReindex_π_apply
      (fun _ : Σ k : I, Operad.partialCompSlot I i J k ↦ X) (Operad.graftSigmaEquiv I i J) (.inr j)
  · rw [graftGenHom_comp_π_of_ne X i₀ g h, Category.assoc, Pi.lift_comp_π,
      Operad.partialCompFamily_of_ne O h]
    change _ ≫ _ ≫ (CartesianMulticat.piReindex (fun _ : PUnit ↦ X)
      (Operad.partialCompSlotEquivOfNe h J) ≫ Pi.π (fun _ : PUnit ↦ X) PUnit.unit) = _
    rw [← Category.assoc]
    have hslot := CartesianMulticat.piReindex_π_apply (fun _ : PUnit ↦ X)
      (Operad.partialCompSlotEquivOfNe h J)
      ((Operad.partialCompSlotEquivOfNe h J).symm PUnit.unit)
    rw [Equiv.apply_symm_apply] at hslot
    rw [Category.assoc, hslot, Pi.lift_comp_π]
    simpa [Operad.graftSigmaEquiv_inl] using CartesianMulticat.piReindex_π_apply
      (fun _ : Σ k : I, Operad.partialCompSlot I i₀ J k ↦ X)
      (Operad.graftSigmaEquiv I i₀ J) (.inl ⟨i, h⟩)

/-- Standard finite-arity grafting morphism inserting `g` at slot `i : Fin d`. -/
noncomputable def graftProdHom (X : C) (d e : ℕ) (i : Fin d)
    (g : (∏ᶜ fun _ : Fin e ↦ X) ⟶ X) :
    (∏ᶜ fun _ : Fin (d + e - 1) ↦ X) ⟶ ∏ᶜ fun _ : Fin d ↦ X :=
  Pi.lift fun j : Fin d ↦
    if hj : j = i then
      Pi.lift (fun m : Fin e ↦ Pi.π (fun _ : Fin (d + e - 1) ↦ X)
        ⟨i.1 + m.1, by have := i.isLt; have := m.isLt; omega⟩) ≫ g
    else if hlt : j < i then
      Pi.π (fun _ : Fin (d + e - 1) ↦ X) ⟨j.1, by have := i.isLt; omega⟩
    else
      Pi.π (fun _ : Fin (d + e - 1) ↦ X) ⟨j.1 + e - 1, by
        have : i.1 < j.1 := Fin.lt_def.mp ((Fin.lt_or_lt_of_ne hj).resolve_left hlt)
        have := j.isLt; omega⟩

/-- Unfolding characterization of `graftProdHom`. -/
lemma graftProdHom_def (X : C) (d e : ℕ) (i : Fin d) (g : (∏ᶜ fun _ : Fin e ↦ X) ⟶ X) :
    graftProdHom X d e i g = Pi.lift fun j : Fin d ↦
      if hj : j = i then
        Pi.lift (fun m : Fin e ↦ Pi.π (fun _ : Fin (d + e - 1) ↦ X)
          ⟨i.1 + m.1, by have := i.isLt; have := m.isLt; omega⟩) ≫ g
      else if hlt : j < i then
        Pi.π (fun _ : Fin (d + e - 1) ↦ X) ⟨j.1, by have := i.isLt; omega⟩
      else
        Pi.π (fun _ : Fin (d + e - 1) ↦ X) ⟨j.1 + e - 1, by
          have : i.1 < j.1 := Fin.lt_def.mp ((Fin.lt_or_lt_of_ne hj).resolve_left hlt)
          have := j.isLt; omega⟩ := by rfl

/-- Projecting `graftProdHom X d e i g` at slot `i` extracts the `e`-block and applies `g`. -/
@[reassoc (attr := simp)]
lemma graftProdHom_comp_π_self (X : C) (d e : ℕ) (i : Fin d) (g : (∏ᶜ fun _ : Fin e ↦ X) ⟶ X) :
    graftProdHom X d e i g ≫ Pi.π (fun _ : Fin d ↦ X) i =
      Pi.lift (fun m : Fin e ↦ Pi.π (fun _ : Fin (d + e - 1) ↦ X)
        ⟨i.1 + m.1, by have := i.isLt; have := m.isLt; omega⟩) ≫ g := by
  rw [graftProdHom_def, Pi.lift_comp_π]; simp

/-- Projecting `graftProdHom X d e i g` at `j < i` recovers coordinate `j.1`. -/
@[reassoc]
lemma graftProdHom_comp_π_of_lt (X : C) (d e : ℕ) {i j : Fin d} (hlt : j < i)
    (g : (∏ᶜ fun _ : Fin e ↦ X) ⟶ X) :
    graftProdHom X d e i g ≫ Pi.π (fun _ : Fin d ↦ X) j =
      Pi.π (fun _ : Fin (d + e - 1) ↦ X) ⟨j.1, by have := i.isLt; omega⟩ := by
  rw [graftProdHom_def, Pi.lift_comp_π]; simp [Fin.ne_of_lt hlt, hlt]

/-- Projecting `graftProdHom X d e i g` at `i < j` recovers coordinate `j.1 + e - 1`. -/
@[reassoc]
lemma graftProdHom_comp_π_of_gt (X : C) (d e : ℕ) {i j : Fin d} (hgt : i < j)
    (g : (∏ᶜ fun _ : Fin e ↦ X) ⟶ X) :
    graftProdHom X d e i g ≫ Pi.π (fun _ : Fin d ↦ X) j =
      Pi.π (fun _ : Fin (d + e - 1) ↦ X)
        ⟨j.1 + e - 1, by have := i.isLt; have := j.isLt; omega⟩ := by
  rw [graftProdHom_def, Pi.lift_comp_π]; simp [Fin.ne_of_gt hgt, Fin.not_lt.mpr hgt.le]

/-- Standard finite-arity categorical partial composition `f ∘_i g` on `X : C`. -/
noncomputable def cartesianPartialCompFin (X : C) {d e : ℕ}
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) (i : Fin d) (g : (∏ᶜ fun _ : Fin e ↦ X) ⟶ X) :
    (∏ᶜ fun _ : Fin (d + e - 1) ↦ X) ⟶ X :=
  graftProdHom X d e i g ≫ f

/-- Unfolding characterization of `cartesianPartialCompFin`. -/
lemma cartesianPartialCompFin_def (X : C) {d e : ℕ}
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) (i : Fin d) (g : (∏ᶜ fun _ : Fin e ↦ X) ⟶ X) :
    cartesianPartialCompFin X f i g = graftProdHom X d e i g ≫ f := by rfl

private lemma graftProdHom_eq_piReindex_graftGenHom (X : C) (d e : ℕ) (i : Fin d)
    (g : (∏ᶜ fun _ : Fin e ↦ X) ⟶ X) :
    graftProdHom X d e i g =
      CartesianMulticat.piReindex
        (fun _ : Operad.GraftIndex (Fin d) i (Fin e) ↦ X) (finGraftIndexEquiv d e i) ≫
      graftGenHom X i g := by
  apply Pi.hom_ext; intro j
  by_cases hj : j = i
  · subst hj
    rw [graftProdHom_comp_π_self, Category.assoc, graftGenHom_comp_π_self, ← Category.assoc]
    congr 1; apply Pi.hom_ext; intro m
    rw [Pi.lift_comp_π, Category.assoc, Pi.lift_comp_π]
    have h := CartesianMulticat.piReindex_π_apply
      (fun _ : Operad.GraftIndex (Fin d) j (Fin e) ↦ X) (finGraftIndexEquiv d e j)
      ((finGraftIndexEquiv d e j).symm (.inr m))
    rw [Equiv.apply_symm_apply] at h; rw [h, finGraftIndexEquiv_symm_inr]
  · by_cases hlt : j < i
    · rw [graftProdHom_comp_π_of_lt X d e hlt g, Category.assoc, graftGenHom_comp_π_of_ne X i g hj]
      have h := CartesianMulticat.piReindex_π_apply
        (fun _ : Operad.GraftIndex (Fin d) i (Fin e) ↦ X) (finGraftIndexEquiv d e i)
        ((finGraftIndexEquiv d e i).symm (.inl ⟨j, Fin.ne_of_lt hlt⟩))
      rw [Equiv.apply_symm_apply] at h; simpa [finGraftIndexEquiv_symm_inl_of_lt hlt] using h.symm
    · have hgt : i < j := (Fin.lt_or_lt_of_ne hj).resolve_left hlt
      rw [graftProdHom_comp_π_of_gt X d e hgt g, Category.assoc, graftGenHom_comp_π_of_ne X i g hj]
      have h := CartesianMulticat.piReindex_π_apply
        (fun _ : Operad.GraftIndex (Fin d) i (Fin e) ↦ X) (finGraftIndexEquiv d e i)
        ((finGraftIndexEquiv d e i).symm (.inl ⟨j, Fin.ne_of_gt hgt⟩))
      rw [Equiv.apply_symm_apply] at h; simpa [finGraftIndexEquiv_symm_inl_of_gt hgt] using h.symm

/-- `cartesianPartialCompFin X f i g` coincides with reindexing coordinate-free `partialComp`
in `Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat C)` along `finGraftIndexEquiv d e i`. -/
theorem cartesianPartialCompFin_eq_reindex_partialComp (X : C) {d e : ℕ}
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) (i : Fin d) (g : (∏ᶜ fun _ : Fin e ↦ X) ⟶ X) :
    cartesianPartialCompFin X f i g =
      (Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat C)).reindex (finGraftIndexEquiv d e i)
        ((Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat C)).partialComp f i g) := by
  change cartesianPartialCompFin X f i g =
    CartesianMulticat.piReindex (fun _ ↦ X) (finGraftIndexEquiv d e i) ≫
      ((Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat C)).partialComp f i g : _)
  rw [ofMulticategoryEnd_partialComp_eq_graftGenHom, cartesianPartialCompFin_def,
    graftProdHom_eq_piReindex_graftGenHom, Category.assoc]

end CategoricalPartialComp

section TypeCompatibility

/-- On `C = Type v`, under `Types.productIso`, `cartesianPartialCompFin` agrees pointwise with
`partialCompFin`. -/
@[simp]
theorem cartesianPartialCompFin_type_apply (X : Type v) {d e : ℕ}
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) (i : Fin d)
    (g : (∏ᶜ fun _ : Fin e ↦ X) ⟶ X) (x : Fin (d + e - 1) → X) :
    cartesianPartialCompFin X f i g ((Types.productIso (fun _ : Fin (d + e - 1) ↦ X)).inv x) =
      partialCompFin
        (fun y ↦ f ((Types.productIso (fun _ : Fin d ↦ X)).inv y)) i
        (fun z ↦ g ((Types.productIso (fun _ : Fin e ↦ X)).inv z)) x := by
  rw [cartesianPartialCompFin_def, partialCompFin_apply]
  change f (graftProdHom X d e i g ((Types.productIso (fun _ : Fin (d + e - 1) ↦ X)).inv x)) = _
  congr 1
  apply (Types.productIso (fun _ : Fin d ↦ X)).toEquiv.injective; ext j
  simp only [Iso.toEquiv_fun, Types.productIso_hom_comp_eval_apply,
    Types.productIso_inv_comp_π_apply]
  change ((Types.productIso (fun _ : Fin (d + e - 1) ↦ X)).inv ≫
    graftProdHom X d e i g ≫ Pi.π (fun _ : Fin d ↦ X) j) x = _
  by_cases hj : j = i
  · subst hj; rw [graftProdHom_comp_π_self]; simp only [↓reduceDIte]
    change g (((Types.productIso (fun _ : Fin (d + e - 1) ↦ X)).inv ≫
      Pi.lift fun m : Fin e ↦ Pi.π (fun _ : Fin (d + e - 1) ↦ X) _) x) = _
    congr 1
    apply (Types.productIso (fun _ : Fin e ↦ X)).toEquiv.injective; ext m
    simp only [Iso.toEquiv_fun, Types.productIso_hom_comp_eval_apply,
      Types.productIso_inv_comp_π_apply]
    change ((Types.productIso (fun _ : Fin (d + e - 1) ↦ X)).inv ≫
      (Pi.lift fun m' : Fin e ↦ Pi.π (fun _ : Fin (d + e - 1) ↦ X) _) ≫
      Pi.π (fun _ : Fin e ↦ X) m) x = _
    rw [Pi.lift_comp_π]
    exact Types.productIso_inv_comp_π_apply (fun _ : Fin (d + e - 1) ↦ X) _ x
  · by_cases hlt : j < i
    · rw [graftProdHom_comp_π_of_lt X d e hlt g]; simp [hj, hlt]
    · rw [graftProdHom_comp_π_of_gt X d e ((Fin.lt_or_lt_of_ne hj).resolve_left hlt) g]
      simp [hj, hlt]

/-- On `C = Type v`, `IsCategoricalLatinOp X f` is equivalent under `Types.productIso` to
`IsLatinMap`. -/
theorem isCategoricalLatinOp_type_iff_isLatinMap (X : Type v) {I : Type} [Finite I]
    (f : (∏ᶜ fun _ : I ↦ X) ⟶ X) :
    IsCategoricalLatinOp X f ↔
      IsLatinMap (fun x : I → X ↦ f ((Types.productIso.{0, v} (fun _ : I ↦ X)).inv x)) := by
  classical
  let e := (Types.productIso.{0, v} (fun _ : I ↦ X)).toEquiv
  let f' : (I → X) → X := fun x ↦ f ((Types.productIso.{0, v} (fun _ : I ↦ X)).inv x)
  rw [isCategoricalLatinOp_iff, isLatinMap_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun s ↦ ?_
  rw [isIso_iff_bijective]
  let R : (I → X) → (I → X) := fun x j ↦ if j = s then f' x else x j
  have hR : ∀ x : I → X, R x = e (replaceSlotGen X f s (e.symm x)) := fun x ↦ by
    ext j
    have hj := Types.productIso_hom_comp_eval_apply (fun _ : I ↦ X) j
      (replaceSlotGen X f s (e.symm x))
    change e (replaceSlotGen X f s (e.symm x)) j =
      (replaceSlotGen X f s ≫ Pi.π (fun _ : I ↦ X) j) (e.symm x) at hj
    rw [hj]
    by_cases hjs : j = s
    · subst hjs; rw [replaceSlotGen_comp_π_self]; simp [R, f', e]
    · rw [replaceSlotGen_comp_π_of_ne X f hjs]; simp [R, hjs, e]
  have hbij_iff : Function.Bijective (replaceSlotGen X f s) ↔ Function.Bijective R := by
    rw [show R = e ∘ replaceSlotGen X f s ∘ e.symm from funext hR]
    exact ⟨fun h ↦ e.bijective.comp (h.comp e.symm.bijective), fun h ↦ by
      convert e.symm.bijective.comp (h.comp e.bijective) using 1; ext t; simp⟩
  rw [hbij_iff, Function.bijective_iff_existsUnique]
  refine ⟨fun hbij y c ↦ ?_, fun hlat z ↦ ?_⟩
  · let z : I → X := fun j ↦ if h : j = s then c else y ⟨j, h⟩
    obtain ⟨x, hx, huniq⟩ := hbij z
    have hxs' : (fun i ↦ if h : i = s then x s else y ⟨i, h⟩) = x := by
      ext i; by_cases h : i = s
      · subst h; simp
      · simpa [R, z, h] using (congrFun hx i).symm
    refine ⟨x s, ?_, fun a ha ↦ ?_⟩
    · dsimp only; rw [hxs']; simpa [R, z] using congrFun hx s
    · let x' : I → X := fun j ↦ if h : j = s then a else y ⟨j, h⟩
      have hx' : R x' = z := by
        ext j; by_cases h : j = s
        · subst h; simpa [R, z, x'] using ha
        · simp [R, z, x', h]
      simpa [x'] using congrFun (huniq x' hx') s
  · let y : {j : I // j ≠ s} → X := fun ⟨j, _⟩ ↦ z j
    obtain ⟨a, ha, huniq⟩ := hlat y (z s)
    let x : I → X := fun j ↦ if h : j = s then a else y ⟨j, h⟩
    refine ⟨x, ?_, fun x' hx' ↦ ?_⟩
    · ext j; by_cases h : j = s
      · subst h; simpa [R, x] using ha
      · simp [R, x, y, h]
    · have hx'_eq : (fun i ↦ if h : i = s then x' s else y ⟨i, h⟩) = x' := by
        ext i; by_cases h : i = s
        · subst h; simp
        · simpa [R, y, h] using (congrFun hx' i).symm
      have hxs : x' s = a :=
        huniq (x' s) (by dsimp only; rw [hx'_eq]; simpa [R] using congrFun hx' s)
      rw [← hx'_eq, hxs]

/-- On `C = Type v`, `f ∈ latinHomSet X d` is equivalent under `Types.productIso` to
`IsLatinMap`. -/
theorem mem_latinHomSet_type_iff_isLatinMap (X : Type v) {d : ℕ}
    (f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X) :
    f ∈ latinHomSet X d ↔
      IsLatinMap (fun x : Fin d → X ↦ f ((Types.productIso.{0, v} (fun _ : Fin d ↦ X)).inv x)) := by
  rw [← isCategoricalLatinOp_fin_iff_mem_latinHomSet, isCategoricalLatinOp_type_iff_isLatinMap]

end TypeCompatibility

section SuboperadClosure

variable {C : Type u} [Category.{v, u} C] [HasFiniteProducts C]

/-- The unary unit operation of `Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat C)` satisfies
`IsCategoricalLatinOp`. -/
theorem isCategoricalLatinOp_unit (X : C) :
    IsCategoricalLatinOp X (Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat C)).unit := by
  refine ⟨⟨PUnit.unit⟩, fun s ↦ ?_⟩
  let uHom : (∏ᶜ fun _ : PUnit ↦ X) ⟶ X := Pi.π (fun _ : PUnit ↦ X) PUnit.unit
  change IsIso (replaceSlotGen X uHom s)
  have hid : replaceSlotGen X uHom s = 𝟙 (∏ᶜ fun _ : PUnit ↦ X) := by
    apply Pi.hom_ext; intro j
    rw [Subsingleton.elim j PUnit.unit, Subsingleton.elim s PUnit.unit,
      replaceSlotGen_comp_π_self, Category.id_comp]
  rw [hid]; infer_instance

/-- Reindexing along a bijection of finite index sets preserves `IsCategoricalLatinOp`. -/
theorem IsCategoricalLatinOp.reindex {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) {X : C} {f : (Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat C)).Op I}
    (hf : IsCategoricalLatinOp X f) :
    IsCategoricalLatinOp X
      ((Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat C)).reindex e f) := by
  let fHom : (∏ᶜ fun _ : I ↦ X) ⟶ X := f
  refine ⟨hf.1.map e.symm, fun s' ↦ ?_⟩
  let P₁ := CartesianMulticat.piReindex (fun _ : I ↦ X) e
  let P₂ := CartesianMulticat.piReindex (fun _ : I' ↦ X) e.symm
  have hP₁₂ : P₁ ≫ P₂ = 𝟙 (∏ᶜ fun _ : I' ↦ X) := by
    have h := CartesianMulticat.piReindex_trans (fun _ : I' ↦ X) e e.symm
    rw [Equiv.self_trans_symm, CartesianMulticat.piReindex_refl] at h; exact h.symm
  have hP₂₁ : P₂ ≫ P₁ = 𝟙 (∏ᶜ fun _ : I ↦ X) := by
    have h := CartesianMulticat.piReindex_trans (fun _ : I ↦ X) e.symm e
    rw [Equiv.symm_trans_self, CartesianMulticat.piReindex_refl] at h; exact h.symm
  have : IsIso P₁ := ⟨⟨P₂, hP₁₂, hP₂₁⟩⟩
  have : IsIso P₂ := ⟨⟨P₁, hP₂₁, hP₁₂⟩⟩
  have : IsIso (replaceSlotGen X fHom (e s')) := hf.2 (e s')
  change IsIso (replaceSlotGen X (P₁ ≫ fHom) s')
  have hconj : replaceSlotGen X (P₁ ≫ fHom) s' = P₁ ≫ replaceSlotGen X fHom (e s') ≫ P₂ := by
    apply Pi.hom_ext; intro j'
    have hπ₂ : P₂ ≫ Pi.π (fun _ : I' ↦ X) j' = Pi.π (fun _ : I ↦ X) (e j') := by
      simpa [P₂] using CartesianMulticat.piReindex_π_apply (fun _ : I' ↦ X) e.symm (e j')
    rw [Category.assoc, Category.assoc, hπ₂]
    by_cases hj : j' = s'
    · subst hj; rw [replaceSlotGen_comp_π_self, replaceSlotGen_comp_π_self]
    · rw [replaceSlotGen_comp_π_of_ne X _ hj,
        replaceSlotGen_comp_π_of_ne X fHom (e.injective.ne hj),
        CartesianMulticat.piReindex_π_apply]
  rw [hconj]; infer_instance

/-- Reindexing along a bijection preserves and reflects `IsCategoricalLatinOp`. -/
@[grind =]
theorem isCategoricalLatinOp_reindex_iff {I I' : Type} [Finite I] [Finite I']
    (e : I' ≃ I) (X : C) (f : (Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat C)).Op I) :
    IsCategoricalLatinOp X
        ((Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat C)).reindex e f) ↔
      IsCategoricalLatinOp X f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.reindex e⟩
  have h' := h.reindex e.symm
  rwa [Operad.reindex_symm_reindex] at h'

private noncomputable def extendSumRight {A B : Type} [Finite A] [Finite B] (X : C)
    (φ : (∏ᶜ fun _ : B ↦ X) ⟶ ∏ᶜ fun _ : B ↦ X) :
    (∏ᶜ fun _ : A ⊕ B ↦ X) ⟶ ∏ᶜ fun _ : A ⊕ B ↦ X :=
  Pi.lift fun
    | .inl a => Pi.π (fun _ : A ⊕ B ↦ X) (.inl a)
    | .inr b =>
      Pi.lift (fun b' : B ↦ Pi.π (fun _ : A ⊕ B ↦ X) (.inr b')) ≫ φ ≫ Pi.π (fun _ : B ↦ X) b

private lemma extendSumRight_comp_π_inl {A B : Type} [Finite A] [Finite B] (X : C)
    (φ : (∏ᶜ fun _ : B ↦ X) ⟶ ∏ᶜ fun _ : B ↦ X) (a : A) :
    extendSumRight X φ ≫ Pi.π (fun _ : A ⊕ B ↦ X) (Sum.inl a) =
      Pi.π (fun _ : A ⊕ B ↦ X) (Sum.inl a) :=
  Pi.lift_comp_π _ (Sum.inl a)

private lemma extendSumRight_comp_π_inr {A B : Type} [Finite A] [Finite B] (X : C)
    (φ : (∏ᶜ fun _ : B ↦ X) ⟶ ∏ᶜ fun _ : B ↦ X) (b : B) :
    extendSumRight X φ ≫ Pi.π (fun _ : A ⊕ B ↦ X) (Sum.inr b) =
      Pi.lift (fun b' : B ↦ Pi.π (fun _ : A ⊕ B ↦ X) (Sum.inr b')) ≫ φ ≫ Pi.π (fun _ : B ↦ X) b :=
  Pi.lift_comp_π _ (Sum.inr b)

private lemma extendSumRight_id {A B : Type} [Finite A] [Finite B] (X : C) :
    extendSumRight (A := A) X (𝟙 (∏ᶜ fun _ : B ↦ X)) = 𝟙 (∏ᶜ fun _ : A ⊕ B ↦ X) := by
  apply Pi.hom_ext; rintro (a | b)
  · rw [extendSumRight_comp_π_inl, Category.id_comp]
  · rw [extendSumRight_comp_π_inr, Category.id_comp, Pi.lift_comp_π, Category.id_comp]

private lemma extendSumRight_comp {A B : Type} [Finite A] [Finite B] (X : C)
    (φ₁ φ₂ : (∏ᶜ fun _ : B ↦ X) ⟶ ∏ᶜ fun _ : B ↦ X) :
    extendSumRight (A := A) X (φ₁ ≫ φ₂) =
      extendSumRight (A := A) X φ₁ ≫ extendSumRight (A := A) X φ₂ := by
  apply Pi.hom_ext; rintro (a | b)
  · rw [extendSumRight_comp_π_inl, Category.assoc, extendSumRight_comp_π_inl,
      extendSumRight_comp_π_inl]
  · rw [extendSumRight_comp_π_inr, Category.assoc (extendSumRight X φ₁),
      extendSumRight_comp_π_inr]
    have hlift : extendSumRight (A := A) X φ₁ ≫
        Pi.lift (fun b' : B ↦ Pi.π (fun _ : A ⊕ B ↦ X) (Sum.inr b')) =
        Pi.lift (fun b' : B ↦ Pi.π (fun _ : A ⊕ B ↦ X) (Sum.inr b')) ≫ φ₁ := by
      apply Pi.hom_ext; intro b'
      rw [Category.assoc, Pi.lift_comp_π, extendSumRight_comp_π_inr, Category.assoc]
    rw [← Category.assoc (extendSumRight X φ₁), hlift, Category.assoc, Category.assoc]

private lemma isIso_extendSumRight {A B : Type} [Finite A] [Finite B] (X : C)
    (φ : (∏ᶜ fun _ : B ↦ X) ⟶ ∏ᶜ fun _ : B ↦ X) [IsIso φ] :
    IsIso (extendSumRight (A := A) X φ) :=
  ⟨⟨extendSumRight (A := A) X (inv φ),
    by rw [← extendSumRight_comp, IsIso.hom_inv_id, extendSumRight_id],
    by rw [← extendSumRight_comp, IsIso.inv_hom_id, extendSumRight_id]⟩⟩

private noncomputable def graftProjOuter {I J : Type} [Finite I] [Finite J] (X : C)
    (i₀ : I) (j₀ : J) :
    (∏ᶜ fun _ : Operad.GraftIndex I i₀ J ↦ X) ⟶ ∏ᶜ fun _ : I ↦ X :=
  Pi.lift fun i : I ↦ by
    classical
    exact if h : i = i₀ then Pi.π (fun _ : Operad.GraftIndex I i₀ J ↦ X) (Sum.inr j₀)
    else Pi.π (fun _ : Operad.GraftIndex I i₀ J ↦ X) (Sum.inl ⟨i, h⟩)

private lemma graftProjOuter_comp_π_self {I J : Type} [Finite I] [Finite J] (X : C)
    (i₀ : I) (j₀ : J) :
    graftProjOuter X i₀ j₀ ≫ Pi.π (fun _ : I ↦ X) i₀ =
      Pi.π (fun _ : Operad.GraftIndex I i₀ J ↦ X) (Sum.inr j₀) := by
  classical dsimp only [graftProjOuter]; rw [Pi.lift_comp_π]; simp

private lemma graftProjOuter_comp_π_of_ne {I J : Type} [Finite I] [Finite J] (X : C)
    (i₀ : I) (j₀ : J) {i : I} (h : i ≠ i₀) :
    graftProjOuter X i₀ j₀ ≫ Pi.π (fun _ : I ↦ X) i =
      Pi.π (fun _ : Operad.GraftIndex I i₀ J ↦ X) (Sum.inl ⟨i, h⟩) := by
  classical dsimp only [graftProjOuter]; rw [Pi.lift_comp_π]; simp [h]

private noncomputable def extendGraftLeft {I J : Type} [Finite I] [Finite J] (X : C)
    (i₀ : I) (j₀ : J) (ψ : (∏ᶜ fun _ : I ↦ X) ⟶ ∏ᶜ fun _ : I ↦ X) :
    (∏ᶜ fun _ : Operad.GraftIndex I i₀ J ↦ X) ⟶ ∏ᶜ fun _ : Operad.GraftIndex I i₀ J ↦ X :=
  Pi.lift fun
    | .inl u => graftProjOuter X i₀ j₀ ≫ ψ ≫ Pi.π (fun _ : I ↦ X) u.1
    | .inr j => by
      classical
      exact if j = j₀ then graftProjOuter X i₀ j₀ ≫ ψ ≫ Pi.π (fun _ : I ↦ X) i₀
      else Pi.π (fun _ : Operad.GraftIndex I i₀ J ↦ X) (Sum.inr j)

private lemma extendGraftLeft_comp_π_inl {I J : Type} [Finite I] [Finite J] (X : C)
    (i₀ : I) (j₀ : J) (ψ : (∏ᶜ fun _ : I ↦ X) ⟶ ∏ᶜ fun _ : I ↦ X) (u : {i : I // i ≠ i₀}) :
    extendGraftLeft X i₀ j₀ ψ ≫ Pi.π (fun _ : Operad.GraftIndex I i₀ J ↦ X) (Sum.inl u) =
      graftProjOuter X i₀ j₀ ≫ ψ ≫ Pi.π (fun _ : I ↦ X) u.1 :=
  Pi.lift_comp_π _ (Sum.inl u)

private lemma extendGraftLeft_comp_π_inr_self {I J : Type} [Finite I] [Finite J] (X : C)
    (i₀ : I) (j₀ : J) (ψ : (∏ᶜ fun _ : I ↦ X) ⟶ ∏ᶜ fun _ : I ↦ X) :
    extendGraftLeft X i₀ j₀ ψ ≫ Pi.π (fun _ : Operad.GraftIndex I i₀ J ↦ X) (Sum.inr j₀) =
      graftProjOuter X i₀ j₀ ≫ ψ ≫ Pi.π (fun _ : I ↦ X) i₀ := by
  classical dsimp only [extendGraftLeft]; rw [Pi.lift_comp_π]; simp

private lemma extendGraftLeft_comp_π_inr_of_ne {I J : Type} [Finite I] [Finite J] (X : C)
    (i₀ : I) (j₀ : J) (ψ : (∏ᶜ fun _ : I ↦ X) ⟶ ∏ᶜ fun _ : I ↦ X) {j : J} (h : j ≠ j₀) :
    extendGraftLeft X i₀ j₀ ψ ≫ Pi.π (fun _ : Operad.GraftIndex I i₀ J ↦ X) (Sum.inr j) =
      Pi.π (fun _ : Operad.GraftIndex I i₀ J ↦ X) (Sum.inr j) := by
  classical dsimp only [extendGraftLeft]; rw [Pi.lift_comp_π]; simp [h]

private lemma extendGraftLeft_comp_graftProjOuter {I J : Type} [Finite I] [Finite J] (X : C)
    (i₀ : I) (j₀ : J) (ψ : (∏ᶜ fun _ : I ↦ X) ⟶ ∏ᶜ fun _ : I ↦ X) :
    extendGraftLeft X i₀ j₀ ψ ≫ graftProjOuter X i₀ j₀ = graftProjOuter X i₀ j₀ ≫ ψ := by
  apply Pi.hom_ext; intro i; classical
  by_cases h : i = i₀
  · subst h
    rw [Category.assoc, graftProjOuter_comp_π_self, extendGraftLeft_comp_π_inr_self,
      Category.assoc]
  · rw [Category.assoc, graftProjOuter_comp_π_of_ne X i₀ j₀ h, extendGraftLeft_comp_π_inl,
      Category.assoc]

private lemma extendGraftLeft_id {I J : Type} [Finite I] [Finite J] (X : C) (i₀ : I) (j₀ : J) :
    extendGraftLeft X i₀ j₀ (𝟙 (∏ᶜ fun _ : I ↦ X)) =
      𝟙 (∏ᶜ fun _ : Operad.GraftIndex I i₀ J ↦ X) := by
  apply Pi.hom_ext; rintro (u | j)
  · rw [extendGraftLeft_comp_π_inl, Category.id_comp, graftProjOuter_comp_π_of_ne X i₀ j₀ u.2,
      Category.id_comp]
  · classical
    by_cases h : j = j₀
    · subst h; rw [extendGraftLeft_comp_π_inr_self, Category.id_comp, graftProjOuter_comp_π_self,
        Category.id_comp]
    · rw [extendGraftLeft_comp_π_inr_of_ne X i₀ j₀ _ h, Category.id_comp]

private lemma extendGraftLeft_comp {I J : Type} [Finite I] [Finite J] (X : C) (i₀ : I) (j₀ : J)
    (ψ₁ ψ₂ : (∏ᶜ fun _ : I ↦ X) ⟶ ∏ᶜ fun _ : I ↦ X) :
    extendGraftLeft X i₀ j₀ (ψ₁ ≫ ψ₂) =
      extendGraftLeft X i₀ j₀ ψ₁ ≫ extendGraftLeft X i₀ j₀ ψ₂ := by
  apply Pi.hom_ext; rintro (u | j)
  · rw [extendGraftLeft_comp_π_inl, Category.assoc (extendGraftLeft X i₀ j₀ ψ₁),
      extendGraftLeft_comp_π_inl, ← Category.assoc (extendGraftLeft X i₀ j₀ ψ₁),
      extendGraftLeft_comp_graftProjOuter, Category.assoc, Category.assoc]
  · classical
    by_cases h : j = j₀
    · subst j
      rw [extendGraftLeft_comp_π_inr_self, Category.assoc (extendGraftLeft X i₀ j₀ ψ₁),
        extendGraftLeft_comp_π_inr_self, ← Category.assoc (extendGraftLeft X i₀ j₀ ψ₁),
        extendGraftLeft_comp_graftProjOuter, Category.assoc, Category.assoc]
    · rw [extendGraftLeft_comp_π_inr_of_ne X i₀ j₀ _ h, Category.assoc,
        extendGraftLeft_comp_π_inr_of_ne X i₀ j₀ _ h, extendGraftLeft_comp_π_inr_of_ne X i₀ j₀ _ h]

private lemma isIso_extendGraftLeft {I J : Type} [Finite I] [Finite J] (X : C) (i₀ : I) (j₀ : J)
    (ψ : (∏ᶜ fun _ : I ↦ X) ⟶ ∏ᶜ fun _ : I ↦ X) [IsIso ψ] :
    IsIso (extendGraftLeft X i₀ j₀ ψ) :=
  ⟨⟨extendGraftLeft X i₀ j₀ (inv ψ),
    by rw [← extendGraftLeft_comp, IsIso.hom_inv_id, extendGraftLeft_id],
    by rw [← extendGraftLeft_comp, IsIso.inv_hom_id, extendGraftLeft_id]⟩⟩

private lemma extendSumRight_replaceSlotGen_comp_graftProjOuter {I J : Type} [Finite I] [Finite J]
    (X : C) (i₀ : I) (j₀ : J) (g : (∏ᶜ fun _ : J ↦ X) ⟶ X) :
    extendSumRight (A := {i : I // i ≠ i₀}) X (replaceSlotGen X g j₀) ≫
      graftProjOuter X i₀ j₀ = graftGenHom X i₀ g := by
  apply Pi.hom_ext; intro i; classical
  by_cases h : i = i₀
  · subst h; rw [Category.assoc, graftProjOuter_comp_π_self, extendSumRight_comp_π_inr,
      replaceSlotGen_comp_π_self, graftGenHom_comp_π_self]
  · rw [Category.assoc, graftProjOuter_comp_π_of_ne X i₀ j₀ h, extendSumRight_comp_π_inl,
      graftGenHom_comp_π_of_ne X i₀ g h]

/-- Closure of `IsCategoricalLatinOp` under coordinate-free `Operad.partialComp` in
`Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat C)`, proved via coordinate-replacement
automorphism conjugation `β ≫ α ≫ inv β` on outer slots and composition `δ ≫ ε` on inner slots. -/
theorem IsCategoricalLatinOp.partialComp {I J : Type} [Finite I] [Finite J] {X : C}
    {f : (Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat C)).Op I}
    {g : (Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat C)).Op J}
    (hf : IsCategoricalLatinOp X f) (i₀ : I) (hg : IsCategoricalLatinOp X g) :
    IsCategoricalLatinOp X
      ((Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat C)).partialComp f i₀ g) := by
  let fHom : (∏ᶜ fun _ : I ↦ X) ⟶ X := f
  let gHom : (∏ᶜ fun _ : J ↦ X) ⟶ X := g
  let fgHom : (∏ᶜ fun _ : Operad.GraftIndex I i₀ J ↦ X) ⟶ X :=
    (Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat C)).partialComp f i₀ g
  have hfg_eq : fgHom = graftGenHom X i₀ gHom ≫ fHom :=
    ofMulticategoryEnd_partialComp_eq_graftGenHom X fHom i₀ gHom
  refine ⟨hg.1.map Sum.inr, fun s ↦ ?_⟩
  change IsIso (replaceSlotGen X fgHom s)
  rcases s with ⟨s₀, hs₀⟩ | j₀
  · obtain ⟨j₀⟩ := hg.1
    have : IsIso (replaceSlotGen X gHom j₀) := hg.2 j₀
    have : IsIso (replaceSlotGen X fHom s₀) := hf.2 s₀
    let β := extendSumRight (A := {i : I // i ≠ i₀}) X (replaceSlotGen X gHom j₀)
    let α := extendGraftLeft X i₀ j₀ (replaceSlotGen X fHom s₀)
    have : IsIso β := isIso_extendSumRight X (replaceSlotGen X gHom j₀)
    have : IsIso α := isIso_extendGraftLeft X i₀ j₀ (replaceSlotGen X fHom s₀)
    have hβ_inv : inv β =
        extendSumRight (A := {i : I // i ≠ i₀}) X (inv (replaceSlotGen X gHom j₀)) :=
      IsIso.inv_eq_of_hom_inv_id
        (by rw [← extendSumRight_comp, IsIso.hom_inv_id, extendSumRight_id])
    have hα_inr : ∀ j : J,
        α ≫ Pi.π (fun _ : Operad.GraftIndex I i₀ J ↦ X) (Sum.inr j) =
          Pi.π (fun _ : Operad.GraftIndex I i₀ J ↦ X) (Sum.inr j) := fun j ↦ by
      classical
      by_cases hj : j = j₀
      · subst hj; rw [extendGraftLeft_comp_π_inr_self, replaceSlotGen_comp_π_of_ne X fHom hs₀.symm,
          graftProjOuter_comp_π_self]
      · exact extendGraftLeft_comp_π_inr_of_ne X i₀ j₀ _ hj
    have hconj : replaceSlotGen X fgHom (Sum.inl ⟨s₀, hs₀⟩) = β ≫ α ≫ inv β := by
      apply Pi.hom_ext; rintro (u | j)
      · rw [Category.assoc, Category.assoc, hβ_inv, extendSumRight_comp_π_inl,
          extendGraftLeft_comp_π_inl, ← Category.assoc β]
        have hβ_proj : β ≫ graftProjOuter X i₀ j₀ = graftGenHom X i₀ gHom :=
          extendSumRight_replaceSlotGen_comp_graftProjOuter X i₀ j₀ gHom
        rw [hβ_proj]
        by_cases hu : u = ⟨s₀, hs₀⟩
        · subst hu
          rw [replaceSlotGen_comp_π_self, replaceSlotGen_comp_π_self, hfg_eq]
        · have hu1 : u.1 ≠ s₀ := fun h ↦ hu (Subtype.ext h)
          have hinl : (Sum.inl u : Operad.GraftIndex I i₀ J) ≠ Sum.inl ⟨s₀, hs₀⟩ :=
            fun h ↦ hu (Sum.inl.inj h)
          rw [replaceSlotGen_comp_π_of_ne X fgHom hinl, replaceSlotGen_comp_π_of_ne X fHom hu1,
            graftGenHom_comp_π_of_ne X i₀ gHom u.2]
      · have hinr : (Sum.inr j : Operad.GraftIndex I i₀ J) ≠ Sum.inl ⟨s₀, hs₀⟩ := Sum.inr_ne_inl
        rw [replaceSlotGen_comp_π_of_ne X fgHom hinr]
        have hα_lift : α ≫
            Pi.lift (fun b' : J ↦ Pi.π (fun _ : Operad.GraftIndex I i₀ J ↦ X) (Sum.inr b')) =
            Pi.lift (fun b' : J ↦ Pi.π (fun _ : Operad.GraftIndex I i₀ J ↦ X) (Sum.inr b')) := by
          apply Pi.hom_ext; intro b'; rw [Category.assoc, Pi.lift_comp_π, hα_inr]
        have hα_invβ : α ≫ inv β ≫ Pi.π (fun _ : Operad.GraftIndex I i₀ J ↦ X) (Sum.inr j) =
            inv β ≫ Pi.π (fun _ : Operad.GraftIndex I i₀ J ↦ X) (Sum.inr j) := by
          rw [hβ_inv, extendSumRight_comp_π_inr, ← Category.assoc α, hα_lift]
        rw [Category.assoc, Category.assoc, hα_invβ, ← Category.assoc β, IsIso.hom_inv_id,
          Category.id_comp]
    rw [hconj]; infer_instance
  · have : IsIso (replaceSlotGen X gHom j₀) := hg.2 j₀
    have : IsIso (replaceSlotGen X fHom i₀) := hf.2 i₀
    let δ := extendSumRight (A := {i : I // i ≠ i₀}) X (replaceSlotGen X gHom j₀)
    let ε := extendGraftLeft X i₀ j₀ (replaceSlotGen X fHom i₀)
    have : IsIso δ := isIso_extendSumRight X (replaceSlotGen X gHom j₀)
    have : IsIso ε := isIso_extendGraftLeft X i₀ j₀ (replaceSlotGen X fHom i₀)
    have hδ_proj : δ ≫ graftProjOuter X i₀ j₀ = graftGenHom X i₀ gHom :=
      extendSumRight_replaceSlotGen_comp_graftProjOuter X i₀ j₀ gHom
    have hcomp : replaceSlotGen X fgHom (Sum.inr j₀) = δ ≫ ε := by
      apply Pi.hom_ext; rintro (u | j)
      · have hinl : (Sum.inl u : Operad.GraftIndex I i₀ J) ≠ Sum.inr j₀ := Sum.inl_ne_inr
        rw [replaceSlotGen_comp_π_of_ne X fgHom hinl, Category.assoc, extendGraftLeft_comp_π_inl,
          replaceSlotGen_comp_π_of_ne X fHom u.2, ← Category.assoc δ, hδ_proj,
          graftGenHom_comp_π_of_ne X i₀ gHom u.2]
      · classical
        by_cases hj : j = j₀
        · subst hj
          rw [replaceSlotGen_comp_π_self, Category.assoc, extendGraftLeft_comp_π_inr_self,
            replaceSlotGen_comp_π_self, ← Category.assoc δ, hδ_proj, hfg_eq]
        · have hinr : (Sum.inr j : Operad.GraftIndex I i₀ J) ≠ Sum.inr j₀ :=
            fun h ↦ hj (Sum.inr.inj h)
          rw [replaceSlotGen_comp_π_of_ne X fgHom hinr, Category.assoc,
            extendGraftLeft_comp_π_inr_of_ne X i₀ j₀ _ hj, extendSumRight_comp_π_inr,
            replaceSlotGen_comp_π_of_ne X gHom hj, Pi.lift_comp_π]
    rw [hcomp]; infer_instance

/-- The positive-arity categorical Latin suboperad `cartesianLatinSuboperad X` of the endomorphism
operad `Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat C)` for `X : C`. -/
noncomputable def cartesianLatinSuboperad (X : C) :
    Operad.Suboperad (Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat C)) :=
  Operad.Suboperad.ofPosPartialComp
    (fun _ _ _ ↦ {f | IsCategoricalLatinOp X f})
    (isCategoricalLatinOp_unit X)
    (fun {_ _} _ _ _ _ e {_} hf ↦ hf.reindex e)
    (fun {_ _} _ _ _ _ {_ _} hf hg i₀ ↦ hf.partialComp i₀ hg)

/-- Unfolding characterization of `cartesianLatinSuboperad`. -/
lemma cartesianLatinSuboperad_def (X : C) :
    cartesianLatinSuboperad X =
      Operad.Suboperad.ofPosPartialComp
        (fun _ _ _ ↦ {f | IsCategoricalLatinOp X f})
        (isCategoricalLatinOp_unit X)
        (fun {_ _} _ _ _ _ e {_} hf ↦ hf.reindex e)
        (fun {_ _} _ _ _ _ {_ _} hf hg i₀ ↦ hf.partialComp i₀ hg) := by rfl

/-- On any nonempty finite `I`, `(cartesianLatinSuboperad X).carrier I` is the set of categorical
Latin operations. -/
@[simp, grind =]
theorem cartesianLatinSuboperad_carrier_of_nonempty (X : C) (I : Type) [Finite I] [Nonempty I] :
    (cartesianLatinSuboperad X).carrier I = {f | IsCategoricalLatinOp X f} :=
  Operad.Suboperad.ofPosPartialComp_carrier_of_nonempty _ _ _ _ I

/-- On any empty finite `I`, `(cartesianLatinSuboperad X).carrier I` is empty. -/
@[simp, grind =]
theorem cartesianLatinSuboperad_carrier_empty (X : C) (I : Type) [Finite I] [IsEmpty I] :
    (cartesianLatinSuboperad X).carrier I = ∅ :=
  Operad.Suboperad.ofPosPartialComp_carrier_empty _ _ _ _ I

/-- For `0 < d`, `(cartesianLatinSuboperad X).arity d` coincides with `latinHomSet X d`. -/
theorem cartesianLatinSuboperad_arity_pos (X : C) {d : ℕ} (hd : 0 < d) :
    (cartesianLatinSuboperad X).arity d = latinHomSet X d := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [Operad.Suboperad.arity_def, cartesianLatinSuboperad_carrier_of_nonempty]
  ext f; exact isCategoricalLatinOp_fin_iff_mem_latinHomSet X f

/-- In arity `0`, `(cartesianLatinSuboperad X).arity 0` is empty. -/
theorem cartesianLatinSuboperad_arity_zero (X : C) :
    (cartesianLatinSuboperad X).arity 0 = ∅ := by
  rw [Operad.Suboperad.arity_def, cartesianLatinSuboperad_carrier_empty]

/-- Closure of `latinHomSet` under standard finite-arity categorical partial composition. -/
theorem cartesianPartialCompFin_mem_latinHomSet (X : C) {d e : ℕ} (i : Fin d)
    {f : (∏ᶜ fun _ : Fin d ↦ X) ⟶ X} {g : (∏ᶜ fun _ : Fin e ↦ X) ⟶ X}
    (hf : f ∈ latinHomSet X d) (hg : g ∈ latinHomSet X e) :
    cartesianPartialCompFin X f i g ∈ latinHomSet X (d + e - 1) := by
  rw [← isCategoricalLatinOp_fin_iff_mem_latinHomSet,
    cartesianPartialCompFin_eq_reindex_partialComp]
  exact (((isCategoricalLatinOp_fin_iff_mem_latinHomSet X f).mpr hf).partialComp i
    ((isCategoricalLatinOp_fin_iff_mem_latinHomSet X g).mpr hg)).reindex
    (finGraftIndexEquiv d e i)

end SuboperadClosure

section TypeSuboperadIso

/-- Canonical operad isomorphism between
`Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat (Type v))` and `Operad.typeEnd X`
induced by `Types.productIso`. -/
noncomputable def cartesianEndTypeIso (X : Type v) :
    Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat (Type v)) ≅ Operad.typeEnd X :=
  Operad.isoMk
    (fun {I} [_] ↦
      { toFun := fun f x ↦
          let f' : (∏ᶜ fun _ : I ↦ X) ⟶ X := f
          f' ((Types.productIso.{0, v} (fun _ : I ↦ X)).inv x)
        invFun := fun g ↦
          let g' : (I → X) → X := g
          ((Types.productIso.{0, v} (fun _ : I ↦ X)).hom ≫ ↾g' : (∏ᶜ fun _ : I ↦ X) ⟶ X)
        left_inv := fun f ↦ by
          let f' : (∏ᶜ fun _ : I ↦ X) ⟶ X := f
          change ((Types.productIso.{0, v} (fun _ : I ↦ X)).hom ≫
            ↾fun x ↦ f' ((Types.productIso.{0, v} (fun _ : I ↦ X)).inv x)) = f'
          exact ConcreteCategory.hom_ext _ _ fun z ↦
            congrArg f' (ConcreteCategory.congr_hom
              (Types.productIso.{0, v} (fun _ : I ↦ X)).hom_inv_id z)
        right_inv := fun g ↦ by
          let g' : (I → X) → X := g
          funext x
          exact congrArg g' (ConcreteCategory.congr_hom
            (Types.productIso.{0, v} (fun _ : I ↦ X)).inv_hom_id x) })
    (by
      funext x
      simp only [Operad.ofMulticategoryEnd_unit, CartesianMulticat.id_eq,
        Operad.typeEnd_unit_apply]
      exact Types.productIso_inv_comp_π_apply (fun _ : PUnit ↦ X) PUnit.unit x)
    (fun {I I'} _ _ e f ↦ by
      let f' : (∏ᶜ fun _ : I ↦ X) ⟶ X := f
      funext x
      simp only [Operad.ofMulticategoryEnd_reindex, Operad.typeEnd_reindex_apply]
      change f' ((CartesianMulticat.piReindex (fun _ : I ↦ X) e)
          ((Types.productIso.{0, v} (fun _ : I' ↦ X)).inv x)) =
        f' ((Types.productIso.{0, v} (fun _ : I ↦ X)).inv (x ∘ e.symm))
      refine congrArg (fun z ↦ f' z) ?_
      apply (Types.productIso.{0, v} (fun _ : I ↦ X)).toEquiv.injective
      ext i
      obtain ⟨i', rfl⟩ := e.surjective i
      simp only [Iso.toEquiv_fun, Types.productIso_hom_comp_eval_apply]
      have h1 : (CartesianMulticat.piReindex (fun _ : I ↦ X) e ≫ Pi.π (fun _ : I ↦ X) (e i'))
          ((Types.productIso.{0, v} (fun _ : I' ↦ X)).inv x) =
          Pi.π (fun _ : I' ↦ X) i' ((Types.productIso.{0, v} (fun _ : I' ↦ X)).inv x) :=
        ConcreteCategory.congr_hom
          (CartesianMulticat.piReindex_π_apply (fun _ : I ↦ X) e i') _
      change (CartesianMulticat.piReindex (fun _ : I ↦ X) e ≫ Pi.π (fun _ : I ↦ X) (e i'))
          ((Types.productIso.{0, v} (fun _ : I' ↦ X)).inv x) = _
      rw [h1, Types.productIso_inv_comp_π_apply]
      simp)
    (fun {I} _ {J} _ θ φ ↦ by
      let θ' : (∏ᶜ fun _ : I ↦ X) ⟶ X := θ
      let φ' : ∀ i, (∏ᶜ fun _ : J i ↦ X) ⟶ X := φ
      funext x
      simp only [Operad.ofMulticategoryEnd_comp, Operad.typeEnd_comp_apply]
      change θ' ((Pi.lift fun i : I ↦
          Pi.lift (fun j : J i ↦ Pi.π (fun _ : Σ k, J k ↦ X) ⟨i, j⟩) ≫ φ' i)
          ((Types.productIso.{0, v} (fun _ : Σ k, J k ↦ X)).inv x)) =
        θ' ((Types.productIso.{0, v} (fun _ : I ↦ X)).inv fun i ↦
          φ' i ((Types.productIso.{0, v} (fun _ : J i ↦ X)).inv fun j ↦ x ⟨i, j⟩))
      refine congrArg (fun z ↦ θ' z) ?_
      apply (Types.productIso.{0, v} (fun _ : I ↦ X)).toEquiv.injective
      ext i
      simp only [Iso.toEquiv_fun, Types.productIso_hom_comp_eval_apply]
      have hi : ((Pi.lift fun i' : I ↦
          Pi.lift (fun j : J i' ↦ Pi.π (fun _ : Σ k, J k ↦ X) ⟨i', j⟩) ≫ φ' i') ≫
          Pi.π (fun _ : I ↦ X) i)
          ((Types.productIso.{0, v} (fun _ : Σ k, J k ↦ X)).inv x) =
          φ' i ((Pi.lift (fun j : J i ↦ Pi.π (fun _ : Σ k, J k ↦ X) ⟨i, j⟩))
            ((Types.productIso.{0, v} (fun _ : Σ k, J k ↦ X)).inv x)) := by
        rw [Pi.lift_comp_π]; rfl
      change ((Pi.lift fun i' : I ↦
          Pi.lift (fun j : J i' ↦ Pi.π (fun _ : Σ k, J k ↦ X) ⟨i', j⟩) ≫ φ' i') ≫
          Pi.π (fun _ : I ↦ X) i)
          ((Types.productIso.{0, v} (fun _ : Σ k, J k ↦ X)).inv x) = _
      rw [hi, Types.productIso_inv_comp_π_apply]
      refine congrArg (fun z ↦ φ' i z) ?_
      apply (Types.productIso.{0, v} (fun _ : J i ↦ X)).toEquiv.injective
      ext j
      simp only [Iso.toEquiv_fun, Types.productIso_hom_comp_eval_apply]
      have hj : (Pi.lift (fun j' : J i ↦ Pi.π (fun _ : Σ k, J k ↦ X) ⟨i, j'⟩) ≫
          Pi.π (fun _ : J i ↦ X) j)
          ((Types.productIso.{0, v} (fun _ : Σ k, J k ↦ X)).inv x) =
          Pi.π (fun _ : Σ k, J k ↦ X) ⟨i, j⟩
            ((Types.productIso.{0, v} (fun _ : Σ k, J k ↦ X)).inv x) := by
        rw [Pi.lift_comp_π]
      change (Pi.lift (fun j' : J i ↦ Pi.π (fun _ : Σ k, J k ↦ X) ⟨i, j'⟩) ≫
          Pi.π (fun _ : J i ↦ X) j)
          ((Types.productIso.{0, v} (fun _ : Σ k, J k ↦ X)).inv x) = _
      rw [hj, Types.productIso_inv_comp_π_apply, Types.productIso_inv_comp_π_apply])

/-- Forward component evaluation of `cartesianEndTypeIso X`. -/
@[simp]
lemma cartesianEndTypeIso_hom_app (X : Type v) {I : Type} [Finite I]
    (f : (Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat (Type v))).Op I) :
    (cartesianEndTypeIso X).hom.app f =
      fun x : I → X ↦
        let f' : (∏ᶜ fun _ : I ↦ X) ⟶ X := f
        f' ((Types.productIso.{0, v} (fun _ : I ↦ X)).inv x) := by
  rfl

private lemma cartesianEndTypeIso_hom_mem_iff (X : Type v) {I : Type} [Finite I]
    (f : (Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat (Type v))).Op I) :
    (cartesianEndTypeIso X).hom.app f ∈ (setLatinSuboperad X).carrier I ↔
      f ∈ (cartesianLatinSuboperad X).carrier I := by
  let f' : (∏ᶜ fun _ : I ↦ X) ⟶ X := f
  by_cases hne : Nonempty I
  · have h1 : (cartesianEndTypeIso X).hom.app f ∈ (setLatinSuboperad X).carrier I ↔
        IsLatinMap (fun x : I → X ↦ f' ((Types.productIso.{0, v} (fun _ : I ↦ X)).inv x)) := by
      rw [setLatinSuboperad_carrier_of_nonempty]
      let g : (I → X) → X := (cartesianEndTypeIso X).hom.app f
      have hg : g = fun x : I → X ↦ f' ((Types.productIso.{0, v} (fun _ : I ↦ X)).inv x) :=
        cartesianEndTypeIso_hom_app X f
      rw [show (cartesianEndTypeIso X).hom.app f ∈ latinMapSet X I ↔ IsLatinMap g from
        mem_latinMapSet_iff X g, hg]
    have h2 : f ∈ (cartesianLatinSuboperad X).carrier I ↔ IsCategoricalLatinOp X f' := by
      rw [cartesianLatinSuboperad_carrier_of_nonempty]
      rfl
    rw [h1, h2]
    exact (isCategoricalLatinOp_type_iff_isLatinMap X f').symm
  · have : IsEmpty I := not_nonempty_iff.mp hne
    rw [setLatinSuboperad_carrier_empty, cartesianLatinSuboperad_carrier_empty]
    simp only [Set.mem_empty_iff_false]

/-- On `Type v`, `(cartesianLatinSuboperad X).toOperad` is canonically isomorphic to
`(setLatinSuboperad X).toOperad`. -/
noncomputable def cartesianLatinSuboperadTypeIso (X : Type v) :
    (cartesianLatinSuboperad X).toOperad ≅ (setLatinSuboperad X).toOperad :=
  Operad.isoMk
    (fun {I} [_] ↦
      { toFun := fun f ↦
          ⟨(cartesianEndTypeIso X).hom.app f.1,
            (cartesianEndTypeIso_hom_mem_iff X f.1).mpr f.2⟩
        invFun := fun g ↦
          ⟨(cartesianEndTypeIso X).inv.app g.1,
            (cartesianEndTypeIso_hom_mem_iff X _).mp <| by
              have h : (cartesianEndTypeIso X).hom.app ((cartesianEndTypeIso X).inv.app g.1) =
                  g.1 :=
                congrArg (fun φ : Operad.typeEnd X ⟶ Operad.typeEnd X ↦ Operad.Hom.app φ g.1)
                  (cartesianEndTypeIso X).inv_hom_id
              rw [h]
              exact g.2⟩
        left_inv := fun f ↦ Subtype.ext <|
          congrArg (fun φ : Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat (Type v)) ⟶
              Operad.ofMulticategoryEnd (⟨X⟩ : CartesianMulticat (Type v)) ↦ Operad.Hom.app φ f.1)
            (cartesianEndTypeIso X).hom_inv_id
        right_inv := fun g ↦ Subtype.ext <|
          congrArg (fun φ : Operad.typeEnd X ⟶ Operad.typeEnd X ↦ Operad.Hom.app φ g.1)
            (cartesianEndTypeIso X).inv_hom_id })
    (Subtype.ext (cartesianEndTypeIso X).hom.map_unit)
    (fun e θ ↦ Subtype.ext ((cartesianEndTypeIso X).hom.map_reindex e θ.1))
    (fun θ φ ↦ Subtype.ext ((cartesianEndTypeIso X).hom.map_comp θ.1 fun i ↦ (φ i).1))

/-- Compatibility of `cartesianLatinSuboperadTypeIso X` with the canonical suboperad inclusions
and `cartesianEndTypeIso X`. -/
@[simp, grind =]
theorem cartesianLatinSuboperadTypeIso_hom_comp_subtype (X : Type v) :
    (cartesianLatinSuboperadTypeIso X).hom ≫ (setLatinSuboperad X).subtype =
      (cartesianLatinSuboperad X).subtype ≫ (cartesianEndTypeIso X).hom := by
  ext; rfl

end TypeSuboperadIso

/-! ### 3. Intended-domain non-vacuity and separation witnesses on `AddCommGrpCat.of ℤ` -/

section Witnesses

/-- Binary subtraction `(x, y) ↦ x - y` on `AddCommGrpCat.of ℤ`. -/
noncomputable def intSubHom :
    (∏ᶜ fun _ : Fin 2 ↦ AddCommGrpCat.of ℤ) ⟶ AddCommGrpCat.of ℤ :=
  Pi.π (fun _ : Fin 2 ↦ AddCommGrpCat.of ℤ) 0 - Pi.π (fun _ : Fin 2 ↦ AddCommGrpCat.of ℤ) 1

/-- Unfolding characterization of `intSubHom`. -/
lemma intSubHom_def :
    intSubHom =
      Pi.π (fun _ : Fin 2 ↦ AddCommGrpCat.of ℤ) 0 -
        Pi.π (fun _ : Fin 2 ↦ AddCommGrpCat.of ℤ) 1 := by rfl

/-- Binary subtraction on `AddCommGrpCat.of ℤ` belongs to
`(cartesianLatinSuboperad (AddCommGrpCat.of ℤ)).arity 2`. -/
theorem intSubHom_mem_cartesianLatinSuboperad :
    intSubHom ∈ (cartesianLatinSuboperad (AddCommGrpCat.of ℤ)).arity 2 := by
  let F : Fin 2 → AddCommGrpCat := fun _ ↦ AddCommGrpCat.of ℤ
  have hmem : intSubHom ∈ latinHomSet (AddCommGrpCat.of ℤ) 2 := by
    rw [isLatinHypercube_prodGraph_iff_forall_isIso_replaceSlot]
    refine ⟨by decide, fun s ↦ ?_⟩
    fin_cases s
    · let inv₀ : (∏ᶜ F) ⟶ ∏ᶜ F := Pi.lift ![Pi.π F 0 + Pi.π F 1, Pi.π F 1]
      refine ⟨⟨inv₀, ?_, ?_⟩⟩ <;> (apply Pi.hom_ext; intro j; fin_cases j <;>
        simp [inv₀, F, intSubHom_def, Preadditive.comp_add, Preadditive.comp_sub,
          replaceSlot_comp_π_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0)])
    · refine ⟨⟨replaceSlot (AddCommGrpCat.of ℤ) intSubHom 1, ?_, ?_⟩⟩ <;>
        (apply Pi.hom_ext; intro j; fin_cases j <;>
          simp [intSubHom_def, Preadditive.comp_sub,
            replaceSlot_comp_π_of_ne _ _ (by decide : (0 : Fin 2) ≠ 1)])
  rwa [cartesianLatinSuboperad_arity_pos (AddCommGrpCat.of ℤ) (by decide)]

/-- Slot-`0` vs slot-`1` partial compositions of `intSubHom` with itself are distinct. -/
theorem cartesianPartialCompFin_intSubHom_zero_ne_one :
    cartesianPartialCompFin (AddCommGrpCat.of ℤ) intSubHom 0 intSubHom ≠
      cartesianPartialCompFin (AddCommGrpCat.of ℤ) intSubHom 1 intSubHom := by
  intro heq
  let probe : AddCommGrpCat.of ℤ ⟶ ∏ᶜ fun _ : Fin 3 ↦ AddCommGrpCat.of ℤ :=
    Pi.lift ![0, 0, 𝟙 (AddCommGrpCat.of ℤ)]
  have hprobe := congrArg (fun φ ↦ (probe ≫ φ) (1 : ℤ)) heq
  have hlhs : probe ≫ cartesianPartialCompFin (AddCommGrpCat.of ℤ) intSubHom 0 intSubHom =
      -𝟙 (AddCommGrpCat.of ℤ) := by
    rw [cartesianPartialCompFin_def, intSubHom_def, Preadditive.comp_sub, Preadditive.comp_sub,
      graftProdHom_comp_π_self, graftProdHom_comp_π_of_gt _ 2 2 (by decide : (0 : Fin 2) < 1),
      Preadditive.comp_sub, Preadditive.comp_sub]
    simp [probe]
  have hrhs : probe ≫ cartesianPartialCompFin (AddCommGrpCat.of ℤ) intSubHom 1 intSubHom =
      𝟙 (AddCommGrpCat.of ℤ) := by
    rw [cartesianPartialCompFin_def, intSubHom_def, Preadditive.comp_sub, Preadditive.comp_sub,
      graftProdHom_comp_π_of_lt _ 2 2 (by decide : (0 : Fin 2) < 1),
      graftProdHom_comp_π_self, Preadditive.comp_sub, Preadditive.comp_sub]
    simp [probe]
  rw [hlhs, hrhs] at hprobe
  exact (by decide : (-1 : ℤ) ≠ 1) hprobe

end Witnesses

end Papers.arxiv_2402_19077
