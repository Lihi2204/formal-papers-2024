module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kerber and Florian Russold,
   "Graphcode: Learning from multiparameter persistent homology using graph neural networks",
   arXiv:2405.14302v1, https://arxiv.org/abs/2405.14302v1. Original paper copyright (c) 2024
   Michael Kerber and Florian Russold, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.IntervalModule
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.StdBasis

import PaperLib.RepresentationTheory.Quiver.OrientedPath
import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Uniqueness

/-!
# Graphcodes of General Two-Parameter Persistence Modules

Algebraic and categorical theory of graphcodes for `1`- and `2`-parameter persistence modules over
arbitrary commutative rings and `ZMod 2` under standard Lean axioms: half-open interval modules,
Gabriel and Krull–Remak–Schmidt barcode bases, unconditional Hom-space overlap classification,
morphism graphcodes, and two-parameter graphcode reconstruction.

## Main declarations
* `halfOpenIntervalSet`, `halfOpenIntervalModule`, `halfOpenIntervalModuleObjLinearEquiv`,
  `nonempty_halfOpenIntervalModule_iso_iff`.
* `ModuleBarcodeBasis`, `exists_moduleBarcodeBasis`, `ModuleBarcodeBasis.exists_equiv_bar_eq`,
  `persistenceDiagram`, `nonempty_iso_iff_persistenceDiagram_eq`, `ModuleBarcodeBasis.basisAt`,
  `ModuleBarcodeBasis.map_basisAt`.
* `IntervalsOverlap`, `overlapHom`, `subsingleton_hom_halfOpenIntervalModule_of_not_overlap`,
  `homHalfOpenIntervalOverlapLinearEquiv`, `homDirectSumLinearEquiv`, `morphismMatrix`,
  `reconstructMorphism_morphismMatrix`, `morphismMatrixLinearEquiv`.
* `MorphGraphcode`, `morphGraphcodeOf`, `reconstructMorphGraphcode_iso`, `graphcodeAdjMatrix`,
  `morphGraphcodeSimpleGraph`, `isBipartiteWith_morphGraphcodeSimpleGraph`,
  `reconstructMorphGraphcodeZMod2_iso`.
* `horizontalSlice`, `verticalSliceHom`, `TwoParamGraphcode`, `twoParamGraphcodeOf`,
  `reconstructTwoParamModule`, `reconstructTwoParamModule_iso`, `twoParamGraphcodeSimpleGraph`,
  `twoParamGraphcodeSimpleGraph_layer_dist`, `reconstructTwoParamFromSimpleGraph_iso`.

## Source correspondence
* `arXiv:2405.14302v1`, Appendix D (`\label{sec:theory_graphcodes}`, lines 910–972, 1030–1056,
  and 1088–1091).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2405_14302
open CategoryTheory CategoryTheory.Limits PaperLib PaperLib.CategoryTheory
universe u

local instance instHasFiniteBiproductsFinModuleCat (k : Type u) [Ring k] (n : ℕ) :
    HasFiniteBiproducts (Fin n ⥤ ModuleCat.{u} k) := HasFiniteBiproducts.of_hasFiniteProducts
local instance instHasFiniteBiproductsProdFinModuleCat (k : Type u) [Ring k] (m n : ℕ) :
    HasFiniteBiproducts (Fin m × Fin n ⥤ ModuleCat.{u} k) :=
  HasFiniteBiproducts.of_hasFiniteProducts
private lemma dite_pos {α : Sort*} {c : Prop} [inst : Decidable c] (hc : c) {t : c → α}
    {e : ¬ c → α} : dite c t e = t hc := by cases inst <;> [exact False.elim (‹¬ c› hc); rfl]
private lemma dite_neg {α : Sort*} {c : Prop} [inst : Decidable c] (hc : ¬ c) {t : c → α}
    {e : ¬ c → α} : dite c t e = e hc := by cases inst <;> [rfl; exact False.elim (hc ‹c›)]
private lemma ite_pos {α : Sort*} {c : Prop} [inst : Decidable c] (hc : c) {t e : α} :
    ite c t e = t := by cases inst with | isTrue _ => rfl | isFalse h => exact False.elim (h hc)
private lemma ite_neg {α : Sort*} {c : Prop} [inst : Decidable c] (hc : ¬ c) {t e : α} :
    ite c t e = e := by cases inst with | isTrue h => exact False.elim (hc h) | isFalse _ => rfl
private lemma fin_naturality_of_step {C : Type*} [Category* C] {m : ℕ} {F G : Fin m ⥤ C}
    (α : ∀ i : Fin m, F.obj i ⟶ G.obj i) (hstep : ∀ (i : Fin m) (hi : i.val + 1 < m),
      F.map (homOfLE (Nat.le_succ i.val : i ≤ ⟨i.val + 1, hi⟩)) ≫ α ⟨i.val + 1, hi⟩ =
        α i ≫ G.map (homOfLE (Nat.le_succ i.val)))
    {i j : Fin m} (f : i ⟶ j) : F.map f ≫ α j = α i ≫ G.map f := by
  have haux : ∀ (fuel : ℕ) {i j : Fin m} (f : i ⟶ j), j.val - i.val ≤ fuel →
      F.map f ≫ α j = α i ≫ G.map f := fun fuel ↦ by
    induction fuel with
    | zero =>
      intro i j f hf; obtain rfl : i = j := Fin.ext (by have : i.val ≤ j.val := leOfHom f; omega)
      rw [Subsingleton.elim f (𝟙 i), F.map_id, G.map_id, Category.id_comp, Category.comp_id]
    | succ fuel ih =>
      intro i j f hf; if hlt : i < j then
        have hi1 : i.val + 1 < m := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) j.isLt
        let f₁ : i ⟶ ⟨i.val + 1, hi1⟩ := homOfLE (Nat.le_succ i.val)
        let f₂ : ⟨i.val + 1, hi1⟩ ⟶ j := homOfLE (Nat.succ_le_of_lt hlt)
        rw [Subsingleton.elim f (f₁ ≫ f₂), F.map_comp, G.map_comp, Category.assoc,
          ih f₂ (by change j.val - (i.val + 1) ≤ fuel; have : i.val < j.val := hlt; omega),
          ← Category.assoc, hstep i hi1, Category.assoc]
      else
        obtain rfl : i = j := le_antisymm (leOfHom f) (not_lt.mp hlt)
        rw [Subsingleton.elim f (𝟙 i), F.map_id, G.map_id, Category.id_comp, Category.comp_id]
  exact haux (j.val - i.val) f le_rfl
private def stepChainFrom {C : Type*} [Category* C] {m : ℕ} (obj : Fin m → C)
    (step : ∀ (i : Fin m) (hi : i.val + 1 < m), obj i ⟶ obj ⟨i.val + 1, hi⟩)
    (j : Fin m) : ∀ (fuel : ℕ) (i : Fin m), i ≤ j → j.val - i.val ≤ fuel → (obj i ⟶ obj j)
  | 0, i, hij, _ => eqToHom (congrArg obj (Fin.ext (by have : i.val ≤ j.val := hij; omega)))
  | fuel + 1, i, hij, _ => if hlt : i < j then
      have hi1 : i.val + 1 < m := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) j.isLt
      step i hi1 ≫ stepChainFrom obj step j fuel ⟨i.val + 1, hi1⟩ (Nat.succ_le_of_lt hlt)
        (by change j.val - (i.val + 1) ≤ fuel; have : i.val < j.val := hlt; omega)
    else eqToHom (congrArg obj (le_antisymm hij (not_lt.mp hlt)))
private lemma stepChainFrom_irrel {C : Type*} [Category* C] {m : ℕ} (obj : Fin m → C)
    (step : ∀ (i : Fin m) (hi : i.val + 1 < m), obj i ⟶ obj ⟨i.val + 1, hi⟩) (j : Fin m) :
    ∀ (f₁ f₂ : ℕ) (i : Fin m) (hij : i ≤ j) (hf₁ : j.val - i.val ≤ f₁) (hf₂ : j.val - i.val ≤ f₂),
      stepChainFrom obj step j f₁ i hij hf₁ = stepChainFrom obj step j f₂ i hij hf₂
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, i, hij, _, _ | _ + 1, 0, i, hij, _, _ => by
    simp [stepChainFrom, show ¬ i < j by have : i.val ≤ j.val := hij; change ¬ i.val < j.val; omega]
  | f₁ + 1, f₂ + 1, i, _, _, _ => by
    dsimp [stepChainFrom]; split_ifs with hlt <;> [rw [stepChainFrom_irrel obj step j f₁ f₂]; rfl]
private lemma stepChainFrom_comp {C : Type*} [Category* C] {m : ℕ} (obj : Fin m → C)
    (step : ∀ (i : Fin m) (hi : i.val + 1 < m), obj i ⟶ obj ⟨i.val + 1, hi⟩) :
    ∀ (fuel : ℕ) {i j l : Fin m} (hij : i ≤ j) (hjl : j ≤ l) (hf₁ : j.val - i.val ≤ fuel)
      (hf₂ : l.val - j.val ≤ l.val - j.val) (hf₃ : l.val - i.val ≤ fuel + (l.val - j.val)),
      stepChainFrom obj step j fuel i hij hf₁ ≫ stepChainFrom obj step l (l.val - j.val) j hjl hf₂ =
        stepChainFrom obj step l (fuel + (l.val - j.val)) i (hij.trans hjl) hf₃
  | 0, i, j, l, hij, hjl, _, _, _ => by
    obtain rfl : i = j := Fin.ext (by have : i.val ≤ j.val := hij; omega)
    dsimp [stepChainFrom]; rw [Category.id_comp]; exact stepChainFrom_irrel obj step l _ _ i hjl _ _
  | fuel + 1, i, j, l, hij, hjl, _, _, hf₃ => by
    dsimp [stepChainFrom]; split_ifs with hlt
    · have hlt_il : i < l := hlt.trans_le hjl
      have hi1 : i.val + 1 < m := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) j.isLt
      have hrhs : stepChainFrom obj step l (fuel + 1 + (l.val - j.val)) i (hij.trans hjl) hf₃ =
          step i hi1 ≫ stepChainFrom obj step l (fuel + (l.val - j.val)) ⟨i.val + 1, hi1⟩
            (Nat.succ_le_of_lt hlt_il) (by
              change l.val - (i.val + 1) ≤ fuel + (l.val - j.val)
              have : i.val < j.val := hlt; have : j.val ≤ l.val := hjl; omega) := by
        rw [stepChainFrom_irrel obj step l _ ((fuel + (l.val - j.val)) + 1) i _ _ (by omega)]
        dsimp [stepChainFrom]; rw [dite_pos hlt_il]
      rw [Category.assoc, stepChainFrom_comp obj step fuel (Nat.succ_le_of_lt hlt) hjl _ _ _, hrhs]
    · obtain rfl : i = j := le_antisymm hij (not_lt.mp hlt)
      simpa using stepChainFrom_irrel obj step l _ _ i hjl _ _
private abbrev functorOfStepHoms {C : Type*} [Category* C] {m : ℕ} (obj : Fin m → C)
    (step : ∀ (i : Fin m) (hi : i.val + 1 < m), obj i ⟶ obj ⟨i.val + 1, hi⟩) : Fin m ⥤ C where
  obj := obj; map {i j} f := stepChainFrom obj step j (j.val - i.val) i (leOfHom f) le_rfl
  map_id _ := by simp [stepChainFrom]
  map_comp {_ j l} f g := ((stepChainFrom_comp obj step (j.val - _) (leOfHom f) (leOfHom g)
    le_rfl le_rfl (by omega)).trans (stepChainFrom_irrel obj step l _ _ _ _ _ _)).symm
private lemma functorOfStepHoms_step {C : Type*} [Category* C] {m : ℕ} (obj : Fin m → C)
    (step : ∀ (i : Fin m) (hi : i.val + 1 < m), obj i ⟶ obj ⟨i.val + 1, hi⟩)
    (i : Fin m) (hi : i.val + 1 < m) :
    (functorOfStepHoms obj step).map (homOfLE (Nat.le_succ i.val : i ≤ ⟨i.val + 1, hi⟩)) =
      step i hi := by
  dsimp [functorOfStepHoms]; rw [stepChainFrom_irrel obj step ⟨i.val + 1, hi⟩ _ 1 i _ _
    (by change (i.val + 1) - i.val ≤ 1; omega)]
  dsimp [stepChainFrom]; simp [show i < ⟨i.val + 1, hi⟩ from Nat.lt_succ_self i.val]
/-! ### 1. One-Parameter Persistence Modules and Half-Open Interval Modules -/
/-- The half-open discrete interval `[a, b)` inside `Fin n` for endpoints `a b : Fin (n + 1)`. -/
@[expose] def halfOpenIntervalSet {n : ℕ} (a b : Fin (n + 1)) : Set (Fin n) :=
  {i : Fin n | a ≤ i.castSucc ∧ i.castSucc < b}
@[simp, grind =] lemma mem_halfOpenIntervalSet_iff {n : ℕ} {a b : Fin (n + 1)} {i : Fin n} :
    i ∈ halfOpenIntervalSet a b ↔ a ≤ i.castSucc ∧ i.castSucc < b := Iff.rfl
/-- Every half-open interval `halfOpenIntervalSet a b` in `Fin n` is order-convex. -/
instance instOrdConnectedHalfOpenIntervalSet {n : ℕ} (a b : Fin (n + 1)) :
    (halfOpenIntervalSet a b).OrdConnected where
  out' _ hx _ hy _ hz := ⟨hx.1.trans (Fin.castSucc_le_castSucc_iff.mpr hz.1),
    (Fin.castSucc_le_castSucc_iff.mpr hz.2).trans_lt hy.2⟩
/-- Whenever `a < b` in `Fin (n + 1)`, `halfOpenIntervalSet a b` is poset-connected. -/
theorem isPosetConnected_halfOpenIntervalSet {n : ℕ} {a b : Fin (n + 1)} (hab : a < b) :
    PaperLib.Set.IsPosetConnected (halfOpenIntervalSet a b) := by
  let r : halfOpenIntervalSet a b → halfOpenIntervalSet a b → Prop := fun u v ↦ (u : Fin n) ≤ v
  refine Set.isPosetConnected_iff.2
    ⟨⟨⟨a.val, lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩, ⟨le_rfl, hab⟩⟩, fun x hx y hy ↦ ?_⟩
  exact (le_total x y).elim (Relation.EqvGen.rel (r := r) ⟨x, hx⟩ ⟨y, hy⟩)
    fun hyx ↦ (Relation.EqvGen.rel (r := r) ⟨y, hy⟩ ⟨x, hx⟩ hyx).symm
/-- The half-open interval persistence module `I_{[a, b)} : Fin n ⥤ ModuleCat.{u} k`. -/
noncomputable abbrev halfOpenIntervalModule (k : Type u) [Ring k] {n : ℕ} (a b : Fin (n + 1)) :
    Fin n ⥤ ModuleCat.{u} k := intervalModule k (halfOpenIntervalSet a b)
/-- Canonical `k`-linear equivalence `(halfOpenIntervalModule k a b).obj i ≃ₗ[k] k` on `[a, b)`. -/
@[expose] noncomputable def halfOpenIntervalModuleObjLinearEquiv (k : Type u) [Ring k] {n : ℕ}
    {a b : Fin (n + 1)} {i : Fin n} (hi : a ≤ i.castSucc ∧ i.castSucc < b) :
    (halfOpenIntervalModule k a b).obj i ≃ₗ[k] k :=
  intervalModuleObjLinearEquiv k (I := halfOpenIntervalSet a b) hi
private noncomputable abbrev hoMod (k : Type u) [Ring k] {n : ℕ} (a b : Fin (n + 1)) :=
  halfOpenIntervalModule k a b
private noncomputable abbrev hoEquiv (k : Type u) [Ring k] {n : ℕ} {a b : Fin (n + 1)} {i : Fin n}
    (hi : a ≤ i.castSucc ∧ i.castSucc < b) := halfOpenIntervalModuleObjLinearEquiv k hi
/-- Outside `[a, b)`, `(halfOpenIntervalModule k a b).obj i` is a zero object. -/
theorem isZero_halfOpenIntervalModule_obj_of_not_mem (k : Type u) [Ring k] {n : ℕ}
    {a b : Fin (n + 1)} {i : Fin n} (hi : ¬ (a ≤ i.castSucc ∧ i.castSucc < b)) :
    IsZero ((halfOpenIntervalModule k a b).obj i) :=
  isZero_intervalModule_obj_of_notMem k (I := halfOpenIntervalSet a b) hi
/-- When `¬ a < b`, `[a, b)` is empty and `halfOpenIntervalModule k a b` is a zero object. -/
theorem isZero_halfOpenIntervalModule_of_not_lt (k : Type u) [Ring k] {n : ℕ}
    {a b : Fin (n + 1)} (hab : ¬ a < b) : IsZero (halfOpenIntervalModule k a b) := by
  rw [IsZero.iff_id_eq_zero]; ext i : 2
  exact (isZero_halfOpenIntervalModule_obj_of_not_mem k
    fun ⟨h1, h2⟩ ↦ hab (h1.trans_lt h2)).eq_of_src _ _
@[simp, grind =] lemma halfOpenIntervalModule_map_coord (k : Type u) [Ring k] {n : ℕ}
    {a b : Fin (n + 1)} {i j : Fin n} (f : i ⟶ j) (hi : a ≤ i.castSucc ∧ i.castSucc < b)
    (hj : a ≤ j.castSucc ∧ j.castSucc < b) (x : (halfOpenIntervalModule k a b).obj i) :
    halfOpenIntervalModuleObjLinearEquiv k hj ((halfOpenIntervalModule k a b).map f x) =
      halfOpenIntervalModuleObjLinearEquiv k hi x :=
  intervalModuleObjLinearEquiv_map_apply k (I := halfOpenIntervalSet a b) f hi hj x
/-- In coordinates, the step map `i.castSucc ⟶ i.succ` acts as the identity inside `[a, b)`. -/
theorem halfOpenIntervalModule_step_map_eq_id_coord (k : Type u) [Ring k] {m : ℕ}
    {a b : Fin (m + 2)} {i : Fin m} (ha : a ≤ i.castSucc.castSucc) (hb : i.succ.castSucc < b)
    (x : (halfOpenIntervalModule k a b).obj i.castSucc) :
    halfOpenIntervalModuleObjLinearEquiv k
        ⟨ha.trans (Fin.castSucc_le_castSucc_iff.mpr i.castSucc_le_succ), hb⟩
      ((halfOpenIntervalModule k a b).map (homOfLE (Fin.castSucc_le_succ i)) x) =
      halfOpenIntervalModuleObjLinearEquiv k
        ⟨ha, lt_trans (Fin.castSucc_lt_castSucc_iff.mpr i.castSucc_lt_succ) hb⟩ x :=
  halfOpenIntervalModule_map_coord k (homOfLE (Fin.castSucc_le_succ i)) _ _ x
/-- The step transition `i.castSucc ⟶ i.succ` vanishes outside `[a, b)`. -/
theorem halfOpenIntervalModule_step_map_eq_zero (k : Type u) [Ring k] {m : ℕ}
    {a b : Fin (m + 2)} {i : Fin m} (h : ¬ (a ≤ i.castSucc.castSucc ∧ i.succ.castSucc < b)) :
    (halfOpenIntervalModule k a b).map (homOfLE (Fin.castSucc_le_succ i)) = 0 := by
  by_cases ha : a ≤ i.castSucc.castSucc
  · exact intervalModule_map_eq_zero_of_notMem_right k (I := halfOpenIntervalSet a b)
      (homOfLE (Fin.castSucc_le_succ i)) fun hmem ↦ h ⟨ha, hmem.2⟩
  · exact intervalModule_map_eq_zero_of_notMem_left k (I := halfOpenIntervalSet a b)
      (homOfLE (Fin.castSucc_le_succ i)) fun hmem ↦ ha hmem.1
/-- Nonempty half-open interval modules over a nontrivial ring are isomorphic iff equal. -/
@[simp] theorem nonempty_halfOpenIntervalModule_iso_iff (k : Type u) [Ring k] [Nontrivial k]
    {n : ℕ} {a₁ b₁ a₂ b₂ : Fin (n + 1)} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) :
    Nonempty (halfOpenIntervalModule k a₁ b₁ ≅ halfOpenIntervalModule k a₂ b₂) ↔
      a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨rfl, rfl⟩ ↦ ⟨Iso.refl _⟩⟩
  have hmem : ∀ {c₁ d₁ c₂ d₂ : Fin (n + 1)} (i : Fin n), (hoMod k c₁ d₁ ≅ hoMod k c₂ d₂) →
      c₁ ≤ i.castSucc → i.castSucc < d₁ → c₂ ≤ i.castSucc ∧ i.castSucc < d₂ := by
    intro c₁ d₁ c₂ d₂ i e' hci hid; by_contra hnot
    have hzk := ((isZero_halfOpenIntervalModule_obj_of_not_mem k hnot).of_iso (e'.app i)).of_iso
      (intervalModuleObjIso k (I := halfOpenIntervalSet c₁ d₁) ⟨hci, hid⟩).symm
    exact one_ne_zero (α := k) (congrArg (fun m : ModuleCat.of k k ⟶ ModuleCat.of k k ↦ m 1)
      ((IsZero.iff_id_eq_zero _).mp hzk))
  have hsub_n : ∀ {c d : Fin (n + 1)}, c < d → d.val - 1 < n := fun {c d} hcd ↦ by
    have := d.isLt; have : c.val < d.val := hcd; omega
  have ha₁ := hmem ⟨a₁.val, lt_of_lt_of_le h₁ (Nat.le_of_lt_succ b₁.isLt)⟩ e le_rfl h₁
  have ha₂ := hmem ⟨a₂.val, lt_of_lt_of_le h₂ (Nat.le_of_lt_succ b₂.isLt)⟩ e.symm le_rfl h₂
  have hj₁ : b₁.val - 1 < b₂.val := (hmem ⟨b₁.val - 1, hsub_n h₁⟩ e (Nat.le_sub_one_of_lt h₁)
    (Nat.sub_lt (Nat.zero_lt_of_lt h₁) Nat.one_pos)).2
  have hj₂ : b₂.val - 1 < b₁.val := (hmem ⟨b₂.val - 1, hsub_n h₂⟩ e.symm (Nat.le_sub_one_of_lt h₂)
    (Nat.sub_lt (Nat.zero_lt_of_lt h₂) Nat.one_pos)).2
  have : 0 < b₁.val := Nat.zero_lt_of_lt h₁; have : 0 < b₂.val := Nat.zero_lt_of_lt h₂
  exact ⟨le_antisymm ha₂.1 ha₁.1, Fin.ext (by omega)⟩
/-! ### 2. Gabriel and Krull–Remak–Schmidt Structure Theorem -/
/-- A barcode basis of a `1`-parameter persistence module `M : Fin n ⥤ ModuleCat.{u} k`. -/
@[ext] structure ModuleBarcodeBasis (k : Type u) [Ring k] {n : ℕ} (M : Fin n ⥤ ModuleCat.{u} k)
    where
  /-- Number of interval summands in the barcode basis. -/
  length : ℕ
  /-- Birth endpoint of each interval summand. -/
  birth : Fin length → Fin (n + 1)
  /-- Death endpoint of each interval summand. -/
  death : Fin length → Fin (n + 1)
  /-- Nonemptiness (`birth j < death j`) of every bar. -/
  birth_lt_death : ∀ j : Fin length, birth j < death j
  /-- Explicit isomorphism from `M` to the biproduct of half-open interval modules. -/
  iso : M ≅ ⨁ fun j : Fin length ↦ halfOpenIntervalModule k (birth j) (death j)
/-- The persistence diagram multiset associated to a `ModuleBarcodeBasis`. -/
@[expose] def ModuleBarcodeBasis.diagram {k : Type u} [Ring k] {n : ℕ}
    {M : Fin n ⥤ ModuleCat.{u} k} (μ : ModuleBarcodeBasis k M) :
    Multiset (Fin (n + 1) × Fin (n + 1)) := Finset.univ.val.map fun j ↦ (μ.birth j, μ.death j)
@[simp, grind =] lemma ModuleBarcodeBasis.card_diagram {k : Type u} [Ring k] {n : ℕ}
    {M : Fin n ⥤ ModuleCat.{u} k} (μ : ModuleBarcodeBasis k M) : μ.diagram.card = μ.length := by
  simp [ModuleBarcodeBasis.diagram]
private abbrev OPQ (N : ℕ) := TauCeti.OrientedPathQuiver N (fun _ ↦ true)
private noncomputable abbrev iRep (k : Type u) [CommRing k] {N : ℕ} (a b : OPQ N) :=
  TauCeti.OrientedPathQuiver.intervalRep k (fun _ : Fin N ↦ true) a b
private noncomputable abbrev iCoord (k : Type u) [CommRing k] {N : ℕ} (a b : OPQ N) :=
  TauCeti.OrientedPathQuiver.intervalRepCoord k (fun _ : Fin N ↦ true) a b
private abbrev finToOrientedPathFunctor (N : ℕ) : Fin (N + 1) ⥤ Paths (OPQ N) :=
  functorOfStepHoms (fun i ↦ (Paths.of _).obj ⟨i⟩) fun i hi ↦
    (TauCeti.OrientedPathQuiver.forwardArrow ⟨i.val, Nat.lt_of_succ_lt_succ hi⟩ rfl).toPath
private abbrev finToQuiverRepBack (k : Type u) [Ring k] (N : ℕ) :
    TauCeti.QuiverRep.{u, 0, 0, u} k (OPQ N) ⥤ (Fin (N + 1) ⥤ ModuleCat.{u} k) :=
  (Functor.whiskeringLeft _ _ (ModuleCat.{u} k)).obj (finToOrientedPathFunctor N)
private noncomputable def backRepLinearEquiv (k : Type u) [CommRing k] {N : ℕ}
    (a b : OPQ N) {i : Fin (N + 1)} (hmem : a ≤ ⟨i⟩ ∧ ⟨i⟩ ≤ b) :
    ((iRep k a b).obj ((Paths.of _).obj ⟨i⟩)) ≃ₗ[k] k where
  toFun := iCoord k a b ⟨i⟩
  map_add' := map_add _; map_smul' := map_smul _
  invFun g := g • TauCeti.OrientedPathQuiver.intervalRepGenerator k (fun _ ↦ true) a b ⟨i⟩
  left_inv :=
    TauCeti.OrientedPathQuiver.intervalRepCoord_smul_intervalRepGenerator k (fun _ ↦ true) a b ⟨i⟩
  right_inv g := by
    rw [map_smul, TauCeti.OrientedPathQuiver.intervalRepCoord_generator, ite_pos hmem,
      smul_eq_mul, mul_one]
private noncomputable def backCompIso (k : Type u) [CommRing k] {N : ℕ}
    (a b : OPQ N) (i : Fin (N + 1)) :
    ((iRep k a b).obj ((Paths.of _).obj ⟨i⟩)) ≅ (hoMod k a.val.castSucc b.val.succ).obj i :=
  if hmem : a ≤ ⟨i⟩ ∧ ⟨i⟩ ≤ b then
    ((backRepLinearEquiv k a b hmem).trans
      (hoEquiv k ⟨hmem.1, Nat.lt_succ_of_le hmem.2⟩).symm).toModuleIso
  else (TauCeti.OrientedPathQuiver.isZero_intervalRep_obj k (fun _ ↦ true) a b hmem).iso
    (isZero_halfOpenIntervalModule_obj_of_not_mem k fun h ↦ hmem ⟨h.1, Nat.le_of_lt_succ h.2⟩)
private noncomputable def backIntervalRepIso (k : Type u) [CommRing k] {N : ℕ} (a b : OPQ N) :
    (finToQuiverRepBack k N).obj (iRep k a b) ≅ hoMod k a.val.castSucc b.val.succ := by
  let rep := iRep k a b
  refine NatIso.ofComponents (backCompIso k a b) fun f ↦
    fin_naturality_of_step (F := (finToQuiverRepBack k N).obj rep)
      (G := hoMod k a.val.castSucc b.val.succ)
      (fun i ↦ (backCompIso k a b i).hom) (fun ⟨iv, hiv⟩ hi ↦ ?_) f
  let r : Fin N := ⟨iv, Nat.lt_of_succ_lt_succ hi⟩
  by_cases hjm : a.val.castSucc ≤ r.succ.castSucc ∧ r.succ.castSucc < b.val.succ
  · have hjm' : a ≤ ⟨r.succ⟩ ∧ ⟨r.succ⟩ ≤ b := ⟨hjm.1, Nat.le_of_lt_succ hjm.2⟩
    have hstep : (finToOrientedPathFunctor N).map (homOfLE (Nat.le_succ iv : r.castSucc ≤ r.succ)) =
        (TauCeti.OrientedPathQuiver.forwardArrow r rfl).toPath :=
      functorOfStepHoms_step _ _ r.castSucc hi
    have hc_succ : backCompIso k a b ⟨iv + 1, hi⟩ =
        ((backRepLinearEquiv k a b hjm').trans (hoEquiv k hjm).symm).toModuleIso := by
      unfold backCompIso; exact dite_pos hjm'
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply (hoEquiv k hjm).injective
    let fStep : (⟨iv, hiv⟩ : Fin (N + 1)) ⟶ ⟨iv + 1, hi⟩ := homOfLE (Nat.le_succ iv)
    have hrep : ((rep.map ((finToOrientedPathFunctor N).map fStep)).hom) x =
        ((rep.map (TauCeti.OrientedPathQuiver.forwardArrow r rfl).toPath).hom) x :=
      congrArg (fun p ↦ ((rep.map p).hom) x) hstep
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hc_succ]
    change hoEquiv k hjm ((hoEquiv k hjm).symm
      (iCoord k a b ⟨r.succ⟩ (((rep.map ((finToOrientedPathFunctor N).map fStep)).hom) x))) = _
    rw [LinearEquiv.apply_symm_apply, hrep,
      TauCeti.OrientedPathQuiver.intervalRepCoord_map_toPath, ite_pos hjm']
    by_cases him : a ≤ ⟨r.castSucc⟩ ∧ ⟨r.castSucc⟩ ≤ b
    · have him' : a.val.castSucc ≤ r.castSucc.castSucc ∧ r.castSucc.castSucc < b.val.succ :=
        ⟨him.1, Nat.lt_succ_of_le him.2⟩
      have hc_cast : backCompIso k a b ⟨iv, hiv⟩ =
          ((backRepLinearEquiv k a b him).trans (hoEquiv k him').symm).toModuleIso := by
        unfold backCompIso; exact dite_pos him
      rw [hc_cast]
      change _ = hoEquiv k hjm ((hoMod k a.val.castSucc b.val.succ).map (homOfLE (Nat.le_succ iv))
        ((hoEquiv k him').symm _))
      rw [halfOpenIntervalModule_map_coord k (homOfLE (Nat.le_succ iv)) him' hjm,
        LinearEquiv.apply_symm_apply]; rfl
    · have h0 : x = 0 := @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero
        (TauCeti.OrientedPathQuiver.isZero_intervalRep_obj k (fun _ ↦ true) a b him)) x 0
      rw [h0, map_zero, map_zero, map_zero, map_zero]
  · exact (isZero_halfOpenIntervalModule_obj_of_not_mem k hjm).eq_of_tgt _ _
/-- **Gabriel's existence theorem**: every pointwise finite-dimensional `1`-parameter persistence
module `M : Fin n ⥤ ModuleCat.{u} k` over a field `k` admits a `ModuleBarcodeBasis`. -/
theorem exists_moduleBarcodeBasis (k : Type u) [Field k] {n : ℕ}
    (M : Fin n ⥤ ModuleCat.{u} k) [hfd : ∀ i : Fin n, FiniteDimensional k (M.obj i)] :
    Nonempty (ModuleBarcodeBasis k M) := by
  cases n with
  | zero => exact ⟨⟨0, finZeroElim, finZeroElim, fun j ↦ j.elim0,
      NatIso.ofComponents (fun i ↦ i.elim0) fun {i} ↦ i.elim0⟩⟩
  | succ N =>
    let P : Prefunctor (OPQ N) (ModuleCat.{u} k) :=
      { obj := fun v ↦ M.obj v.val, map := fun | .forward r _ => M.map (homOfLE r.castSucc_le_succ)
                                               | .backward _ h => Bool.noConfusion h }
    let R : TauCeti.QuiverRep.{u, 0, 0, u} k (OPQ N) := Paths.lift P
    let eComp : ∀ i : Fin (N + 1), M.obj i ≅ ((finToQuiverRepBack k N).obj R).obj i :=
      fun i ↦ Iso.refl (M.obj i)
    let eUnit : M ≅ (finToQuiverRepBack k N).obj R :=
      NatIso.ofComponents eComp fun f ↦
        fin_naturality_of_step (F := M) (G := (finToQuiverRepBack k N).obj R)
          (fun i ↦ (eComp i).hom) (fun ⟨iv, hiv⟩ hi ↦ by
            let r : Fin N := ⟨iv, Nat.lt_of_succ_lt_succ hi⟩
            have hmap : ((finToQuiverRepBack k N).obj R).map (homOfLE r.castSucc_le_succ) =
                M.map (homOfLE r.castSucc_le_succ) :=
              (congrArg (Paths.lift P).map (functorOfStepHoms_step _ _ r.castSucc hi)).trans
                (Paths.lift_toPath P (TauCeti.OrientedPathQuiver.forwardArrow r rfl))
            exact (Category.comp_id _).trans (hmap.symm.trans (Category.id_comp _).symm)) f
    obtain ⟨len, a, b, hab, ⟨eR⟩⟩ := TauCeti.OrientedPathQuiver.exists_iso_biproduct_intervalRep R
      (TauCeti.isFinDim_iff.2 fun v ↦ hfd v.val)
    exact ⟨⟨len, fun j ↦ (a j).val.castSucc, fun j ↦ (b j).val.succ,
      fun j ↦ Nat.lt_succ_of_le (hab j), eUnit ≪≫ (finToQuiverRepBack k N).mapIso eR ≪≫
        (finToQuiverRepBack k N).mapBiproduct (fun j ↦ iRep k (a j) (b j)) ≪≫
        biproduct.mapIso (fun j ↦ backIntervalRepIso k (a j) (b j))⟩⟩
/-- **Krull–Remak–Schmidt uniqueness of barcode bases** over any local ring. -/
theorem ModuleBarcodeBasis.exists_equiv_bar_eq {k : Type u} [Ring k] [IsLocalRing k] {n : ℕ}
    {M : Fin n ⥤ ModuleCat.{u} k} (μ₁ μ₂ : ModuleBarcodeBasis k M) :
    ∃ σ : Fin μ₁.length ≃ Fin μ₂.length,
      ∀ j : Fin μ₁.length, μ₁.birth j = μ₂.birth (σ j) ∧ μ₁.death j = μ₂.death (σ j) := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_equiv_iso_of_biproduct_iso_of_isLocalRing
    (fun j ↦ hoMod k (μ₁.birth j) (μ₁.death j)) (fun j ↦ hoMod k (μ₂.birth j) (μ₂.death j))
    (fun j ↦ isLocalRing_end_intervalModule k
      (isPosetConnected_halfOpenIntervalSet (μ₁.birth_lt_death j)))
    (fun j ↦ isLocalRing_end_intervalModule k
      (isPosetConnected_halfOpenIntervalSet (μ₂.birth_lt_death j))) (μ₁.iso.symm ≪≫ μ₂.iso)
  exact ⟨σ, fun j ↦ (nonempty_halfOpenIntervalModule_iso_iff k
    (μ₁.birth_lt_death j) (μ₂.birth_lt_death (σ j))).mp (hσ j)⟩
/-- **Krull–Remak–Schmidt uniqueness of barcode bases over a division ring**. -/
theorem ModuleBarcodeBasis.exists_equiv_bar_eq_of_divisionRing {k : Type u} [DivisionRing k]
    {n : ℕ} {M : Fin n ⥤ ModuleCat.{u} k} (μ₁ μ₂ : ModuleBarcodeBasis k M) :
    ∃ σ : Fin μ₁.length ≃ Fin μ₂.length,
      ∀ j : Fin μ₁.length, μ₁.birth j = μ₂.birth (σ j) ∧ μ₁.death j = μ₂.death (σ j) := by
  have : IsLocalRing k := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ by
    classical exact if ha : a = 0 then Or.inr (by simp [ha]) else Or.inl (IsUnit.mk0 a ha)
  exact μ₁.exists_equiv_bar_eq μ₂
/-- Isomorphic persistence modules over a local ring have identical persistence diagrams. -/
theorem ModuleBarcodeBasis.diagram_eq_of_iso {k : Type u} [Ring k] [IsLocalRing k] {n : ℕ}
    {M N : Fin n ⥤ ModuleCat.{u} k} (μ : ModuleBarcodeBasis k M) (ν : ModuleBarcodeBasis k N)
    (e : M ≅ N) : μ.diagram = ν.diagram := by
  let μ' : ModuleBarcodeBasis k M := ⟨ν.length, ν.birth, ν.death, ν.birth_lt_death, e ≪≫ ν.iso⟩
  obtain ⟨σ, hσ⟩ := μ.exists_equiv_bar_eq μ'
  have hu : Finset.univ.val.map σ = Finset.univ.val := congrArg Finset.val (Finset.map_univ_equiv σ)
  change μ.diagram = μ'.diagram; dsimp [ModuleBarcodeBasis.diagram]
  conv_rhs => rw [← hu, Multiset.map_map]
  exact congrArg (Multiset.map · Finset.univ.val) (funext fun j ↦ Prod.ext (hσ j).1 (hσ j).2)
/-- Canonical persistence diagram multiset of a pointwise finite-dimensional module over `k`. -/
noncomputable def persistenceDiagram (k : Type u) [Field k] {n : ℕ}
    (M : Fin n ⥤ ModuleCat.{u} k) [∀ i : Fin n, FiniteDimensional k (M.obj i)] :
    Multiset (Fin (n + 1) × Fin (n + 1)) := (exists_moduleBarcodeBasis k M).some.diagram
/-- Every barcode basis of `M` computes `persistenceDiagram k M`. -/
@[simp, grind =] theorem ModuleBarcodeBasis.diagram_eq_persistenceDiagram {k : Type u} [Field k]
    {n : ℕ} {M : Fin n ⥤ ModuleCat.{u} k} [∀ i : Fin n, FiniteDimensional k (M.obj i)]
    (μ : ModuleBarcodeBasis k M) : μ.diagram = persistenceDiagram k M :=
  μ.diagram_eq_of_iso (exists_moduleBarcodeBasis k M).some (Iso.refl M)
private lemma exists_equiv_of_map_univ_eq {α β γ : Type*} [Fintype α] [Fintype β]
    {f : α → γ} {g : β → γ} (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ σ : α ≃ β, ∀ a, f a = g (σ a) := by
  classical
  have hcard : ∀ c : γ, Fintype.card {a : α // f a = c} = Fintype.card {b : β // g b = c} := by
    intro c; have hc := congrArg (Multiset.count c) h; simp only [Multiset.count_map] at hc
    rw [Fintype.card_subtype, Fintype.card_subtype]; simp only [Finset.card_def, Finset.filter_val]
    simpa only [eq_comm] using hc
  let hfib : ∀ c : γ, {a : α // f a = c} ≃ {b : β // g b = c} :=
    fun c ↦ Fintype.equivOfCardEq (hcard c)
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight hfib).trans (Equiv.sigmaFiberEquiv g)),
    fun a ↦ ((hfib (f a) ⟨a, rfl⟩).2).symm⟩
/-- **Persistence diagrams are complete isomorphism invariants** over any field `k`. -/
theorem nonempty_iso_iff_persistenceDiagram_eq (k : Type u) [Field k] {n : ℕ}
    (M N : Fin n ⥤ ModuleCat.{u} k) [∀ i : Fin n, FiniteDimensional k (M.obj i)]
    [∀ i : Fin n, FiniteDimensional k (N.obj i)] :
    Nonempty (M ≅ N) ↔ persistenceDiagram k M = persistenceDiagram k N := by
  refine ⟨fun ⟨e⟩ ↦ (exists_moduleBarcodeBasis k M).some.diagram_eq_of_iso
    (exists_moduleBarcodeBasis k N).some e, fun hdiag ↦ ?_⟩
  let μ := (exists_moduleBarcodeBasis k M).some; let ν := (exists_moduleBarcodeBasis k N).some
  obtain ⟨σ, hσ⟩ := exists_equiv_of_map_univ_eq (f := fun j ↦ (μ.birth j, μ.death j))
    (g := fun j ↦ (ν.birth j, ν.death j)) hdiag
  exact ⟨μ.iso ≪≫ biproduct.whiskerEquiv σ (fun j ↦ eqToIso (by
    have hj := Prod.mk.inj (hσ j); rw [hj.1, hj.2])) ≪≫ ν.iso.symm⟩
/-- Subtype of bars in a barcode basis `μ` that are alive at index `i : Fin n`. -/
abbrev ModuleBarcodeBasis.AliveIndex {k : Type u} [Ring k] {n : ℕ}
    {M : Fin n ⥤ ModuleCat.{u} k} (μ : ModuleBarcodeBasis k M) (i : Fin n) : Type :=
  {j : Fin μ.length // μ.birth j ≤ i.castSucc ∧ i.castSucc < μ.death j}
/-- Finiteness of `ModuleBarcodeBasis.AliveIndex`. -/
instance instFintypeAliveIndex {k : Type u} [Ring k] {n : ℕ} {M : Fin n ⥤ ModuleCat.{u} k}
    (μ : ModuleBarcodeBasis k M) (i : Fin n) : Fintype (μ.AliveIndex i) :=
  inferInstanceAs (Fintype {j : Fin μ.length // μ.birth j ≤ i.castSucc ∧ i.castSucc < μ.death j})
/-- Decidable equality on `ModuleBarcodeBasis.AliveIndex`. -/
instance instDecidableEqAliveIndex {k : Type u} [Ring k] {n : ℕ} {M : Fin n ⥤ ModuleCat.{u} k}
    (μ : ModuleBarcodeBasis k M) (i : Fin n) : DecidableEq (μ.AliveIndex i) :=
  inferInstanceAs
    (DecidableEq {j : Fin μ.length // μ.birth j ≤ i.castSucc ∧ i.castSucc < μ.death j})
private noncomputable def evalBiprodPiEquiv {k : Type u} [Ring k] {n : ℕ}
    {M : Fin n ⥤ ModuleCat.{u} k} (μ : ModuleBarcodeBasis k M) (i : Fin n) :
    M.obj i ≃ₗ[k] (μ.AliveIndex i → k) := by
  let E := (evaluation (Fin n) (ModuleCat.{u} k)).obj i
  let f : Fin μ.length → Fin n ⥤ ModuleCat.{u} k := fun j ↦ hoMod k (μ.birth j) (μ.death j)
  refine (E.mapIso μ.iso ≪≫ E.mapBiproduct f ≪≫
    ModuleCat.biproductIsoPi (fun j ↦ (f j).obj i)).toLinearEquiv ≪≫ₗ
    { toFun := fun g j ↦ hoEquiv k j.2 (g j.1)
      map_add' := fun g₁ g₂ ↦ by ext j; exact map_add (hoEquiv k j.2) (g₁ j.1) (g₂ j.1)
      map_smul' := fun r g ↦ by ext j; exact map_smul (hoEquiv k j.2) r (g j.1)
      invFun := fun v j ↦ if hj : μ.birth j ≤ i.castSucc ∧ i.castSucc < μ.death j then
          (hoEquiv k hj).symm (v ⟨j, hj⟩) else 0
      left_inv := fun g ↦ by
        funext j; dsimp only; by_cases hj : μ.birth j ≤ i.castSucc ∧ i.castSucc < μ.death j
        · rw [dite_pos hj]; exact (hoEquiv k hj).symm_apply_apply (g j)
        · rw [dite_neg hj]; exact @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero
            (isZero_halfOpenIntervalModule_obj_of_not_mem k hj)) _ _
      right_inv := fun v ↦ by
        funext ⟨j, hj⟩; dsimp only; rw [dite_pos hj]; exact (hoEquiv k hj).apply_symm_apply _ }
/-- **Simultaneous basis diagonalization**: `k`-basis of `M.obj i` indexed by `μ.AliveIndex i`. -/
noncomputable def ModuleBarcodeBasis.basisAt {k : Type u} [Ring k] {n : ℕ}
    {M : Fin n ⥤ ModuleCat.{u} k} (μ : ModuleBarcodeBasis k M) (i : Fin n) :
    Module.Basis (μ.AliveIndex i) k (M.obj i) :=
  (Pi.basisFun k (μ.AliveIndex i)).map (evalBiprodPiEquiv μ i).symm
/-- Transition maps send `μ.basisAt i₁ j` either to `μ.basisAt i₂ ⟨j.1, hj₂⟩` or to `0`. -/
theorem ModuleBarcodeBasis.map_basisAt {k : Type u} [Ring k] {n : ℕ}
    {M : Fin n ⥤ ModuleCat.{u} k} (μ : ModuleBarcodeBasis k M) {i₁ i₂ : Fin n}
    (hij : i₁ ≤ i₂) (j : μ.AliveIndex i₁) :
    M.map (homOfLE hij) (μ.basisAt i₁ j) =
      if hj₂ : μ.birth j.1 ≤ i₂.castSucc ∧ i₂.castSucc < μ.death j.1 then
        μ.basisAt i₂ ⟨j.1, hj₂⟩ else 0 := by
  apply (evalBiprodPiEquiv μ i₂).injective
  let f : Fin μ.length → Fin n ⥤ ModuleCat.{u} k := fun t ↦ hoMod k (μ.birth t) (μ.death t)
  have hcomm : ∀ (i : Fin n) (x : M.obj i) (a : μ.AliveIndex i), evalBiprodPiEquiv μ i x a =
      hoEquiv k a.2 ((μ.iso.hom.app i ≫ (biproduct.π f a.1).app i) x) := by
    intro i x a; let E := (evaluation (Fin n) (ModuleCat.{u} k)).obj i
    have h2 := congrArg (fun m ↦ (ModuleCat.biproductIsoPi (fun t ↦ (f t).obj i)).hom ≫ m)
      (ModuleCat.biproductIsoPi_inv_comp_π (fun t ↦ (f t).obj i) a.1)
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at h2
    have hπ : (E.mapBiproduct f).hom ≫ (ModuleCat.biproductIsoPi (fun t ↦ (f t).obj i)).hom ≫
        ModuleCat.ofHom (LinearMap.proj a.1) = (biproduct.π f a.1).app i := by
      rw [← h2, Functor.mapBiproduct_hom]; exact biproduct.lift_π _ _
    exact congrArg (fun m : M.obj i ⟶ (f a.1).obj i ↦ hoEquiv k a.2 (m x))
      (congrArg (fun m ↦ μ.iso.hom.app i ≫ m) hπ)
  have hbasis : ∀ (i : Fin n) (a b : μ.AliveIndex i),
      evalBiprodPiEquiv μ i (μ.basisAt i a) b = if a = b then 1 else 0 := fun i a b ↦ by
    dsimp [ModuleBarcodeBasis.basisAt]; rw [LinearEquiv.apply_symm_apply]
    simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
  funext b
  have hnat_b : (μ.iso.hom.app i₁ ≫ (biproduct.π f b.1).app i₁) ≫ (f b.1).map (homOfLE hij) =
      M.map (homOfLE hij) ≫ μ.iso.hom.app i₂ ≫ (biproduct.π f b.1).app i₂ := by
    have hnat1 := (reassoc_of% (μ.iso.hom.naturality (homOfLE hij))) ((biproduct.π f b.1).app i₂)
    rw [Category.assoc, ← (biproduct.π f b.1).naturality (homOfLE hij), ← hnat1]
  rw [hcomm i₂ _ b, ← ModuleCat.comp_apply (M.map (homOfLE hij)),
    ← congrArg (fun m ↦ hoEquiv k b.2 (m (μ.basisAt i₁ j))) hnat_b]
  by_cases hb1 : μ.birth b.1 ≤ i₁.castSucc ∧ i₁.castSucc < μ.death b.1
  · rw [ModuleCat.comp_apply, halfOpenIntervalModule_map_coord k (homOfLE hij) hb1 b.2,
      ← hcomm i₁ (μ.basisAt i₁ j) ⟨b.1, hb1⟩, hbasis i₁ j ⟨b.1, hb1⟩]
    by_cases hj₂ : μ.birth j.1 ≤ i₂.castSucc ∧ i₂.castSucc < μ.death j.1
    · rw [dite_pos hj₂, hbasis i₂ ⟨j.1, hj₂⟩ b]; simp [Subtype.ext_iff]
    · rw [dite_neg hj₂, map_zero]
      simp [show j ≠ ⟨b.1, hb1⟩ from fun h ↦ hj₂ (congrArg Subtype.val h ▸ b.2)]
  · have h0 : (μ.iso.hom.app i₁ ≫ (biproduct.π f b.1).app i₁) (μ.basisAt i₁ j) = 0 :=
      @Subsingleton.elim _ (ModuleCat.subsingleton_of_isZero
        (isZero_halfOpenIntervalModule_obj_of_not_mem k hb1)) _ _
    rw [ModuleCat.comp_apply, h0, map_zero, map_zero]
    by_cases hj₂ : μ.birth j.1 ≤ i₂.castSucc ∧ i₂.castSucc < μ.death j.1
    · rw [dite_pos hj₂, hbasis i₂ ⟨j.1, hj₂⟩ b]
      simp [show (⟨j.1, hj₂⟩ : μ.AliveIndex i₂) ≠ b from fun h ↦ hb1 (congrArg Subtype.val h ▸ j.2)]
    · rw [dite_neg hj₂, map_zero]; rfl
/-! ### 3. Unconditional Hom-Space Overlap Formula and Matrix Representation -/
/-- Overlap predicate `c ≤ a ∧ a < d ∧ d ≤ b` governing nonzero interval-module morphisms. -/
@[expose] def IntervalsOverlap {n : ℕ} (a b c d : Fin (n + 1)) : Prop := c ≤ a ∧ a < d ∧ d ≤ b
@[simp, grind =] lemma intervalsOverlap_iff {n : ℕ} {a b c d : Fin (n + 1)} :
    IntervalsOverlap a b c d ↔ c ≤ a ∧ a < d ∧ d ≤ b := Iff.rfl
/-- Decidability of `IntervalsOverlap` on `Fin (n + 1)`. -/
instance instDecidableIntervalsOverlap {n : ℕ} (a b c d : Fin (n + 1)) :
    Decidable (IntervalsOverlap a b c d) := inferInstanceAs (Decidable (c ≤ a ∧ a < d ∧ d ≤ b))
private noncomputable def overlapHomApp (k : Type u) [CommRing k] {n : ℕ}
    {a b c d : Fin (n + 1)} (lam : k) (i : Fin n) : (hoMod k a b).obj i ⟶ (hoMod k c d).obj i :=
  if hi_ab : a ≤ i.castSucc ∧ i.castSucc < b then
    if hi_cd : c ≤ i.castSucc ∧ i.castSucc < d then
      (hoEquiv k hi_ab).toModuleIso.hom ≫ ModuleCat.ofHom (LinearMap.lsmul k k lam) ≫
        (hoEquiv k hi_cd).toModuleIso.inv
    else 0 else 0
private lemma overlapHomApp_of_mem (k : Type u) [CommRing k] {n : ℕ} {a b c d : Fin (n + 1)}
    (lam : k) {i : Fin n} (hi_ab : a ≤ i.castSucc ∧ i.castSucc < b)
    (hi_cd : c ≤ i.castSucc ∧ i.castSucc < d) : overlapHomApp k lam i =
      (hoEquiv k hi_ab).toModuleIso.hom ≫ ModuleCat.ofHom (LinearMap.lsmul k k lam) ≫
        (hoEquiv k hi_cd).toModuleIso.inv := by
  unfold overlapHomApp; rw [dite_pos hi_ab, dite_pos hi_cd]
/-- Canonical morphism `halfOpenIntervalModule k a b ⟶ halfOpenIntervalModule k c d` scaled by
`lam : k` when `IntervalsOverlap a b c d` holds. -/
noncomputable def overlapHom (k : Type u) [CommRing k] {n : ℕ} {a b c d : Fin (n + 1)}
    (hov : IntervalsOverlap a b c d) (lam : k) :
    halfOpenIntervalModule k a b ⟶ halfOpenIntervalModule k c d where
  app := overlapHomApp k lam
  naturality {i j} f := by
    by_cases hi_ab : a ≤ i.castSucc ∧ i.castSucc < b
    · by_cases hj_cd : c ≤ j.castSucc ∧ j.castSucc < d
      · have hij : i.castSucc ≤ j.castSucc := Fin.castSucc_le_castSucc_iff.mpr (leOfHom f)
        have hi_cd : c ≤ i.castSucc ∧ i.castSucc < d := ⟨hov.1.trans hi_ab.1, hij.trans_lt hj_cd.2⟩
        have hj_ab : a ≤ j.castSucc ∧ j.castSucc < b :=
          ⟨hi_ab.1.trans hij, hj_cd.2.trans_le hov.2.2⟩
        rw [overlapHomApp_of_mem k lam hj_ab hj_cd, overlapHomApp_of_mem k lam hi_ab hi_cd]
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply (hoEquiv k hj_cd).injective
        change hoEquiv k hj_cd ((hoEquiv k hj_cd).symm
            (lam • hoEquiv k hj_ab ((hoMod k a b).map f x))) =
          hoEquiv k hj_cd ((hoMod k c d).map f ((hoEquiv k hi_cd).symm (lam • hoEquiv k hi_ab x)))
        rw [LinearEquiv.apply_symm_apply, halfOpenIntervalModule_map_coord k f hi_cd hj_cd,
          LinearEquiv.apply_symm_apply, halfOpenIntervalModule_map_coord k f hi_ab hj_ab]
      · exact (isZero_halfOpenIntervalModule_obj_of_not_mem k hj_cd).eq_of_tgt _ _
    · exact (isZero_halfOpenIntervalModule_obj_of_not_mem k hi_ab).eq_of_src _ _
@[simp, grind =] lemma overlapHom_app_coord (k : Type u) [CommRing k] {n : ℕ}
    {a b c d : Fin (n + 1)} (hov : IntervalsOverlap a b c d) (lam : k) {i : Fin n}
    (hi_ab : a ≤ i.castSucc ∧ i.castSucc < b) (hi_cd : c ≤ i.castSucc ∧ i.castSucc < d)
    (x : (halfOpenIntervalModule k a b).obj i) :
    halfOpenIntervalModuleObjLinearEquiv k hi_cd ((overlapHom k hov lam).app i x) =
      lam * halfOpenIntervalModuleObjLinearEquiv k hi_ab x := by
  have happ : (overlapHom k hov lam).app i = overlapHomApp k lam i := rfl
  rw [happ, overlapHomApp_of_mem k lam hi_ab hi_cd]
  change hoEquiv k hi_cd ((hoEquiv k hi_cd).symm (lam • hoEquiv k hi_ab x)) = _
  rw [LinearEquiv.apply_symm_apply, smul_eq_mul]
@[simp] private lemma overlapHom_zero (k : Type u) [CommRing k] {n : ℕ} {a b c d : Fin (n + 1)}
    (hov : IntervalsOverlap a b c d) : overlapHom k hov 0 = 0 := by
  apply NatTrans.ext; funext i; rw [NatTrans.app_zero]; change overlapHomApp k 0 i = 0
  unfold overlapHomApp; by_cases hi_ab : a ≤ i.castSucc ∧ i.castSucc < b
  · by_cases hi_cd : c ≤ i.castSucc ∧ i.castSucc < d
    · rw [dite_pos hi_ab, dite_pos hi_cd, map_zero (LinearMap.lsmul k k), ModuleCat.ofHom_zero,
        Limits.zero_comp, Limits.comp_zero]
    · rw [dite_pos hi_ab, dite_neg hi_cd]
  · rw [dite_neg hi_ab]
private lemma hoMod_map_symm (k : Type u) [Ring k] {n : ℕ} {a b : Fin (n + 1)} {i j : Fin n}
    (hij : i ≤ j) (hi : a ≤ i.castSucc ∧ i.castSucc < b) (hj : a ≤ j.castSucc ∧ j.castSucc < b)
    (r : k) : (hoMod k a b).map (homOfLE hij) ((hoEquiv k hi).symm r) = (hoEquiv k hj).symm r := by
  apply (hoEquiv k hj).injective
  rw [halfOpenIntervalModule_map_coord k (homOfLE hij) hi hj]; simp
private lemma halfOpenIntervalModule_hom_eq_zero_of_lt_not_mem (k : Type u) [Ring k] {n : ℕ}
    {a b c d : Fin (n + 1)} (φ : hoMod k a b ⟶ hoMod k c d)
    (hnot : ¬ IntervalsOverlap a b c d) (hab : a < b) : φ = 0 := by
  apply NatTrans.ext; funext i; by_cases hi_ab : a ≤ i.castSucc ∧ i.castSucc < b
  · by_cases hi_cd : c ≤ i.castSucc ∧ i.castSucc < d
    · rw [NatTrans.app_zero]; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      change φ.app i x = 0; rcases lt_or_ge a c with hac | hca
      · let i₀ : Fin n := ⟨a.val, lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
        have hi₀_ncd : ¬ (c ≤ i₀.castSucc ∧ i₀.castSucc < d) := fun h ↦ not_le_of_gt hac h.1
        have hi₀_le_i : i₀ ≤ i := hi_ab.1
        let y := (hoEquiv k (⟨le_rfl, hab⟩ : a ≤ i₀.castSucc ∧ i₀.castSucc < b)).symm
          (hoEquiv k hi_ab x)
        have hnat := congrArg (fun m ↦ m y) (φ.naturality (homOfLE hi₀_le_i))
        have h0_src : φ.app i₀ y = 0 := by
          rw [(isZero_halfOpenIntervalModule_obj_of_not_mem k hi₀_ncd).eq_of_tgt (φ.app i₀) 0]; rfl
        rw [ModuleCat.comp_apply, ModuleCat.comp_apply, h0_src, map_zero,
          hoMod_map_symm k hi₀_le_i _ hi_ab, LinearEquiv.symm_apply_apply] at hnat
        exact hnat
      · have hbd : b < d := by
          by_contra hdb; exact hnot ⟨hca, hi_ab.1.trans_lt hi_cd.2, le_of_not_gt hdb⟩
        let j₀ : Fin n := ⟨b.val, lt_of_lt_of_le hbd (Nat.le_of_lt_succ d.isLt)⟩
        have hj₀_nab : ¬ (a ≤ j₀.castSucc ∧ j₀.castSucc < b) := fun h ↦ lt_irrefl b.val h.2
        have hi_le_j₀ : i ≤ j₀ := Nat.le_of_lt hi_ab.2
        have hnat := congrArg (fun m ↦ m x) (φ.naturality (homOfLE hi_le_j₀))
        have h0_lhs : (hoMod k a b).map (homOfLE hi_le_j₀) x = 0 := by
          rw [intervalModule_map_eq_zero_of_notMem_right k (homOfLE hi_le_j₀) hj₀_nab]; rfl
        rw [ModuleCat.comp_apply, ModuleCat.comp_apply, h0_lhs, map_zero] at hnat
        apply (hoEquiv k hi_cd).injective
        rw [← halfOpenIntervalModule_map_coord k (homOfLE hi_le_j₀) hi_cd ⟨hca.trans hab.le, hbd⟩,
          ← hnat, map_zero, map_zero]
    · exact (isZero_halfOpenIntervalModule_obj_of_not_mem k hi_cd).eq_of_tgt _ _
  · exact (isZero_halfOpenIntervalModule_obj_of_not_mem k hi_ab).eq_of_src _ _
/-- **Unconditional non-overlap vanishing**: whenever `¬ IntervalsOverlap a b c d`, the morphism
space `halfOpenIntervalModule k a b ⟶ halfOpenIntervalModule k c d` is a subsingleton. -/
theorem subsingleton_hom_halfOpenIntervalModule_of_not_overlap (k : Type u) [Ring k] {n : ℕ}
    {a b c d : Fin (n + 1)} (hnot : ¬ IntervalsOverlap a b c d) :
    Subsingleton (halfOpenIntervalModule k a b ⟶ halfOpenIntervalModule k c d) := by
  by_cases hab : a < b
  · exact ⟨fun φ ψ ↦ (halfOpenIntervalModule_hom_eq_zero_of_lt_not_mem k φ hnot hab).trans
      (halfOpenIntervalModule_hom_eq_zero_of_lt_not_mem k ψ hnot hab).symm⟩
  · exact ⟨(isZero_halfOpenIntervalModule_of_not_lt k hab).eq_of_src⟩
private lemma overlapHom_scalar_eq {k : Type u} [CommRing k] {n : ℕ} {a b c d : Fin (n + 1)}
    (hov : IntervalsOverlap a b c d) (φ : hoMod k a b ⟶ hoMod k c d)
    (i₀ : Fin n) (hi₀_ab : a ≤ i₀.castSucc ∧ i₀.castSucc < b)
    (hi₀_cd : c ≤ i₀.castSucc ∧ i₀.castSucc < d) (hi₀_min : ∀ i : Fin n, a ≤ i.castSucc → i₀ ≤ i) :
    φ = overlapHom k hov (hoEquiv k hi₀_cd (φ.app i₀ ((hoEquiv k hi₀_ab).symm 1))) := by
  apply NatTrans.ext; funext i; by_cases hi_ab : a ≤ i.castSucc ∧ i.castSucc < b
  · by_cases hi_cd : c ≤ i.castSucc ∧ i.castSucc < d
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply (hoEquiv k hi_cd).injective
      rw [overlapHom_app_coord k hov _ hi_ab hi_cd]
      have hi₀_le_i : i₀ ≤ i := hi₀_min i hi_ab.1
      have hnat := congrArg (fun m ↦ hoEquiv k hi_cd (m ((hoEquiv k hi₀_ab).symm 1)))
        (φ.naturality (homOfLE hi₀_le_i))
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hoMod_map_symm k hi₀_le_i hi₀_ab hi_ab 1,
        halfOpenIntervalModule_map_coord k (homOfLE hi₀_le_i) hi₀_cd hi_cd] at hnat
      have hx : x = (hoEquiv k hi_ab x) • (hoEquiv k hi_ab).symm 1 := by
        apply (hoEquiv k hi_ab).injective; simp
      have h1 := congrArg (fun z ↦ hoEquiv k hi_cd (φ.app i z)) hx
      rw [map_smul, map_smul, hnat, smul_eq_mul, mul_comm] at h1; exact h1
    · exact (isZero_halfOpenIntervalModule_obj_of_not_mem k hi_cd).eq_of_tgt _ _
  · exact (isZero_halfOpenIntervalModule_obj_of_not_mem k hi_ab).eq_of_src _ _
/-- **Hom-space overlap isomorphism**: when `IntervalsOverlap a b c d` holds, the morphism space
`halfOpenIntervalModule k a b ⟶ halfOpenIntervalModule k c d` is `k`-linearly equivalent to `k`. -/
noncomputable def homHalfOpenIntervalOverlapLinearEquiv (k : Type u) [CommRing k] {n : ℕ}
    {a b c d : Fin (n + 1)} (hov : IntervalsOverlap a b c d) :
    (halfOpenIntervalModule k a b ⟶ halfOpenIntervalModule k c d) ≃ₗ[k] k :=
  let hab : a < b := hov.2.1.trans_le hov.2.2
  let i₀ : Fin n := ⟨a.val, lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
  have hi₀_ab : a ≤ i₀.castSucc ∧ i₀.castSucc < b := ⟨le_rfl, hab⟩
  have hi₀_cd : c ≤ i₀.castSucc ∧ i₀.castSucc < d := ⟨hov.1, hov.2.1⟩
  { toFun := fun φ ↦ hoEquiv k hi₀_cd (φ.app i₀ ((hoEquiv k hi₀_ab).symm 1))
    map_add' := fun φ ψ ↦ by
      change hoEquiv k hi₀_cd (φ.app i₀ _ + ψ.app i₀ _) = _; exact map_add _ _ _
    map_smul' := fun r φ ↦ by
      change hoEquiv k hi₀_cd (r • φ.app i₀ _) = _; exact map_smul _ _ _
    invFun := overlapHom k hov
    left_inv := fun φ ↦ (overlapHom_scalar_eq hov φ i₀ hi₀_ab hi₀_cd fun _ h ↦ h).symm
    right_inv := fun lam ↦ by dsimp only; rw [overlapHom_app_coord k hov lam hi₀_ab hi₀_cd]; simp }
@[simp] lemma homHalfOpenIntervalOverlapLinearEquiv_symm_apply (k : Type u) [CommRing k] {n : ℕ}
    {a b c d : Fin (n + 1)} (hov : IntervalsOverlap a b c d) (lam : k) :
    (homHalfOpenIntervalOverlapLinearEquiv k hov).symm lam = overlapHom k hov lam := by rfl
/-- **Direct-sum Hom decomposition** relative to barcode bases `μ` of `M` and `ν` of `N`. -/
@[expose] noncomputable def homDirectSumLinearEquiv {k : Type u} [CommRing k] {n : ℕ}
    {M N : Fin n ⥤ ModuleCat.{u} k} (μ : ModuleBarcodeBasis k M) (ν : ModuleBarcodeBasis k N) :
    (M ⟶ N) ≃ₗ[k] ∀ (s : Fin μ.length) (t : Fin ν.length),
      halfOpenIntervalModule k (μ.birth s) (μ.death s) ⟶
        halfOpenIntervalModule k (ν.birth t) (ν.death t) where
  toFun φ s t := biproduct.ι (fun j ↦ halfOpenIntervalModule k (μ.birth j) (μ.death j)) s ≫
    μ.iso.inv ≫ φ ≫ ν.iso.hom ≫
    biproduct.π (fun j ↦ halfOpenIntervalModule k (ν.birth j) (ν.death j)) t
  map_add' φ ψ := by ext s t; simp only [Pi.add_apply, Preadditive.comp_add, Preadditive.add_comp]
  map_smul' r φ := by
    ext s t; simp only [Pi.smul_apply, RingHom.id_apply, Linear.comp_smul, Linear.smul_comp]
  invFun m := μ.iso.hom ≫ biproduct.matrix m ≫ ν.iso.inv
  left_inv φ := by
    have hmat : biproduct.matrix (fun s t ↦ biproduct.ι (fun j ↦ hoMod k (μ.birth j) (μ.death j)) s
        ≫ μ.iso.inv ≫ φ ≫ ν.iso.hom ≫ biproduct.π (fun j ↦ hoMod k (ν.birth j) (ν.death j)) t) =
        μ.iso.inv ≫ φ ≫ ν.iso.hom := by
      apply biproduct.hom_ext'; intro s; apply biproduct.hom_ext; intro t; simp [Category.assoc]
    dsimp only; rw [hmat]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  right_inv m := by funext s t; simp [Category.assoc, Iso.inv_hom_id_assoc]
/-- Matrix representation `M(φ)` of a persistence morphism `φ : M ⟶ N` in bases `(μ, ν)`. -/
@[expose] noncomputable def morphismMatrix {k : Type u} [CommRing k] {n : ℕ}
    {M N : Fin n ⥤ ModuleCat.{u} k} (μ : ModuleBarcodeBasis k M) (ν : ModuleBarcodeBasis k N)
    (φ : M ⟶ N) : Matrix (Fin ν.length) (Fin μ.length) k := Matrix.of fun t s ↦
  if hov : IntervalsOverlap (μ.birth s) (μ.death s) (ν.birth t) (ν.death t) then
    homHalfOpenIntervalOverlapLinearEquiv k hov (homDirectSumLinearEquiv μ ν φ s t) else 0
private lemma morphismMatrix_apply {k : Type u} [CommRing k] {n : ℕ}
    {M N : Fin n ⥤ ModuleCat.{u} k} (μ : ModuleBarcodeBasis k M) (ν : ModuleBarcodeBasis k N)
    (φ : M ⟶ N) (t : Fin ν.length) (s : Fin μ.length) : morphismMatrix μ ν φ t s =
      if hov : IntervalsOverlap (μ.birth s) (μ.death s) (ν.birth t) (ν.death t) then
        homHalfOpenIntervalOverlapLinearEquiv k hov (homDirectSumLinearEquiv μ ν φ s t)
      else 0 := rfl
/-- If bars `s` and `t` do not overlap, then `(morphismMatrix μ ν φ) t s = 0`. -/
theorem morphismMatrix_apply_eq_zero_of_not_overlap {k : Type u} [CommRing k] {n : ℕ}
    {M N : Fin n ⥤ ModuleCat.{u} k} (μ : ModuleBarcodeBasis k M) (ν : ModuleBarcodeBasis k N)
    (φ : M ⟶ N) (t : Fin ν.length) (s : Fin μ.length)
    (hnot : ¬ IntervalsOverlap (μ.birth s) (μ.death s) (ν.birth t) (ν.death t)) :
    morphismMatrix μ ν φ t s = 0 := by rw [morphismMatrix_apply, dite_neg hnot]
/-- Reconstruct a morphism `M ⟶ N` from a matrix `A : Matrix (Fin ν.length) (Fin μ.length) k`. -/
noncomputable def reconstructMorphism {k : Type u} [CommRing k] {n : ℕ}
    {M N : Fin n ⥤ ModuleCat.{u} k} (μ : ModuleBarcodeBasis k M) (ν : ModuleBarcodeBasis k N)
    (A : Matrix (Fin ν.length) (Fin μ.length) k) : M ⟶ N :=
  (homDirectSumLinearEquiv μ ν).symm fun s t ↦
    if hov : IntervalsOverlap (μ.birth s) (μ.death s) (ν.birth t) (ν.death t) then
      overlapHom k hov (A t s) else 0
/-- **Matrix reconstruction theorem**: `reconstructMorphism μ ν (morphismMatrix μ ν φ) = φ`. -/
@[simp] theorem reconstructMorphism_morphismMatrix {k : Type u} [CommRing k] {n : ℕ}
    {M N : Fin n ⥤ ModuleCat.{u} k} (μ : ModuleBarcodeBasis k M) (ν : ModuleBarcodeBasis k N)
    (φ : M ⟶ N) : reconstructMorphism μ ν (morphismMatrix μ ν φ) = φ := by
  apply (homDirectSumLinearEquiv μ ν).injective
  rw [reconstructMorphism, LinearEquiv.apply_symm_apply]; funext s t
  by_cases hov : IntervalsOverlap (μ.birth s) (μ.death s) (ν.birth t) (ν.death t)
  · rw [dite_pos hov, morphismMatrix_apply, dite_pos hov]
    exact (homHalfOpenIntervalOverlapLinearEquiv k hov).left_inv _
  · rw [dite_neg hov]; exact (subsingleton_hom_halfOpenIntervalModule_of_not_overlap k hov).elim _ _
/-- The `k`-submodule of `ν.length × μ.length` matrices supported on overlapping bar pairs. -/
def overlapMatrixSubmodule {k : Type u} [CommRing k] {n : ℕ}
    {M N : Fin n ⥤ ModuleCat.{u} k} (μ : ModuleBarcodeBasis k M) (ν : ModuleBarcodeBasis k N) :
    Submodule k (Matrix (Fin ν.length) (Fin μ.length) k) where
  carrier := {A | ∀ t s,
    ¬ IntervalsOverlap (μ.birth s) (μ.death s) (ν.birth t) (ν.death t) → A t s = 0}
  add_mem' ha hb t s h := by simp [ha t s h, hb t s h]
  zero_mem' _ _ _ := rfl; smul_mem' _ _ ha t s h := by simp [ha t s h]
/-- **Bijective matrix representation of morphisms**: `(M ⟶ N) ≃ₗ[k] overlapMatrixSubmodule μ ν`. -/
noncomputable def morphismMatrixLinearEquiv {k : Type u} [CommRing k] {n : ℕ}
    {M N : Fin n ⥤ ModuleCat.{u} k} (μ : ModuleBarcodeBasis k M) (ν : ModuleBarcodeBasis k N) :
    (M ⟶ N) ≃ₗ[k] overlapMatrixSubmodule μ ν where
  toFun φ := ⟨morphismMatrix μ ν φ, morphismMatrix_apply_eq_zero_of_not_overlap μ ν φ⟩
  map_add' φ ψ := Subtype.ext <| Matrix.ext fun t s ↦ by
    change morphismMatrix μ ν (φ + ψ) t s = morphismMatrix μ ν φ t s + morphismMatrix μ ν ψ t s
    by_cases hov : IntervalsOverlap (μ.birth s) (μ.death s) (ν.birth t) (ν.death t) <;>
      [simp only [morphismMatrix_apply, dite_pos hov, map_add, Pi.add_apply];
       simp only [morphismMatrix_apply, dite_neg hov, add_zero]]
  map_smul' r φ := Subtype.ext <| Matrix.ext fun t s ↦ by
    change morphismMatrix μ ν (r • φ) t s = r • morphismMatrix μ ν φ t s
    by_cases hov : IntervalsOverlap (μ.birth s) (μ.death s) (ν.birth t) (ν.death t) <;>
      [simp only [morphismMatrix_apply, dite_pos hov, map_smul, Pi.smul_apply];
       simp only [morphismMatrix_apply, dite_neg hov, smul_zero]]
  invFun A := reconstructMorphism μ ν A.1; left_inv := reconstructMorphism_morphismMatrix μ ν
  right_inv A := Subtype.ext <| Matrix.ext fun t s ↦ by
    change morphismMatrix μ ν (reconstructMorphism μ ν A.1) t s = A.1 t s; rw [morphismMatrix_apply]
    have hds : homDirectSumLinearEquiv μ ν (reconstructMorphism μ ν A.1) s t =
        if hov : IntervalsOverlap (μ.birth s) (μ.death s) (ν.birth t) (ν.death t) then
          overlapHom k hov (A.1 t s) else 0 :=
      congrFun (congrFun ((homDirectSumLinearEquiv μ ν).apply_symm_apply _) s) t
    by_cases hov : IntervalsOverlap (μ.birth s) (μ.death s) (ν.birth t) (ν.death t)
    · rw [dite_pos hov, hds, dite_pos hov]
      exact (homHalfOpenIntervalOverlapLinearEquiv k hov).right_inv (A.1 t s)
    · rw [dite_neg hov]; exact (A.2 t s hov).symm
/-! ### 4. General Graphcodes of Morphisms -/
/-- Weighted bipartite graphcode of a persistence morphism over a commutative ring `k`. -/
@[ext] structure MorphGraphcode (k : Type u) [CommRing k] (n : ℕ) where
  /-- Number of source bars. -/
  srcLen : ℕ
  /-- Number of target bars. -/
  tgtLen : ℕ
  /-- Source bar endpoints `(birth, death)`. -/
  srcBars : Fin srcLen → Fin (n + 1) × Fin (n + 1)
  /-- Target bar endpoints `(birth, death)`. -/
  tgtBars : Fin tgtLen → Fin (n + 1) × Fin (n + 1)
  /-- Source bars are nonempty (`birth < death`). -/
  srcBars_lt : ∀ s, (srcBars s).1 < (srcBars s).2
  /-- Target bars are nonempty (`birth < death`). -/
  tgtBars_lt : ∀ t, (tgtBars t).1 < (tgtBars t).2
  /-- Overlap weight matrix `M(φ)` of size `tgtLen × srcLen`. -/
  weights : Matrix (Fin tgtLen) (Fin srcLen) k
  /-- Weights vanish on non-overlapping bar pairs. -/
  weights_support : ∀ t s,
    ¬ IntervalsOverlap (srcBars s).1 (srcBars s).2 (tgtBars t).1 (tgtBars t).2 → weights t s = 0
/-- Construct the `MorphGraphcode` of `φ : M ⟶ N` relative to barcode bases `(μ, ν)`. -/
@[expose] noncomputable def morphGraphcodeOf {k : Type u} [CommRing k] {n : ℕ}
    {M N : Fin n ⥤ ModuleCat.{u} k} (μ : ModuleBarcodeBasis k M) (ν : ModuleBarcodeBasis k N)
    (φ : M ⟶ N) : MorphGraphcode k n :=
  ⟨μ.length, ν.length, fun s ↦ (μ.birth s, μ.death s), fun t ↦ (ν.birth t, ν.death t),
    μ.birth_lt_death, ν.birth_lt_death, morphismMatrix μ ν φ,
    morphismMatrix_apply_eq_zero_of_not_overlap μ ν φ⟩
/-- Reconstruct the source persistence module of a `MorphGraphcode`. -/
noncomputable abbrev MorphGraphcode.reconstructSrc (k : Type u) [CommRing k] {n : ℕ}
    (G : MorphGraphcode k n) : Fin n ⥤ ModuleCat.{u} k :=
  ⨁ fun s : Fin G.srcLen ↦ halfOpenIntervalModule k (G.srcBars s).1 (G.srcBars s).2
/-- Reconstruct the target persistence module of a `MorphGraphcode`. -/
noncomputable abbrev MorphGraphcode.reconstructTgt (k : Type u) [CommRing k] {n : ℕ}
    (G : MorphGraphcode k n) : Fin n ⥤ ModuleCat.{u} k :=
  ⨁ fun t : Fin G.tgtLen ↦ halfOpenIntervalModule k (G.tgtBars t).1 (G.tgtBars t).2
/-- Reconstruct the morphism `reconstructSrc k G ⟶ reconstructTgt k G` from a `MorphGraphcode`. -/
noncomputable def MorphGraphcode.reconstructHom (k : Type u) [CommRing k] {n : ℕ}
    (G : MorphGraphcode k n) : G.reconstructSrc k ⟶ G.reconstructTgt k :=
  biproduct.matrix fun s t ↦
    if hov : IntervalsOverlap (G.srcBars s).1 (G.srcBars s).2 (G.tgtBars t).1 (G.tgtBars t).2 then
      overlapHom k hov (G.weights t s) else 0
/-- **Weighted morphism reconstruction**: `φ` is arrow-isomorphic to its `MorphGraphcode`
reconstruction over any commutative ring `k`. -/
theorem reconstructMorphGraphcode_iso {k : Type u} [CommRing k] {n : ℕ}
    {M N : Fin n ⥤ ModuleCat.{u} k} (μ : ModuleBarcodeBasis k M)
    (ν : ModuleBarcodeBasis k N) (φ : M ⟶ N) :
    Nonempty (Arrow.mk φ ≅ Arrow.mk ((morphGraphcodeOf μ ν φ).reconstructHom k)) := by
  let G := morphGraphcodeOf μ ν φ
  let eSrc : M ≅ G.reconstructSrc k := μ.iso; let eTgt : N ≅ G.reconstructTgt k := ν.iso
  have hrecon : eSrc.hom ≫ G.reconstructHom k ≫ eTgt.inv = φ :=
    reconstructMorphism_morphismMatrix μ ν φ
  refine ⟨Arrow.isoMk' φ (G.reconstructHom k) eSrc eTgt ?_⟩
  rw [← hrecon, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
private lemma zmod2_eq_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
private lemma overlapHom_zmod2_ite {n : ℕ} {a b c d : Fin (n + 1)}
    (hov : IntervalsOverlap a b c d) (p : Prop) [Decidable p] (w : ZMod 2) (hp : p ↔ w = 1) :
    (if p then overlapHom (ZMod 2) hov 1 else 0) = overlapHom (ZMod 2) hov w := by
  rcases zmod2_eq_zero_or_one w with rfl | rfl
  · rw [ite_neg (mt hp.mp zero_ne_one), overlapHom_zero]
  · rw [ite_pos (hp.mpr rfl)]
/-- Block adjacency matrix `[[0, Mᵀ], [M, 0]]` on `Fin srcLen ⊕ Fin tgtLen` over `ZMod 2`. -/
@[expose] def graphcodeAdjMatrix {n : ℕ} (G : MorphGraphcode (ZMod 2) n) :
    Matrix (Fin G.srcLen ⊕ Fin G.tgtLen) (Fin G.srcLen ⊕ Fin G.tgtLen) (ZMod 2) :=
  Matrix.fromBlocks 0 G.weights.transpose G.weights 0
/-- `graphcodeAdjMatrix G` satisfies `Matrix.IsAdjMatrix` over `ZMod 2`. -/
theorem isAdjMatrix_graphcodeAdjMatrix {n : ℕ} (G : MorphGraphcode (ZMod 2) n) :
    (graphcodeAdjMatrix G).IsAdjMatrix where
  zero_or_one i j := by
    rcases i with i | i <;> rcases j with j | j <;> simp [graphcodeAdjMatrix, zmod2_eq_zero_or_one]
  symm := by ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [graphcodeAdjMatrix]
  apply_diag i := by rcases i with i | i <;> simp [graphcodeAdjMatrix]
/-- Unweighted bipartite `SimpleGraph` associated to a `ZMod 2` morphism graphcode `G`. -/
@[expose] def morphGraphcodeSimpleGraph {n : ℕ} (G : MorphGraphcode (ZMod 2) n) :
    SimpleGraph (Fin G.srcLen ⊕ Fin G.tgtLen) := (isAdjMatrix_graphcodeAdjMatrix G).toGraph
@[simp, grind =] lemma morphGraphcodeSimpleGraph_adj_inl_inr {n : ℕ}
    (G : MorphGraphcode (ZMod 2) n) (s : Fin G.srcLen) (t : Fin G.tgtLen) :
    (morphGraphcodeSimpleGraph G).Adj (Sum.inl s) (Sum.inr t) ↔ G.weights t s = 1 := by
  simp [morphGraphcodeSimpleGraph, graphcodeAdjMatrix]
/-- `morphGraphcodeSimpleGraph G` is bipartite in `Set.range Sum.inl` and `Set.range Sum.inr`. -/
theorem isBipartiteWith_morphGraphcodeSimpleGraph {n : ℕ} (G : MorphGraphcode (ZMod 2) n) :
    (morphGraphcodeSimpleGraph G).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_range_iff.mpr fun _ _ ↦ Sum.inl_ne_inr
  mem_of_adj u v huv := by
    rcases u with s | t <;> rcases v with s' | t' <;>
      simp [morphGraphcodeSimpleGraph, graphcodeAdjMatrix] at huv ⊢
/-- Reconstruct a morphism over `ZMod 2` directly from a bipartite `SimpleGraph` and bar labels. -/
noncomputable def reconstructHomFromSimpleGraph {n : ℕ} {srcLen tgtLen : ℕ}
    (srcBars : Fin srcLen → Fin (n + 1) × Fin (n + 1))
    (tgtBars : Fin tgtLen → Fin (n + 1) × Fin (n + 1))
    (gr : SimpleGraph (Fin srcLen ⊕ Fin tgtLen)) :
    (⨁ fun s : Fin srcLen ↦ halfOpenIntervalModule (ZMod 2) (srcBars s).1 (srcBars s).2) ⟶
      (⨁ fun t : Fin tgtLen ↦ halfOpenIntervalModule (ZMod 2) (tgtBars t).1 (tgtBars t).2) :=
  biproduct.matrix fun s t ↦
    if hov : IntervalsOverlap (srcBars s).1 (srcBars s).2 (tgtBars t).1 (tgtBars t).2 then
      @ite _ (gr.Adj (.inl s) (.inr t)) (Classical.propDecidable _) (overlapHom (ZMod 2) hov 1) 0
    else 0
/-- **Morphism reconstruction over `ZMod 2`** from the unweighted bipartite `SimpleGraph`. -/
theorem reconstructMorphGraphcodeZMod2_iso {n : ℕ} {M N : Fin n ⥤ ModuleCat (ZMod 2)}
    (μ : ModuleBarcodeBasis (ZMod 2) M) (ν : ModuleBarcodeBasis (ZMod 2) N) (φ : M ⟶ N) :
    Nonempty (Arrow.mk φ ≅ Arrow.mk (reconstructHomFromSimpleGraph
      (morphGraphcodeOf μ ν φ).srcBars (morphGraphcodeOf μ ν φ).tgtBars
      (morphGraphcodeSimpleGraph (morphGraphcodeOf μ ν φ)))) := by
  let G := morphGraphcodeOf μ ν φ
  have hEq : reconstructHomFromSimpleGraph G.srcBars G.tgtBars (morphGraphcodeSimpleGraph G) =
      G.reconstructHom (ZMod 2) := by
    apply biproduct.hom_ext'; intro s; apply biproduct.hom_ext; intro t
    dsimp only [reconstructHomFromSimpleGraph, MorphGraphcode.reconstructHom]
    rw [Category.assoc, biproduct.ι_matrix_assoc, biproduct.lift_π,
      Category.assoc, biproduct.ι_matrix_assoc, biproduct.lift_π]; classical
    by_cases hov : IntervalsOverlap (G.srcBars s).1 (G.srcBars s).2 (G.tgtBars t).1 (G.tgtBars t).2
    · rw [dite_pos hov, dite_pos hov]
      exact overlapHom_zmod2_ite hov _ _ (morphGraphcodeSimpleGraph_adj_inl_inr G s t)
    · rw [dite_neg hov, dite_neg hov]
  rw [hEq]; exact reconstructMorphGraphcode_iso μ ν φ

/-! ### 5. Two-Parameter Persistence Module Graphcodes and Reconstruction -/

/-- Horizontal `1`-parameter slice `M(i, -)` of `M : Fin m × Fin n ⥤ ModuleCat.{u} k`. -/
@[expose] def horizontalSlice {k : Type u} [Ring k] {m n : ℕ}
    (M : Fin m × Fin n ⥤ ModuleCat.{u} k) (i : Fin m) : Fin n ⥤ ModuleCat.{u} k :=
  (Functor.curry.obj M).obj i
@[simp, grind =] lemma horizontalSlice_obj {k : Type u} [Ring k] {m n : ℕ}
    (M : Fin m × Fin n ⥤ ModuleCat.{u} k) (i : Fin m) (j : Fin n) :
    (horizontalSlice M i).obj j = M.obj (i, j) := rfl
@[simp, grind =] lemma horizontalSlice_map {k : Type u} [Ring k] {m n : ℕ}
    (M : Fin m × Fin n ⥤ ModuleCat.{u} k) (i : Fin m) {j₁ j₂ : Fin n} (g : j₁ ⟶ j₂) :
    (horizontalSlice M i).map g = M.map (𝟙 i, g) := rfl
/-- Vertical transition morphism `horizontalSlice M i₁ ⟶ horizontalSlice M i₂` for `i₁ ≤ i₂`. -/
@[expose] def verticalSliceHom {k : Type u} [Ring k] {m n : ℕ}
    (M : Fin m × Fin n ⥤ ModuleCat.{u} k) {i₁ i₂ : Fin m} (hij : i₁ ≤ i₂) :
    horizontalSlice M i₁ ⟶ horizontalSlice M i₂ := (Functor.curry.obj M).map (homOfLE hij)
@[simp, grind =] lemma verticalSliceHom_app {k : Type u} [Ring k] {m n : ℕ}
    (M : Fin m × Fin n ⥤ ModuleCat.{u} k) {i₁ i₂ : Fin m} (hij : i₁ ≤ i₂) (j : Fin n) :
    (verticalSliceHom M hij).app j = M.map (homOfLE hij, 𝟙 j) := rfl
/-- Layered graphcode of a two-parameter persistence module on `Fin m × Fin n` over `k`. -/
@[ext] structure TwoParamGraphcode (k : Type u) [CommRing k] (m n : ℕ) where
  /-- Number of bars on each horizontal slice `i : Fin m`. -/
  sliceLen : Fin m → ℕ
  /-- Birth and death endpoints of each bar in slice `i`. -/
  bars : ∀ i : Fin m, Fin (sliceLen i) → Fin (n + 1) × Fin (n + 1)
  /-- Nonemptiness of every bar (`birth < death`). -/
  bars_lt : ∀ i s, (bars i s).1 < (bars i s).2
  /-- Overlap weight matrices between consecutive horizontal slices `i` and `i + 1`. -/
  stepWeights : ∀ (i : Fin m) (hi : i.val + 1 < m),
    Matrix (Fin (sliceLen ⟨i.val + 1, hi⟩)) (Fin (sliceLen i)) k
  /-- Overlap support condition for consecutive-slice edge weights. -/
  stepWeights_support : ∀ (i : Fin m) (hi : i.val + 1 < m) t s,
    ¬ IntervalsOverlap (bars i s).1 (bars i s).2
      (bars ⟨i.val + 1, hi⟩ t).1 (bars ⟨i.val + 1, hi⟩ t).2 → stepWeights i hi t s = 0
/-- Construct the `TwoParamGraphcode` of `M` with respect to chosen slice barcode bases `μ`. -/
@[expose] noncomputable def twoParamGraphcodeOf {k : Type u} [CommRing k] {m n : ℕ}
    (M : Fin m × Fin n ⥤ ModuleCat.{u} k)
    (μ : ∀ i : Fin m, ModuleBarcodeBasis k (horizontalSlice M i)) : TwoParamGraphcode k m n where
  sliceLen i := (μ i).length; bars i s := ((μ i).birth s, (μ i).death s)
  bars_lt i s := (μ i).birth_lt_death s
  stepWeights i hi := morphismMatrix (μ i) (μ ⟨i.val + 1, hi⟩)
    (verticalSliceHom M (Nat.le_succ i.val : i ≤ ⟨i.val + 1, hi⟩))
  stepWeights_support i hi :=
    morphismMatrix_apply_eq_zero_of_not_overlap (μ i) (μ ⟨i.val + 1, hi⟩) _
/-- Reconstruct the `i`-th horizontal slice biproduct of a `TwoParamGraphcode`. -/
noncomputable abbrev TwoParamGraphcode.reconstructSlice {k : Type u} [CommRing k] {m n : ℕ}
    (G : TwoParamGraphcode k m n) (i : Fin m) : Fin n ⥤ ModuleCat.{u} k :=
  ⨁ fun s : Fin (G.sliceLen i) ↦ halfOpenIntervalModule k (G.bars i s).1 (G.bars i s).2
/-- Reconstruct the consecutive-slice transition morphism `i ⟶ i + 1` of a `TwoParamGraphcode`. -/
noncomputable def TwoParamGraphcode.reconstructStepHom {k : Type u} [CommRing k] {m n : ℕ}
    (G : TwoParamGraphcode k m n) (i : Fin m) (hi : i.val + 1 < m) :
    G.reconstructSlice i ⟶ G.reconstructSlice ⟨i.val + 1, hi⟩ :=
  biproduct.matrix fun s t ↦
    if hov : IntervalsOverlap (G.bars i s).1 (G.bars i s).2
        (G.bars ⟨i.val + 1, hi⟩ t).1 (G.bars ⟨i.val + 1, hi⟩ t).2 then
      overlapHom k hov (G.stepWeights i hi t s) else 0
/-- Reconstruct the slice diagram functor `Fin m ⥤ (Fin n ⥤ ModuleCat.{u} k)`. -/
noncomputable def reconstructSliceDiagram {k : Type u} [CommRing k] {m n : ℕ}
    (G : TwoParamGraphcode k m n) : Fin m ⥤ (Fin n ⥤ ModuleCat.{u} k) :=
  functorOfStepHoms G.reconstructSlice G.reconstructStepHom
@[simp] lemma reconstructSliceDiagram_obj {k : Type u} [CommRing k] {m n : ℕ}
    (G : TwoParamGraphcode k m n) (i : Fin m) :
    (reconstructSliceDiagram G).obj i = G.reconstructSlice i := by rfl
/-- Reconstruct `Fin m × Fin n ⥤ ModuleCat.{u} k` from `G` via `Functor.uncurry`. -/
noncomputable def reconstructTwoParamModule {k : Type u} [CommRing k] {m n : ℕ}
    (G : TwoParamGraphcode k m n) : Fin m × Fin n ⥤ ModuleCat.{u} k :=
  Functor.uncurry.obj (reconstructSliceDiagram G)
/-- **Full two-parameter graphcode reconstruction theorem** over any commutative ring `k`. -/
theorem reconstructTwoParamModule_iso {k : Type u} [CommRing k] {m n : ℕ}
    (M : Fin m × Fin n ⥤ ModuleCat.{u} k)
    (μ : ∀ i : Fin m, ModuleBarcodeBasis k (horizontalSlice M i)) :
    Nonempty (M ≅ reconstructTwoParamModule (twoParamGraphcodeOf M μ)) := by
  let G := twoParamGraphcodeOf M μ
  let eSlice : ∀ i : Fin m, (Functor.curry.obj M).obj i ≅ (reconstructSliceDiagram G).obj i :=
    fun i ↦ (μ i).iso
  have heSlice : Functor.curry.obj M ≅ reconstructSliceDiagram G :=
    NatIso.ofComponents eSlice fun f ↦
      fin_naturality_of_step (F := Functor.curry.obj M) (G := reconstructSliceDiagram G)
        (fun i ↦ (eSlice i).hom) (fun i hi ↦ by
          let stepG : (reconstructSliceDiagram G).obj i ⟶
              (reconstructSliceDiagram G).obj ⟨i.val + 1, hi⟩ := G.reconstructStepHom i hi
          have hstep : (reconstructSliceDiagram G).map
              (homOfLE (Nat.le_succ i.val : i ≤ ⟨i.val + 1, hi⟩)) = stepG :=
            functorOfStepHoms_step G.reconstructSlice G.reconstructStepHom i hi
          have hrec2 : (eSlice i).hom ≫ stepG ≫ (eSlice ⟨i.val + 1, hi⟩).inv =
              (Functor.curry.obj M).map (homOfLE (Nat.le_succ i.val : i ≤ ⟨i.val + 1, hi⟩)) :=
            reconstructMorphism_morphismMatrix (μ i) (μ ⟨i.val + 1, hi⟩) _
          rw [hstep, ← hrec2, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]) f
  exact ⟨(Functor.currying.counitIso.app M).symm ≪≫ Functor.uncurry.mapIso heSlice⟩
private def twoParamStepRel {m n : ℕ} (G : TwoParamGraphcode (ZMod 2) m n)
    (u v : Σ i : Fin m, Fin (G.sliceLen i)) : Prop :=
  ∃ (hi : u.1.val + 1 < m) (t : Fin (G.sliceLen ⟨u.1.val + 1, hi⟩)),
    v = ⟨⟨u.1.val + 1, hi⟩, t⟩ ∧ G.stepWeights u.1 hi t u.2 = 1
/-- Layered unweighted `SimpleGraph` on `Σ i : Fin m, Fin (G.sliceLen i)` over `ZMod 2`. -/
def twoParamGraphcodeSimpleGraph {m n : ℕ} (G : TwoParamGraphcode (ZMod 2) m n) :
    SimpleGraph (Σ i : Fin m, Fin (G.sliceLen i)) where
  Adj u v := twoParamStepRel G u v ∨ twoParamStepRel G v u; symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, _, hu, _⟩ | ⟨_, _, hu, _⟩ <;>
    · have := congrArg (fun x : Σ i : Fin m, Fin (G.sliceLen i) ↦ x.1.val) hu; dsimp at this; omega⟩
@[simp, grind =] lemma twoParamGraphcodeSimpleGraph_adj_step_iff {m n : ℕ}
    (G : TwoParamGraphcode (ZMod 2) m n) (i : Fin m) (hi : i.val + 1 < m)
    (s : Fin (G.sliceLen i)) (t : Fin (G.sliceLen ⟨i.val + 1, hi⟩)) :
    (twoParamGraphcodeSimpleGraph G).Adj ⟨i, s⟩ ⟨⟨i.val + 1, hi⟩, t⟩ ↔
      G.stepWeights i hi t s = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨hi, t, rfl, h⟩⟩
  rcases h with ⟨_, _, heq, hw⟩ | ⟨_, _, heq, _⟩
  · cases heq; exact hw
  · have := congrArg (fun x : Σ j : Fin m, Fin (G.sliceLen j) ↦ x.1.val) heq; dsimp at this; omega
/-- Every edge in `twoParamGraphcodeSimpleGraph G` connects consecutive horizontal slices. -/
theorem twoParamGraphcodeSimpleGraph_layer_dist {m n : ℕ}
    (G : TwoParamGraphcode (ZMod 2) m n) {u v : Σ i : Fin m, Fin (G.sliceLen i)}
    (h : (twoParamGraphcodeSimpleGraph G).Adj u v) : |((u.1.val : ℤ) - (v.1.val : ℤ))| = 1 := by
  rcases h with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩
  · rw [show (u.1.val : ℤ) - ↑(u.1.val + 1) = -1 by push_cast; ring]; norm_num
  · rw [show (↑(v.1.val + 1) : ℤ) - (v.1.val : ℤ) = 1 by push_cast; ring]; norm_num
/-- Reconstruct a `2`-parameter persistence module over `ZMod 2` from the layered `SimpleGraph`. -/
noncomputable def reconstructTwoParamFromSimpleGraph {m n : ℕ} (sliceLen : Fin m → ℕ)
    (bars : ∀ i : Fin m, Fin (sliceLen i) → Fin (n + 1) × Fin (n + 1))
    (gr : SimpleGraph (Σ i : Fin m, Fin (sliceLen i))) : Fin m × Fin n ⥤ ModuleCat (ZMod 2) :=
  Functor.uncurry.obj <| functorOfStepHoms
    (fun i ↦ ⨁ fun s : Fin (sliceLen i) ↦ hoMod (ZMod 2) (bars i s).1 (bars i s).2)
    fun i hi ↦ biproduct.matrix fun s t ↦
      if hov : IntervalsOverlap (bars i s).1 (bars i s).2
          (bars ⟨i.val + 1, hi⟩ t).1 (bars ⟨i.val + 1, hi⟩ t).2 then
        @ite _ (gr.Adj ⟨i, s⟩ ⟨⟨i.val + 1, hi⟩, t⟩) (Classical.propDecidable _)
          (overlapHom (ZMod 2) hov 1) 0 else 0
/-- **Two-parameter reconstruction over `ZMod 2`** from the unweighted layered `SimpleGraph`. -/
theorem reconstructTwoParamFromSimpleGraph_iso {m n : ℕ}
    (M : Fin m × Fin n ⥤ ModuleCat (ZMod 2))
    (μ : ∀ i : Fin m, ModuleBarcodeBasis (ZMod 2) (horizontalSlice M i)) :
    let G := twoParamGraphcodeOf M μ
    Nonempty (M ≅ reconstructTwoParamFromSimpleGraph
      G.sliceLen G.bars (twoParamGraphcodeSimpleGraph G)) := by
  intro G
  have hEq : reconstructTwoParamFromSimpleGraph
      G.sliceLen G.bars (twoParamGraphcodeSimpleGraph G) = reconstructTwoParamModule G := by
    dsimp only [reconstructTwoParamFromSimpleGraph, reconstructTwoParamModule,
      reconstructSliceDiagram]
    congr 2; funext i hi; apply biproduct.hom_ext'; intro s; apply biproduct.hom_ext; intro t
    dsimp only [TwoParamGraphcode.reconstructStepHom]
    rw [Category.assoc, biproduct.ι_matrix_assoc, biproduct.lift_π,
      Category.assoc, biproduct.ι_matrix_assoc, biproduct.lift_π]; classical
    by_cases hov : IntervalsOverlap (G.bars i s).1 (G.bars i s).2
        (G.bars ⟨i.val + 1, hi⟩ t).1 (G.bars ⟨i.val + 1, hi⟩ t).2
    · rw [dite_pos hov, dite_pos hov]
      exact overlapHom_zmod2_ite hov _ _ (twoParamGraphcodeSimpleGraph_adj_step_iff G i hi s t)
    · rw [dite_neg hov, dite_neg hov]
  rw [hEq]; exact reconstructTwoParamModule_iso M μ

end Papers.arxiv_2405_14302
