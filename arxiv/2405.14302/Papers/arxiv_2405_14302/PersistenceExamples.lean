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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2405_14302.ModuleGraphcode

import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Worked Graphcode Examples, Basis Dependence, and Slice Decomposition Analysis

Worked examples of `1`- and `2`-parameter persistence morphisms, overlap matrices, basis
dependence of graphcodes, and horizontal slice decompositions under standard Lean axioms.

## Main declarations
* `exampleD1M`, `exampleD1N`, `exampleD1Phi`, `exampleD1BasisM`, `exampleD1BasisN`,
  `exampleD1Phi_morphismMatrix`, `exampleD1_simpleGraph_adj_iff`.
* `exampleD2Src`, `exampleD2Tgt`, `exampleD2PhiFront`, `exampleD2PhiBack`, `exampleD2ArrowIso`,
  `exampleD2_morphismMatrix_ne`, `exampleD2_simpleGraph_not_iso`.
* `exampleD3PrintedM2`, `exampleD3PrintedBimodule`, `exampleD3PrintedM2_zmod2_iso`,
  `exampleD3PrintedM2_zmod2_not_iso_claimed`, `exampleD3PrintedM2_char_ne_two_iso`.
* `exampleD3RepairedPhi2`, `exampleD3RepairedBimodule`, `exampleD3RepairedGraphcode`,
  `exampleD3Repaired_simpleGraph_adj_iff`, `exampleD3Repaired_reconstruct_iso`.

## Source correspondence
* `arXiv:2405.14302v1`, Appendix D: Example `\label{exp:matrix}`
  (lines 973–993), the isomorphic-arrow cube example (lines 997–1028), and Example
  `\label{exp:bimodules}` (lines 1058–1087).

## Formalization Notes
* In Example `\label{exp:bimodules}` (lines 1058–1087), over the standing coefficient field
  `ZMod 2` (line 1030) the middle slice `M₂` splits as `I_{[0, 2)} ⊞ I_{[1, 3)}` rather than
  `I_{[0, 3)} ⊞ I_{[1, 2)}` (`exampleD3PrintedM2_zmod2_not_iso_claimed`); the printed decomposition
  holds when `(2 : k) ≠ 0` (`exampleD3PrintedM2_char_ne_two_iso`), and `exampleD3RepairedBimodule`
  restores the intended `ZMod 2` diamond graphcode. -/
public section
namespace Papers.arxiv_2405_14302
open CategoryTheory CategoryTheory.Limits
universe u

local instance instHasFiniteBiproductsFinModEx (k : Type u) [Ring k] (n : ℕ) :
    HasFiniteBiproducts (Fin n ⥤ ModuleCat.{u} k) := HasFiniteBiproducts.of_hasFiniteProducts
local instance instFactPrimeTwoEx : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private noncomputable abbrev hoMod (k : Type u) [Ring k] {n : ℕ} (a b : Fin (n + 1)) :=
  halfOpenIntervalModule k a b
private noncomputable abbrev hoEquiv (k : Type u) [Ring k] {n : ℕ} {a b : Fin (n + 1)} {i : Fin n}
    (hi : a ≤ i.castSucc ∧ i.castSucc < b) := halfOpenIntervalModuleObjLinearEquiv k hi
private lemma dite_pos_ex {α : Sort*} {c : Prop} [inst : Decidable c] (hc : c) {t : c → α}
    {e : ¬ c → α} : dite c t e = t hc := by cases inst <;> [exact False.elim (‹¬ c› hc); rfl]
private lemma dite_neg_ex {α : Sort*} {c : Prop} [inst : Decidable c] (hc : ¬ c) {t : c → α}
    {e : ¬ c → α} : dite c t e = e hc := by cases inst <;> [rfl; exact False.elim (hc ‹c›)]
private lemma ite_pos_ex {α : Sort*} {c : Prop} [inst : Decidable c] (hc : c) {t e : α} :
    ite c t e = t := by cases inst with | isTrue _ => rfl | isFalse h => exact False.elim (h hc)
private lemma ite_neg_ex {α : Sort*} {c : Prop} [inst : Decidable c] (hc : ¬ c) {t e : α} :
    ite c t e = e := by cases inst with | isTrue h => exact False.elim (hc h) | isFalse _ => rfl
private lemma sum1_pos {A : Type*} [AddCommMonoid A] {p : Fin 1 → Prop} [DecidablePred p]
    (f : Fin 1 → A) (h0 : p 0) : (∑ s : Fin 1, if p s then f s else 0) = f 0 :=
  (Fin.sum_univ_one _).trans (ite_pos_ex h0)
private lemma sum2_pn {A : Type*} [AddCommMonoid A] {p : Fin 2 → Prop} [DecidablePred p]
    (f : Fin 2 → A) (h0 : p 0) (h1 : ¬ p 1) : (∑ s : Fin 2, if p s then f s else 0) = f 0 :=
  (Fin.sum_univ_two _).trans
    ((congrArg₂ (· + ·) (ite_pos_ex h0) (ite_neg_ex h1)).trans (add_zero _))
private lemma sum2_np {A : Type*} [AddCommMonoid A] {p : Fin 2 → Prop} [DecidablePred p]
    (f : Fin 2 → A) (h0 : ¬ p 0) (h1 : p 1) : (∑ s : Fin 2, if p s then f s else 0) = f 1 :=
  (Fin.sum_univ_two _).trans
    ((congrArg₂ (· + ·) (ite_neg_ex h0) (ite_pos_ex h1)).trans (zero_add _))
private lemma sum2_pp {A : Type*} [AddCommMonoid A] {p : Fin 2 → Prop} [DecidablePred p]
    (f : Fin 2 → A) (h0 : p 0) (h1 : p 1) : (∑ s : Fin 2, if p s then f s else 0) = f 0 + f 1 :=
  (Fin.sum_univ_two _).trans (congrArg₂ (· + ·) (ite_pos_ex h0) (ite_pos_ex h1))
private lemma fin_naturality_of_succ {C : Type*} [Category* C] {m : ℕ} {F G : Fin (m + 1) ⥤ C}
    (α : ∀ i : Fin (m + 1), F.obj i ⟶ G.obj i) (hstep : ∀ r : Fin m,
      F.map (homOfLE (Fin.castSucc_le_succ r)) ≫ α r.succ =
        α r.castSucc ≫ G.map (homOfLE (Fin.castSucc_le_succ r)))
    {i j : Fin (m + 1)} (f : i ⟶ j) : F.map f ≫ α j = α i ≫ G.map f := by
  have haux : ∀ (d : ℕ) {i j : Fin (m + 1)} (f : i ⟶ j), j.val - i.val = d →
      F.map f ≫ α j = α i ≫ G.map f := fun d ↦ by
    induction d with
    | zero =>
      intro i j f _; obtain rfl : i = j := Fin.ext (by have : i.val ≤ j.val := leOfHom f; omega)
      rw [Subsingleton.elim f (𝟙 i), F.map_id, G.map_id, Category.id_comp, Category.comp_id]
    | succ d ih =>
      intro i j f _; have hlt : i < j := by omega
      let r : Fin m := ⟨i.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j.isLt)⟩
      let f₁ : r.castSucc ⟶ r.succ := homOfLE (Fin.castSucc_le_succ r)
      let f₂ : r.succ ⟶ j := homOfLE (Nat.succ_le_of_lt hlt)
      rw [Subsingleton.elim f (f₁ ≫ f₂), F.map_comp, G.map_comp, Category.assoc,
        ih f₂ (by change j.val - (i.val + 1) = d; omega), ← Category.assoc,
        show F.map f₁ ≫ α r.succ = α i ≫ G.map f₁ from hstep r, Category.assoc]
  exact haux (j.val - i.val) f rfl
private lemma moduleCat_hom_sum {k : Type u} [Ring k] {X Y : ModuleCat.{u} k} {ι : Type*}
    (s : Finset ι) (f : ι → (X ⟶ Y)) (x : X) : (∑ a ∈ s, f a).hom x = ∑ a ∈ s, (f a).hom x := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ModuleCat.hom_add, LinearMap.add_apply, ih]
private noncomputable def fromIntervalHom {k : Type u} [Ring k] {m : ℕ} {a b : Fin (m + 2)}
    {M : Fin (m + 1) ⥤ ModuleCat.{u} k} (v : ∀ i : Fin (m + 1), M.obj i)
    (hstep : ∀ r : Fin m, a ≤ r.castSucc.castSucc ∧ r.castSucc.castSucc < b →
      M.map (homOfLE (Fin.castSucc_le_succ r)) (v r.castSucc) =
        if a ≤ r.succ.castSucc ∧ r.succ.castSucc < b then v r.succ else 0) : hoMod k a b ⟶ M :=
  let fn : ∀ i : Fin (m + 1), (hoMod k a b).obj i ⟶ M.obj i := fun i ↦
    if hi : a ≤ i.castSucc ∧ i.castSucc < b then
      (hoEquiv k hi).toModuleIso.hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (v i))
    else 0
  { app := fn, naturality := fun _ _ f ↦ fin_naturality_of_succ fn (fun r ↦ by
      by_cases hi : a ≤ r.castSucc.castSucc ∧ r.castSucc.castSucc < b
      · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
        dsimp only [fn]; rw [dite_pos_ex hi, show ((hoEquiv k hi).toModuleIso.hom ≫
          ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (v r.castSucc))).hom x =
          (hoEquiv k hi x) • v r.castSucc from rfl, map_smul, hstep r hi]
        by_cases hj : a ≤ r.succ.castSucc ∧ r.succ.castSucc < b
        · rw [dite_pos_ex hj, ite_pos_ex hj]; exact congrArg (· • v r.succ)
            (halfOpenIntervalModule_map_coord k (homOfLE (Fin.castSucc_le_succ r)) hi hj x)
        · rw [dite_neg_ex hj, ite_neg_ex hj, smul_zero, ModuleCat.hom_zero, LinearMap.zero_apply]
      · exact (isZero_halfOpenIntervalModule_obj_of_not_mem k hi).eq_of_src _ _) f }
private noncomputable def toIntervalHom {k : Type u} [Ring k] {m : ℕ} {a b : Fin (m + 2)}
    {M : Fin (m + 1) ⥤ ModuleCat.{u} k} (α : ∀ i : Fin (m + 1), M.obj i →ₗ[k] k)
    (hstep : ∀ r : Fin m, a ≤ r.succ.castSucc ∧ r.succ.castSucc < b → ∀ x : M.obj r.castSucc,
      α r.succ (M.map (homOfLE (Fin.castSucc_le_succ r)) x) =
        if a ≤ r.castSucc.castSucc ∧ r.castSucc.castSucc < b then α r.castSucc x else 0) :
    M ⟶ hoMod k a b :=
  let fn : ∀ i : Fin (m + 1), M.obj i ⟶ (hoMod k a b).obj i := fun i ↦
    if hi : a ≤ i.castSucc ∧ i.castSucc < b then
      ModuleCat.ofHom (α i) ≫ (hoEquiv k hi).toModuleIso.inv else 0
  { app := fn, naturality := fun _ _ f ↦ fin_naturality_of_succ fn (fun r ↦ by
      by_cases hj : a ≤ r.succ.castSucc ∧ r.succ.castSucc < b
      · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply (hoEquiv k hj).injective
        rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
        dsimp only [fn]; rw [dite_pos_ex hj]
        change hoEquiv k hj ((hoEquiv k hj).symm
          (α r.succ (M.map (homOfLE (Fin.castSucc_le_succ r)) x))) = _
        rw [LinearEquiv.apply_symm_apply, hstep r hj x]
        by_cases hi : a ≤ r.castSucc.castSucc ∧ r.castSucc.castSucc < b
        · rw [ite_pos_ex hi, dite_pos_ex hi]; exact ((halfOpenIntervalModule_map_coord k
            (homOfLE (Fin.castSucc_le_succ r)) hi hj _).trans
            ((hoEquiv k hi).apply_symm_apply _)).symm
        · rw [ite_neg_ex hi, dite_neg_ex hi, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero,
            map_zero]
      · exact (isZero_halfOpenIntervalModule_obj_of_not_mem k hj).eq_of_tgt _ _) f }
private structure IntervalRetractSystem (k : Type u) [Ring k] {m : ℕ}
    (M : Fin (m + 1) ⥤ ModuleCat.{u} k) (len : ℕ) (birth death : Fin len → Fin (m + 2)) where
  hlt : ∀ s : Fin len, birth s < death s
  gen : Fin len → ∀ i : Fin (m + 1), M.obj i
  proj : Fin len → ∀ i : Fin (m + 1), M.obj i →ₗ[k] k
  hgen : ∀ (s : Fin len) (r : Fin m), birth s ≤ r.castSucc.castSucc ∧
    r.castSucc.castSucc < death s → M.map (homOfLE (Fin.castSucc_le_succ r)) (gen s r.castSucc) =
      if birth s ≤ r.succ.castSucc ∧ r.succ.castSucc < death s then gen s r.succ else 0
  hproj : ∀ (s : Fin len) (r : Fin m), birth s ≤ r.succ.castSucc ∧ r.succ.castSucc < death s →
    ∀ x : M.obj r.castSucc, proj s r.succ (M.map (homOfLE (Fin.castSucc_le_succ r)) x) =
      if birth s ≤ r.castSucc.castSucc ∧ r.castSucc.castSucc < death s then proj s r.castSucc x
      else 0
  horth : ∀ (s t : Fin len) (i : Fin (m + 1)), birth s ≤ i.castSucc ∧ i.castSucc < death s →
    birth t ≤ i.castSucc ∧ i.castSucc < death t → proj t i (gen s i) = if s = t then 1 else 0
  hsum : ∀ (i : Fin (m + 1)) (x : M.obj i), (∑ s : Fin len,
    if birth s ≤ i.castSucc ∧ i.castSucc < death s then (proj s i x) • gen s i else 0) = x
private noncomputable def IntervalRetractSystem.iso {k : Type u} [Ring k] {m len : ℕ}
    {M : Fin (m + 1) ⥤ ModuleCat.{u} k} {birth death : Fin len → Fin (m + 2)}
    (R : IntervalRetractSystem k M len birth death) :
    M ≅ ⨁ fun s : Fin len ↦ hoMod k (birth s) (death s) :=
  let π := fun s : Fin len ↦ toIntervalHom (R.proj s) (R.hproj s)
  let ι := fun s : Fin len ↦ fromIntervalHom (R.gen s) (R.hgen s)
  { hom := biproduct.lift π, inv := biproduct.desc ι
    hom_inv_id := by
      rw [biproduct.lift_desc]; apply NatTrans.ext; funext i
      simp only [NatTrans.app_sum, NatTrans.comp_app, NatTrans.id_app]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      rw [moduleCat_hom_sum, ModuleCat.hom_id, LinearMap.id_apply]
      have hterm : ∀ s : Fin len, ((π s).app i ≫ (ι s).app i).hom x =
          if birth s ≤ i.castSucc ∧ i.castSucc < death s then (R.proj s i x) • R.gen s i else 0 :=
        fun s ↦ by
          rw [ModuleCat.hom_comp, LinearMap.comp_apply]
          dsimp only [ι, π, fromIntervalHom, toIntervalHom]
          by_cases hi : birth s ≤ i.castSucc ∧ i.castSucc < death s
          · rw [dite_pos_ex hi, dite_pos_ex hi, ite_pos_ex hi]
            exact congrArg (· • R.gen s i) ((hoEquiv k hi).apply_symm_apply (R.proj s i x))
          · rw [dite_neg_ex hi, dite_neg_ex hi, ite_neg_ex hi, ModuleCat.hom_zero,
              LinearMap.zero_apply]
      simp_rw [hterm]; exact R.hsum i x
    inv_hom_id := by
      apply biproduct.hom_ext'; intro s; apply biproduct.hom_ext; intro t
      simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
      apply NatTrans.ext; funext i; by_cases his : birth s ≤ i.castSucc ∧ i.castSucc < death s
      · by_cases hit : birth t ≤ i.castSucc ∧ i.castSucc < death t
        · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply (hoEquiv k hit).injective
          rw [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
          dsimp only [ι, π, fromIntervalHom, toIntervalHom]; rw [dite_pos_ex his, dite_pos_ex hit]
          change hoEquiv k hit ((hoEquiv k hit).symm
            (R.proj t i ((hoEquiv k his x) • R.gen s i))) = _
          rw [LinearEquiv.apply_symm_apply, map_smul, R.horth s t i his hit]
          by_cases hst : s = t
          · subst hst; rw [ite_pos_ex rfl, smul_eq_mul, mul_one, biproduct.ι_π_self,
              NatTrans.id_app, ModuleCat.hom_id, LinearMap.id_apply]
          · rw [ite_neg_ex hst, smul_zero, biproduct.ι_π_ne _ hst, NatTrans.app_zero,
              ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
        · exact (isZero_halfOpenIntervalModule_obj_of_not_mem k hit).eq_of_tgt _ _
      · exact (isZero_halfOpenIntervalModule_obj_of_not_mem k his).eq_of_src _ _ }
private noncomputable abbrev IntervalRetractSystem.toBasis {k : Type u} [Ring k] {m len : ℕ}
    {M : Fin (m + 1) ⥤ ModuleCat.{u} k} {birth death : Fin len → Fin (m + 2)}
    (R : IntervalRetractSystem k M len birth death) : ModuleBarcodeBasis k M :=
  ⟨len, birth, death, R.hlt, R.iso⟩
private lemma morphismMatrix_toBasis_eq {k : Type u} [CommRing k] {m l₁ l₂ : ℕ}
    {M N : Fin (m + 1) ⥤ ModuleCat.{u} k} {b₁ d₁ : Fin l₁ → Fin (m + 2)}
    {b₂ d₂ : Fin l₂ → Fin (m + 2)} (R₁ : IntervalRetractSystem k M l₁ b₁ d₁)
    (R₂ : IntervalRetractSystem k N l₂ b₂ d₂) (φ : M ⟶ N) (t : Fin l₂) (s : Fin l₁)
    (hov : IntervalsOverlap (b₁ s) (d₁ s) (b₂ t) (d₂ t)) (lam : k)
    (hlam : ∀ i : Fin (m + 1), b₁ s ≤ i.castSucc ∧ i.castSucc < d₁ s →
      b₂ t ≤ i.castSucc ∧ i.castSucc < d₂ t → R₂.proj t i (φ.app i (R₁.gen s i)) = lam) :
    morphismMatrix R₁.toBasis R₂.toBasis φ t s = lam := by
  change (if hov' : IntervalsOverlap (b₁ s) (d₁ s) (b₂ t) (d₂ t) then
    homHalfOpenIntervalOverlapLinearEquiv k hov'
      (homDirectSumLinearEquiv R₁.toBasis R₂.toBasis φ s t) else 0) = lam; rw [dite_pos_ex hov]
  suffices hhom : homDirectSumLinearEquiv R₁.toBasis R₂.toBasis φ s t = overlapHom k hov lam by
    rw [hhom, ← homHalfOpenIntervalOverlapLinearEquiv_symm_apply k hov lam,
      LinearEquiv.apply_symm_apply]
  have hds : homDirectSumLinearEquiv R₁.toBasis R₂.toBasis φ s t =
      fromIntervalHom (R₁.gen s) (R₁.hgen s) ≫ φ ≫ toIntervalHom (R₂.proj t) (R₂.hproj t) := by
    change biproduct.ι (fun j ↦ hoMod k (b₁ j) (d₁ j)) s ≫
      biproduct.desc (fun j ↦ fromIntervalHom (R₁.gen j) (R₁.hgen j)) ≫ φ ≫
      biproduct.lift (fun j ↦ toIntervalHom (R₂.proj j) (R₂.hproj j)) ≫
      biproduct.π (fun j ↦ hoMod k (b₂ j) (d₂ j)) t = _
    rw [biproduct.ι_desc_assoc, biproduct.lift_π]
  rw [hds]; apply NatTrans.ext; funext i; by_cases his : b₁ s ≤ i.castSucc ∧ i.castSucc < d₁ s
  · by_cases hit : b₂ t ≤ i.castSucc ∧ i.castSucc < d₂ t
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply (hoEquiv k hit).injective
      rw [overlapHom_app_coord k hov lam his hit, NatTrans.comp_app, NatTrans.comp_app,
        ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
      dsimp only [fromIntervalHom, toIntervalHom]; rw [dite_pos_ex his, dite_pos_ex hit]
      change hoEquiv k hit ((hoEquiv k hit).symm
        (R₂.proj t i (φ.app i ((hoEquiv k his x) • R₁.gen s i)))) = lam * hoEquiv k his x
      rw [LinearEquiv.apply_symm_apply, map_smul, map_smul, hlam i his hit, smul_eq_mul, mul_comm]
    · exact (isZero_halfOpenIntervalModule_obj_of_not_mem k hit).eq_of_tgt _ _
  · exact (isZero_halfOpenIntervalModule_obj_of_not_mem k his).eq_of_src _ _
private lemma morphGraphcodeSimpleGraph_adj_cases {n : ℕ} (G : MorphGraphcode (ZMod 2) n)
    (u v : Fin G.srcLen ⊕ Fin G.tgtLen) : (morphGraphcodeSimpleGraph G).Adj u v ↔
      (∃ s t, u = Sum.inl s ∧ v = Sum.inr t ∧ G.weights t s = 1) ∨
        (∃ s t, v = Sum.inl s ∧ u = Sum.inr t ∧ G.weights t s = 1) := by
  have hb := (isBipartiteWith_morphGraphcodeSimpleGraph G).mem_of_adj
  rcases u with s | t <;> rcases v with s' | t'
  · exact iff_of_false (fun h ↦ by rcases hb h with ⟨_, _, ⟨⟩⟩ | ⟨⟨_, ⟨⟩⟩, _⟩) (by simp)
  · simp
  · rw [SimpleGraph.adj_comm]; simp
  · exact iff_of_false (fun h ↦ by rcases hb h with ⟨⟨_, ⟨⟩⟩, _⟩ | ⟨_, _, ⟨⟩⟩) (by simp)
private noncomputable def biprodTwoIsoBiproduct {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] [HasFiniteBiproducts C] (X Y : C) :
    (X ⊞ Y) ≅ ⨁ (fun j : Fin 2 ↦ if j = 0 then X else Y) :=
  let f : Fin 2 → C := fun j ↦ if j = 0 then X else Y
  { hom := biprod.desc (biproduct.ι f 0) (biproduct.ι f 1)
    inv := biproduct.desc fun j ↦
      if hj : j = 0 then eqToHom (show f j = X by simp [f, hj]) ≫ biprod.inl
      else eqToHom (show f j = Y by simp [f, hj]) ≫ biprod.inr
    hom_inv_id := by apply biprod.hom_ext' <;> simp
    inv_hom_id := by
      apply biproduct.hom_ext'; intro s; apply biproduct.hom_ext; intro t
      simp only [Category.assoc, biproduct.ι_desc_assoc, Category.id_comp]
      fin_cases s <;> fin_cases t <;> simp [f] }
private def uncurrySliceIso {k : Type u} [Ring k] {m n : ℕ}
    (D : Fin m ⥤ (Fin n ⥤ ModuleCat.{u} k)) (i : Fin m) :
    horizontalSlice (Functor.uncurry.obj D) i ≅ D.obj i :=
  NatIso.ofComponents (fun j ↦ Iso.refl ((D.obj i).obj j)) fun g ↦ by
    change (D.map (𝟙 i)).app _ ≫ (D.obj i).map g ≫ 𝟙 _ = 𝟙 _ ≫ (D.obj i).map g
    rw [D.map_id, NatTrans.id_app, Category.comp_id]
private lemma uncurrySlice_morphismMatrix_eq {k : Type u} [CommRing k] {m n : ℕ}
    (D : Fin m ⥤ (Fin n ⥤ ModuleCat.{u} k)) (i : Fin m) (hi : i.val + 1 < m)
    (μ : ModuleBarcodeBasis k (D.obj i)) (ν : ModuleBarcodeBasis k (D.obj ⟨i.val + 1, hi⟩))
    {hlt₁ : ∀ s, μ.birth s < μ.death s} {hlt₂ : ∀ t, ν.birth t < ν.death t} :
    morphismMatrix ⟨μ.length, μ.birth, μ.death, hlt₁, uncurrySliceIso D i ≪≫ μ.iso⟩
        ⟨ν.length, ν.birth, ν.death, hlt₂, uncurrySliceIso D ⟨i.val + 1, hi⟩ ≪≫ ν.iso⟩
        (verticalSliceHom (Functor.uncurry.obj D) (Nat.le_succ i.val : i ≤ ⟨i.val + 1, hi⟩)) =
      morphismMatrix μ ν (D.map (homOfLE (Nat.le_succ i.val : i ≤ ⟨i.val + 1, hi⟩))) := by
  let e := uncurrySliceIso D; let i' : Fin m := ⟨i.val + 1, hi⟩; let hle : i ≤ i' := i.val.le_succ
  let μ' : ModuleBarcodeBasis k _ := ⟨μ.length, μ.birth, μ.death, hlt₁, e i ≪≫ μ.iso⟩
  let ν' : ModuleBarcodeBasis k _ := ⟨ν.length, ν.birth, ν.death, hlt₂, e i' ≪≫ ν.iso⟩
  have hmid : (e i).inv ≫ verticalSliceHom (Functor.uncurry.obj D) hle ≫ (e i').hom =
      D.map (homOfLE hle) := by
    apply NatTrans.ext; funext j
    change (𝟙 _ ≫ (D.map (homOfLE hle)).app j ≫ (D.obj i').map (𝟙 j)) ≫ 𝟙 _ = _
    rw [(D.obj i').map_id, Category.id_comp, Category.comp_id, Category.comp_id]
  have hds : homDirectSumLinearEquiv μ' ν' (verticalSliceHom (Functor.uncurry.obj D) hle) =
      homDirectSumLinearEquiv μ ν (D.map (homOfLE hle)) := by
    funext s t; change biproduct.ι _ s ≫ (e i ≪≫ μ.iso).inv ≫
      verticalSliceHom (Functor.uncurry.obj D) hle ≫ (e i' ≪≫ ν.iso).hom ≫ biproduct.π _ t =
      biproduct.ι _ s ≫ μ.iso.inv ≫ D.map (homOfLE hle) ≫ ν.iso.hom ≫ biproduct.π _ t
    dsimp only [Iso.trans_inv, Iso.trans_hom]; simp only [Category.assoc]
    rw [← Category.assoc (e i).inv, ← Category.assoc ((e i).inv ≫ _), Category.assoc (e i).inv,
      hmid]
  ext t s; exact congrArg (fun f ↦
    if hov : IntervalsOverlap (μ.birth s) (μ.death s) (ν.birth t) (ν.death t) then
      homHalfOpenIntervalOverlapLinearEquiv k hov (f s t) else 0) hds

/-! ### 1. First Worked Example: Overlap Matrix and Bipartite Graphcode -/

/-- Four-stage persistence module `0 → k → k → 0` on `Fin 4` with `id` on `1 ⟶ 2`. -/
@[expose] def exampleD1M (k : Type u) [CommRing k] : Fin 4 ⥤ ModuleCat.{u} k where
  obj | 0 | 3 => ModuleCat.of k (Fin 0 → k) | 1 | 2 => ModuleCat.of k k
  map {i j} h := match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 𝟙 _ | 1, 2 => 𝟙 (ModuleCat.of k k)
    | 0, 1 | 0, 2 | 0, 3 | 1, 3 | 2, 3 => 0
    | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 => absurd (leOfHom h) (by decide)
  map_id i := by fin_cases i <;> rfl
  map_comp {i j l} f g := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;> dsimp only at f g ⊢ <;> first
      | rfl | (simp; done) | exact absurd (leOfHom f) (by decide)
      | exact absurd (leOfHom g) (by decide)
/-- Four-stage persistence module `k → (Fin 2 → k) → k → 0` (`x ↦ ![x, 0]` and `v ↦ v 0`). -/
@[expose] def exampleD1N (k : Type u) [CommRing k] : Fin 4 ⥤ ModuleCat.{u} k where
  obj | 0 | 2 => ModuleCat.of k k | 1 => ModuleCat.of k (Fin 2 → k)
      | 3 => ModuleCat.of k (Fin 0 → k)
  map {i j} h := match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 𝟙 _ | 0, 1 => ModuleCat.ofHom (LinearMap.pi ![LinearMap.id, 0])
    | 1, 2 => ModuleCat.ofHom (LinearMap.proj (R := k) (φ := fun _ : Fin 2 ↦ k) 0)
    | 0, 2 => 𝟙 (ModuleCat.of k k) | 0, 3 | 1, 3 | 2, 3 => 0
    | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 => absurd (leOfHom h) (by decide)
  map_id i := by fin_cases i <;> rfl
  map_comp {i j l} f g := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;> dsimp only at f g ⊢ <;> first
      | rfl | (simp; done) | exact absurd (leOfHom f) (by decide)
      | exact absurd (leOfHom g) (by decide)
/-- Persistence morphism `exampleD1M k ⟶ exampleD1N k` (`x ↦ ![x, x]` at `1`, `id` at `2`). -/
@[expose] def exampleD1Phi (k : Type u) [CommRing k] : exampleD1M k ⟶ exampleD1N k where
  app | 0 | 3 => 0 | 1 => ModuleCat.ofHom (LinearMap.pi ![LinearMap.id, LinearMap.id])
      | 2 => 𝟙 (ModuleCat.of k k)
  naturality {i j} f := by
    fin_cases i <;> fin_cases j <;> dsimp only at f ⊢ <;> first
      | rfl | exact absurd (leOfHom f) (by decide)
      | (apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; first
          | (simp [exampleD1M, exampleD1N]; done)
          | (rw [show x = 0 from funext fun z ↦ z.elim0, map_zero, map_zero]))
private def d1RetractM (k : Type u) [CommRing k] :
    IntervalRetractSystem k (exampleD1M k) 1 ![1] ![3] :=
  { hlt := by decide, gen := fun _ ↦ fun | 1 | 2 => (1 : k) | _ => 0
    proj := fun _ ↦ fun | 1 | 2 => LinearMap.id | _ => 0
    hgen := fun s r ↦ by
      fin_cases s; fin_cases r <;> dsimp [exampleD1M] <;> intro hi <;>
        first | rfl | exact absurd hi (by decide)
    hproj := fun s r ↦ by
      fin_cases s; fin_cases r <;> dsimp [exampleD1M] <;> intro hj _ <;>
        first | rfl | exact absurd hj (by decide)
    horth := fun s t i ↦ by
      fin_cases s; fin_cases t; fin_cases i <;> dsimp [exampleD1M] <;> intro his _ <;>
        first | rfl | exact absurd his (by decide)
    hsum := fun i x ↦ by
      fin_cases i <;> first | (funext z; exact z.elim0) |
        (refine (sum1_pos _ (by decide)).trans ?_; let xk : k := x; exact mul_one xk) }
/-- Explicit interval-biproduct isomorphism for `exampleD1M k`. -/
noncomputable def exampleD1IsoM (k : Type u) [CommRing k] : exampleD1M k ≅
    ⨁ fun s : Fin 1 ↦ halfOpenIntervalModule k (![1] s) (![3] s) := (d1RetractM k).iso
/-- Canonical single-bar `ModuleBarcodeBasis` of `exampleD1M k` with bar `(1, 3)`. -/
noncomputable abbrev exampleD1BasisM (k : Type u) [CommRing k] :
    ModuleBarcodeBasis k (exampleD1M k) := ⟨1, ![1], ![3], by decide, exampleD1IsoM k⟩
private def d1RetractN (k : Type u) [CommRing k] :
    IntervalRetractSystem k (exampleD1N k) 2 ![0, 1] ![3, 2] :=
  { hlt := by decide
    gen := fun s ↦ fun
      | 0 | 2 => if s = 0 then (1 : k) else 0
      | 1 => if s = 0 then ![(1 : k), 0] else ![(0 : k), 1] | _ => 0
    proj := fun s ↦ fun
      | 0 | 2 => if s = 0 then LinearMap.id else 0
      | 1 => if s = 0 then LinearMap.proj 0 else LinearMap.proj 1 | _ => 0
    hgen := fun s r ↦ by
      fin_cases s <;> fin_cases r <;> dsimp [exampleD1N] <;> intro hi <;>
        first | rfl | exact absurd hi (by decide) | (funext j; fin_cases j <;> rfl)
    hproj := fun s r ↦ by
      fin_cases s <;> fin_cases r <;> dsimp [exampleD1N] <;> intro hj _ <;>
        first | rfl | exact absurd hj (by decide)
    horth := fun s t i ↦ by
      fin_cases s <;> fin_cases t <;> fin_cases i <;> dsimp [exampleD1N] <;> intro his _ <;>
        first | rfl | exact absurd his (by decide)
    hsum := fun i x ↦ by
      fin_cases i
      · refine (sum2_pn _ (by decide) (by decide)).trans ?_; let xk : k := x; exact mul_one xk
      · refine (sum2_pp _ (by decide) (by decide)).trans ?_; let v : Fin 2 → k := x
        change v 0 • ![(1 : k), 0] + v 1 • ![(0 : k), 1] = v; funext j; fin_cases j <;> simp
      · refine (sum2_pn _ (by decide) (by decide)).trans ?_; let xk : k := x; exact mul_one xk
      · funext z; exact z.elim0 }
/-- Explicit interval-biproduct isomorphism for `exampleD1N k`. -/
noncomputable def exampleD1IsoN (k : Type u) [CommRing k] : exampleD1N k ≅
    ⨁ fun s : Fin 2 ↦ halfOpenIntervalModule k (![0, 1] s) (![3, 2] s) := (d1RetractN k).iso
/-- Canonical two-bar `ModuleBarcodeBasis` of `exampleD1N k` with bars `(0, 3)` and `(1, 2)`. -/
noncomputable abbrev exampleD1BasisN (k : Type u) [CommRing k] :
    ModuleBarcodeBasis k (exampleD1N k) := ⟨2, ![0, 1], ![3, 2], by decide, exampleD1IsoN k⟩
/-- In `(exampleD1BasisM k, exampleD1BasisN k)`, `exampleD1Phi k` has matrix entries `1, 1`. -/
theorem exampleD1Phi_morphismMatrix (k : Type u) [CommRing k] :
    morphismMatrix (exampleD1BasisM k) (exampleD1BasisN k) (exampleD1Phi k) 0 0 = 1 ∧
      morphismMatrix (exampleD1BasisM k) (exampleD1BasisN k) (exampleD1Phi k) 1 0 = 1 := by
  let f := morphismMatrix_toBasis_eq (d1RetractM k) (d1RetractN k) (exampleD1Phi k)
  refine ⟨f 0 0 (by decide) 1 ?_, f 1 0 (by decide) 1 ?_⟩ <;>
  · intro i; fin_cases i <;> dsimp [d1RetractM, d1RetractN, exampleD1Phi] <;> intro his hit <;>
      first | rfl | exact absurd his (by decide) | exact absurd hit (by decide)
/-- Over `ZMod 2`, the bipartite graphcode of `exampleD1Phi` connects `Sum.inl 0` to both bars. -/
theorem exampleD1_simpleGraph_adj_iff (u v : Fin 1 ⊕ Fin 2) :
    (morphGraphcodeSimpleGraph (morphGraphcodeOf (exampleD1BasisM (ZMod 2))
      (exampleD1BasisN (ZMod 2)) (exampleD1Phi (ZMod 2)))).Adj u v ↔
      (u = Sum.inl 0 ∧ (v = Sum.inr 0 ∨ v = Sum.inr 1)) ∨
        (v = Sum.inl 0 ∧ (u = Sum.inr 0 ∨ u = Sum.inr 1)) := by
  let G := morphGraphcodeOf (exampleD1BasisM (ZMod 2)) (exampleD1BasisN (ZMod 2))
    (exampleD1Phi (ZMod 2))
  have hM := exampleD1Phi_morphismMatrix (ZMod 2)
  have hw : ∀ s t, G.weights t s = 1 := fun s t ↦ by fin_cases s; fin_cases t; exacts [hM.1, hM.2]
  refine (morphGraphcodeSimpleGraph_adj_cases G u v).trans ?_; simp only [hw, and_true]
  change ((∃ (s : Fin 1) (t : Fin 2), u = Sum.inl s ∧ v = Sum.inr t) ∨
      (∃ (s : Fin 1) (t : Fin 2), v = Sum.inl s ∧ u = Sum.inr t)) ↔ _; revert u v; decide

/-! ### 2. Second Worked Example: Basis Dependence of Overlap Matrices and Graphcodes -/

/-- Two-stage source persistence module `k → k` on `Fin 2` with the identity transition map. -/
abbrev exampleD2Src (k : Type u) [CommRing k] : Fin 2 ⥤ ModuleCat.{u} k :=
  (Functor.const (Fin 2)).obj (ModuleCat.of k k)
/-- Two-stage target persistence module `(Fin 2 → k) → (Fin 2 → k)` on `Fin 2` with `id`. -/
abbrev exampleD2Tgt (k : Type u) [CommRing k] : Fin 2 ⥤ ModuleCat.{u} k :=
  (Functor.const (Fin 2)).obj (ModuleCat.of k (Fin 2 → k))
/-- Front morphism `exampleD2Src k ⟶ exampleD2Tgt k` acting at both stages by `x ↦ ![x, 0]`. -/
@[expose] def exampleD2PhiFront (k : Type u) [CommRing k] : exampleD2Src k ⟶ exampleD2Tgt k :=
  { app := fun _ ↦ ModuleCat.ofHom (LinearMap.pi ![LinearMap.id, 0]) }
/-- Back morphism `exampleD2Src k ⟶ exampleD2Tgt k` acting at both stages by `x ↦ ![x, x]`. -/
@[expose] def exampleD2PhiBack (k : Type u) [CommRing k] : exampleD2Src k ⟶ exampleD2Tgt k :=
  { app := fun _ ↦ ModuleCat.ofHom (LinearMap.pi ![LinearMap.id, LinearMap.id]) }
private def shearLinearEquiv (k : Type u) [CommRing k] : (Fin 2 → k) ≃ₗ[k] (Fin 2 → k) :=
  { toFun := fun v ↦ ![v 0, v 0 + v 1], invFun := fun w ↦ ![w 0, w 1 - w 0]
    map_add' := fun u v ↦ by funext j; fin_cases j <;> simp [add_left_comm, add_assoc]
    map_smul' := fun r v ↦ by funext j; fin_cases j <;> simp [mul_add]
    left_inv := fun v ↦ by funext j; fin_cases j <;> simp
    right_inv := fun w ↦ by funext j; fin_cases j <;> simp }
/-- Shear isomorphism `Arrow.mk (exampleD2PhiFront k) ≅ Arrow.mk (exampleD2PhiBack k)`. -/
def exampleD2ArrowIso (k : Type u) [CommRing k] :
    Arrow.mk (exampleD2PhiFront k) ≅ Arrow.mk (exampleD2PhiBack k) :=
  Arrow.isoMk (Iso.refl (exampleD2Src k))
    ((Functor.const (Fin 2)).mapIso (shearLinearEquiv k).toModuleIso) <| by
      apply NatTrans.ext; funext i; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      change (_ : Fin 2 → k) = _; funext j
      fin_cases i <;> fin_cases j <;> simp [exampleD2PhiFront, exampleD2PhiBack, shearLinearEquiv]
private def d2SrcRetract (k : Type u) [CommRing k] :
    IntervalRetractSystem k (exampleD2Src k) 1 ![0] ![2] :=
  { hlt := by decide, gen := fun _ _ ↦ (1 : k), proj := fun _ _ ↦ LinearMap.id
    hgen := fun s r ↦ by fin_cases s; fin_cases r; dsimp only; intro _; rfl
    hproj := fun s r ↦ by fin_cases s; fin_cases r; dsimp only; intro _ _; rfl
    horth := fun s t _ _ _ ↦ by fin_cases s; fin_cases t; rfl
    hsum := fun i x ↦ by fin_cases i <;>
      (refine (sum1_pos _ (by decide)).trans ?_; let xk : k := x; exact mul_one xk) }
/-- Explicit interval-biproduct isomorphism for `exampleD2Src k`. -/
noncomputable def exampleD2SrcIso (k : Type u) [CommRing k] : exampleD2Src k ≅
    ⨁ fun s : Fin 1 ↦ halfOpenIntervalModule k (![0] s) (![2] s) := (d2SrcRetract k).iso
/-- Canonical single-bar `ModuleBarcodeBasis` of `exampleD2Src k` with bar `(0, 2)`. -/
noncomputable abbrev exampleD2SrcBasis (k : Type u) [CommRing k] :
    ModuleBarcodeBasis k (exampleD2Src k) := ⟨1, ![0], ![2], by decide, exampleD2SrcIso k⟩
private def d2TgtRetract (k : Type u) [CommRing k] :
    IntervalRetractSystem k (exampleD2Tgt k) 2 ![0, 0] ![2, 2] :=
  { hlt := by decide, proj := fun s _ ↦ LinearMap.proj s
    gen := fun s _ ↦ if s = 0 then ![(1 : k), 0] else ![(0 : k), 1]
    hgen := fun s r ↦ by fin_cases s <;> fin_cases r <;> dsimp only <;> intro _ <;> rfl
    hproj := fun s r ↦ by fin_cases s <;> fin_cases r <;> dsimp only <;> intro _ _ <;> rfl
    horth := fun s t _ _ _ ↦ by fin_cases s <;> fin_cases t <;> rfl
    hsum := fun i x ↦ by fin_cases i <;>
      (refine (sum2_pp _ (by decide) (by decide)).trans ?_; let v : Fin 2 → k := x
       change v 0 • ![(1 : k), 0] + v 1 • ![(0 : k), 1] = v; funext j; fin_cases j <;> simp) }
/-- Explicit interval-biproduct isomorphism for `exampleD2Tgt k`. -/
noncomputable def exampleD2TgtIso (k : Type u) [CommRing k] : exampleD2Tgt k ≅
    ⨁ fun s : Fin 2 ↦ halfOpenIntervalModule k (![0, 0] s) (![2, 2] s) := (d2TgtRetract k).iso
/-- Canonical two-bar `ModuleBarcodeBasis` of `exampleD2Tgt k` with bars `(0, 2)` and `(0, 2)`. -/
noncomputable abbrev exampleD2TgtBasis (k : Type u) [CommRing k] :
    ModuleBarcodeBasis k (exampleD2Tgt k) := ⟨2, ![0, 0], ![2, 2], by decide, exampleD2TgtIso k⟩
/-- In `(exampleD2SrcBasis k, exampleD2TgtBasis k)`, `exampleD2PhiFront k` has entries `1, 0`. -/
theorem exampleD2PhiFront_morphismMatrix (k : Type u) [CommRing k] :
    morphismMatrix (exampleD2SrcBasis k) (exampleD2TgtBasis k) (exampleD2PhiFront k) 0 0 = 1 ∧
      morphismMatrix (exampleD2SrcBasis k) (exampleD2TgtBasis k) (exampleD2PhiFront k) 1 0 = 0 :=
  let f := morphismMatrix_toBasis_eq (d2SrcRetract k) (d2TgtRetract k) (exampleD2PhiFront k)
  ⟨f 0 0 (by decide) 1 fun i _ _ ↦ by fin_cases i <;> rfl,
   f 1 0 (by decide) 0 fun i _ _ ↦ by fin_cases i <;> rfl⟩
/-- In `(exampleD2SrcBasis k, exampleD2TgtBasis k)`, `exampleD2PhiBack k` has entries `1, 1`. -/
theorem exampleD2PhiBack_morphismMatrix (k : Type u) [CommRing k] :
    morphismMatrix (exampleD2SrcBasis k) (exampleD2TgtBasis k) (exampleD2PhiBack k) 0 0 = 1 ∧
      morphismMatrix (exampleD2SrcBasis k) (exampleD2TgtBasis k) (exampleD2PhiBack k) 1 0 = 1 :=
  let f := morphismMatrix_toBasis_eq (d2SrcRetract k) (d2TgtRetract k) (exampleD2PhiBack k)
  ⟨f 0 0 (by decide) 1 fun i _ _ ↦ by fin_cases i <;> rfl,
   f 1 0 (by decide) 1 fun i _ _ ↦ by fin_cases i <;> rfl⟩
/-- Over nontrivial `k`, `exampleD2PhiFront k` and `exampleD2PhiBack k` have distinct matrices. -/
theorem exampleD2_morphismMatrix_ne (k : Type u) [CommRing k] [Nontrivial k] :
    Nonempty (Arrow.mk (exampleD2PhiFront k) ≅ Arrow.mk (exampleD2PhiBack k)) ∧
      morphismMatrix (exampleD2SrcBasis k) (exampleD2TgtBasis k) (exampleD2PhiFront k) ≠
        morphismMatrix (exampleD2SrcBasis k) (exampleD2TgtBasis k) (exampleD2PhiBack k) := by
  refine ⟨⟨exampleD2ArrowIso k⟩, fun hEq ↦ zero_ne_one (α := k) ?_⟩
  have h10 := congrFun (congrFun hEq 1) 0
  rwa [(exampleD2PhiFront_morphismMatrix k).2, (exampleD2PhiBack_morphismMatrix k).2] at h10
/-- Unweighted `ZMod 2` bipartite graphcode of `exampleD2PhiFront (ZMod 2)`. -/
noncomputable abbrev exampleD2FrontSimpleGraph : SimpleGraph (Fin 1 ⊕ Fin 2) :=
  morphGraphcodeSimpleGraph
    (morphGraphcodeOf (exampleD2SrcBasis _) (exampleD2TgtBasis _) (exampleD2PhiFront (ZMod 2)))
/-- Unweighted `ZMod 2` bipartite graphcode of `exampleD2PhiBack (ZMod 2)`. -/
noncomputable abbrev exampleD2BackSimpleGraph : SimpleGraph (Fin 1 ⊕ Fin 2) :=
  morphGraphcodeSimpleGraph
    (morphGraphcodeOf (exampleD2SrcBasis _) (exampleD2TgtBasis _) (exampleD2PhiBack (ZMod 2)))
private lemma d2Front_adj_iff (u v : Fin 1 ⊕ Fin 2) : exampleD2FrontSimpleGraph.Adj u v ↔
    (u = Sum.inl 0 ∧ v = Sum.inr 0) ∨ (u = Sum.inr 0 ∧ v = Sum.inl 0) := by
  let φF := exampleD2PhiFront (ZMod 2); have hF := exampleD2PhiFront_morphismMatrix (ZMod 2)
  let GF := morphGraphcodeOf (exampleD2SrcBasis _) (exampleD2TgtBasis _) φF
  have hw : ∀ s t, GF.weights t s = if t.val = 0 then 1 else 0 := fun s t ↦ by
    fin_cases s; fin_cases t; exacts [hF.1, hF.2]
  refine (morphGraphcodeSimpleGraph_adj_cases GF u v).trans ?_; simp only [hw]
  change ((∃ (s : Fin 1) (t : Fin 2), u = Sum.inl s ∧ v = Sum.inr t ∧
      (if t.val = 0 then (1 : ZMod 2) else 0) = 1) ∨
    (∃ (s : Fin 1) (t : Fin 2), v = Sum.inl s ∧ u = Sum.inr t ∧
      (if t.val = 0 then (1 : ZMod 2) else 0) = 1)) ↔ _; revert u v; decide
/-- Neighbor sets of `Sum.inl 0` in `exampleD2FrontSimpleGraph` and `exampleD2BackSimpleGraph`. -/
theorem exampleD2_source_neighborSet :
    exampleD2FrontSimpleGraph.neighborSet (Sum.inl 0) = {Sum.inr 0} ∧
      exampleD2BackSimpleGraph.neighborSet (Sum.inl 0) = {Sum.inr 0, Sum.inr 1} := by
  let φB := exampleD2PhiBack (ZMod 2); have hB := exampleD2PhiBack_morphismMatrix (ZMod 2)
  let GB := morphGraphcodeOf (exampleD2SrcBasis _) (exampleD2TgtBasis _) φB
  have hw : ∀ s t, GB.weights t s = 1 := fun s t ↦ by
    fin_cases s; fin_cases t; exacts [hB.1, hB.2]
  refine ⟨Set.ext fun v ↦ ?_, Set.ext fun v ↦ ?_⟩
  · rw [SimpleGraph.mem_neighborSet, d2Front_adj_iff, Set.mem_singleton_iff]; revert v; decide
  · rw [SimpleGraph.mem_neighborSet]
    refine (morphGraphcodeSimpleGraph_adj_cases GB (Sum.inl ⟨0, by decide⟩) v).trans ?_
    simp only [hw, and_true]; change ((∃ (s : Fin 1) (t : Fin 2),
      (Sum.inl 0 : Fin 1 ⊕ Fin 2) = Sum.inl s ∧ v = Sum.inr t) ∨ (∃ (s : Fin 1) (t : Fin 2),
      v = Sum.inl s ∧ (Sum.inl 0 : Fin 1 ⊕ Fin 2) = Sum.inr t)) ↔ _; revert v; decide
/-- Over `ZMod 2`, the front and back simple graphcodes are not graph-isomorphic. -/
theorem exampleD2_simpleGraph_not_iso :
    IsEmpty (exampleD2FrontSimpleGraph ≃g exampleD2BackSimpleGraph) := by
  refine ⟨fun e ↦ ?_⟩
  have hb : ∀ t : Fin 2, exampleD2BackSimpleGraph.Adj (Sum.inl 0) (Sum.inr t) := fun t ↦ by
    rw [← SimpleGraph.mem_neighborSet, exampleD2_source_neighborSet.2]; fin_cases t <;> simp
  have hne : e.symm (Sum.inr 0) ≠ e.symm (Sum.inr 1) :=
    fun h ↦ absurd (e.symm.injective h) (by decide)
  rcases (d2Front_adj_iff _ _).mp (e.symm.map_adj_iff.mpr (hb 0)) with ⟨h0, u0⟩ | ⟨h0, u0⟩ <;>
    rcases (d2Front_adj_iff _ _).mp (e.symm.map_adj_iff.mpr (hb 1)) with ⟨h1, u1⟩ | ⟨h1, u1⟩ <;>
    first | exact hne (u0.trans u1.symm) | exact Sum.inl_ne_inr (h0.symm.trans h1) |
      exact Sum.inl_ne_inr (h1.symm.trans h0)
/-! ### 3. Third Worked Example: Characteristic-2 Discrepancy and Repaired Bimodule -/

/-- Middle horizontal slice `k → (Fin 2 → k) → k → 0` (`x ↦ ![x, x]` and `v ↦ v 0 + v 1`). -/
@[expose] def exampleD3PrintedM2 (k : Type u) [CommRing k] : Fin 4 ⥤ ModuleCat.{u} k where
  obj | 0 | 2 => ModuleCat.of k k | 1 => ModuleCat.of k (Fin 2 → k)
      | 3 => ModuleCat.of k (Fin 0 → k)
  map {i j} h := match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 𝟙 _
    | 0, 1 => ModuleCat.ofHom (LinearMap.pi ![LinearMap.id, LinearMap.id])
    | 1, 2 => ModuleCat.ofHom (LinearMap.proj (R := k) (φ := fun _ : Fin 2 ↦ k) 0 +
        LinearMap.proj (R := k) (φ := fun _ : Fin 2 ↦ k) 1)
    | 0, 2 => ModuleCat.ofHom (LinearMap.id (R := k) (M := k) + LinearMap.id (R := k) (M := k))
    | 0, 3 | 1, 3 | 2, 3 => 0
    | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 => absurd (leOfHom h) (by decide)
  map_id i := by fin_cases i <;> rfl
  map_comp {i j l} f g := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;> dsimp only at f g ⊢ <;> first
      | rfl | (simp; done) | exact absurd (leOfHom f) (by decide)
      | exact absurd (leOfHom g) (by decide)
/-- Top horizontal slice `k → k → 0 → 0` on `Fin 4` with the identity map on `0 ⟶ 1`. -/
@[expose] def exampleD3M3 (k : Type u) [CommRing k] : Fin 4 ⥤ ModuleCat.{u} k where
  obj | 0 | 1 => ModuleCat.of k k | 2 | 3 => ModuleCat.of k (Fin 0 → k)
  map {i j} h := match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 𝟙 _ | 0, 1 => 𝟙 (ModuleCat.of k k)
    | 0, 2 | 0, 3 | 1, 2 | 1, 3 | 2, 3 => 0
    | 1, 0 | 2, 0 | 2, 1 | 3, 0 | 3, 1 | 3, 2 => absurd (leOfHom h) (by decide)
  map_id i := by fin_cases i <;> rfl
  map_comp {i j l} f g := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;> dsimp only at f g ⊢ <;> first
      | rfl | (simp; done) | exact absurd (leOfHom f) (by decide)
      | exact absurd (leOfHom g) (by decide)
/-- Morphism `exampleD1M k ⟶ exampleD3PrintedM2 k` (`x ↦ ![x, 0]` at `1`, `id` at `2`). -/
@[expose] def exampleD3PrintedPhi1 (k : Type u) [CommRing k] :
    exampleD1M k ⟶ exampleD3PrintedM2 k where
  app | 0 | 3 => 0 | 1 => ModuleCat.ofHom (LinearMap.pi ![LinearMap.id, 0])
      | 2 => 𝟙 (ModuleCat.of k k)
  naturality {i j} f := by
    fin_cases i <;> fin_cases j <;> dsimp only at f ⊢ <;> first
      | rfl | exact absurd (leOfHom f) (by decide)
      | (apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; first
          | (simp [exampleD1M, exampleD3PrintedM2]; done)
          | (rw [show x = 0 from funext fun z ↦ z.elim0, map_zero, map_zero]))
/-- Vertical morphism `exampleD3PrintedM2 k ⟶ exampleD3M3 k` (`id` at `0`, `v ↦ v 0` at `1`). -/
@[expose] def exampleD3PrintedPhi2 (k : Type u) [CommRing k] :
    exampleD3PrintedM2 k ⟶ exampleD3M3 k where
  app | 0 => 𝟙 (ModuleCat.of k k)
      | 1 => ModuleCat.ofHom (LinearMap.proj (R := k) (φ := fun _ : Fin 2 ↦ k) 0) | 2 | 3 => 0
  naturality {i j} f := by
    fin_cases i <;> fin_cases j <;> dsimp only at f ⊢ <;>
      first | rfl | exact absurd (leOfHom f) (by decide)
/-- Slice diagram `Fin 3 ⥤ (Fin 4 ⥤ ModuleCat.{u} k)` of the printed `3 × 4` example. -/
@[expose] def exampleD3PrintedDiagram (k : Type u) [CommRing k] :
    Fin 3 ⥤ (Fin 4 ⥤ ModuleCat.{u} k) where
  obj | 0 => exampleD1M k | 1 => exampleD3PrintedM2 k | 2 => exampleD3M3 k
  map {i j} h := match i, j with
    | 0, 0 | 1, 1 | 2, 2 => 𝟙 _ | 0, 1 => exampleD3PrintedPhi1 k | 1, 2 => exampleD3PrintedPhi2 k
    | 0, 2 => exampleD3PrintedPhi1 k ≫ exampleD3PrintedPhi2 k
    | 1, 0 | 2, 0 | 2, 1 => absurd (leOfHom h) (by decide)
  map_id i := by fin_cases i <;> rfl
  map_comp {i j l} f g := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;> dsimp only at f g ⊢ <;> first
      | rfl | (simp; done) | exact absurd (leOfHom f) (by decide)
      | exact absurd (leOfHom g) (by decide)
/-- Printed `3 × 4` two-parameter persistence module over `k`. -/
@[expose] def exampleD3PrintedBimodule (k : Type u) [CommRing k] :
    Fin 3 × Fin 4 ⥤ ModuleCat.{u} k := Functor.uncurry.obj (exampleD3PrintedDiagram k)
private def printedM2ZMod2Retract :
    IntervalRetractSystem (ZMod 2) (exampleD3PrintedM2 (ZMod 2)) 2 ![0, 1] ![2, 3] :=
  let p0 := LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 ↦ ZMod 2) 0
  let p1 := LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 2 ↦ ZMod 2) 1
  { hlt := by decide
    gen := fun s ↦ fun
      | 0 => if s = 0 then (1 : ZMod 2) else 0
      | 1 => if s = 0 then ![(1 : ZMod 2), 1] else ![(0 : ZMod 2), 1]
      | 2 => if s = 0 then 0 else (1 : ZMod 2) | _ => 0
    proj := fun s ↦ fun
      | 0 => if s = 0 then LinearMap.id else 0 | 1 => if s = 0 then p0 else p0 + p1
      | 2 => if s = 0 then 0 else LinearMap.id | _ => 0
    hgen := fun s r ↦ by
      fin_cases s <;> fin_cases r <;> dsimp [exampleD3PrintedM2] <;> intro hi <;>
        first | rfl | decide | exact absurd hi (by decide)
    hproj := fun s r ↦ by
      fin_cases s <;> fin_cases r <;> dsimp [exampleD3PrintedM2, p0, p1] <;> intro hj x <;>
        first | rfl | exact absurd hj (by decide) | (change x + x = 0; revert x; decide)
    horth := fun s t i ↦ by
      fin_cases s <;> fin_cases t <;> fin_cases i <;> dsimp [exampleD3PrintedM2, p0, p1] <;>
        intro his _ <;> first | decide | exact absurd his (by decide)
    hsum := fun i x ↦ by
      fin_cases i
      · refine (sum2_pn _ (by decide) (by decide)).trans ?_; let y : ZMod 2 := x; exact mul_one y
      · refine (sum2_pp _ (by decide) (by decide)).trans ?_; let v : Fin 2 → ZMod 2 := x
        change v 0 • ![(1 : ZMod 2), 1] + (v 0 + v 1) • ![(0 : ZMod 2), 1] = v
        funext j; fin_cases j; · simp
        · change v 0 * 1 + (v 0 + v 1) * 1 = v 1; generalize v 0 = a, v 1 = b; revert a b; decide
      · refine (sum2_np _ (by decide) (by decide)).trans ?_; let y : ZMod 2 := x; exact mul_one y
      · funext z; exact z.elim0 }
/-- Explicit interval-biproduct isomorphism for printed slice `1` over `ZMod 2`. -/
noncomputable def exampleD3PrintedM2ZMod2Iso :
    horizontalSlice (exampleD3PrintedBimodule (ZMod 2)) 1 ≅ ⨁ fun s : Fin 2 ↦
      halfOpenIntervalModule (ZMod 2) (![0, 1] s) (![2, 3] s) :=
  uncurrySliceIso (exampleD3PrintedDiagram (ZMod 2)) 1 ≪≫ printedM2ZMod2Retract.iso
/-- Over `ZMod 2`, printed slice `1` has barcode basis with bars `(0, 2)` and `(1, 3)`. -/
noncomputable abbrev exampleD3PrintedM2ZMod2Basis :
    ModuleBarcodeBasis (ZMod 2) (horizontalSlice (exampleD3PrintedBimodule (ZMod 2)) 1) :=
  ⟨2, ![0, 1], ![2, 3], by decide, exampleD3PrintedM2ZMod2Iso⟩
/-- Pointwise finite-dimensionality of `horizontalSlice (exampleD3PrintedBimodule k) 1`. -/
instance instFiniteDimensionalPrintedSlice1 (k : Type u) [Field k] (j : Fin 4) :
    FiniteDimensional k ((horizontalSlice (exampleD3PrintedBimodule k) 1).obj j) := by
  fin_cases j <;> [change FiniteDimensional k k; change FiniteDimensional k (Fin 2 → k);
    change FiniteDimensional k k; change FiniteDimensional k (Fin 0 → k)] <;> infer_instance
/-- Over `ZMod 2`, printed slice `1` is isomorphic to `I_{[0, 2)} ⊞ I_{[1, 3)}`. -/
theorem exampleD3PrintedM2_zmod2_iso :
    Nonempty (horizontalSlice (exampleD3PrintedBimodule (ZMod 2)) 1 ≅
      halfOpenIntervalModule (ZMod 2) 0 2 ⊞ halfOpenIntervalModule (ZMod 2) 1 3) :=
  ⟨exampleD3PrintedM2ZMod2Basis.iso ≪≫ biproduct.mapIso (fun | 0 => Iso.refl _ | 1 => Iso.refl _)
    ≪≫ (biprodTwoIsoBiproduct (hoMod (ZMod 2) (n := 4) 0 2) (hoMod (ZMod 2) (n := 4) 1 3)).symm⟩
/-- Over `ZMod 2`, `persistenceDiagram` of printed slice `1` is `{(0, 2), (1, 3)}`. -/
theorem exampleD3PrintedM2_zmod2_persistenceDiagram :
    let P := persistenceDiagram (ZMod 2) (horizontalSlice (exampleD3PrintedBimodule (ZMod 2)) 1)
    P = {(0, 2), (1, 3)} ∧ P ≠ {(0, 3), (1, 2)} := by
  have hd : persistenceDiagram (ZMod 2) (horizontalSlice (exampleD3PrintedBimodule (ZMod 2)) 1) =
      {(0, 2), (1, 3)} := by
    rw [← exampleD3PrintedM2ZMod2Basis.diagram_eq_persistenceDiagram]; decide
  exact ⟨hd, by rw [hd]; decide⟩
/-- Over `ZMod 2`, printed slice `1` is not isomorphic to `I_{[0, 3)} ⊞ I_{[1, 2)}`. -/
theorem exampleD3PrintedM2_zmod2_not_iso_claimed :
    IsEmpty (horizontalSlice (exampleD3PrintedBimodule (ZMod 2)) 1 ≅
      halfOpenIntervalModule (ZMod 2) 0 3 ⊞ halfOpenIntervalModule (ZMod 2) 1 2) :=
  ⟨fun e ↦ absurd (exampleD3PrintedM2ZMod2Basis.diagram_eq_of_iso ⟨2, ![0, 1], ![3, 2], by decide,
    biprodTwoIsoBiproduct (hoMod (ZMod 2) (n := 4) 0 3) (hoMod (ZMod 2) (n := 4) 1 2) ≪≫
      biproduct.mapIso (fun | 0 => Iso.refl _ | 1 => Iso.refl _)⟩ e) (by decide)⟩
private noncomputable def printedM2CharNeTwoRetract (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    IntervalRetractSystem k (exampleD3PrintedM2 k) 2 ![0, 1] ![3, 2] :=
  let p0 := LinearMap.proj (R := k) (φ := fun _ : Fin 2 ↦ k) 0
  let p1 := LinearMap.proj (R := k) (φ := fun _ : Fin 2 ↦ k) 1
  { hlt := by decide
    gen := fun s ↦ fun
      | 0 => if s = 0 then (1 : k) else 0 | 2 => if s = 0 then (2 : k) else 0
      | 1 => if s = 0 then ![(1 : k), 1] else ![(1 : k), -1] | _ => 0
    proj := fun s ↦ fun
      | 0 => if s = 0 then .id else 0 | 2 => if s = 0 then (2 : k)⁻¹ • .id else 0
      | 1 => if s = 0 then (2 : k)⁻¹ • (p0 + p1) else (2 : k)⁻¹ • (p0 - p1) | _ => 0
    hgen := fun s r ↦ by
      fin_cases s <;> fin_cases r <;> dsimp [exampleD3PrintedM2] <;> intro hi <;> first
        | rfl | exact one_add_one_eq_two | exact add_neg_cancel (1 : k)
        | exact absurd hi (by decide) | (funext j; fin_cases j <;> rfl)
    hproj := fun s r ↦ by
      fin_cases s <;> fin_cases r <;> dsimp [exampleD3PrintedM2, p0, p1] <;> intro hj x <;> first
        | rfl | exact absurd hj (by decide)
        | (change (2 : k)⁻¹ * (x + x) = x; rw [← two_mul, inv_mul_cancel_left₀ h2])
        | (change (2 : k)⁻¹ * (x - x) = 0; simp)
    horth := fun s t i ↦ by
      fin_cases s <;> fin_cases t <;> fin_cases i <;> dsimp [p0, p1] <;> intro his _ <;> first
        | rfl | exact inv_mul_cancel₀ h2 | exact absurd his (by decide)
        | (change (2 : k)⁻¹ * (1 + 1) = 1; rw [one_add_one_eq_two, inv_mul_cancel₀ h2])
        | (change (2 : k)⁻¹ * (1 - 1) = 0; simp) | (change (2 : k)⁻¹ * (1 + -1) = 0; simp)
        | (change (2 : k)⁻¹ * (1 - -1) = 1; rw [sub_neg_eq_add, one_add_one_eq_two,
            inv_mul_cancel₀ h2])
    hsum := fun i x ↦ by
      fin_cases i
      · refine (sum2_pn _ (by decide) (by decide)).trans ?_; let xk : k := x; exact mul_one xk
      · refine (sum2_pp _ (by decide) (by decide)).trans ?_; dsimp only [p0, p1]; funext j
        fin_cases j
        · change (2 : k)⁻¹ * (x 0 + x 1) * 1 + (2 : k)⁻¹ * (x 0 - x 1) * 1 = x 0
          rw [show (2 : k)⁻¹ * (x 0 + x 1) * 1 + (2 : k)⁻¹ * (x 0 - x 1) * 1 =
            (2 : k)⁻¹ * (2 * x 0) by ring, inv_mul_cancel_left₀ h2]
        · change (2 : k)⁻¹ * (x 0 + x 1) * 1 + (2 : k)⁻¹ * (x 0 - x 1) * (-1) = x 1
          rw [show (2 : k)⁻¹ * (x 0 + x 1) * 1 + (2 : k)⁻¹ * (x 0 - x 1) * (-1) =
            (2 : k)⁻¹ * (2 * x 1) by ring, inv_mul_cancel_left₀ h2]
      · refine (sum2_pn _ (by decide) (by decide)).trans ?_; let xk : k := x
        change ((2 : k)⁻¹ * xk) * 2 = xk; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
      · funext z; exact z.elim0 }
/-- Explicit interval-biproduct isomorphism for printed slice `1` when `(2 : k) ≠ 0`. -/
noncomputable def exampleD3PrintedM2CharNeTwoIso (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    horizontalSlice (exampleD3PrintedBimodule k) 1 ≅ ⨁ fun s : Fin 2 ↦
      halfOpenIntervalModule k (![0, 1] s) (![3, 2] s) :=
  uncurrySliceIso (exampleD3PrintedDiagram k) 1 ≪≫ (printedM2CharNeTwoRetract k h2).iso
/-- Over any field `k` with `(2 : k) ≠ 0`, printed slice `1` has bars `(0, 3)` and `(1, 2)`. -/
noncomputable abbrev exampleD3PrintedM2CharNeTwoBasis (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ModuleBarcodeBasis k (horizontalSlice (exampleD3PrintedBimodule k) 1) :=
  ⟨2, ![0, 1], ![3, 2], by decide, exampleD3PrintedM2CharNeTwoIso k h2⟩
/-- For `(2 : k) ≠ 0`, printed slice `1` has diagram `{(0, 3), (1, 2)}` and splits accordingly. -/
theorem exampleD3PrintedM2_char_ne_two_iso (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    persistenceDiagram k (horizontalSlice (exampleD3PrintedBimodule k) 1) = {(0, 3), (1, 2)} ∧
      Nonempty (horizontalSlice (exampleD3PrintedBimodule k) 1 ≅
        halfOpenIntervalModule k 0 3 ⊞ halfOpenIntervalModule k 1 2) := by
  let μ := exampleD3PrintedM2CharNeTwoBasis k h2
  refine ⟨?_, ⟨μ.iso ≪≫ biproduct.mapIso (fun | 0 => Iso.refl _ | 1 => Iso.refl _) ≪≫
    (biprodTwoIsoBiproduct (hoMod k (n := 4) 0 3) (hoMod k (n := 4) 1 2)).symm⟩⟩
  rw [← μ.diagram_eq_persistenceDiagram]
  change Finset.univ.val.map (fun j : Fin 2 ↦ ((![0, 1] : Fin 2 → Fin 5) j,
    (![3, 2] : Fin 2 → Fin 5) j)) = {(0, 3), (1, 2)}; decide

/-! ### 4. Repaired `ZMod 2` Two-Parameter Persistence Module and Diamond Graphcode -/

private def d3M3Retract (k : Type u) [CommRing k] :
    IntervalRetractSystem k (exampleD3M3 k) 1 ![0] ![2] :=
  { hlt := by decide, gen := fun _ ↦ fun | 0 | 1 => (1 : k) | _ => 0
    proj := fun _ ↦ fun | 0 | 1 => LinearMap.id | _ => 0
    hgen := fun s r _ ↦ by fin_cases s; fin_cases r <;> rfl
    hproj := fun s r ↦ by
      fin_cases s; fin_cases r <;> dsimp [exampleD3M3] <;> intro hj _ <;>
        first | rfl | exact absurd hj (by decide)
    horth := fun s t i ↦ by
      fin_cases s; fin_cases t; fin_cases i <;> dsimp [exampleD3M3] <;> intro his _ <;>
        first | rfl | exact absurd his (by decide)
    hsum := fun i x ↦ by
      fin_cases i <;> first | (funext z; exact z.elim0) |
        (refine (sum1_pos _ (by decide)).trans ?_; let xk : k := x; exact mul_one xk) }
/-- Explicit interval-biproduct isomorphism for `exampleD3M3 k`. -/
noncomputable def exampleD3IsoM3 (k : Type u) [CommRing k] : exampleD3M3 k ≅
    ⨁ fun s : Fin 1 ↦ halfOpenIntervalModule k (![0] s) (![2] s) := (d3M3Retract k).iso
/-- Canonical single-bar `ModuleBarcodeBasis` of `exampleD3M3 k` with bar `(0, 2)`. -/
noncomputable abbrev exampleD3BasisM3 (k : Type u) [CommRing k] :
    ModuleBarcodeBasis k (exampleD3M3 k) := ⟨1, ![0], ![2], by decide, exampleD3IsoM3 k⟩
/-- Vertical morphism `exampleD1N k ⟶ exampleD3M3 k` (`id` at `0`, `v ↦ v 0 + v 1` at `1`). -/
@[expose] def exampleD3RepairedPhi2 (k : Type u) [CommRing k] : exampleD1N k ⟶ exampleD3M3 k where
  app | 0 => 𝟙 (ModuleCat.of k k)
      | 1 => ModuleCat.ofHom (LinearMap.proj (R := k) (φ := fun _ : Fin 2 ↦ k) 0 +
          LinearMap.proj (R := k) (φ := fun _ : Fin 2 ↦ k) 1) | 2 | 3 => 0
  naturality {i j} f := by
    fin_cases i <;> fin_cases j <;> dsimp only at f ⊢ <;> first
      | rfl | exact absurd (leOfHom f) (by decide)
      | (apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; simp [exampleD1N, exampleD3M3])
/-- Slice diagram `Fin 3 ⥤ (Fin 4 ⥤ ModuleCat (ZMod 2))` of the repaired `ZMod 2` bimodule. -/
@[expose] def exampleD3RepairedDiagram : Fin 3 ⥤ (Fin 4 ⥤ ModuleCat (ZMod 2)) where
  obj | 0 => exampleD1M (ZMod 2) | 1 => exampleD1N (ZMod 2) | 2 => exampleD3M3 (ZMod 2)
  map {i j} h := match i, j with
    | 0, 0 | 1, 1 | 2, 2 => 𝟙 _ | 0, 1 => exampleD1Phi (ZMod 2)
    | 1, 2 => exampleD3RepairedPhi2 (ZMod 2)
    | 0, 2 => exampleD1Phi (ZMod 2) ≫ exampleD3RepairedPhi2 (ZMod 2)
    | 1, 0 | 2, 0 | 2, 1 => absurd (leOfHom h) (by decide)
  map_id i := by fin_cases i <;> rfl
  map_comp {i j l} f g := by
    fin_cases i <;> fin_cases j <;> fin_cases l <;> dsimp only at f g ⊢ <;> first
      | rfl | (simp; done) | exact absurd (leOfHom f) (by decide)
      | exact absurd (leOfHom g) (by decide)
/-- Repaired `3 × 4` two-parameter persistence module over `ZMod 2`. -/
@[expose] def exampleD3RepairedBimodule : Fin 3 × Fin 4 ⥤ ModuleCat (ZMod 2) :=
  Functor.uncurry.obj exampleD3RepairedDiagram
/-- Slice bar counts `0 ↦ 1`, `1 ↦ 2`, `2 ↦ 1` for `exampleD3RepairedBases`. -/
abbrev exampleD3RepairedLen : Fin 3 → ℕ | 0 => 1 | 1 => 2 | 2 => 1
/-- Slice birth endpoints for `exampleD3RepairedBases`. -/
abbrev exampleD3RepairedBirth : (i : Fin 3) → Fin (exampleD3RepairedLen i) → Fin 5
  | 0 => ![1] | 1 => ![0, 1] | 2 => ![0]
/-- Slice death endpoints for `exampleD3RepairedBases`. -/
abbrev exampleD3RepairedDeath : (i : Fin 3) → Fin (exampleD3RepairedLen i) → Fin 5
  | 0 => ![3] | 1 => ![3, 2] | 2 => ![2]
/-- Slice interval-biproduct isomorphisms for `exampleD3RepairedBimodule`. -/
noncomputable def exampleD3RepairedSliceIso : (i : Fin 3) →
    horizontalSlice exampleD3RepairedBimodule i ≅ ⨁ fun s : Fin (exampleD3RepairedLen i) ↦
      halfOpenIntervalModule (ZMod 2) (exampleD3RepairedBirth i s) (exampleD3RepairedDeath i s)
  | 0 => uncurrySliceIso exampleD3RepairedDiagram 0 ≪≫ exampleD1IsoM (ZMod 2)
  | 1 => uncurrySliceIso exampleD3RepairedDiagram 1 ≪≫ exampleD1IsoN (ZMod 2)
  | 2 => uncurrySliceIso exampleD3RepairedDiagram 2 ≪≫ exampleD3IsoM3 (ZMod 2)
/-- Canonical horizontal slice barcode bases of `exampleD3RepairedBimodule`. -/
noncomputable abbrev exampleD3RepairedBases (i : Fin 3) :
    ModuleBarcodeBasis (ZMod 2) (horizontalSlice exampleD3RepairedBimodule i) :=
  ⟨exampleD3RepairedLen i, exampleD3RepairedBirth i, exampleD3RepairedDeath i,
    by fin_cases i <;> decide, exampleD3RepairedSliceIso i⟩
/-- Layered `TwoParamGraphcode` of `exampleD3RepairedBimodule` in `exampleD3RepairedBases`. -/
noncomputable abbrev exampleD3RepairedGraphcode : TwoParamGraphcode (ZMod 2) 3 4 :=
  twoParamGraphcodeOf exampleD3RepairedBimodule exampleD3RepairedBases
local instance instNeZeroRepairedLen (i : Fin 3) :
    NeZero (exampleD3RepairedGraphcode.sliceLen i) := ⟨by fin_cases i <;> decide⟩
/-- Slice bar lengths and endpoints of `exampleD3RepairedGraphcode`. -/
theorem exampleD3Repaired_bars : let G := exampleD3RepairedGraphcode
    G.sliceLen 0 = 1 ∧ G.sliceLen 1 = 2 ∧ G.sliceLen 2 = 1 ∧ G.bars 0 0 = (1, 3) ∧
      G.bars 1 0 = (0, 3) ∧ G.bars 1 1 = (1, 2) ∧ G.bars 2 0 = (0, 2) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- Overlap matrix `stepWeights 0` from slice `0` to slice `1` has entries `1, 1`. -/
theorem exampleD3Repaired_stepWeights_zero :
    exampleD3RepairedGraphcode.stepWeights 0 (by decide) 0 0 = 1 ∧
      exampleD3RepairedGraphcode.stepWeights 0 (by decide) 1 0 = 1 := by
  let B := exampleD3RepairedBases
  have h0 := uncurrySlice_morphismMatrix_eq exampleD3RepairedDiagram 0 (by decide)
    (exampleD1BasisM (ZMod 2)) (exampleD1BasisN (ZMod 2))
    (hlt₁ := (B 0).birth_lt_death) (hlt₂ := (B 1).birth_lt_death)
  have hphi := exampleD1Phi_morphismMatrix (ZMod 2)
  exact ⟨(congrFun (congrFun h0 0) 0).trans hphi.1, (congrFun (congrFun h0 1) 0).trans hphi.2⟩
/-- Overlap matrix `stepWeights 1` from slice `1` to slice `2` has entries `1, 1`. -/
theorem exampleD3Repaired_stepWeights_one :
    exampleD3RepairedGraphcode.stepWeights 1 (by decide) 0 0 = 1 ∧
      exampleD3RepairedGraphcode.stepWeights 1 (by decide) 0 1 = 1 := by
  let B := exampleD3RepairedBases
  have h1 := uncurrySlice_morphismMatrix_eq exampleD3RepairedDiagram 1 (by decide)
    (exampleD1BasisN (ZMod 2)) (exampleD3BasisM3 (ZMod 2))
    (hlt₁ := (B 1).birth_lt_death) (hlt₂ := (B 2).birth_lt_death)
  let f := morphismMatrix_toBasis_eq (d1RetractN (ZMod 2)) (d3M3Retract (ZMod 2))
    (exampleD3RepairedPhi2 (ZMod 2))
  refine ⟨(congrFun (congrFun h1 0) 0).trans (f 0 0 (by decide) 1 ?_),
    (congrFun (congrFun h1 0) 1).trans (f 0 1 (by decide) 1 ?_)⟩ <;>
  · intro i; fin_cases i <;> dsimp [d1RetractN, d3M3Retract, exampleD3RepairedPhi2] <;>
      intro his hit <;> first | rfl | exact absurd his (by decide) | exact absurd hit (by decide)
/-- Four-edge characterization of `twoParamGraphcodeSimpleGraph exampleD3RepairedGraphcode`. -/
theorem exampleD3Repaired_simpleGraph_adj_iff
    (u v : Σ i : Fin 3, Fin (exampleD3RepairedGraphcode.sliceLen i)) :
    (twoParamGraphcodeSimpleGraph exampleD3RepairedGraphcode).Adj u v ↔
      (u = ⟨0, 0⟩ ∧ (v = ⟨1, 0⟩ ∨ v = ⟨1, 1⟩)) ∨ (v = ⟨0, 0⟩ ∧ (u = ⟨1, 0⟩ ∨ u = ⟨1, 1⟩)) ∨
        (v = ⟨2, 0⟩ ∧ (u = ⟨1, 0⟩ ∨ u = ⟨1, 1⟩)) ∨ (u = ⟨2, 0⟩ ∧ (v = ⟨1, 0⟩ ∨ v = ⟨1, 1⟩)) := by
  let G := exampleD3RepairedGraphcode; let gr := twoParamGraphcodeSimpleGraph G
  have hw0 := exampleD3Repaired_stepWeights_zero; have hw1 := exampleD3Repaired_stepWeights_one
  have hns : ∀ {a b : Σ i : Fin 3, Fin (G.sliceLen i)},
      |((a.1.val : ℤ) - (b.1.val : ℤ))| ≠ 1 → ¬ gr.Adj a b :=
    fun hne h ↦ hne (twoParamGraphcodeSimpleGraph_layer_dist G h)
  let st := twoParamGraphcodeSimpleGraph_adj_step_iff G
  have h00 := (st 0 (by decide) 0 0).mpr hw0.1; have h01 := (st 0 (by decide) 0 1).mpr hw0.2
  have h10 := (st 1 (by decide) 0 0).mpr hw1.1; have h11 := (st 1 (by decide) 1 0).mpr hw1.2
  rcases u with ⟨iu, su⟩; rcases v with ⟨iv, sv⟩
  fin_cases iu <;> fin_cases iv <;> fin_cases su <;> fin_cases sv <;> first
    | exact iff_of_false (hns (by decide)) (by decide) | exact iff_of_true h00 (by decide)
    | exact iff_of_true h01 (by decide) | exact iff_of_true h00.symm (by decide)
    | exact iff_of_true h01.symm (by decide) | exact iff_of_true h10 (by decide)
    | exact iff_of_true h11 (by decide) | exact iff_of_true h10.symm (by decide)
    | exact iff_of_true h11.symm (by decide)
/-- Unweighted graphcode reconstruction recovers `exampleD3RepairedBimodule` up to isomorphism. -/
theorem exampleD3Repaired_reconstruct_iso :
    Nonempty (exampleD3RepairedBimodule ≅ reconstructTwoParamFromSimpleGraph
      exampleD3RepairedGraphcode.sliceLen exampleD3RepairedGraphcode.bars
      (twoParamGraphcodeSimpleGraph exampleD3RepairedGraphcode)) :=
  reconstructTwoParamFromSimpleGraph_iso exampleD3RepairedBimodule exampleD3RepairedBases
end Papers.arxiv_2405_14302
