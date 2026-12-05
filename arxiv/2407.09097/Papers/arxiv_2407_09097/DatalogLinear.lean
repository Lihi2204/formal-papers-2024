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


public import Papers.arxiv_2407_09097.DatalogReduction
public import Papers.arxiv_2407_09097.Algorithms
public import CslibFrontier.Logics.FirstOrder.Problems.Coloring
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Conjecture 5.1 (Dalmau–Opršal) and `ℤ`-Affine Soundness

This module defines the integer linear-equation template `ZLinLang` / `zLinTemplate`, states
**Conjecture 5.1** (`DalmauOprsalConjecture`), and proves the Dalmau–Opršal soundness theorem
`zAffineSolves_of_datalogUnionReduces_Z`: if `CSP(A)` is Datalog$^\cup$-reducible to `CSP(ℤ)`,
then `ℤ`-affine `k`-consistency solves `CSP(A)` for some constant `k ≥ 1`.
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset CategoryTheory
open Cslib.Logic Cslib.Logic.FO

/-! ### Conjecture 5.1 (Dalmau–Opršal) and `ℤ`-Affine Soundness -/

/-- Relational signature of `CSP(ℤ)` (linear equations over `ℤ`: `x + y = z` and `x = 1`). -/
inductive ZLinRel : ℕ → Type
  | add3 : ZLinRel 3
  | eqOne : ZLinRel 1
  deriving DecidableEq

/-- First-order relational language for `CSP(ℤ)`. -/
@[expose] def ZLinLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := ZLinRel

instance instIsRelationalZLinLang : ZLinLang.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Standard template structure `(ℤ; x + y = z, x = 1)` for `CSP(ℤ)`. -/
@[instance_reducible]
def zLinTemplate : ZLinLang.Structure ℤ where
  funMap fn := isEmptyElim fn
  RelMap
    | .add3, xs => xs 0 + xs 1 = xs 2
    | .eqOne, xs => xs 0 = 1

/-- **Conjecture 5.1 (`con:s3-or-Z`, Dalmau–Opršal [2024])**: For every finite relational
structure `A` over a finite signature, either `ThreeColorable` (`CSP(K_3)`) is
Datalog$^\cup$-reducible to `CSP(A)`, or `CSP(A)` is Datalog$^\cup$-reducible to `CSP(ℤ)`. -/
def DalmauOprsalConjecture : Prop :=
  let _ : ZLinLang.Structure ℤ := zLinTemplate
  ∀ (L : Language.{0, 0}) [L.IsRelational] [Finite (Σ r, L.Relations r)]
    (A : Type) [Fintype A] [L.Structure A],
    DatalogUnionReduces Cslib.Logic.FO.graph.ThreeColorable.{0} (CSPClass L A) ∨
    DatalogUnionReduces (CSPClass L A) (CSPClass ZLinLang ℤ)

/-- Unfolding lemma for `DalmauOprsalConjecture`. -/
theorem dalmauOprsalConjecture_iff :
    let _ : ZLinLang.Structure ℤ := zLinTemplate
    DalmauOprsalConjecture ↔
      ∀ (L : Language.{0, 0}) [L.IsRelational] [Finite (Σ r, L.Relations r)]
        (A : Type) [Fintype A] [L.Structure A],
        DatalogUnionReduces Cslib.Logic.FO.graph.ThreeColorable.{0} (CSPClass L A) ∨
        DatalogUnionReduces (CSPClass L A) (CSPClass ZLinLang ℤ) := by
  rfl

/-- **Dalmau–Opršal [2024] Soundness (`journalVersion.tex:1983`)**: If `CSP(A)` is
Datalog$^\cup$-reducible to `CSP(ℤ)`, then there exists a constant `k ≥ 1` such that `ℤ`-affine
`k`-consistency solves `CSP(A)`. -/
theorem zAffineSolves_of_datalogUnionReduces_Z {L : Language.{0, 0}}
    (A : Type) [Fintype A] [L.Structure A]
    (hred : let _ : ZLinLang.Structure ℤ := zLinTemplate
      DatalogUnionReduces (CSPClass L A) (CSPClass ZLinLang ℤ)) :
    ∃ k : ℕ, 1 ≤ k ∧ ZAffineSolves L A (fun _ ↦ k) := by
  classical
  let _ : ZLinLang.Structure ℤ := zLinTemplate
  obtain ⟨I, hI⟩ := datalogUnionReduces_iff.mp hred
  have hA_in : Bundled.of (c := L.Structure) A ∈ CSPClass L A :=
    mem_cspClass_iff.mpr (inCSP_iff.mpr ⟨Hom.id L A⟩)
  have hIA_in : InCSP ZLinLang ℤ (I.Model A) :=
    mem_cspClass_iff.mp
      ((@hI (Bundled.of (c := L.Structure) A) (inferInstanceAs (Finite A))).mp hA_in)
  obtain ⟨hA⟩ := inCSP_iff.mp hIA_in
  let maxRuleVars : ℕ := I.prog.rules.foldr (fun r m ↦ max r.numVars m) 0
  let maxSortAr : ℕ :=
    (Finset.univ : Finset (Fin I.numSorts)).sup fun s ↦ I.prog.idbArity (I.sortDom s)
  let k : ℕ := max 1 (max maxRuleVars (3 * maxSortAr))
  have hk1 : 1 ≤ k := le_max_left 1 _
  have hk_rule : ∀ r ∈ I.prog.rules, r.numVars ≤ k := by
    intro r hr
    have hle : r.numVars ≤ maxRuleVars := by
      suffices h : ∀ l : List (DatalogRule L I.prog.numIDB I.prog.idbArity),
          r ∈ l → r.numVars ≤ l.foldr (fun r m ↦ max r.numVars m) 0 from h I.prog.rules hr
      intro l hl
      induction l with
      | nil => cases hl
      | cons x xs ih =>
        rcases List.mem_cons.mp hl with rfl | hxs
        · exact le_max_left _ _
        · exact (ih hxs).trans (le_max_right _ _)
    exact hle.trans ((le_max_left _ _).trans (le_max_right 1 _))
  have hk_sort : ∀ s : Fin I.numSorts, I.prog.idbArity (I.sortDom s) ≤ maxSortAr :=
    fun s ↦ Finset.le_sup (f := fun s ↦ I.prog.idbArity (I.sortDom s)) (Finset.mem_univ s)
  refine ⟨k, hk1, zAffineSolves_iff.mpr fun B _ _ ↦ ⟨fun hacc ↦ ?_, zAffineAccepts_of_inCSP k⟩⟩
  obtain ⟨z, hz⟩ := zAffineAccepts_iff.mp hacc
  obtain ⟨hz_supp, hz_sum, hz_sub⟩ := isZAffineSolution_iff.mp hz
  have hkc := isKConsistent_iff.mp (isKConsistent_kConsistency L B A k)
  -- Marginal equation holds for ALL `g` (also `g ∉ κ_k(Y)` by down-closure).
  have hz_sub_all : ∀ (X Y : {Z : Finset B // Z.card ≤ k}) (hYX : Y.1 ⊆ X.1)
      (g : PartialHom L (B := B) (A := A) Y.1),
      ∑ f ∈ (partialHomFinset (L := L) (B := B) (A := A) X.1).filter
        (fun f ↦ f.restrict hYX = g), z ⟨X, f⟩ = z ⟨Y, g⟩ := by
    intro X Y hYX g
    by_cases hg : g ∈ kConsistency L B A k Y
    · exact hz_sub X Y hYX g hg
    · rw [hz_supp Y g hg]
      refine Finset.sum_eq_zero fun f hf ↦ ?_
      have hfg : f.restrict hYX = g := (Finset.mem_filter.mp hf).2
      exact hz_supp X f fun hfK ↦ hg (hfg ▸ hkc.2 X Y hYX f hfK)
  -- Key Datalog preservation lemma: `k`-consistent partial homomorphisms push every derived tuple
  -- from `B` to `A`!
  have hpush_step : ∀ (n : ℕ) (p : Fin I.prog.numIDB) (t : Fin (I.prog.idbArity p) → B)
      (X : {Z : Finset B // Z.card ≤ k}) (htX : ∀ i, t i ∈ X.1)
      (f : PartialHom L (B := B) (A := A) X.1) (hf : f ∈ kConsistency L B A k X),
      t ∈ I.prog.evalStep B n p →
      (fun i ↦ f ⟨t i, htX i⟩) ∈ I.prog.evalStep A n p := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ _ h; cases h
    | succ n ih =>
      intro p t X htX f hf ht
      rcases ht with hprev | ⟨r, hr, rfl, val, hhead, hbody⟩
      · exact Or.inl (ih p t X htX f hf hprev)
      · right
        let S : Finset B := Finset.univ.image t
        have hSX : S ⊆ X.1 := fun b hb ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb; exact htX i
        let U : Finset B := Finset.univ.image val
        have hSU : S ⊆ U := fun b hb ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
          exact Finset.mem_image.mpr ⟨r.headArgs i, Finset.mem_univ _, hhead i⟩
        have hUcard : U.card ≤ k :=
          Finset.card_image_le.trans (by simpa using hk_rule r hr)
        have hScard : S.card ≤ k := (Finset.card_le_card hSU).trans hUcard
        have hfS : f.restrict hSX ∈ kConsistency L B A k ⟨S, hScard⟩ :=
          hkc.2 X ⟨S, hScard⟩ hSX f hf
        obtain ⟨g, hgK, hg_res⟩ := hkc.1 ⟨U, hUcard⟩ ⟨S, hScard⟩ hSU (f.restrict hSX) hfS
        let valA : Fin r.numVars → A :=
          fun v ↦ g ⟨val v, Finset.mem_image_of_mem val (Finset.mem_univ v)⟩
        refine ⟨r, hr, rfl, valA, fun i ↦ ?_, fun a ha ↦ ?_⟩
        · have hmemS : t i ∈ S := Finset.mem_image_of_mem t (Finset.mem_univ i)
          have hg1 : g ⟨val (r.headArgs i),
              Finset.mem_image_of_mem val (Finset.mem_univ (r.headArgs i))⟩ =
              (g.restrict hSU) ⟨t i, hmemS⟩ := by
            change g _ = g ⟨t i, hSU hmemS⟩
            exact congrArg g (Subtype.ext (hhead i))
          dsimp only [valA]
          rw [hg1, hg_res]
          rfl
        · have hab := hbody a ha
          cases a with
          | edb R args =>
            exact g.map_rel R
              (fun i ↦ ⟨val (args i), Finset.mem_image_of_mem val (Finset.mem_univ (args i))⟩) hab
          | idb q args =>
            exact ih q (fun i ↦ val (args i)) ⟨U, hUcard⟩
              (fun i ↦ Finset.mem_image_of_mem val (Finset.mem_univ (args i))) g hgK hab
          | eq u v => exact congrArg g (Subtype.ext hab)
  have hpush_eval : ∀ (p : Fin I.prog.numIDB) (t : Fin (I.prog.idbArity p) → B)
      (X : {Z : Finset B // Z.card ≤ k}) (htX : ∀ i, t i ∈ X.1)
      (f : PartialHom L (B := B) (A := A) X.1) (hf : f ∈ kConsistency L B A k X),
      t ∈ I.prog.eval B p → (fun i ↦ f ⟨t i, htX i⟩) ∈ I.prog.eval A p := by
    rintro p t X htX f hf ⟨n, hn⟩
    exact ⟨n, hpush_step n p t X htX f hf hn⟩
  -- For each `u ∈ I.Model B`, define its support `supp u ⊆ B` of size `≤ maxSortAr ≤ k`.
  let supp (u : I.Model B) : {Z : Finset B // Z.card ≤ k} :=
    ⟨Finset.univ.image u.2.1,
      Finset.card_image_le.trans (by
        have hle := hk_sort u.1
        have h3 : maxSortAr ≤ k := by omega
        simpa using hle.trans h3)⟩
  have hmem_supp : ∀ (u : I.Model B) (i : Fin (I.prog.idbArity (I.sortDom u.1))),
      u.2.1 i ∈ (supp u).1 := fun u i ↦ Finset.mem_image_of_mem u.2.1 (Finset.mem_univ i)
  -- Push `u ∈ I.Model B` along `f ∈ κ_k(supp u)` to `I.Model A`.
  let pushVal (u : I.Model B) (f : PartialHom L (B := B) (A := A) (supp u).1) : ℤ :=
    if hf : f ∈ kConsistency L B A k (supp u) then
      hA ⟨u.1, fun i ↦ f ⟨u.2.1 i, hmem_supp u i⟩,
        hpush_eval (I.sortDom u.1) u.2.1 (supp u) (hmem_supp u) f hf u.2.2⟩
    else 0
  -- Define candidate homomorphism `hB : I.Model B → ℤ` by affine averaging!
  let hBfun : I.Model B → ℤ := fun u ↦
    ∑ f ∈ partialHomFinset (L := L) (B := B) (A := A) (supp u).1,
      z ⟨supp u, f⟩ * pushVal u f
  -- Reindexing helper: for any `U ⊇ supp u` with `#U ≤ k`, `hBfun u` equals the sum over `U`.
  have hB_eq_over : ∀ (u : I.Model B) (U : {Z : Finset B // Z.card ≤ k})
      (hsub : (supp u).1 ⊆ U.1),
      hBfun u = ∑ f ∈ partialHomFinset (L := L) (B := B) (A := A) U.1,
        z ⟨U, f⟩ * pushVal u (f.restrict hsub) := by
    intro u U hsub
    dsimp only [hBfun]
    have hstep : ∀ g ∈ partialHomFinset (L := L) (B := B) (A := A) (supp u).1,
        z ⟨supp u, g⟩ * pushVal u g =
        ∑ f ∈ (partialHomFinset (L := L) (B := B) (A := A) U.1).filter
          (fun f ↦ f.restrict hsub = g), z ⟨U, f⟩ * pushVal u (f.restrict hsub) := by
      intro g _
      rw [← hz_sub_all U (supp u) hsub g, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f hf ↦ ?_
      rw [(Finset.mem_filter.mp hf).2]
    rw [Finset.sum_congr rfl hstep, ← Finset.sum_biUnion]
    · congr 1
      ext f
      simp only [mem_partialHomFinset, Finset.mem_biUnion, Finset.mem_filter, true_and, iff_true]
      exact ⟨f.restrict hsub, rfl⟩
    · intro g₁ _ g₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro f hf₁ hf₂
      simp only [Finset.mem_filter, mem_partialHomFinset, true_and] at hf₁ hf₂
      exact hne (hf₁.symm.trans hf₂)
  -- Verify `hBfun` is a `ZLinLang`-homomorphism `I.Model B →[ZLinLang] ℤ`!
  have hIB_in : InCSP ZLinLang ℤ (I.Model B) := by
    refine inCSP_iff.mpr ⟨{ toFun := hBfun
                            map_fun' := fun fn ↦ isEmptyElim fn
                            map_rel' := fun {r} R xs hxs ↦ ?_ }⟩
    obtain ⟨c, hc, hs, hmem⟩ := hxs
    match r, R with
    | 1, .eqOne =>
      change hBfun (xs 0) = 1
      dsimp only [hBfun]
      have hterm : ∀ f ∈ partialHomFinset (L := L) (B := B) (A := A) (supp (xs 0)).1,
          z ⟨supp (xs 0), f⟩ * pushVal (xs 0) f = z ⟨supp (xs 0), f⟩ := by
        intro f _
        by_cases hf : f ∈ kConsistency L B A k (supp (xs 0))
        · simp only [pushVal, hf, ↓reduceDIte]
          let uA : I.Model A := ⟨(xs 0).1, fun i ↦ f ⟨(xs 0).2.1 i, hmem_supp (xs 0) i⟩,
            hpush_eval _ _ _ _ f hf (xs 0).2.2⟩
          have hrelA : RelMap (L := ZLinLang) (M := I.Model A) ZLinRel.eqOne ![uA] := by
            refine ⟨c, hc, fun j ↦ by fin_cases j; exact hs 0, ?_⟩
            have hres := hpush_eval c.pred
              (fun i ↦ ((xs (c.proj i).1).2.1
                (Fin.cast (congrArg (fun s ↦ I.prog.idbArity (I.sortDom s))
                  (hs (c.proj i).1).symm) (c.proj i).2)))
              (supp (xs 0))
              (fun i ↦ by
                have hmi := hmem_supp (xs (c.proj i).1)
                  (Fin.cast (congrArg (fun s ↦ I.prog.idbArity (I.sortDom s))
                    (hs (c.proj i).1).symm) (c.proj i).2)
                exact Finset.mem_of_subset (by rw [Fin.eq_zero (c.proj i).1]) hmi)
              f hf hmem
            convert hres using 1
            funext i
            suffices ∀ (j : Fin 1) (idx : Fin (I.prog.idbArity (I.sortDom (c.sorts j))))
                (h1 : I.prog.idbArity (I.sortDom (c.sorts j)) =
                  I.prog.idbArity (I.sortDom (![uA] j).1))
                (h2 : I.prog.idbArity (I.sortDom (c.sorts j)) =
                  I.prog.idbArity (I.sortDom (xs j).1))
                (h3 : (xs j).2.1 (Fin.cast h2 idx) ∈ (supp (xs 0)).1),
                (![uA] j).2.1 (Fin.cast h1 idx) = f ⟨(xs j).2.1 (Fin.cast h2 idx), h3⟩ from
              this (c.proj i).1 (c.proj i).2 _ _ _
            intro j idx h1 h2 h3
            fin_cases j
            rfl
          have h1 : hA uA = 1 := hA.map_rel' ZLinRel.eqOne ![uA] hrelA
          rw [h1, mul_one]
        · rw [hz_supp (supp (xs 0)) f hf, zero_mul]
      rw [Finset.sum_congr rfl hterm, hz_sum (supp (xs 0))]
    | 3, .add3 =>
      change hBfun (xs 0) + hBfun (xs 1) = hBfun (xs 2)
      let Uset : Finset B := (supp (xs 0)).1 ∪ (supp (xs 1)).1 ∪ (supp (xs 2)).1
      have hUcard : Uset.card ≤ k := by
        have h0 : (supp (xs 0)).1.card ≤ maxSortAr :=
          Finset.card_image_le.trans (by simpa using hk_sort (xs 0).1)
        have h1 : (supp (xs 1)).1.card ≤ maxSortAr :=
          Finset.card_image_le.trans (by simpa using hk_sort (xs 1).1)
        have h2 : (supp (xs 2)).1.card ≤ maxSortAr :=
          Finset.card_image_le.trans (by simpa using hk_sort (xs 2).1)
        have hu : Uset.card ≤
            (supp (xs 0)).1.card + (supp (xs 1)).1.card + (supp (xs 2)).1.card :=
          (Finset.card_union_le ((supp (xs 0)).1 ∪ (supp (xs 1)).1) (supp (xs 2)).1).trans
            (Nat.add_le_add_right (Finset.card_union_le (supp (xs 0)).1 (supp (xs 1)).1) _)
        omega
      let U : {Z : Finset B // Z.card ≤ k} := ⟨Uset, hUcard⟩
      have hsub0 : (supp (xs 0)).1 ⊆ U.1 :=
        Finset.subset_union_left.trans Finset.subset_union_left
      have hsub1 : (supp (xs 1)).1 ⊆ U.1 :=
        Finset.subset_union_right.trans Finset.subset_union_left
      have hsub2 : (supp (xs 2)).1 ⊆ U.1 := Finset.subset_union_right
      rw [hB_eq_over (xs 0) U hsub0, hB_eq_over (xs 1) U hsub1, hB_eq_over (xs 2) U hsub2,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [← mul_add]
      by_cases hf : f ∈ kConsistency L B A k U
      · have hf0 : f.restrict hsub0 ∈ kConsistency L B A k (supp (xs 0)) :=
          hkc.2 U (supp (xs 0)) hsub0 f hf
        have hf1 : f.restrict hsub1 ∈ kConsistency L B A k (supp (xs 1)) :=
          hkc.2 U (supp (xs 1)) hsub1 f hf
        have hf2 : f.restrict hsub2 ∈ kConsistency L B A k (supp (xs 2)) :=
          hkc.2 U (supp (xs 2)) hsub2 f hf
        simp only [pushVal, hf0, hf1, hf2, ↓reduceDIte]
        let uA : Fin 3 → I.Model A := fun j ↦
          let hsubj : (supp (xs j)).1 ⊆ U.1 := by fin_cases j <;> assumption
          let hfj : f.restrict hsubj ∈ kConsistency L B A k (supp (xs j)) :=
            hkc.2 U (supp (xs j)) hsubj f hf
          ⟨(xs j).1, fun i ↦ (f.restrict hsubj) ⟨(xs j).2.1 i, hmem_supp (xs j) i⟩,
            hpush_eval _ _ _ _ _ hfj (xs j).2.2⟩
        have hrelA : RelMap (L := ZLinLang) (M := I.Model A) ZLinRel.add3 uA := by
          refine ⟨c, hc, hs, ?_⟩
          have hmemU : ∀ i : Fin (I.prog.idbArity c.pred),
              (xs (c.proj i).1).2.1
                (Fin.cast (congrArg (fun s ↦ I.prog.idbArity (I.sortDom s))
                  (hs (c.proj i).1).symm) (c.proj i).2) ∈ U.1 := by
            intro i
            have hmi := hmem_supp (xs (c.proj i).1)
              (Fin.cast (congrArg (fun s ↦ I.prog.idbArity (I.sortDom s))
                (hs (c.proj i).1).symm) (c.proj i).2)
            refine Finset.mem_of_subset ?_ hmi
            generalize (c.proj i).1 = j
            fin_cases j
            · exact hsub0
            · exact hsub1
            · exact hsub2
          have hres := hpush_eval c.pred _ U hmemU f hf hmem
          convert hres using 1
          funext i
          suffices ∀ (j : Fin 3) (idx : Fin (I.prog.idbArity (I.sortDom (c.sorts j))))
              (h1 : I.prog.idbArity (I.sortDom (c.sorts j)) =
                I.prog.idbArity (I.sortDom (uA j).1))
              (h2 : I.prog.idbArity (I.sortDom (c.sorts j)) =
                I.prog.idbArity (I.sortDom (xs j).1))
              (h3 : (xs j).2.1 (Fin.cast h2 idx) ∈ U.1),
              (uA j).2.1 (Fin.cast h1 idx) = f ⟨(xs j).2.1 (Fin.cast h2 idx), h3⟩ from
            this (c.proj i).1 (c.proj i).2 _ _ _
          intro j idx h1 h2 h3
          fin_cases j <;> rfl
        have hadd : hA (uA 0) + hA (uA 1) = hA (uA 2) := hA.map_rel' ZLinRel.add3 uA hrelA
        exact congrArg (z ⟨U, f⟩ * ·) hadd
      · rw [hz_supp U f hf, zero_mul, zero_mul]
  exact mem_cspClass_iff.mp ((@hI (Bundled.of (c := L.Structure) B)
    (inferInstanceAs (Finite B))).mpr (mem_cspClass_iff.mpr hIB_in))

end Papers.arxiv_2407_09097
