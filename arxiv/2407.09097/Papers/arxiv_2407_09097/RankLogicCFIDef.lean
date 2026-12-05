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

public import Papers.arxiv_2407_09097.RankLogic
public import Papers.arxiv_2407_09097.Tseitin
import Papers.arxiv_2407_09097.ExpanderClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Inexpressibility of `CSP(ℤ_p^[r])` in Characteristic-`P` Rank Logic (Grädel–Pakusa 2019)

This module proves unconditionally under standard Lean axioms that for every set of primes `P`,
every prime `p ∉ P`, and every arity `r ≥ 3`, the coset-CSP `CSP(ℤ_p^[r])` is not definable in
characteristic-`P` rank logic `FPR_P` (`not_fprDefinable_cosetCSP_zmod`, used in Lemma 5.3):
- Relational `ℤ_p`-CFI structures `CFIPCarrier p H hreg lam` over `3`-regular `2`-connected
  `c`-closed expander graphs (`cubicExpander n`).
- Parameter-free `1`-dimensional FO-interpretation `cfiToCosetInterp` reducing `ℤ_p`-CFI
  distinguishing to `CSP(ℤ_p^[r])` (`inCSP_cfiToCosetInterp_iff`: satisfiable iff `∑ v, lam v = 0`).
- `FPR_P`-indistinguishability (`robEquiv_realize`) between the untwisted (`lam = 0`) and twisted
  (`lam = δ_{v₀}`) CFI structures via the splitting-field character-eigenspace intertwiner theorem
  (`matrix_rank_eq_of_char_intertwiner`).
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset SimpleGraph CategoryTheory
open Cslib.Logic Cslib.Logic.FO

/-! ### Relational Signature and `ℤ_p`-CFI Structures on `3`-Regular Graphs -/

/-- Relational signature for `ℤ_p`-CFI structures on `3`-regular oriented graphs. -/
inductive CFIPRel : ℕ → Type
  | isEdge : CFIPRel 1
  | isVert : CFIPRel 1
  | stepEdge : CFIPRel 2
  | inc (j : Fin 3) (s : Bool) : CFIPRel 2
  deriving DecidableEq

/-- Relational language for `ℤ_p`-CFI structures. -/
abbrev CFIPLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := CFIPRel

/-- `CFIPLang` is a purely relational language. -/
instance instIsRelationalCFIPLang : CFIPLang.IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Fixed `Fin 3`-enumeration of the edges incident to a vertex `v` in a `3`-regular graph `G`. -/
noncomputable def incEdge3 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hreg : ∀ v : V, (incEdgeFinset G v).card = 3) (v : V) (j : Fin 3) : G.edgeSet :=
  ((incEdgeFinset G v).equivFin.symm (finCongr (hreg v).symm j)).1

private theorem incEdge3_mem {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hreg : ∀ v : V, (incEdgeFinset G v).card = 3) (v : V) (j : Fin 3) :
    incEdge3 G hreg v j ∈ incEdgeFinset G v :=
  ((incEdgeFinset G v).equivFin.symm (finCongr (hreg v).symm j)).2

private theorem incEdge3_injective {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hreg : ∀ v : V, (incEdgeFinset G v).card = 3) (v : V) :
    Function.Injective (incEdge3 G hreg v) := by
  intro j₁ j₂ h
  have hsub : ((incEdgeFinset G v).equivFin.symm (finCongr (hreg v).symm j₁)) =
      ((incEdgeFinset G v).equivFin.symm (finCongr (hreg v).symm j₂)) := Subtype.ext h
  exact (finCongr (hreg v).symm).injective ((incEdgeFinset G v).equivFin.symm.injective hsub)

private theorem incEdge3_surj {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hreg : ∀ v : V, (incEdgeFinset G v).card = 3) (v : V) {e : G.edgeSet}
    (he : e ∈ incEdgeFinset G v) : ∃ j : Fin 3, incEdge3 G hreg v j = e := by
  refine ⟨finCongr (hreg v) ((incEdgeFinset G v).equivFin ⟨e, he⟩), ?_⟩
  simp [incEdge3]

private theorem sum_incEdge3_eq {V α : Type*} [Fintype V] [AddCommMonoid α] (G : SimpleGraph V)
    (hreg : ∀ v : V, (incEdgeFinset G v).card = 3) (v : V) (f : G.edgeSet → α) :
    ∑ j : Fin 3, f (incEdge3 G hreg v j) = ∑ e ∈ incEdgeFinset G v, f e := by
  refine Finset.sum_bij (fun j _ ↦ incEdge3 G hreg v j) (fun j _ ↦ incEdge3_mem G hreg v j)
    (fun _ _ _ _ h ↦ incEdge3_injective G hreg v h)
    (fun e he ↦ by obtain ⟨j, rfl⟩ := incEdge3_surj G hreg v he; exact ⟨j, Finset.mem_univ j, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Additive divergence of an edge assignment `σ : G.edgeSet → ZMod p` at vertex `v`. -/
noncomputable def divZMod (p : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : GraphOrientation G) (σ : G.edgeSet → ZMod p) (v : V) : ZMod p :=
  ∑ e ∈ incEdgeFinset G v, (incSign H v e : ZMod p) * σ e

/-- Helper declaration `divZMod_zero` for the `ℤ_p`-CFI construction. -/
theorem divZMod_zero (p : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : GraphOrientation G) (v : V) : divZMod p H 0 v = 0 := by
  simp [divZMod]

/-- Helper declaration `divZMod_add` for the `ℤ_p`-CFI construction. -/
theorem divZMod_add (p : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : GraphOrientation G) (σ₁ σ₂ : G.edgeSet → ZMod p) (v : V) :
    divZMod p H (σ₁ + σ₂) v = divZMod p H σ₁ v + divZMod p H σ₂ v := by
  simp only [divZMod, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Helper declaration `divZMod_neg` for the `ℤ_p`-CFI construction. -/
theorem divZMod_neg (p : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : GraphOrientation G) (σ : G.edgeSet → ZMod p) (v : V) :
    divZMod p H (-σ) v = -divZMod p H σ v := by
  simp [divZMod]

/-- Helper declaration `divZMod_sub` for the `ℤ_p`-CFI construction. -/
theorem divZMod_sub (p : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : GraphOrientation G) (σ₁ σ₂ : G.edgeSet → ZMod p) (v : V) :
    divZMod p H (σ₁ - σ₂) v = divZMod p H σ₁ v - divZMod p H σ₂ v := by
  rw [sub_eq_add_neg, divZMod_add, divZMod_neg, sub_eq_add_neg]

private theorem divZMod_smul (p : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : GraphOrientation G) (c : ZMod p) (σ : G.edgeSet → ZMod p) (v : V) :
    divZMod p H (c • σ) v = c * divZMod p H σ v := by
  simp only [divZMod, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ by ring

private theorem divZMod_eq_sum_all (p : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : GraphOrientation G) (σ : G.edgeSet → ZMod p) (v : V) :
    let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
    divZMod p H σ v = ∑ e : G.edgeSet, (incSign H v e : ZMod p) * σ e := by
  classical
  dsimp only [divZMod]
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  refine Finset.sum_subset (Finset.subset_univ (incEdgeFinset G v)) fun e _ he ↦ ?_
  rw [incSign_of_not_mem H (mt mem_incEdgeFinset.mpr he)]
  simp

private noncomputable def edgeFlowZMod (p : ℕ) {V : Type*} {G : SimpleGraph V}
    (H : GraphOrientation G) {u w : V} (hadj : G.Adj u w) : G.edgeSet → ZMod p :=
  let _ : DecidableEq V := Classical.decEq V
  let e₀ : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr hadj⟩
  fun e ↦ if e = e₀ then (incSign H u e₀ : ZMod p) else 0

private theorem divZMod_edgeFlowZMod (p : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (H : GraphOrientation G) {u w : V} (hadj : G.Adj u w) (x : V) :
    divZMod p H (edgeFlowZMod p H hadj) x =
      (if x = u then 1 else 0) - (if x = w then 1 else 0) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let e₀ : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr hadj⟩
  rw [divZMod_eq_sum_all]
  rw [Finset.sum_eq_single e₀]
  · simp only [edgeFlowZMod, e₀, ↓reduceIte]
    have hne : u ≠ w := G.ne_of_adj hadj
    rcases Sym2.eq_iff.mp (H.mk_eq e₀) with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · have hsu : incSign H u e₀ = 1 := by rw [← ht]; exact incSign_tail H e₀
      by_cases hxu : x = u
      · subst hxu
        change (incSign H x e₀ : ZMod p) * (incSign H x e₀ : ZMod p) = _
        rw [hsu]; simp [hne]
      · by_cases hxw : x = w
        · subst hxw
          have hx : incSign H x e₀ = -1 := by rw [← hh]; exact incSign_head H e₀
          change (incSign H x e₀ : ZMod p) * (incSign H u e₀ : ZMod p) = _
          rw [hsu, hx]; simp [hne.symm]
        · have hnot : x ∉ e₀.1 := by simp [e₀, hxu, hxw]
          change (incSign H x e₀ : ZMod p) * (incSign H u e₀ : ZMod p) = _
          rw [incSign_of_not_mem H hnot]; simp [hxu, hxw]
    · have hsu : incSign H u e₀ = -1 := by rw [← hh]; exact incSign_head H e₀
      by_cases hxu : x = u
      · subst hxu
        change (incSign H x e₀ : ZMod p) * (incSign H x e₀ : ZMod p) = _
        rw [hsu]; simp [hne]
      · by_cases hxw : x = w
        · subst hxw
          have hx : incSign H x e₀ = 1 := by rw [← ht]; exact incSign_tail H e₀
          change (incSign H x e₀ : ZMod p) * (incSign H u e₀ : ZMod p) = _
          rw [hsu, hx]; simp [hne.symm]
        · have hnot : x ∉ e₀.1 := by simp [e₀, hxu, hxw]
          change (incSign H x e₀ : ZMod p) * (incSign H u e₀ : ZMod p) = _
          rw [incSign_of_not_mem H hnot]; simp [hxu, hxw]
  · intro e _ hne
    simp [edgeFlowZMod, e₀, hne]
  · intro h; exact absurd (Finset.mem_univ e₀) h

/-- Helper declaration `walkFlowZMod` for the `ℤ_p`-CFI construction. -/
noncomputable def walkFlowZMod (p : ℕ) {V : Type*} {G : SimpleGraph V}
    (H : GraphOrientation G) {X : Finset G.edgeSet} :
    ∀ {a b : V}, (delGraph G X).Walk a b → G.edgeSet → ZMod p
  | _, _, .nil => 0
  | _, _, .cons hadj w => edgeFlowZMod p H (delGraph_adj.mp hadj).1 + walkFlowZMod p H w

/-- Helper declaration `divZMod_walkFlowZMod` for the `ℤ_p`-CFI construction. -/
theorem divZMod_walkFlowZMod (p : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (H : GraphOrientation G) {X : Finset G.edgeSet} {a b : V}
    (w : (delGraph G X).Walk a b) (x : V) :
    divZMod p H (walkFlowZMod p H w) x = (if x = a then 1 else 0) - (if x = b then 1 else 0) := by
  induction w with
  | nil => simp [walkFlowZMod, divZMod_zero]
  | @cons u v z hadj w ih =>
    simp only [walkFlowZMod, divZMod_add, divZMod_edgeFlowZMod, ih]
    ring

/-- Helper declaration `walkFlowZMod_eq_zero_of_mem` for the `ℤ_p`-CFI construction. -/
theorem walkFlowZMod_eq_zero_of_mem (p : ℕ) {V : Type*} {G : SimpleGraph V}
    (H : GraphOrientation G) {X : Finset G.edgeSet} {a b : V}
    (w : (delGraph G X).Walk a b) {e : G.edgeSet} (he : e ∈ X) :
    walkFlowZMod p H w e = 0 := by
  induction w with
  | nil => rfl
  | @cons u v z hadj w ih =>
    simp only [walkFlowZMod, Pi.add_apply, ih, add_zero]
    classical
    obtain ⟨hadjG, hnotX⟩ := delGraph_adj.mp hadj
    have hne : e ≠ ⟨s(u, v), G.mem_edgeSet.mpr hadjG⟩ := fun h ↦ hnotX (h ▸ he)
    simp [edgeFlowZMod, hne]

/-- Carrier of the `ℤ_p`-CFI structure `CFI_p(G, H, lam)`. -/
abbrev CFIPCarrier (p : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : GraphOrientation G) (hreg : ∀ v : V, (incEdgeFinset G v).card = 3)
    (lam : V → ZMod p) : Type _ :=
  (G.edgeSet × ZMod p) ⊕
    (Σ v : V, {a : Fin 3 → ZMod p //
      ∑ j : Fin 3, (incSign H v (incEdge3 G hreg v j) : ZMod p) * a j = lam v})

/-- Helper declaration `instFiniteCFIPCarrier` for the `ℤ_p`-CFI construction. -/
instance instFiniteCFIPCarrier (p : ℕ) [NeZero p] {V : Type*} [Fintype V]
    {G : SimpleGraph V} (H : GraphOrientation G)
    (hreg : ∀ v : V, (incEdgeFinset G v).card = 3) (lam : V → ZMod p) :
    Finite (CFIPCarrier p H hreg lam) := by
  let _ : Finite G.edgeSet := Subtype.finite
  infer_instance

/-- Relational `CFIPLang`-structure on `CFIPCarrier p H hreg lam`. -/
@[instance_reducible]
noncomputable def cfiPStruct (p : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : GraphOrientation G) (hreg : ∀ v : V, (incEdgeFinset G v).card = 3)
    (lam : V → ZMod p) : CFIPLang.Structure (CFIPCarrier p H hreg lam) where
  funMap fn := isEmptyElim fn
  RelMap {n} R xs :=
    match n, R with
    | 1, .isEdge => ∃ e g, xs 0 = .inl (e, g)
    | 1, .isVert => ∃ w, xs 0 = .inr w
    | 2, .stepEdge => ∃ e g, xs 0 = .inl (e, g) ∧ xs 1 = .inl (e, g + 1)
    | 2, .inc j s =>
      ∃ e g v a ha, xs 0 = .inl (e, g) ∧ xs 1 = .inr ⟨v, a, ha⟩ ∧
        incEdge3 G hreg v j = e ∧ (incSign H v e = 1 ↔ s = true) ∧ a j = g

/-- Global shift isomorphism `CFIPCarrier ... lam₁ ≃[CFIPLang] CFIPCarrier ... lam₂` induced by
`σ : G.edgeSet → ZMod p` whenever `lam₁ + divZMod σ = lam₂`. -/
noncomputable def cfiPShiftEquiv (p : ℕ) {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : GraphOrientation G) (hreg : ∀ v : V, (incEdgeFinset G v).card = 3)
    {lam₁ lam₂ : V → ZMod p} (σ : G.edgeSet → ZMod p)
    (hlam : ∀ v : V, lam₁ v + divZMod p H σ v = lam₂ v) :
    let _ := cfiPStruct p H hreg lam₁
    let _ := cfiPStruct p H hreg lam₂
    CFIPCarrier p H hreg lam₁ ≃[CFIPLang] CFIPCarrier p H hreg lam₂ := by
  let _ := cfiPStruct p H hreg lam₁
  let _ := cfiPStruct p H hreg lam₂
  have hsum_add : ∀ (v : V) (a : Fin 3 → ZMod p),
      ∑ j : Fin 3, (incSign H v (incEdge3 G hreg v j) : ZMod p) * a j = lam₁ v →
      ∑ j : Fin 3, (incSign H v (incEdge3 G hreg v j) : ZMod p) *
        (a j + σ (incEdge3 G hreg v j)) = lam₂ v := fun v a ha ↦ by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [ha, sum_incEdge3_eq G hreg v (fun e ↦ (incSign H v e : ZMod p) * σ e)]
    exact hlam v
  have hsum_sub : ∀ (v : V) (a : Fin 3 → ZMod p),
      ∑ j : Fin 3, (incSign H v (incEdge3 G hreg v j) : ZMod p) * a j = lam₂ v →
      ∑ j : Fin 3, (incSign H v (incEdge3 G hreg v j) : ZMod p) *
        (a j - σ (incEdge3 G hreg v j)) = lam₁ v := fun v a ha ↦ by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [ha, sum_incEdge3_eq G hreg v (fun e ↦ (incSign H v e : ZMod p) * σ e), ← hlam v]
    change lam₁ v + divZMod p H σ v - divZMod p H σ v = lam₁ v
    ring
  refine
    { toFun := fun
        | .inl (e, g) => .inl (e, g + σ e)
        | .inr ⟨v, a, ha⟩ => .inr ⟨v, fun j ↦ a j + σ (incEdge3 G hreg v j), hsum_add v a ha⟩
      invFun := fun
        | .inl (e, g) => .inl (e, g - σ e)
        | .inr ⟨v, a, ha⟩ => .inr ⟨v, fun j ↦ a j - σ (incEdge3 G hreg v j), hsum_sub v a ha⟩
      left_inv := fun x ↦ by
        rcases x with ⟨e, g⟩ | ⟨v, a, ha⟩
        · simp
        · exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j ↦ by simp))))
      right_inv := fun x ↦ by
        rcases x with ⟨e, g⟩ | ⟨v, a, ha⟩
        · simp
        · exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j ↦ by simp))))
      map_fun' := fun fn ↦ isEmptyElim fn
      map_rel' := fun {n} R xs ↦ by
        match n, R with
        | 1, .isEdge =>
          rcases h0 : xs 0 with ⟨e, g⟩ | w
          · exact iff_of_true ⟨e, g + σ e, by simp [h0]⟩ ⟨e, g, h0⟩
          · exact iff_of_false (by rintro ⟨_, _, h⟩; simp [h0] at h)
              (by rintro ⟨_, _, h⟩; simp [h0] at h)
        | 1, .isVert =>
          rcases h0 : xs 0 with ⟨e, g⟩ | ⟨v, a, ha⟩
          · exact iff_of_false (by rintro ⟨_, h⟩; simp [h0] at h)
              (by rintro ⟨_, h⟩; simp [h0] at h)
          · exact iff_of_true
              ⟨⟨v, fun j ↦ a j + σ (incEdge3 G hreg v j), hsum_add v a ha⟩, by simp [h0]⟩
              ⟨⟨v, a, ha⟩, h0⟩
        | 2, .stepEdge =>
          rcases h0 : xs 0 with ⟨e₀, g₀⟩ | _ <;> rcases h1 : xs 1 with ⟨e₁, g₁⟩ | _
          · constructor
            · rintro ⟨e, g, hL, hR⟩
              simp only [Function.comp_apply, h0, h1, Sum.inl.injEq, Prod.mk.injEq] at hL hR
              refine ⟨e₀, g₀, h0, ?_⟩
              rw [h1, hL.1, ← hR.1]
              have hg : g₁ + σ e₁ = g₀ + σ e₀ + 1 :=
                hR.2.trans (congrArg (· + 1) hL.2.symm)
              have hσ : σ e₁ = σ e₀ := by rw [hL.1, hR.1]
              have hg' : g₁ = g₀ + 1 := by
                have h1' : g₁ + σ e₀ = (g₀ + 1) + σ e₀ :=
                  calc g₁ + σ e₀ = g₁ + σ e₁ := by rw [hσ]
                    _ = g₀ + σ e₀ + 1 := hg
                    _ = (g₀ + 1) + σ e₀ := by ring
                exact add_right_cancel h1'
              rw [hg']
            · rintro ⟨e, g, hL, hR⟩
              simp only [h0, h1, Sum.inl.injEq, Prod.mk.injEq] at hL hR
              refine ⟨e, g + σ e, by simp [h0, hL.1, hL.2], ?_⟩
              simp only [Function.comp_apply, h1, Sum.inl.injEq, Prod.mk.injEq]
              exact ⟨hR.1, by rw [hR.1, hR.2]; ring⟩
          · exact iff_of_false (by rintro ⟨_, _, _, h⟩; simp [h1] at h)
              (by rintro ⟨_, _, _, h⟩; simp [h1] at h)
          · exact iff_of_false (by rintro ⟨_, _, h, _⟩; simp [h0] at h)
              (by rintro ⟨_, _, h, _⟩; simp [h0] at h)
          · exact iff_of_false (by rintro ⟨_, _, h, _⟩; simp [h0] at h)
              (by rintro ⟨_, _, h, _⟩; simp [h0] at h)
        | 2, .inc j s =>
          rcases h0 : xs 0 with ⟨e₀, g₀⟩ | _ <;> rcases h1 : xs 1 with _ | ⟨v₁, a₁, ha₁⟩
          · exact iff_of_false (by rintro ⟨_, _, _, _, _, _, h, _⟩; simp [h1] at h)
              (by rintro ⟨_, _, _, _, _, _, h, _⟩; simp [h1] at h)
          · constructor
            · rintro ⟨e, g, v, a, ha, hL, hR, hedge, hsign, haj⟩
              simp only [Function.comp_apply, h0, h1, Sum.inl.injEq, Prod.mk.injEq,
                Sum.inr.injEq] at hL hR
              obtain ⟨rfl, hsig⟩ := Sigma.mk.inj_iff.mp hR
              have haeq : a = fun k ↦ a₁ k + σ (incEdge3 G hreg v₁ k) :=
                (congrArg Subtype.val (eq_of_heq hsig)).symm
              refine ⟨e₀, g₀, v₁, a₁, ha₁, h0, h1, hL.1 ▸ hedge, hL.1 ▸ hsign, ?_⟩
              have hj := congrFun haeq j
              have he0 : incEdge3 G hreg v₁ j = e₀ := hedge.trans hL.1.symm
              rw [haj, ← hL.2, he0] at hj
              exact add_right_cancel hj.symm
            · rintro ⟨e, g, v, a, ha, hL, hR, hedge, hsign, haj⟩
              simp only [h0, h1, Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq] at hL hR
              obtain ⟨rfl, hsig⟩ := Sigma.mk.inj_iff.mp hR
              have haeq : a₁ = a := congrArg Subtype.val (eq_of_heq hsig)
              refine ⟨e₀, g₀ + σ e₀, v₁, fun k ↦ a₁ k + σ (incEdge3 G hreg v₁ k),
                hsum_add v₁ a₁ ha₁, by simp [h0], by simp [h1], hL.1 ▸ hedge, hL.1 ▸ hsign, ?_⟩
              have he0 : incEdge3 G hreg v₁ j = e₀ := hedge.trans hL.1.symm
              dsimp only
              rw [haeq, haj, ← hL.2, he0]
          · exact iff_of_false (by rintro ⟨_, _, _, _, _, h, _⟩; simp [h0] at h)
              (by rintro ⟨_, _, _, _, _, h, _⟩; simp [h0] at h)
          · exact iff_of_false (by rintro ⟨_, _, _, _, _, h, _⟩; simp [h0] at h)
              (by rintro ⟨_, _, _, _, _, h, _⟩; simp [h0] at h) }

/-! ### FO-Interpretation of `CSP(ℤ_p^[r])` from `ℤ_p`-CFI Structures -/

/-- Parameter-free `1`-dimensional FO-interpretation (`FPRInterpretation` over any `P`) sending
`CFIStruct p H hreg lam` to a `CosetLang (Multiplicative (ZMod p)) r`-structure (`r ≥ 3`) that lies
in `CSP(ℤ_p^[r])` iff `∑ v, lam v = 0` (Grädel–Pakusa 2019, Lemma 3.18). -/
noncomputable def cfiToCosetInterp (P : Set ℕ) (p r : ℕ) :
    FPRInterpretation CFIPLang (CosetLang (Multiplicative (ZMod p)) r) P 1 Empty where
  domain := .ofFO (Relations.formula (L := CFIPLang) CFIPRel.isEdge ![Term.var (.inr 0)])
  rel {k} R :=
    match k with
    | 2 =>
      let _ : Decidable (R.1 = {a : Fin 2 → Multiplicative (ZMod p) |
          Multiplicative.toAdd (a 1) = Multiplicative.toAdd (a 0) + 1}) := Classical.dec _
      if R.1 = {a : Fin 2 → Multiplicative (ZMod p) |
          Multiplicative.toAdd (a 1) = Multiplicative.toAdd (a 0) + 1} then
        .ofFO (Relations.formula (L := CFIPLang) CFIPRel.stepEdge
          ![Term.var (.inr (0, 0)), Term.var (.inr (1, 0))])
      else .ofFO ⊥
    | 3 =>
      .ofFO (Formula.iSup fun s : Fin 3 → Bool ↦
        let _ : Decidable (R.1 = {a : Fin 3 → Multiplicative (ZMod p) |
            ∑ j : Fin 3, (if s j then (1 : ZMod p) else -1) * Multiplicative.toAdd (a j) = 0}) :=
          Classical.dec _
        if R.1 = {a : Fin 3 → Multiplicative (ZMod p) |
            ∑ j : Fin 3, (if s j then (1 : ZMod p) else -1) * Multiplicative.toAdd (a j) = 0} then
          Formula.iExs (Fin 1)
            (Relations.formula (L := CFIPLang) CFIPRel.isVert ![Term.var (Sum.inr 0)] ⊓
              Formula.iInf fun j : Fin 3 ↦
                Relations.formula (L := CFIPLang) (CFIPRel.inc j (s j))
                  ![Term.var (Sum.inl (Sum.inr (j, 0))), Term.var (Sum.inr 0)])
        else ⊥)
    | _ => .ofFO ⊥

private theorem isRightCoset_step (p : ℕ) :
    IsRightCoset {a : Fin 2 → Multiplicative (ZMod p) |
      Multiplicative.toAdd (a 1) = Multiplicative.toAdd (a 0) + 1} := by
  let φ : (Fin 2 → Multiplicative (ZMod p)) →* Multiplicative (ZMod p) :=
    { toFun := fun a ↦
        Multiplicative.ofAdd (Multiplicative.toAdd (a 1) - Multiplicative.toAdd (a 0))
      map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [Pi.mul_apply, toAdd_mul, ← ofAdd_add]
        congr 1; ring }
  let δ : Fin 2 → Multiplicative (ZMod p) := ![Multiplicative.ofAdd 0, Multiplicative.ofAdd 1]
  refine isRightCoset_iff.mpr ⟨φ.ker, δ, ?_⟩
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, MonoidHom.mem_ker]
  constructor
  · intro ha
    refine ⟨a * δ⁻¹, ?_, by simp [mul_assoc]⟩
    change Multiplicative.ofAdd _ = 1
    rw [← ofAdd_zero]
    congr 1
    simp [δ, ha]
  · rintro ⟨d, hd, rfl⟩
    change Multiplicative.ofAdd (Multiplicative.toAdd (d 1) - Multiplicative.toAdd (d 0)) =
      Multiplicative.ofAdd 0 at hd
    have h0 : Multiplicative.toAdd (d 1) - Multiplicative.toAdd (d 0) = 0 :=
      Multiplicative.ofAdd.injective hd
    simp only [Pi.mul_apply, toAdd_mul, δ, Matrix.cons_val_zero, Matrix.cons_val_one, toAdd_ofAdd,
      add_zero]
    have hd1 : Multiplicative.toAdd (d 1) = Multiplicative.toAdd (d 0) := sub_eq_zero.mp h0
    rw [hd1]

private theorem isRightCoset_signSum (p : ℕ) (s : Fin 3 → Bool) :
    IsRightCoset {a : Fin 3 → Multiplicative (ZMod p) |
      ∑ j : Fin 3, (if s j then (1 : ZMod p) else -1) * Multiplicative.toAdd (a j) = 0} := by
  let φ : (Fin 3 → Multiplicative (ZMod p)) →* Multiplicative (ZMod p) :=
    { toFun := fun a ↦ Multiplicative.ofAdd
        (∑ j : Fin 3, (if s j then (1 : ZMod p) else -1) * Multiplicative.toAdd (a j))
      map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [Pi.mul_apply, toAdd_mul, mul_add, Finset.sum_add_distrib, ofAdd_add] }
  refine isRightCoset_iff.mpr ⟨φ.ker, 1, ?_⟩
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, MonoidHom.mem_ker, mul_one,
    exists_eq_right]
  change (Multiplicative.ofAdd _ = Multiplicative.ofAdd 0) ↔ _
  exact Multiplicative.ofAdd.injective.eq_iff

/-- **Grädel–Pakusa [2019, Lemma 3.18]**: On a connected `3`-regular graph `G`, the `r`-ary
`ℤ_p`-coset-CSP interpreted from `CFI_p(G, H, lam)` is satisfiable iff `∑ v, lam v = 0`. -/
theorem inCSP_cfiToCosetInterp_iff (P : Set ℕ) {p r : ℕ} [Fact p.Prime] (hr : 3 ≤ r)
    {V : Type*} [Fintype V] {G : SimpleGraph V} (H : GraphOrientation G)
    (hconn : G.Connected) (hreg : ∀ v : V, (incEdgeFinset G v).card = 3) (lam : V → ZMod p) :
    let _ := cfiPStruct p H hreg lam
    let _ : (CosetLang (Multiplicative (ZMod p)) r).Structure (Multiplicative (ZMod p)) :=
      cosetTemplate (Multiplicative (ZMod p)) r
    InCSP (CosetLang (Multiplicative (ZMod p)) r) (Multiplicative (ZMod p))
        ((cfiToCosetInterp P p r).Model (CFIPCarrier p H hreg lam) Empty.elim) ↔
      ∑ v : V, lam v = 0 := by
  classical
  have hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let _ := cfiPStruct p H hreg lam
  let _ : (CosetLang (Multiplicative (ZMod p)) r).Structure (Multiplicative (ZMod p)) :=
    cosetTemplate (Multiplicative (ZMod p)) r
  let I := cfiToCosetInterp P p r
  let M := I.Model (CFIPCarrier p H hreg lam) Empty.elim
  have hdeg3 : ∀ v : V, 1 ≤ G.degree v ∧ G.degree v ≤ 3 := fun v ↦ by
    have hc := card_incEdgeFinset G v
    have hv := hreg v
    omega
  have hmem_edge : ∀ (e : G.edgeSet) (g : ZMod p),
      I.domain.Realize (fprInterp P (CFIPCarrier p H hreg lam)) Operator.RelEnv.empty
        (Sum.elim Empty.elim (fun _ : Fin 1 ↦ (.inl (e, g) : CFIPCarrier p H hreg lam))) :=
    fun e g ↦ by
      simp only [I, cfiToCosetInterp, Operator.Formula.realize_ofFO, Relations.formula,
        Formula.Realize, BoundedFormula.realize_rel, Term.realize_relabel]
      exact ⟨e, g, rfl⟩
  let mkE : G.edgeSet → ZMod p → M := fun e g ↦ ⟨fun _ ↦ .inl (e, g), hmem_edge e g⟩
  have hsign_eq : ∀ (v : V) (j : Fin 3),
      (if decide (incSign H v (incEdge3 G hreg v j) = 1) then (1 : ZMod p) else -1) =
        (incSign H v (incEdge3 G hreg v j) : ZMod p) := fun v j ↦ by
    let e := incEdge3 G hreg v j
    have hv : v ∈ e.1 := mem_incEdgeFinset.mp (incEdge3_mem G hreg v j)
    rw [← H.mk_eq e, Sym2.mem_iff] at hv
    change (if decide (incSign H v e = 1) then (1 : ZMod p) else -1) = (incSign H v e : ZMod p)
    rcases hv with heq | heq
    · have hs : incSign H v e = 1 := by rw [heq]; exact incSign_tail H e
      simp [hs]
    · have hs : incSign H v e = -1 := by rw [heq]; exact incSign_head H e
      simp [hs]
  change InCSP (CosetLang (Multiplicative (ZMod p)) r) (Multiplicative (ZMod p)) M ↔ _
  rw [inCSP_iff]
  constructor
  · rintro ⟨h⟩
    let f : G.edgeSet → ZMod p := fun e ↦ Multiplicative.toAdd (h (mkE e 0))
    have hstep : ∀ (e : G.edgeSet) (g : ZMod p),
        Multiplicative.toAdd (h (mkE e (g + 1))) = Multiplicative.toAdd (h (mkE e g)) + 1 := by
      intro e g
      let Rstep : (CosetLang (Multiplicative (ZMod p)) r).Relations 2 :=
        ⟨{a | Multiplicative.toAdd (a 1) = Multiplicative.toAdd (a 0) + 1},
          by omega, by omega, isRightCoset_step p⟩
      have hrel : RelMap (M := M) Rstep ![mkE e g, mkE e (g + 1)] := by
        change (if Rstep.1 = {a | Multiplicative.toAdd (a 1) = Multiplicative.toAdd (a 0) + 1} then
            Operator.Formula.ofFO (Relations.formula (L := CFIPLang) CFIPRel.stepEdge
              ![Term.var (Sum.inr (0, 0)), Term.var (Sum.inr (1, 0))])
          else Operator.Formula.ofFO ⊥).Realize
            (fprInterp P (CFIPCarrier p H hreg lam)) Operator.RelEnv.empty _
        simp only [Rstep, ↓reduceIte, Operator.Formula.realize_ofFO, Relations.formula,
          Formula.Realize, BoundedFormula.realize_rel, Term.realize_relabel]
        exact ⟨e, g, rfl, rfl⟩
      exact h.map_rel' Rstep ![mkE e g, mkE e (g + 1)] hrel
    have hval : ∀ (e : G.edgeSet) (g : ZMod p),
        Multiplicative.toAdd (h (mkE e g)) = f e + g := by
      intro e g
      have hnat : ∀ n : ℕ, Multiplicative.toAdd (h (mkE e (n : ZMod p))) = f e + (n : ZMod p) := by
        intro n
        induction n with
        | zero => simp [f]
        | succ n ihn =>
          push_cast
          rw [hstep e (n : ZMod p), ihn, add_assoc]
      simpa [ZMod.natCast_zmod_val] using hnat g.val
    have hvert : ∀ v : V, divZMod p H f v + lam v = 0 := by
      intro v
      let sv : Fin 3 → Bool := fun j ↦ decide (incSign H v (incEdge3 G hreg v j) = 1)
      let Rv : (CosetLang (Multiplicative (ZMod p)) r).Relations 3 :=
        ⟨{a | ∑ j : Fin 3, (if sv j then (1 : ZMod p) else -1) * Multiplicative.toAdd (a j) = 0},
          by omega, hr, isRightCoset_signSum p sv⟩
      let a : Fin 3 → ZMod p := fun j ↦
        if j = 0 then (incSign H v (incEdge3 G hreg v 0) : ZMod p) * lam v else 0
      have ha : ∑ j : Fin 3, (incSign H v (incEdge3 G hreg v j) : ZMod p) * a j = lam v := by
        rw [Finset.sum_eq_single (0 : Fin 3)]
        · simp only [a, ↓reduceIte, ← mul_assoc]
          have hsq : (incSign H v (incEdge3 G hreg v 0) : ZMod p) *
              (incSign H v (incEdge3 G hreg v 0) : ZMod p) = 1 := by
            have h0 : (if sv 0 then (1 : ZMod p) else -1) =
                (incSign H v (incEdge3 G hreg v 0) : ZMod p) := hsign_eq v 0
            rw [← h0]
            cases sv 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
          rw [hsq, one_mul]
        · intro j _ hj; simp [a, hj]
        · intro h0; exact absurd (Finset.mem_univ (0 : Fin 3)) h0
      have hrel : RelMap (M := M) Rv (fun j ↦ mkE (incEdge3 G hreg v j) (a j)) := by
        change (I.rel Rv).Realize (fprInterp P (CFIPCarrier p H hreg lam))
          Operator.RelEnv.empty _
        dsimp only [I, cfiToCosetInterp]
        simp only [Operator.Formula.realize_ofFO, Formula.realize_iSup]
        refine ⟨sv, ?_⟩
        simp only [Rv, ↓reduceIte, Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf]
        simp only [Relations.formula, Formula.Realize, BoundedFormula.realize_rel,
          Term.realize_relabel]
        refine ⟨fun _ ↦ .inr ⟨v, a, ha⟩, ⟨⟨v, a, ha⟩, rfl⟩, fun j ↦ ?_⟩
        refine ⟨incEdge3 G hreg v j, a j, v, a, ha, rfl, rfl, rfl, ?_, rfl⟩
        simp [sv]
      have hsat : ∑ j : Fin 3, (if sv j then (1 : ZMod p) else -1) *
          Multiplicative.toAdd (h (mkE (incEdge3 G hreg v j) (a j))) = 0 :=
        h.map_rel' Rv (fun j ↦ mkE (incEdge3 G hreg v j) (a j)) hrel
      have hsat' : ∑ j : Fin 3, (incSign H v (incEdge3 G hreg v j) : ZMod p) *
          (f (incEdge3 G hreg v j) + a j) = 0 := by
        convert hsat using 2 with j
        rw [← hsign_eq v j, hval]
      simp_rw [mul_add, Finset.sum_add_distrib] at hsat'
      rw [ha, sum_incEdge3_eq G hreg v (fun e ↦ (incSign H v e : ZMod p) * f e)] at hsat'
      exact hsat'
    have hsum_div : ∑ v : V, divZMod p H f v = 0 := by
      let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
      simp_rw [divZMod_eq_sum_all]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [← Finset.sum_mul]
      have h0 : ∑ v : V, (incSign H v e : ZMod p) = 0 := by
        have hsub : ({H.tail e, H.head e} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (H.tail_ne_head e), incSign_tail, incSign_head]
          simp
        · intro v _ hv
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          have hnot : v ∉ e.1 := by
            rw [← H.mk_eq e, Sym2.mem_iff]; push Not; exact hv
          simp [incSign_of_not_mem H hnot]
      rw [h0, zero_mul]
    have htot := Finset.sum_congr rfl fun v (_ : v ∈ Finset.univ) ↦ hvert v
    rw [Finset.sum_add_distrib, Finset.sum_const_zero, hsum_div, zero_add] at htot
    exact htot
  · intro hsum
    let lamM : V → Multiplicative (ZMod p) := fun v ↦ Multiplicative.ofAdd (-lam v)
    have hprod1 : ∏ v : V, lamM v = 1 := by
      simp only [lamM, ← ofAdd_sum, Finset.sum_neg_distrib, hsum, neg_zero, ofAdd_zero]
    let _ : (CosetLang (Multiplicative (ZMod p)) 3).Structure G.edgeSet := tseitinStruct H lamM
    let _ : (CosetLang (Multiplicative (ZMod p)) 3).Structure (Multiplicative (ZMod p)) :=
      cosetTemplate (Multiplicative (ZMod p)) 3
    have hin : InCSP (CosetLang (Multiplicative (ZMod p)) 3) (Multiplicative (ZMod p)) G.edgeSet :=
      (tseitin_inCSP_iff H lamM hconn hdeg3).mpr hprod1
    obtain ⟨hf⟩ := inCSP_iff.mp hin
    let pf : PartialHom (CosetLang (Multiplicative (ZMod p)) 3)
        (B := G.edgeSet) (A := Multiplicative (ZMod p)) Finset.univ :=
      PartialHom.ofHom hf Finset.univ
    have hpf := (partialHom_tseitin_iff H lamM hdeg3 pf).mp pf.map_rel'
    let f : G.edgeSet → ZMod p := fun e ↦ Multiplicative.toAdd (hf e)
    have hf_div : ∀ v : V, divZMod p H f v = -lam v := fun v ↦ by
      have hv := hpf v (Finset.subset_univ _)
      have hext : extendOne Finset.univ pf = hf :=
        funext fun e ↦ extendOne_of_mem pf (Finset.mem_univ e)
      rw [hext, bdryProd_singleton_eq_incEdge_prod] at hv
      have hconv : ∏ e ∈ incEdgeFinset G v, hf e ^ incSign H v e =
          Multiplicative.ofAdd (divZMod p H f v) := by
        simp only [divZMod, ofAdd_sum]
        refine Finset.prod_congr rfl fun e _ ↦ ?_
        have h1 : hf e = Multiplicative.ofAdd (f e) := (ofAdd_toAdd (hf e)).symm
        rw [h1, ← ofAdd_zsmul, zsmul_eq_mul]
      rw [hconv] at hv
      exact Multiplicative.ofAdd.injective hv
    have hdom_inl : ∀ x : M, ∃ e g, x.1 0 = .inl (e, g) := fun x ↦ by
      have hx := x.2
      simp only [I, cfiToCosetInterp, Operator.Formula.realize_ofFO, Relations.formula,
        Formula.Realize, BoundedFormula.realize_rel, Term.realize_relabel] at hx
      exact hx
    refine ⟨{ toFun := fun x ↦
                match x.1 0 with
                | .inl (e, g) => Multiplicative.ofAdd (f e + g)
                | .inr _ => 1
              map_fun' := fun fn ↦ isEmptyElim fn
              map_rel' := fun {k} R xs hxs ↦ ?_ }⟩
    change (I.rel R).Realize (fprInterp P (CFIPCarrier p H hreg lam))
      Operator.RelEnv.empty _ at hxs
    match k with
    | 0 => simp [I, cfiToCosetInterp] at hxs
    | 1 => simp [I, cfiToCosetInterp] at hxs
    | 2 =>
      simp only [I, cfiToCosetInterp] at hxs
      split_ifs at hxs with hR
      · simp only [Operator.Formula.realize_ofFO, Relations.formula, Formula.Realize,
          BoundedFormula.realize_rel, Term.realize_relabel] at hxs
        obtain ⟨e, g, h0, h1⟩ := hxs
        have h0' : (xs 0).1 0 = .inl (e, g) := h0
        have h1' : (xs 1).1 0 = .inl (e, g + 1) := h1
        change (fun i ↦ _) ∈ R.1
        rw [hR]
        simp only [Set.mem_ofPred_eq]
        change Multiplicative.toAdd (match (xs 1).1 0 with
            | .inl (e, g) => Multiplicative.ofAdd (f e + g) | .inr _ => 1) =
          Multiplicative.toAdd (match (xs 0).1 0 with
            | .inl (e, g) => Multiplicative.ofAdd (f e + g) | .inr _ => 1) + 1
        rw [h0', h1']
        simp only [toAdd_ofAdd]
        ring
      · simp at hxs
    | 3 =>
      simp only [I, cfiToCosetInterp, Operator.Formula.realize_ofFO, Formula.realize_iSup] at hxs
      obtain ⟨s, hs⟩ := hxs
      split_ifs at hs with hR
      · simp only [Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf] at hs
        simp only [Relations.formula, Formula.Realize, BoundedFormula.realize_rel,
          Term.realize_relabel] at hs
        obtain ⟨w, ⟨w', hw⟩, hinc⟩ := hs
        have hall : ∀ j : Fin 3, ∃ e g v a ha, (xs j).1 0 = .inl (e, g) ∧
            w 0 = .inr ⟨v, a, ha⟩ ∧ incEdge3 G hreg v j = e ∧
            (incSign H v e = 1 ↔ s j = true) ∧ a j = g := hinc
        obtain ⟨_, _, v, a, ha, _, hvw, _, _, _⟩ := hall 0
        change (fun j ↦ _) ∈ R.1
        rw [hR]
        simp only [Set.mem_ofPred_eq]
        have hterm : ∀ j : Fin 3,
            (if s j then (1 : ZMod p) else -1) *
              Multiplicative.toAdd (match (xs j).1 0 with
                | .inl (e, g) => Multiplicative.ofAdd (f e + g) | .inr _ => 1) =
            (incSign H v (incEdge3 G hreg v j) : ZMod p) * (f (incEdge3 G hreg v j) + a j) := by
          intro j
          obtain ⟨e, g, v', a', ha', hxj, hvw', hedge, hsign, haj⟩ := hall j
          have heq :
              (⟨v', ⟨a', ha'⟩⟩ : Σ v : V, {a : Fin 3 → ZMod p //
                ∑ k : Fin 3, (incSign H v (incEdge3 G hreg v k) : ZMod p) * a k = lam v}) =
              ⟨v, ⟨a, ha⟩⟩ := Sum.inr.inj (hvw'.symm.trans hvw)
          obtain ⟨rfl, hsig⟩ := Sigma.mk.inj_iff.mp heq
          have haeq : a' = a := congrArg Subtype.val (eq_of_heq hsig)
          subst haeq; subst hedge; subst haj
          rw [hxj, toAdd_ofAdd]
          have hsb : s j = decide (incSign H v' (incEdge3 G hreg v' j) = 1) :=
            Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff]; exact hsign.symm)
          rw [hsb, hsign_eq v' j]
        change ∑ j : Fin 3, (if s j then (1 : ZMod p) else -1) *
            Multiplicative.toAdd (match (xs j).1 0 with
              | .inl (e, g) => Multiplicative.ofAdd (f e + g) | .inr _ => 1) = 0
        simp_rw [hterm, mul_add, Finset.sum_add_distrib]
        rw [sum_incEdge3_eq G hreg v (fun e ↦ (incSign H v e : ZMod p) * f e), ha]
        change divZMod p H f v + lam v = 0
        rw [hf_div v, neg_add_cancel]
      · simp at hs
    | k + 4 => simp [I, cfiToCosetInterp] at hxs

/-! ### Giant Components, Supports, and `FPR_P`-Indistinguishability -/

section Indistinguishability

variable {p : ℕ} {V : Type*} [Fintype V] {G : SimpleGraph V}
  (H : GraphOrientation G) (hreg : ∀ v : V, (incEdgeFinset G v).card = 3)

/-- Edges supporting an element of `CFIPCarrier`. -/
noncomputable abbrev elemEdgeSupp {lam : V → ZMod p} :
    CFIPCarrier p H hreg lam → Finset G.edgeSet
  | .inl (e, _) => {e}
  | .inr ⟨v, _⟩ => incEdgeFinset G v

private theorem card_elemEdgeSupp_le {lam : V → ZMod p} (x : CFIPCarrier p H hreg lam) :
    (elemEdgeSupp H hreg x).card ≤ 3 := by
  cases x with
  | inl p => simp [elemEdgeSupp]
  | inr w => simp [elemEdgeSupp, hreg w.1]

/-- Edge support of a finite tuple of elements in `CFIPCarrier`. -/
noncomputable abbrev tupleEdgeSupp {α : Type*} [Fintype α] {lam : V → ZMod p}
    (x : α → CFIPCarrier p H hreg lam) : Finset G.edgeSet :=
  let _ : DecidableEq G.edgeSet := Classical.decEq _
  Finset.univ.biUnion fun i ↦ elemEdgeSupp H hreg (x i)

/-- Membership characterization for `tupleEdgeSupp`. -/
theorem mem_tupleEdgeSupp {α : Type*} [Fintype α] {lam : V → ZMod p}
    {x : α → CFIPCarrier p H hreg lam} {e : G.edgeSet} :
    e ∈ tupleEdgeSupp H hreg x ↔ ∃ i : α, e ∈ elemEdgeSupp H hreg (x i) := by
  classical
  simp [tupleEdgeSupp]

/-- Helper declaration `card_tupleEdgeSupp_le` for the `ℤ_p`-CFI construction. -/
theorem card_tupleEdgeSupp_le {α : Type*} [Fintype α] {lam : V → ZMod p}
    (x : α → CFIPCarrier p H hreg lam) :
    (tupleEdgeSupp H hreg x).card ≤ 3 * Fintype.card α := by
  calc (tupleEdgeSupp H hreg x).card
      ≤ ∑ i : α, (elemEdgeSupp H hreg (x i)).card :=
        @Finset.card_biUnion_le _ _ (Classical.decEq _) _ _
    _ ≤ ∑ _i : α, 3 := Finset.sum_le_sum fun i _ ↦ card_elemEdgeSupp_le H hreg (x i)
    _ = 3 * Fintype.card α := by simp [mul_comm]

/-- Vertices incident to at least one edge in `X`. -/
noncomputable abbrev incidentVerts (X : Finset G.edgeSet) : Finset V :=
  let _ : DecidablePred (fun v : V ↦ ∃ e ∈ X, v ∈ e.1) := Classical.decPred _
  Finset.univ.filter fun v ↦ ∃ e ∈ X, v ∈ e.1

/-- Helper declaration `mem_incidentVerts` for the `ℤ_p`-CFI construction. -/
theorem mem_incidentVerts {X : Finset G.edgeSet} {v : V} :
    v ∈ incidentVerts X ↔ ∃ e ∈ X, v ∈ e.1 := by
  classical
  simp [incidentVerts]

private theorem card_incidentVerts_le (X : Finset G.edgeSet) :
    (incidentVerts X).card ≤ 2 * X.card := by
  classical
  obtain ⟨H₀⟩ := exists_graphOrientation G
  have hsub : incidentVerts X ⊆ X.biUnion fun e ↦ {H₀.tail e, H₀.head e} := by
    intro v hv
    obtain ⟨e, heX, hve⟩ := mem_incidentVerts.mp hv
    rw [← H₀.mk_eq e, Sym2.mem_iff] at hve
    exact Finset.mem_biUnion.mpr ⟨e, heX, by simp [hve]⟩
  calc (incidentVerts X).card
      ≤ (X.biUnion fun e ↦ ({H₀.tail e, H₀.head e} : Finset V)).card := Finset.card_le_card hsub
    _ ≤ ∑ e ∈ X, ({H₀.tail e, H₀.head e} : Finset V).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ X, 2 := Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two
    _ = 2 * X.card := by simp [mul_comm]

private theorem vert_mem_incidentVerts_of_inr {lam : V → ZMod p}
    (v : V) (a : Fin 3 → ZMod p)
    (ha : ∑ j : Fin 3, (incSign H v (incEdge3 G hreg v j) : ZMod p) * a j = lam v) :
    v ∈ incidentVerts (elemEdgeSupp H hreg (.inr ⟨v, a, ha⟩ : CFIPCarrier p H hreg lam)) := by
  rw [mem_incidentVerts]
  refine ⟨incEdge3 G hreg v 0, ?_, mem_incEdgeFinset.mp (incEdge3_mem G hreg v 0)⟩
  exact incEdge3_mem G hreg v 0

/-- Vertex `v` lies in the unique giant component (`size > |V| / 3`) of `delGraph G X`. -/
abbrev InGiant (G : SimpleGraph V) (X : Finset G.edgeSet) (v : V) : Prop :=
  Fintype.card V / 3 < (delComp G X v).card

/-- Helper declaration `inGiant_mono` for the `ℤ_p`-CFI construction. -/
theorem inGiant_mono {X₁ X₂ : Finset G.edgeSet} (hsub : X₁ ⊆ X₂) {v : V}
    (hv : InGiant G X₂ v) : InGiant G X₁ v := by
  have hcomp : delComp G X₂ v ⊆ delComp G X₁ v := fun w hw ↦ by
    rw [mem_delComp] at hw ⊢
    have hle : delGraph G X₂ ≤ delGraph G X₁ := fun a b hadj ↦ by
      obtain ⟨hG, hnot⟩ := delGraph_adj.mp hadj
      exact delGraph_adj.mpr ⟨hG, fun h1 ↦ hnot (hsub h1)⟩
    exact hw.mono hle
  exact lt_of_lt_of_le hv (Finset.card_le_card hcomp)

/-- Helper declaration `reachable_of_inGiant` for the `ℤ_p`-CFI construction. -/
theorem reachable_of_inGiant (h2 : G.IsVertexConnected 2) {c : ℝ}
    (hclosed : IsClosedWithSlack G c 0) {X : Finset G.edgeSet}
    (hsmall : c * (X.card : ℝ) < ((Fintype.card V / 3 : ℕ) : ℝ))
    {v₁ v₂ : V} (h1 : InGiant G X v₁) (h2g : InGiant G X v₂) :
    (delGraph G X).Reachable v₁ v₂ := by
  classical
  obtain ⟨w₀, hcompl, _⟩ := exists_giantComponent_of_isClosedWithSlack h2 hclosed X
    (by simpa using hsmall)
  have hmem : ∀ v, InGiant G X v → v ∈ delComp G X w₀ := by
    intro v hv
    by_contra hnot
    have hsub : delComp G X v ⊆ Finset.univ \ delComp G X w₀ := by
      intro u hu
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hu0 ↦ hnot ?_⟩
      exact mem_delComp.mpr ((mem_delComp.mp hu0).trans (mem_delComp.mp hu).symm)
    have hle := (Finset.card_le_card hsub).trans hcompl.le
    exact not_lt_of_ge hle hv
  exact (mem_delComp.mp (hmem v₁ h1)).symm.trans (mem_delComp.mp (hmem v₂ h2g))

/-- Helper declaration `exists_fresh_giant` for the `ℤ_p`-CFI construction. -/
theorem exists_fresh_giant (h2 : G.IsVertexConnected 2) {c : ℝ}
    (hclosed : IsClosedWithSlack G c 0) {X₁ X₂ : Finset G.edgeSet}
    (hsmall₁ : c * (X₁.card : ℝ) < ((Fintype.card V / 3 : ℕ) : ℝ))
    (hsmall₂ : c * (X₂.card : ℝ) < ((Fintype.card V / 3 : ℕ) : ℝ))
    (hinc : 2 * X₁.card < Fintype.card V / 3) :
    ∃ w : V, InGiant G X₁ w ∧ InGiant G X₂ w ∧ w ∉ incidentVerts X₁ := by
  classical
  obtain ⟨w₁, hcompl₁, hgt₁⟩ := exists_giantComponent_of_isClosedWithSlack h2 hclosed X₁
    (by simpa using hsmall₁)
  obtain ⟨w₂, hcompl₂, hgt₂⟩ := exists_giantComponent_of_isClosedWithSlack h2 hclosed X₂
    (by simpa using hsmall₂)
  let bad : Finset V := (Finset.univ \ delComp G X₁ w₁) ∪ (Finset.univ \ delComp G X₂ w₂) ∪
    incidentVerts X₁
  have hbad : bad.card < Fintype.card V := by
    have hbad_le : bad.card ≤ (Finset.univ \ delComp G X₁ w₁).card +
        (Finset.univ \ delComp G X₂ w₂).card + (incidentVerts X₁).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h3 := card_incidentVerts_le X₁
    have hc1 : (Finset.univ \ delComp G X₁ w₁).card < Fintype.card V / 3 := by convert hcompl₁
    have hc2 : (Finset.univ \ delComp G X₂ w₂).card < Fintype.card V / 3 := by convert hcompl₂
    omega
  have hne : (Finset.univ \ bad).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega)
  obtain ⟨w, hw⟩ := hne
  have hnot := (Finset.mem_sdiff.mp hw).2
  simp only [bad, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or,
    not_not] at hnot
  refine ⟨w, ?_, ?_, hnot.2⟩
  · change Fintype.card V / 3 < (delComp G X₁ w).card
    rwa [delComp_eq_iff.mpr (mem_delComp.mp hnot.1.1).symm]
  · change Fintype.card V / 3 < (delComp G X₂ w).card
    rwa [delComp_eq_iff.mpr (mem_delComp.mp hnot.1.2).symm]

/-- Elementwise shift relation `shiftElemAt σ y x` (without dependent casts across `lam`). -/
def shiftElemAt {lam₁ lam₂ : V → ZMod p} (σ : G.edgeSet → ZMod p) :
    CFIPCarrier p H hreg lam₁ → CFIPCarrier p H hreg lam₂ → Prop
  | .inl (e₁, g₁), .inl (e₂, g₂) => e₁ = e₂ ∧ g₂ = g₁ + σ e₁
  | .inr ⟨v₁, a₁, _⟩, .inr ⟨v₂, a₂, _⟩ =>
    v₁ = v₂ ∧ ∀ j : Fin 3, a₂ j = a₁ j + σ (incEdge3 G hreg v₁ j)
  | _, _ => False

/-- Helper declaration `shiftElemAt_edgeSupp` for the `ℤ_p`-CFI construction. -/
theorem shiftElemAt_edgeSupp {lam₁ lam₂ : V → ZMod p} {σ : G.edgeSet → ZMod p}
    {y : CFIPCarrier p H hreg lam₁} {x : CFIPCarrier p H hreg lam₂}
    (h : shiftElemAt H hreg σ y x) : elemEdgeSupp H hreg y = elemEdgeSupp H hreg x := by
  rcases y with ⟨e₁, g₁⟩ | ⟨v₁, a₁, ha₁⟩ <;> rcases x with ⟨e₂, g₂⟩ | ⟨v₂, a₂, ha₂⟩
  · rcases h with ⟨rfl, _⟩; rfl
  · exact h.elim
  · exact h.elim
  · rcases h with ⟨rfl, _⟩; rfl

/-- Helper declaration `shiftElemAt_trans` for the `ℤ_p`-CFI construction. -/
theorem shiftElemAt_trans {lam₁ lam₂ lam₃ : V → ZMod p} {σ₁ σ₂ : G.edgeSet → ZMod p}
    {z : CFIPCarrier p H hreg lam₁} {y : CFIPCarrier p H hreg lam₂}
    {x : CFIPCarrier p H hreg lam₃}
    (h1 : shiftElemAt H hreg σ₁ z y) (h2 : shiftElemAt H hreg σ₂ y x) :
    shiftElemAt H hreg (σ₁ + σ₂) z x := by
  rcases z with ⟨e₁, g₁⟩ | ⟨v₁, a₁, ha₁⟩ <;> rcases y with ⟨e₂, g₂⟩ | ⟨v₂, a₂, ha₂⟩ <;>
    rcases x with ⟨e₃, g₃⟩ | ⟨v₃, a₃, ha₃⟩
  · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩
    exact ⟨rfl, by simp [add_assoc]⟩
  · exact h2.elim
  · exact h1.elim
  · exact h1.elim
  · exact h1.elim
  · exact h1.elim
  · exact h2.elim
  · rcases h1 with ⟨rfl, h1a⟩; rcases h2 with ⟨rfl, h2a⟩
    exact ⟨rfl, fun j ↦ by simp [h1a j, h2a j, add_assoc]⟩

/-- Helper declaration `shiftElemAt_symm` for the `ℤ_p`-CFI construction. -/
theorem shiftElemAt_symm {lam₁ lam₂ : V → ZMod p} {σ : G.edgeSet → ZMod p}
    {y : CFIPCarrier p H hreg lam₁} {x : CFIPCarrier p H hreg lam₂}
    (h : shiftElemAt H hreg σ y x) : shiftElemAt H hreg (-σ) x y := by
  rcases y with ⟨e₁, g₁⟩ | ⟨v₁, a₁, ha₁⟩ <;> rcases x with ⟨e₂, g₂⟩ | ⟨v₂, a₂, ha₂⟩
  · rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, by simp⟩
  · exact h.elim
  · exact h.elim
  · rcases h with ⟨rfl, ha⟩; exact ⟨rfl, fun j ↦ by simp [ha j]⟩

/-- Helper declaration `shiftElemAt_unique` for the `ℤ_p`-CFI construction. -/
theorem shiftElemAt_unique {lam₁ lam₂ : V → ZMod p} {σ : G.edgeSet → ZMod p}
    {y : CFIPCarrier p H hreg lam₁} {x₁ x₂ : CFIPCarrier p H hreg lam₂}
    (h1 : shiftElemAt H hreg σ y x₁) (h2 : shiftElemAt H hreg σ y x₂) : x₁ = x₂ := by
  rcases y with ⟨e, g⟩ | ⟨v, a, ha⟩ <;> rcases x₁ with ⟨e₁, g₁⟩ | ⟨v₁, a₁, ha₁⟩ <;>
    rcases x₂ with ⟨e₂, g₂⟩ | ⟨v₂, a₂, ha₂⟩
  · rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rfl
  · exact h2.elim
  · exact h1.elim
  · exact h1.elim
  · exact h1.elim
  · exact h1.elim
  · exact h2.elim
  · rcases h1 with ⟨rfl, ha₁'⟩; rcases h2 with ⟨rfl, ha₂'⟩
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun j ↦
      (ha₁' j).trans (ha₂' j).symm))))

/-- Helper declaration `shiftElemAt_exists` for the `ℤ_p`-CFI construction. -/
theorem shiftElemAt_exists {lam₁ lam₂ : V → ZMod p} (σ : G.edgeSet → ZMod p)
    (y : CFIPCarrier p H hreg lam₁)
    (hlam : ∀ v : V, v ∈ incidentVerts (elemEdgeSupp H hreg y) →
      lam₁ v + divZMod p H σ v = lam₂ v) :
    ∃ x : CFIPCarrier p H hreg lam₂, shiftElemAt H hreg σ y x := by
  cases y with
  | inl eg => exact ⟨.inl (eg.1, eg.2 + σ eg.1), rfl, rfl⟩
  | inr w =>
    rcases w with ⟨v, a, ha⟩
    have hv : lam₁ v + divZMod p H σ v = lam₂ v :=
      hlam v (vert_mem_incidentVerts_of_inr H hreg v a ha)
    have ha' : ∑ j : Fin 3, (incSign H v (incEdge3 G hreg v j) : ZMod p) *
        (a j + σ (incEdge3 G hreg v j)) = lam₂ v := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [ha, sum_incEdge3_eq G hreg v (fun e ↦ (incSign H v e : ZMod p) * σ e)]
      exact hv
    exact ⟨.inr ⟨v, fun j ↦ a j + σ (incEdge3 G hreg v j), ha'⟩, rfl, fun _ ↦ rfl⟩

/-- Helper declaration `shiftElemAt_self_of_zero` for the `ℤ_p`-CFI construction. -/
theorem shiftElemAt_self_of_zero {lam : V → ZMod p} {σ : G.edgeSet → ZMod p}
    (x : CFIPCarrier p H hreg lam) (hzero : ∀ e ∈ elemEdgeSupp H hreg x, σ e = 0) :
    shiftElemAt H hreg σ x x := by
  cases x with
  | inl eg =>
    have h0 : σ eg.1 = 0 := hzero eg.1 (Finset.mem_singleton_self _)
    exact ⟨rfl, by simp [h0]⟩
  | inr w =>
    rcases w with ⟨v, a, ha⟩
    exact ⟨rfl, fun j ↦ by simp [hzero (incEdge3 G hreg v j) (incEdge3_mem G hreg v j)]⟩

/-- Helper declaration `shiftElemAt_equiv_apply` for the `ℤ_p`-CFI construction. -/
theorem shiftElemAt_equiv_apply {lam₁ lam₂ : V → ZMod p} (σ : G.edgeSet → ZMod p)
    (hlam : ∀ v : V, lam₁ v + divZMod p H σ v = lam₂ v) (y : CFIPCarrier p H hreg lam₁) :
    shiftElemAt H hreg σ y (cfiPShiftEquiv p H hreg σ hlam y) := by
  cases y with
  | inl eg => exact ⟨rfl, rfl⟩
  | inr w => exact ⟨rfl, fun _ ↦ rfl⟩

/-- `RobEquiv` between tuples `x : α → A₀` (untwisted, `lam = 0`) and `y : α → A₁` (twisted at
`v₀`, `lam = δ_{v₀}`). -/
abbrev RobEquiv [DecidableEq V] (v₀ : V) {α : Type*} [Fintype α]
    (x : α → CFIPCarrier p H hreg (0 : V → ZMod p))
    (y : α → CFIPCarrier p H hreg (fun v ↦ if v = v₀ then 1 else 0)) : Prop :=
  let X := tupleEdgeSupp H hreg x
  tupleEdgeSupp H hreg y = X ∧
  ∃ (vstar : V) (σ : G.edgeSet → ZMod p),
    InGiant G X vstar ∧ vstar ∉ incidentVerts X ∧
    (∀ v : V, (if v = v₀ then (1 : ZMod p) else 0) + divZMod p H σ v =
      if v = vstar then 1 else 0) ∧
    ∀ i : α, shiftElemAt H hreg σ (y i) (x i)

/-- Helper declaration `robEquiv_reindex` for the `ℤ_p`-CFI construction. -/
theorem robEquiv_reindex [DecidableEq V] (v₀ : V) {α β : Type*} [Fintype α] [Fintype β]
    {x : α → CFIPCarrier p H hreg 0}
    {y : α → CFIPCarrier p H hreg (fun v ↦ if v = v₀ then 1 else 0)}
    (f : β → α) (h : RobEquiv H hreg v₀ x y) :
    RobEquiv H hreg v₀ (x ∘ f) (y ∘ f) := by
  obtain ⟨hsupp, vstar, σ, hgiant, hnotinc, hdiv, hshift⟩ := h
  have hsub : tupleEdgeSupp H hreg (x ∘ f) ⊆ tupleEdgeSupp H hreg x := by
    intro e he
    obtain ⟨j, hej⟩ := (mem_tupleEdgeSupp H hreg).mp he
    exact (mem_tupleEdgeSupp H hreg).mpr ⟨f j, hej⟩
  have hsupp' : tupleEdgeSupp H hreg (y ∘ f) = tupleEdgeSupp H hreg (x ∘ f) := by
    ext e
    simp only [mem_tupleEdgeSupp, Function.comp_apply]
    exact exists_congr fun j ↦ by rw [shiftElemAt_edgeSupp H hreg (hshift (f j))]
  refine ⟨hsupp', vstar, σ, inGiant_mono hsub hgiant, fun hmem ↦ hnotinc ?_, hdiv,
    fun j ↦ hshift (f j)⟩
  obtain ⟨e, he, hve⟩ := mem_incidentVerts.mp hmem
  exact mem_incidentVerts.mpr ⟨e, hsub he, hve⟩

/-- Helper declaration `robEquiv_extend_left` for the `ℤ_p`-CFI construction. -/
theorem robEquiv_extend_left [DecidableEq V] (h2 : G.IsVertexConnected 2) {c : ℝ}
    (hc : 0 ≤ c) (hclosed : IsClosedWithSlack G c 0) (v₀ : V) {α : Type*} [Fintype α]
    {x : α → CFIPCarrier p H hreg 0}
    {y : α → CFIPCarrier p H hreg (fun v ↦ if v = v₀ then 1 else 0)}
    (h : RobEquiv H hreg v₀ x y) (z₀ : CFIPCarrier p H hreg 0)
    (hsmall : c * ((tupleEdgeSupp H hreg x).card + 3 : ℝ) < ((Fintype.card V / 3 : ℕ) : ℝ))
    (hinc : 2 * ((tupleEdgeSupp H hreg x).card + 3) < Fintype.card V / 3) :
    ∃ z₁ : CFIPCarrier p H hreg (fun v ↦ if v = v₀ then 1 else 0),
      RobEquiv H hreg v₀ (Option.elim' z₀ x) (Option.elim' z₁ y) := by
  obtain ⟨hsupp, vstar, σ, hgiant, hnotinc, hdiv, hshift⟩ := h
  let X := tupleEdgeSupp H hreg x
  let X' := tupleEdgeSupp H hreg (Option.elim' z₀ x)
  have hXsub : X ⊆ X' := fun e he ↦ by
    obtain ⟨i, hei⟩ := (mem_tupleEdgeSupp H hreg).mp he
    exact (mem_tupleEdgeSupp H hreg).mpr ⟨some i, hei⟩
  have hX'card : X'.card ≤ X.card + 3 := by
    have hsub : X' ⊆ X ∪ elemEdgeSupp H hreg z₀ := by
      intro e he
      obtain ⟨i, hei⟩ := (mem_tupleEdgeSupp H hreg).mp he
      cases i with
      | none => exact Finset.mem_union_right _ hei
      | some a => exact Finset.mem_union_left _ ((mem_tupleEdgeSupp H hreg).mpr ⟨a, hei⟩)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (card_elemEdgeSupp_le H hreg z₀) _))
  have hsmallX' : c * (X'.card : ℝ) < ((Fintype.card V / 3 : ℕ) : ℝ) := by
    have hle : (X'.card : ℝ) ≤ (X.card : ℝ) + 3 := by exact_mod_cast hX'card
    nlinarith
  have hsmallX : c * (X.card : ℝ) < ((Fintype.card V / 3 : ℕ) : ℝ) := by
    have hle : (X.card : ℝ) ≤ (X.card : ℝ) + 3 := by linarith
    nlinarith
  have hincX' : 2 * X'.card < Fintype.card V / 3 := by
    have : X.card = (tupleEdgeSupp H hreg x).card := rfl
    omega
  obtain ⟨w, hwX', hwX, hwnotinc⟩ := exists_fresh_giant h2 hclosed hsmallX' hsmallX hincX'
  have hreach : (delGraph G X).Reachable vstar w :=
    reachable_of_inGiant h2 hclosed hsmallX hgiant hwX
  let σ' : G.edgeSet → ZMod p := σ - walkFlowZMod p H hreach.some
  have hdiv' : ∀ v : V, (if v = v₀ then (1 : ZMod p) else 0) + divZMod p H σ' v =
      if v = w then 1 else 0 := fun v ↦ by
    simp only [σ', divZMod_sub, divZMod_walkFlowZMod]
    have hv := hdiv v
    have : (if v = v₀ then (1 : ZMod p) else 0) + (divZMod p H σ v -
        ((if v = vstar then 1 else 0) - (if v = w then 1 else 0))) =
        ((if v = v₀ then (1 : ZMod p) else 0) + divZMod p H σ v) -
          (if v = vstar then 1 else 0) + (if v = w then 1 else 0) := by ring
    rw [this, hv, sub_self, zero_add]
  have hlam_inv : ∀ v : V, v ∈ incidentVerts (elemEdgeSupp H hreg z₀) →
      (0 : V → ZMod p) v + divZMod p H (-σ') v = if v = v₀ then 1 else 0 := fun v hv ↦ by
    have hvX' : v ∈ incidentVerts X' := by
      obtain ⟨e, he, hve⟩ := mem_incidentVerts.mp hv
      exact mem_incidentVerts.mpr ⟨e, (mem_tupleEdgeSupp H hreg).mpr ⟨none, he⟩, hve⟩
    have hvw : v ≠ w := fun hEq ↦ hwnotinc (hEq ▸ hvX')
    have h1 := hdiv' v
    simp only [hvw, ↓reduceIte] at h1
    simp only [Pi.zero_apply, zero_add, divZMod_neg]
    exact (eq_neg_of_add_eq_zero_left h1).symm
  obtain ⟨z₁, hz₁⟩ := shiftElemAt_exists H hreg (-σ') z₀ hlam_inv
  have hz₁' : shiftElemAt H hreg σ' z₁ z₀ := by
    simpa using shiftElemAt_symm H hreg hz₁
  have hshift' : ∀ i : Option α,
      shiftElemAt H hreg σ' (Option.elim' z₁ y i) (Option.elim' z₀ x i) := by
    intro i
    cases i with
    | none => exact hz₁'
    | some a =>
      have hzero : ∀ e ∈ elemEdgeSupp H hreg (x a), walkFlowZMod p H hreach.some e = 0 := fun e he ↦
        walkFlowZMod_eq_zero_of_mem p H hreach.some ((mem_tupleEdgeSupp H hreg).mpr ⟨a, he⟩)
      have hself : shiftElemAt H hreg (-walkFlowZMod p H hreach.some) (x a) (x a) :=
        shiftElemAt_self_of_zero H hreg (x a) fun e he ↦ by simp [hzero e he]
      simpa [σ', sub_eq_add_neg] using shiftElemAt_trans H hreg (hshift a) hself
  refine ⟨z₁, ?_, w, σ', hwX', hwnotinc, hdiv', hshift'⟩
  ext e
  simp only [mem_tupleEdgeSupp]
  exact exists_congr fun i ↦ by rw [shiftElemAt_edgeSupp H hreg (hshift' i)]

/-- Helper declaration `robEquiv_extend_right` for the `ℤ_p`-CFI construction. -/
theorem robEquiv_extend_right [DecidableEq V] (h2 : G.IsVertexConnected 2) {c : ℝ}
    (hc : 0 ≤ c) (hclosed : IsClosedWithSlack G c 0) (v₀ : V) {α : Type*} [Fintype α]
    {x : α → CFIPCarrier p H hreg 0}
    {y : α → CFIPCarrier p H hreg (fun v ↦ if v = v₀ then 1 else 0)}
    (h : RobEquiv H hreg v₀ x y)
    (z₁ : CFIPCarrier p H hreg (fun v ↦ if v = v₀ then 1 else 0))
    (hsmall : c * ((tupleEdgeSupp H hreg x).card + 3 : ℝ) < ((Fintype.card V / 3 : ℕ) : ℝ))
    (hinc : 2 * ((tupleEdgeSupp H hreg x).card + 3) < Fintype.card V / 3) :
    ∃ z₀ : CFIPCarrier p H hreg 0,
      RobEquiv H hreg v₀ (Option.elim' z₀ x) (Option.elim' z₁ y) := by
  obtain ⟨hsupp, vstar, σ, hgiant, hnotinc, hdiv, hshift⟩ := h
  let X := tupleEdgeSupp H hreg x
  let X' := tupleEdgeSupp H hreg (Option.elim' z₁ y)
  have hXsub : X ⊆ X' := fun e he ↦ by
    have he' : e ∈ tupleEdgeSupp H hreg y := hsupp.symm ▸ he
    obtain ⟨i, hei⟩ := (mem_tupleEdgeSupp H hreg).mp he'
    exact (mem_tupleEdgeSupp H hreg).mpr ⟨some i, hei⟩
  have hX'card : X'.card ≤ X.card + 3 := by
    have hsub : X' ⊆ X ∪ elemEdgeSupp H hreg z₁ := by
      intro e he
      obtain ⟨i, hei⟩ := (mem_tupleEdgeSupp H hreg).mp he
      cases i with
      | none => exact Finset.mem_union_right _ hei
      | some a =>
        have hmem : e ∈ tupleEdgeSupp H hreg y := (mem_tupleEdgeSupp H hreg).mpr ⟨a, hei⟩
        exact Finset.mem_union_left _ (by change e ∈ tupleEdgeSupp H hreg x; rwa [← hsupp])
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (card_elemEdgeSupp_le H hreg z₁) _))
  have hsmallX' : c * (X'.card : ℝ) < ((Fintype.card V / 3 : ℕ) : ℝ) := by
    have hle : (X'.card : ℝ) ≤ (X.card : ℝ) + 3 := by exact_mod_cast hX'card
    nlinarith
  have hsmallX : c * (X.card : ℝ) < ((Fintype.card V / 3 : ℕ) : ℝ) := by
    have hle : (X.card : ℝ) ≤ (X.card : ℝ) + 3 := by linarith
    nlinarith
  have hincX' : 2 * X'.card < Fintype.card V / 3 := by
    have : X.card = (tupleEdgeSupp H hreg x).card := rfl
    omega
  obtain ⟨w, hwX', hwX, hwnotinc⟩ := exists_fresh_giant h2 hclosed hsmallX' hsmallX hincX'
  have hreach : (delGraph G X).Reachable vstar w :=
    reachable_of_inGiant h2 hclosed hsmallX hgiant hwX
  let σ' : G.edgeSet → ZMod p := σ - walkFlowZMod p H hreach.some
  have hdiv' : ∀ v : V, (if v = v₀ then (1 : ZMod p) else 0) + divZMod p H σ' v =
      if v = w then 1 else 0 := fun v ↦ by
    simp only [σ', divZMod_sub, divZMod_walkFlowZMod]
    have hv := hdiv v
    have : (if v = v₀ then (1 : ZMod p) else 0) + (divZMod p H σ v -
        ((if v = vstar then 1 else 0) - (if v = w then 1 else 0))) =
        ((if v = v₀ then (1 : ZMod p) else 0) + divZMod p H σ v) -
          (if v = vstar then 1 else 0) + (if v = w then 1 else 0) := by ring
    rw [this, hv, sub_self, zero_add]
  have hlam_fwd : ∀ v : V, v ∈ incidentVerts (elemEdgeSupp H hreg z₁) →
      (if v = v₀ then (1 : ZMod p) else 0) + divZMod p H σ' v = (0 : V → ZMod p) v := fun v hv ↦ by
    have hvX' : v ∈ incidentVerts X' := by
      obtain ⟨e, he, hve⟩ := mem_incidentVerts.mp hv
      exact mem_incidentVerts.mpr ⟨e, (mem_tupleEdgeSupp H hreg).mpr ⟨none, he⟩, hve⟩
    have hvw : v ≠ w := fun hEq ↦ hwnotinc (hEq ▸ hvX')
    simpa [hvw] using hdiv' v
  obtain ⟨z₀, hz₀⟩ := shiftElemAt_exists H hreg σ' z₁ hlam_fwd
  have hshift' : ∀ i : Option α,
      shiftElemAt H hreg σ' (Option.elim' z₁ y i) (Option.elim' z₀ x i) := by
    intro i
    cases i with
    | none => exact hz₀
    | some a =>
      have hzero : ∀ e ∈ elemEdgeSupp H hreg (x a), walkFlowZMod p H hreach.some e = 0 := fun e he ↦
        walkFlowZMod_eq_zero_of_mem p H hreach.some ((mem_tupleEdgeSupp H hreg).mpr ⟨a, he⟩)
      have hself : shiftElemAt H hreg (-walkFlowZMod p H hreach.some) (x a) (x a) :=
        shiftElemAt_self_of_zero H hreg (x a) fun e he ↦ by simp [hzero e he]
      simpa [σ', sub_eq_add_neg] using shiftElemAt_trans H hreg (hshift a) hself
  have hsupp' : tupleEdgeSupp H hreg (Option.elim' z₀ x) = X' := by
    ext e
    simp only [X', mem_tupleEdgeSupp]
    exact exists_congr fun i ↦ by rw [shiftElemAt_edgeSupp H hreg (hshift' i)]
  refine ⟨z₀, hsupp'.symm, w, σ', hsupp'.symm ▸ hwX', hsupp'.symm ▸ hwnotinc, hdiv', hshift'⟩

/-- Quantifier depth of a first-order bounded formula. -/
def foDepth {L : Language.{0, 0}} : ∀ {α : Type} {n : ℕ}, L.BoundedFormula α n → ℕ
  | _, _, .falsum => 0
  | _, _, .equal _ _ => 0
  | _, _, .rel _ _ => 0
  | _, _, .imp φ ψ => max (foDepth φ) (foDepth ψ)
  | _, _, .all φ => foDepth φ + 1

/-- Helper declaration `robEquiv_realize_boundedFormula` for the `ℤ_p`-CFI construction. -/
theorem robEquiv_realize_boundedFormula [DecidableEq V] (h2 : G.IsVertexConnected 2) {c : ℝ}
    (hc : 0 ≤ c) (hclosed : IsClosedWithSlack G c 0) (v₀ : V) :
    ∀ {α : Type} [Fintype α] {n : ℕ} (φ : CFIPLang.BoundedFormula α n)
      (x : α → CFIPCarrier p H hreg 0)
      (y : α → CFIPCarrier p H hreg (fun v ↦ if v = v₀ then 1 else 0))
      (xs : Fin n → CFIPCarrier p H hreg 0)
      (ys : Fin n → CFIPCarrier p H hreg (fun v ↦ if v = v₀ then 1 else 0)),
      RobEquiv H hreg v₀ (Sum.elim x xs) (Sum.elim y ys) →
      c * (3 * (Fintype.card α + n + foDepth φ) : ℝ) < ((Fintype.card V / 3 : ℕ) : ℝ) →
      2 * (3 * (Fintype.card α + n + foDepth φ)) < Fintype.card V / 3 →
      let _ := cfiPStruct p H hreg 0
      let _ := cfiPStruct p H hreg (fun v ↦ if v = v₀ then 1 else 0)
      (φ.Realize x xs ↔ φ.Realize y ys) := by
  intro α _ n φ
  induction φ with
  | falsum => intro _ _ _ _ _ _ _; exact Iff.rfl
  | equal t₁ t₂ =>
    intro x y xs ys hrob _ _
    obtain ⟨_, _, σ, _, _, _, hshift⟩ := hrob
    cases t₁ with
    | func f _ => exact isEmptyElim f
    | var u₁ =>
      cases t₂ with
      | func f _ => exact isEmptyElim f
      | var u₂ =>
        change Sum.elim x xs u₁ = Sum.elim x xs u₂ ↔ Sum.elim y ys u₁ = Sum.elim y ys u₂
        have h1 := hshift u₁
        have h2s := hshift u₂
        constructor
        · intro hEq
          rw [hEq] at h1
          exact shiftElemAt_unique H hreg (shiftElemAt_symm H hreg h1) (shiftElemAt_symm H hreg h2s)
        · intro hEq
          rw [hEq] at h1
          exact shiftElemAt_unique H hreg h1 h2s
  | @rel _ l R ts =>
    intro x y xs ys hrob hsm hinc
    let _ := cfiPStruct p H hreg 0
    let _ := cfiPStruct p H hreg (fun v ↦ if v = v₀ then 1 else 0)
    obtain ⟨_, _, σ, _, _, _, hshift⟩ := hrob
    have hvar : ∀ i : Fin l, ∃ u : α ⊕ Fin _, ts i = Term.var u := fun i ↦ by
      cases ts i with
      | var u => exact ⟨u, rfl⟩
      | func f _ => exact isEmptyElim f
    choose u hu using hvar
    change RelMap (M := CFIPCarrier p H hreg 0) R (fun i ↦ (ts i).realize (Sum.elim x xs)) ↔
      RelMap (M := CFIPCarrier p H hreg (fun v ↦ if v = v₀ then 1 else 0)) R
        (fun i ↦ (ts i).realize (Sum.elim y ys))
    have hts : ∀ (lam : V → ZMod p) (a : α → CFIPCarrier p H hreg lam)
        (b : Fin _ → CFIPCarrier p H hreg lam),
        let _ := cfiPStruct p H hreg lam
        (fun i ↦ (ts i).realize (Sum.elim a b)) = fun i ↦ Sum.elim a b (u i) := fun _ _ _ ↦ by
      funext i; rw [hu i]; rfl
    rw [hts 0 x xs, hts _ y ys]
    clear hsm hinc hts hu ts
    revert u
    match l, R with
    | 1, .isEdge =>
      intro u
      have h0 := hshift (u 0)
      rcases hy : Sum.elim y ys (u 0) with ⟨ey, gy⟩ | wy <;>
        rcases hx : Sum.elim x xs (u 0) with ⟨ex, gx⟩ | wx
      · exact iff_of_true ⟨ex, gx, hx⟩ ⟨ey, gy, hy⟩
      · rw [hy, hx] at h0; exact h0.elim
      · rw [hy, hx] at h0; exact h0.elim
      · exact iff_of_false (by rintro ⟨_, _, h⟩; exact Sum.inl_ne_inr (h.symm.trans hx))
          (by rintro ⟨_, _, h⟩; exact Sum.inl_ne_inr (h.symm.trans hy))
    | 1, .isVert =>
      intro u
      have h0 := hshift (u 0)
      rcases hy : Sum.elim y ys (u 0) with ⟨ey, gy⟩ | wy <;>
        rcases hx : Sum.elim x xs (u 0) with ⟨ex, gx⟩ | wx
      · exact iff_of_false (by rintro ⟨_, h⟩; exact Sum.inr_ne_inl (h.symm.trans hx))
          (by rintro ⟨_, h⟩; exact Sum.inr_ne_inl (h.symm.trans hy))
      · rw [hy, hx] at h0; exact h0.elim
      · rw [hy, hx] at h0; exact h0.elim
      · exact iff_of_true ⟨wx, hx⟩ ⟨wy, hy⟩
    | 2, .stepEdge =>
      intro u
      have h0 := hshift (u 0); have h1 := hshift (u 1)
      rcases hy0 : Sum.elim y ys (u 0) with ⟨ey0, gy0⟩ | wy0 <;>
        rcases hx0 : Sum.elim x xs (u 0) with ⟨ex0, gx0⟩ | wx0 <;>
        rcases hy1 : Sum.elim y ys (u 1) with ⟨ey1, gy1⟩ | wy1 <;>
        rcases hx1 : Sum.elim x xs (u 1) with ⟨ex1, gx1⟩ | wx1
      all_goals try (rw [hy0, hx0] at h0; exact h0.elim)
      all_goals try (rw [hy1, hx1] at h1; exact h1.elim)
      · rw [hy0, hx0] at h0; rw [hy1, hx1] at h1
        rcases h0 with ⟨rfl, rfl⟩; rcases h1 with ⟨rfl, rfl⟩
        constructor
        · rintro ⟨e, g, hL, hR⟩
          have hL' : ey0 = e ∧ gy0 + σ ey0 = g := Prod.mk.inj (Sum.inl.inj (hx0.symm.trans hL))
          have hR' : ey1 = e ∧ gy1 + σ ey1 = g + 1 := Prod.mk.inj (Sum.inl.inj (hx1.symm.trans hR))
          have hσ : σ ey1 = σ ey0 := by rw [hL'.1, hR'.1]
          have hg : gy1 + σ ey1 = gy0 + σ ey0 + 1 := hR'.2.trans (congrArg (· + 1) hL'.2.symm)
          have hg' : gy1 = gy0 + 1 := add_right_cancel (
            calc gy1 + σ ey0 = gy1 + σ ey1 := by rw [hσ]
              _ = gy0 + σ ey0 + 1 := hg
              _ = (gy0 + 1) + σ ey0 := by ring)
          exact ⟨ey0, gy0, hy0, by change Sum.elim y ys (u 1) = _; rw [hy1, hR'.1, ← hL'.1, hg']⟩
        · rintro ⟨e, g, hL, hR⟩
          have hL' : ey0 = e ∧ gy0 = g := Prod.mk.inj (Sum.inl.inj (hy0.symm.trans hL))
          have hR' : ey1 = e ∧ gy1 = g + 1 := Prod.mk.inj (Sum.inl.inj (hy1.symm.trans hR))
          refine ⟨e, g + σ e, ?_, ?_⟩
          · change Sum.elim x xs (u 0) = _; rw [hx0, hL'.1, hL'.2]
          · change Sum.elim x xs (u 1) = _; rw [hx1, hR'.1, hR'.2]; congr 2; ring
      all_goals
        exact iff_of_false
          (by rintro ⟨_, _, hL, hR⟩; first
            | exact Sum.inl_ne_inr (hL.symm.trans hx0)
            | exact Sum.inl_ne_inr (hR.symm.trans hx1))
          (by rintro ⟨_, _, hL, hR⟩; first
            | exact Sum.inl_ne_inr (hL.symm.trans hy0)
            | exact Sum.inl_ne_inr (hR.symm.trans hy1))
    | 2, .inc j s =>
      intro u
      have h0 := hshift (u 0); have h1 := hshift (u 1)
      rcases hy0 : Sum.elim y ys (u 0) with ⟨ey0, gy0⟩ | wy0 <;>
        rcases hx0 : Sum.elim x xs (u 0) with ⟨ex0, gx0⟩ | wx0 <;>
        rcases hy1 : Sum.elim y ys (u 1) with ⟨ey1, gy1⟩ | ⟨vy1, ay1, hay1⟩ <;>
        rcases hx1 : Sum.elim x xs (u 1) with ⟨ex1, gx1⟩ | ⟨vx1, ax1, hax1⟩
      all_goals try (rw [hy0, hx0] at h0; exact h0.elim)
      all_goals try (rw [hy1, hx1] at h1; exact h1.elim)
      all_goals
        try
          exact iff_of_false
            (by rintro ⟨_, _, _, _, _, hL, hR, _⟩; first
              | exact Sum.inl_ne_inr (hL.symm.trans hx0)
              | exact Sum.inr_ne_inl (hR.symm.trans hx1))
            (by rintro ⟨_, _, _, _, _, hL, hR, _⟩; first
              | exact Sum.inl_ne_inr (hL.symm.trans hy0)
              | exact Sum.inr_ne_inl (hR.symm.trans hy1))
      · rw [hy0, hx0] at h0; rw [hy1, hx1] at h1
        rcases h0 with ⟨rfl, rfl⟩; rcases h1 with ⟨rfl, ha⟩
        constructor
        · rintro ⟨e, g, v, a, ha', hL, hR, hedge, hsign, haj⟩
          have hL' : ey0 = e ∧ gy0 + σ ey0 = g := Prod.mk.inj (Sum.inl.inj (hx0.symm.trans hL))
          obtain ⟨rfl, hsig⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj (hx1.symm.trans hR))
          have haeq : a = ax1 := (congrArg Subtype.val (eq_of_heq hsig)).symm
          refine ⟨ey0, gy0, vy1, ay1, hay1, hy0, hy1, hL'.1 ▸ hedge, hL'.1 ▸ hsign, ?_⟩
          have hj := ha j
          rw [← haeq, haj, ← hL'.2, hedge, ← hL'.1] at hj
          exact add_right_cancel hj.symm
        · rintro ⟨e, g, v, a, ha', hL, hR, hedge, hsign, haj⟩
          have hL' : ey0 = e ∧ gy0 = g := Prod.mk.inj (Sum.inl.inj (hy0.symm.trans hL))
          obtain ⟨rfl, hsig⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj (hy1.symm.trans hR))
          have haeq : a = ay1 := (congrArg Subtype.val (eq_of_heq hsig)).symm
          refine ⟨ey0, gy0 + σ ey0, vy1, ax1, hax1, hx0, hx1, hL'.1 ▸ hedge, hL'.1 ▸ hsign, ?_⟩
          rw [ha j, ← haeq, haj, ← hL'.2, hedge, ← hL'.1]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro x y xs ys hrob hsm hinc
    have hd1 : foDepth φ₁ ≤ foDepth (φ₁.imp φ₂) := by simp only [foDepth]; exact le_max_left _ _
    have hd2 : foDepth φ₂ ≤ foDepth (φ₁.imp φ₂) := by simp only [foDepth]; exact le_max_right _ _
    have h1 := ih₁ x y xs ys hrob
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : _ ≤ _)) hc) hsm)
      (by omega)
    have h2' := ih₂ x y xs ys hrob
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : _ ≤ _)) hc) hsm)
      (by omega)
    simp only [BoundedFormula.realize_imp]
    exact imp_congr h1 h2'
  | @all n φ ih =>
    intro x y xs ys hrob hsm hinc
    simp only [BoundedFormula.realize_all]
    have hcard_le : (tupleEdgeSupp H hreg (Sum.elim x xs)).card ≤ 3 * (Fintype.card α + n) := by
      have h1 := card_tupleEdgeSupp_le H hreg (Sum.elim x xs)
      simpa [Fintype.card_sum] using h1
    have hsm_ext : c * ((tupleEdgeSupp H hreg (Sum.elim x xs)).card + 3 : ℝ) <
        ((Fintype.card V / 3 : ℕ) : ℝ) := by
      have hle : ((tupleEdgeSupp H hreg (Sum.elim x xs)).card + 3 : ℝ) ≤
          (3 * (Fintype.card α + n + foDepth φ.all) : ℝ) := by
        simp only [foDepth]; exact_mod_cast (by omega : _ ≤ _)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hc) hsm
    have hinc_ext : 2 * ((tupleEdgeSupp H hreg (Sum.elim x xs)).card + 3) <
        Fintype.card V / 3 := by
      simp only [foDepth] at hinc; omega
    let fsnoc : α ⊕ Fin (n + 1) → Option (α ⊕ Fin n) := fun
      | .inl a => some (.inl a)
      | .inr j => Fin.lastCases none (fun k ↦ some (.inr k)) j
    have hsnoc_eq : ∀ (lam : V → ZMod p) (a : α → CFIPCarrier p H hreg lam)
        (b : Fin n → CFIPCarrier p H hreg lam) (z : CFIPCarrier p H hreg lam),
        Sum.elim a (Fin.snoc b z) = Option.elim' z (Sum.elim a b) ∘ fsnoc := fun _ _ _ _ ↦ by
      funext u
      rcases u with a | j
      · rfl
      · refine Fin.lastCases ?_ ?_ j <;> simp [fsnoc, Fin.snoc]
    constructor
    · intro hall z₁
      obtain ⟨z₀, hz⟩ := robEquiv_extend_right H hreg h2 hc hclosed v₀ hrob z₁ hsm_ext hinc_ext
      have hrob' :
          RobEquiv H hreg v₀ (Sum.elim x (Fin.snoc xs z₀)) (Sum.elim y (Fin.snoc ys z₁)) := by
        rw [hsnoc_eq 0 x xs z₀, hsnoc_eq _ y ys z₁]
        exact robEquiv_reindex H hreg v₀ fsnoc hz
      exact (ih x y (Fin.snoc xs z₀) (Fin.snoc ys z₁) hrob'
        (by simp only [foDepth] at hsm ⊢; convert hsm using 2; push_cast; ring)
        (by simp only [foDepth] at hinc ⊢; omega)).mp (hall z₀)
    · intro hall z₀
      obtain ⟨z₁, hz⟩ := robEquiv_extend_left H hreg h2 hc hclosed v₀ hrob z₀ hsm_ext hinc_ext
      have hrob' :
          RobEquiv H hreg v₀ (Sum.elim x (Fin.snoc xs z₀)) (Sum.elim y (Fin.snoc ys z₁)) := by
        rw [hsnoc_eq 0 x xs z₀, hsnoc_eq _ y ys z₁]
        exact robEquiv_reindex H hreg v₀ fsnoc hz
      exact (ih x y (Fin.snoc xs z₀) (Fin.snoc ys z₁) hrob'
        (by simp only [foDepth] at hsm ⊢; convert hsm using 2; push_cast; ring)
        (by simp only [foDepth] at hinc ⊢; omega)).mpr (hall z₁)

/-- `CycleShifts H X` is the `ZMod p`-subspace of zero-divergence edge flows vanishing on `X`. -/
noncomputable abbrev CycleShifts (p : ℕ) (H : GraphOrientation G) (X : Finset G.edgeSet) :
    Submodule (ZMod p) (G.edgeSet → ZMod p) where
  carrier := {τ | (∀ e ∈ X, τ e = 0) ∧ ∀ v : V, divZMod p H τ v = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun v ↦ divZMod_zero p H v⟩
  add_mem' := fun h1 h2 ↦ ⟨fun e he ↦ by simp [h1.1 e he, h2.1 e he],
    fun v ↦ by rw [divZMod_add, h1.2 v, h2.2 v, add_zero]⟩
  smul_mem' := fun c _ h ↦ ⟨fun e he ↦ by simp [h.1 e he],
    fun v ↦ by rw [divZMod_smul, h.2 v, mul_zero]⟩

/-- Compatibility invariant for relation environments `(ρ₀, ρ₁)` relative to `(v₀, v₁)`. -/
abbrev RelRobCompat [DecidableEq V] (v₀ : V) {Γ : List ℕ} {α : Type*} [Fintype α]
    (x : α → CFIPCarrier p H hreg 0)
    (y : α → CFIPCarrier p H hreg (fun v ↦ if v = v₀ then 1 else 0))
    (ρ₀ : Operator.RelEnv Γ (CFIPCarrier p H hreg 0))
    (ρ₁ : Operator.RelEnv Γ (CFIPCarrier p H hreg (fun v ↦ if v = v₀ then 1 else 0))) : Prop :=
  (∀ {k : ℕ} (r : Operator.RelVar Γ k) (xs : Fin k → CFIPCarrier p H hreg 0)
      (ys : Fin k → CFIPCarrier p H hreg (fun v ↦ if v = v₀ then 1 else 0)),
      RobEquiv H hreg v₀ (Sum.elim x xs) (Sum.elim y ys) → (xs ∈ ρ₀ r ↔ ys ∈ ρ₁ r)) ∧
  (∀ {k : ℕ} (r : Operator.RelVar Γ k) (xs : Fin k → CFIPCarrier p H hreg 0)
      (τ : CycleShifts p H (tupleEdgeSupp H hreg x)),
      xs ∈ ρ₀ r ↔
        (fun i ↦ cfiPShiftEquiv p H hreg τ.1 (fun v ↦ by simp [τ.2.2 v]) (xs i)) ∈ ρ₀ r) ∧
  (∀ {k : ℕ} (r : Operator.RelVar Γ k)
      (ys : Fin k → CFIPCarrier p H hreg (fun v ↦ if v = v₀ then 1 else 0))
      (τ : CycleShifts p H (tupleEdgeSupp H hreg y)),
      ys ∈ ρ₁ r ↔
        (fun i ↦ cfiPShiftEquiv p H hreg τ.1 (fun v ↦ by simp [τ.2.2 v]) (ys i)) ∈ ρ₁ r)

/-- Helper declaration `relRobCompat_reindex` for the `ℤ_p`-CFI construction. -/
theorem relRobCompat_reindex [DecidableEq V] (v₀ : V) {Γ : List ℕ} {α β : Type*} [Fintype α]
    [Fintype β]
    {x : α → CFIPCarrier p H hreg 0}
    {y : α → CFIPCarrier p H hreg (fun v ↦ if v = v₀ then 1 else 0)}
    {x' : β → CFIPCarrier p H hreg 0}
    {y' : β → CFIPCarrier p H hreg (fun v ↦ if v = v₀ then 1 else 0)}
    (f : α → β) (hfx : x' ∘ f = x) (hfy : y' ∘ f = y)
    {ρ₀ : Operator.RelEnv Γ (CFIPCarrier p H hreg 0)}
    {ρ₁ : Operator.RelEnv Γ (CFIPCarrier p H hreg (fun v ↦ if v = v₀ then 1 else 0))}
    (h : RelRobCompat H hreg v₀ x y ρ₀ ρ₁) :
    RelRobCompat H hreg v₀ x' y' ρ₀ ρ₁ := by
  refine ⟨fun r xs ys hrob ↦ h.1 r xs ys ?_, fun r xs τ ↦ ?_, fun r ys τ ↦ ?_⟩
  · have hEq0 : Sum.elim x xs = Sum.elim x' xs ∘ Sum.map f id := by
      funext u; rcases u with a | i
      · exact (congrFun hfx a).symm
      · rfl
    have hEq1 : Sum.elim y ys = Sum.elim y' ys ∘ Sum.map f id := by
      funext u; rcases u with a | i
      · exact (congrFun hfy a).symm
      · rfl
    rw [hEq0, hEq1]
    exact robEquiv_reindex H hreg v₀ (Sum.map f id) hrob
  · have hsub : tupleEdgeSupp H hreg x ⊆ tupleEdgeSupp H hreg x' := by
      intro e he
      obtain ⟨a, hea⟩ := (mem_tupleEdgeSupp H hreg).mp he
      rw [← congrFun hfx a] at hea
      exact (mem_tupleEdgeSupp H hreg).mpr ⟨f a, hea⟩
    exact h.2.1 r xs ⟨τ.1, fun e he ↦ τ.2.1 e (hsub he), τ.2.2⟩
  · have hsub : tupleEdgeSupp H hreg y ⊆ tupleEdgeSupp H hreg y' := by
      intro e he
      obtain ⟨a, hea⟩ := (mem_tupleEdgeSupp H hreg).mp he
      rw [← congrFun hfy a] at hea
      exact (mem_tupleEdgeSupp H hreg).mpr ⟨f a, hea⟩
    exact h.2.2 r ys ⟨τ.1, fun e he ↦ τ.2.1 e (hsub he), τ.2.2⟩


end Indistinguishability

end Papers.arxiv_2407_09097
