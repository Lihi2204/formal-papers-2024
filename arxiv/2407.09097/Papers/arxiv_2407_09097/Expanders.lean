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

public import CslibFrontier.Foundations.Combinatorics.Expander.Existence
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Cheeger
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2407_09097.Defs
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import CslibFrontier.Foundations.Combinatorics.Expander.Cheeger
import Mathlib.Combinatorics.SimpleGraph.Density
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic 2-Connected Expander Graphs and Closure Properties (Section 4.1)

This module formalizes Section 4.1 of Lichter and Pago (`arXiv:2407.09097`,
`journalVersion.tex`):

- Definition 4.1 (`def:expanderGraphs`): expansion ratio `h(G)` via `SimpleGraph.isoperimetricNum`
  and expander graph families.
- Lemma 4.2 (`lem:existenceOfExpanders`): unconditional construction of a family of `3`-regular
  `2`-connected expander graphs of size `480 * (n + 2) ∈ Θ(n)` from `Cslib.RotationMap.expander`.
- Definition 4.3 (`def:expanderClosureProperty`): `c`-closed and weakly `c`-closed families of
  `2`-connected graphs.
- Lemma 4.4 (`lem:expanderKeyProperty`): counterexample via wheel graphs `W_n` showing that
  unbounded-degree `2`-connected expanders need not be `c`-closed, together with the repaired
  theorem that every bounded-degree (in particular `3`-regular) family of `2`-connected expanders
  is `c`-closed.
- Lemma 4.5 (`lem:expandersRobust`): removing `≤ c * k(|E(G_n)|)` edges via `c`-closure yields a
  weakly `c`-closed family of `2`-connected subgraphs.
-/

public section

namespace Papers.arxiv_2407_09097

open Finset SimpleGraph

/-! ### Definition 4.1: Expander Graphs -/

/-- A family of finite graphs `(G_n)` is a family of expander graphs if their isoperimetric
expansion ratios `h(G_n) = (G_n).isoperimetricNum` are uniformly bounded below by a positive
constant `ε > 0`. -/
def IsExpanderFamily {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ,
    let _ : DecidableEq (V n) := Classical.decEq (V n)
    let _ : DecidableRel (G n).Adj := Classical.decRel (G n).Adj
    ε ≤ (G n).isoperimetricNum

/-- A family of finite graphs `(G_n)` has uniformly bounded maximum degree `Δ`. -/
def HasBoundedDegree {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (Δ : ℕ) : Prop :=
  ∀ n : ℕ, let _ : DecidableRel (G n).Adj := Classical.decRel (G n).Adj
    ∀ v : V n, (G n).degree v ≤ Δ

/-! ### Lemma 4.2: Existence of `3`-Regular `2`-Connected Expander Graphs -/

/-- Explicit equivalence `ZMod 240 ≃ Fin 120 × Bool` splitting `240` ports into two copies of
`Fin 120`. -/
private def portEquiv : ZMod 240 ≃ Fin 120 × Bool where
  toFun p := (⟨p.val % 120, Nat.mod_lt _ (by decide)⟩, decide (120 ≤ p.val))
  invFun q := ((q.1.val + if q.2 then 120 else 0 : ℕ) : ZMod 240)
  left_inv p := by
    have hp : p.val < 240 := p.val_lt
    apply ZMod.val_injective
    by_cases h120 : 120 ≤ p.val
    · have hlt : p.val % 120 + 120 < 240 := by omega
      simp only [h120, decide_true, ↓reduceIte, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      omega
    · have hlt : p.val % 120 + 0 < 240 := by omega
      simp only [h120, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero, ZMod.val_natCast,
        Nat.mod_eq_of_lt (by omega : p.val % 120 < 240)]
      omega
  right_inv q := by
    rcases q with ⟨⟨i, hi⟩, b⟩
    cases b
    · have hval : (((i + 0 : ℕ) : ZMod 240)).val = i := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
      apply Prod.ext
      · apply Fin.ext
        change (((i + 0 : ℕ) : ZMod 240)).val % 120 = i
        rw [hval]; omega
      · change decide (120 ≤ (((i + 0 : ℕ) : ZMod 240)).val) = false
        rw [hval]
        exact decide_eq_false (by omega)
    · have hval : (((i + 120 : ℕ) : ZMod 240)).val = i + 120 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      apply Prod.ext
      · apply Fin.ext
        change (((i + 120 : ℕ) : ZMod 240)).val % 120 = i
        rw [hval]; omega
      · change decide (120 ≤ (((i + 120 : ℕ) : ZMod 240)).val) = true
        rw [hval]
        exact decide_eq_true (by omega)

/-- Doubled fixed-point-free rotation map on `Fin (n + 2)` with `240` ports (`ZMod 240`), built
from `Cslib.RotationMap.expander`. -/
private noncomputable def doubledExpander (n : ℕ) :
    Cslib.RotationMap (Fin (n + 2)) (ZMod 240) where
  rot x :=
    let M := Cslib.RotationMap.expander (Fin (n + 2))
    let q := portEquiv x.2
    let r := M.rot (x.1, q.1)
    (r.1, portEquiv.symm (r.2, !q.2))
  rot_involutive x := by
    dsimp only
    simp only [Equiv.apply_symm_apply, Bool.not_not]
    have h := (Cslib.RotationMap.expander (Fin (n + 2))).rot_rot (x.1, (portEquiv x.2).1)
    rcases x with ⟨v, p⟩
    dsimp only at h ⊢
    rw [h]
    simp

/-- `doubledExpander n` has no fixed points. -/
private theorem doubledExpander_rot_ne_self (n : ℕ) (x : Fin (n + 2) × ZMod 240) :
    (doubledExpander n).rot x ≠ x := by
  intro h
  have h2 := congrArg (fun y ↦ (portEquiv y.2).2) h
  dsimp only [doubledExpander] at h2
  rw [Equiv.apply_symm_apply] at h2
  cases hb : (portEquiv x.2).2 <;> simp [hb] at h2

/-- Cut size of `doubledExpander n` is exactly twice that of `Cslib.RotationMap.expander`. -/
private theorem card_interedges_doubledExpander (n : ℕ) (S : Finset (Fin (n + 2))) :
    #((doubledExpander n).interedges S Sᶜ) =
      2 * #((Cslib.RotationMap.expander (Fin (n + 2))).interedges S Sᶜ) := by
  classical
  let M := Cslib.RotationMap.expander (Fin (n + 2))
  let e : (Fin (n + 2) × ZMod 240) ≃ (Fin (n + 2) × Fin 120) × Bool :=
    (Equiv.prodCongr (Equiv.refl _) portEquiv).trans (Equiv.prodAssoc _ _ _).symm
  have hcard : #((doubledExpander n).interedges S Sᶜ) =
      #(M.interedges S Sᶜ ×ˢ (Finset.univ : Finset Bool)) := by
    refine Finset.card_bij (fun x _ ↦ e x) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro x hx
      rw [Cslib.RotationMap.mem_interedges] at hx
      rw [Finset.mem_product, Cslib.RotationMap.mem_interedges]
      refine ⟨⟨hx.1, ?_⟩, Finset.mem_univ _⟩
      simpa [e, doubledExpander, Cslib.RotationMap.neighbor_def, M] using hx.2
    · intro y hy
      rw [Finset.mem_product, Cslib.RotationMap.mem_interedges] at hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [Cslib.RotationMap.mem_interedges]
      refine ⟨hy.1.1, ?_⟩
      simpa [e, doubledExpander, Cslib.RotationMap.neighbor_def, M] using hy.1.2
  rw [hcard, Finset.card_product]
  simp [M, mul_comm]

/-- Edge expansion lower bound for `doubledExpander n`. -/
private theorem doubledExpander_cut_ge (n : ℕ) {S : Finset (Fin (n + 2))} (_hS : S.Nonempty)
    (h2 : 2 * #S ≤ n + 2) :
    (1 / 3000 : ℝ) * (#S : ℝ) ≤ (#((doubledExpander n).interedges S Sᶜ) : ℝ) := by
  classical
  let M := Cslib.RotationMap.expander (Fin (n + 2))
  have hM : (1 / 6000 : ℝ) ≤ M.edgeExpansion :=
    Cslib.RotationMap.le_edgeExpansion_expander (V := Fin (n + 2))
  have hcut := (Cslib.RotationMap.le_edgeExpansion_iff (G := M)).mp hM S (by simpa using h2)
  rw [card_interedges_doubledExpander, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- Every nonempty proper cut of `doubledExpander n` has at least `2` crossing darts. -/
private theorem two_le_card_interedges_doubledExpander (n : ℕ) {S : Finset (Fin (n + 2))}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    2 ≤ #((doubledExpander n).interedges S Sᶜ) := by
  classical
  suffices h : ∀ T : Finset (Fin (n + 2)), T.Nonempty → 2 * #T ≤ n + 2 →
      2 ≤ #((doubledExpander n).interedges T Tᶜ) by
    by_cases hle : 2 * #S ≤ n + 2
    · exact h S hS hle
    · have hle' : 2 * #Sᶜ ≤ n + 2 := by
        have hsum : #S + #Sᶜ = n + 2 := by simp
        omega
      rw [(doubledExpander n).card_interedges_comm S Sᶜ]
      have hres := h Sᶜ hSc hle'
      rwa [compl_compl] at hres
  intro T hT h2
  have hpos : (0 : ℝ) < (#((doubledExpander n).interedges T Tᶜ) : ℝ) := by
    have hge := doubledExpander_cut_ge n hT h2
    have hTpos : (0 : ℝ) < (#T : ℝ) := Nat.cast_pos.mpr hT.card_pos
    linarith
  have h1 : 0 < #((Cslib.RotationMap.expander (Fin (n + 2))).interedges T Tᶜ) := by
    have hnat : 0 < #((doubledExpander n).interedges T Tᶜ) := Nat.cast_pos.mp hpos
    rw [card_interedges_doubledExpander] at hnat
    omega
  rw [card_interedges_doubledExpander]
  omega

/-- Vertex set of the `n`-th cubic `2`-connected expander graph: `Fin (n + 2) × ZMod 240 × Bool`,
having `480 * (n + 2)` vertices. -/
abbrev CubicExpanderVert (n : ℕ) : Type :=
  Fin (n + 2) × ZMod 240 × Bool

/-- Cardinality of `CubicExpanderVert n` is `480 * (n + 2)`. -/
theorem card_cubicExpanderVert (n : ℕ) :
    Fintype.card (CubicExpanderVert n) = 480 * (n + 2) := by
  simp [CubicExpanderVert]
  ring

/-- First neighbor involution (internal cycle edge flipping the parity bit). -/
private def cubicStep1 (n : ℕ) : CubicExpanderVert n → CubicExpanderVert n
  | (v, p, b) => (v, p, !b)

/-- Second neighbor involution (internal cycle edge stepping along `ZMod 240`). -/
private def cubicStep2 (n : ℕ) : CubicExpanderVert n → CubicExpanderVert n
  | (v, p, false) => (v, p - 1, true)
  | (v, p, true) => (v, p + 1, false)

/-- Third neighbor involution: external `doubledExpander` edge on `false`-vertices and
antipodal chord `p + 120` on `true`-vertices. -/
private noncomputable def cubicStep3 (n : ℕ) : CubicExpanderVert n → CubicExpanderVert n
  | (v, p, false) =>
      let r := (doubledExpander n).rot (v, p)
      (r.1, r.2, false)
  | (v, p, true) => (v, p + 120, true)

private theorem cubicStep1_involutive (n : ℕ) : Function.Involutive (cubicStep1 n) := by
  rintro ⟨v, p, b⟩; simp [cubicStep1]

private theorem cubicStep2_involutive (n : ℕ) : Function.Involutive (cubicStep2 n) := by
  rintro ⟨v, p, b⟩; cases b <;> simp [cubicStep2]

private theorem cubicStep3_involutive (n : ℕ) : Function.Involutive (cubicStep3 n) := by
  rintro ⟨v, p, b⟩
  cases b
  · dsimp only [cubicStep3]
    have h := (doubledExpander n).rot_rot (v, p)
    rw [Prod.mk.eta, h]
  · dsimp only [cubicStep3]
    have h240 : (120 : ZMod 240) + 120 = 0 := by decide
    rw [add_assoc, h240, add_zero]

private theorem cubicSteps_distinct (n : ℕ) (x : CubicExpanderVert n) :
    x ≠ cubicStep1 n x ∧ x ≠ cubicStep2 n x ∧ x ≠ cubicStep3 n x ∧
    cubicStep1 n x ≠ cubicStep2 n x ∧ cubicStep1 n x ≠ cubicStep3 n x ∧
    cubicStep2 n x ≠ cubicStep3 n x := by
  rcases x with ⟨v, p, b⟩
  have h1 : (1 : ZMod 240) ≠ 0 := by decide
  have h120 : (120 : ZMod 240) ≠ 0 := by decide
  cases b
  · refine ⟨by simp [cubicStep1], by simp [cubicStep2], ?_, ?_, by simp [cubicStep1, cubicStep3],
      by simp [cubicStep2, cubicStep3]⟩
    · intro h
      apply doubledExpander_rot_ne_self n (v, p)
      exact Prod.ext (congrArg Prod.fst h).symm (congrArg (fun z ↦ z.2.1) h).symm
    · intro h
      have hp : p = p - 1 := congrArg (fun z ↦ z.2.1) h
      have : (1 : ZMod 240) = 0 := by linear_combination hp
      exact h1 this
  · refine ⟨by simp [cubicStep1], by simp [cubicStep2], ?_, ?_, by simp [cubicStep1, cubicStep3],
      by simp [cubicStep2, cubicStep3]⟩
    · intro h
      have hp : p = p + 120 := congrArg (fun z ↦ z.2.1) h
      have : (120 : ZMod 240) = 0 := by linear_combination -hp
      exact h120 this
    · intro h
      have hp : p = p + 1 := congrArg (fun z ↦ z.2.1) h
      have : (1 : ZMod 240) = 0 := by linear_combination -hp
      exact h1 this

/-- The `n`-th `3`-regular `2`-connected expander graph on `480 * (n + 2)` vertices. -/
noncomputable def cubicExpander (n : ℕ) : SimpleGraph (CubicExpanderVert n) where
  Adj x y := y = cubicStep1 n x ∨ y = cubicStep2 n x ∨ y = cubicStep3 n x
  symm := ⟨fun x y h ↦ by
    rcases h with rfl | rfl | rfl
    · exact Or.inl (cubicStep1_involutive n x).symm
    · exact Or.inr (Or.inl (cubicStep2_involutive n x).symm)
    · exact Or.inr (Or.inr (cubicStep3_involutive n x).symm)⟩
  loopless := ⟨fun x h ↦ by
    have hd := cubicSteps_distinct n x
    rcases h with h1 | h2 | h3
    · exact hd.1 h1
    · exact hd.2.1 h2
    · exact hd.2.2.1 h3⟩

/-- `cubicExpander n` is `3`-regular. -/
theorem cubicExpander_isRegularOfDegree_three (n : ℕ) :
    let _ : DecidableRel (cubicExpander n).Adj := Classical.decRel _
    (cubicExpander n).IsRegularOfDegree 3 := by
  classical
  dsimp only
  intro x
  have hnb : (cubicExpander n).neighborFinset x =
      {cubicStep1 n x, cubicStep2 n x, cubicStep3 n x} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    rfl
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb]
  have hd := cubicSteps_distinct n x
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hd.2.2.2.2.2]
  · simp [hd.2.2.2.1, hd.2.2.2.2.1]

/-- Indexing the `480`-cycle of the gadget `H_v` at vertex `v` by `ZMod 480`. -/
private def gadgetCycleVert (n : ℕ) (v : Fin (n + 2)) (i : ZMod 480) : CubicExpanderVert n :=
  (v, ((i.val / 2 : ℕ) : ZMod 240), decide (i.val % 2 = 1))

/-- Consecutive vertices on the `480`-cycle inside gadget `H_v` are adjacent in
`cubicExpander n`. -/
private theorem gadgetCycleVert_adj_succ (n : ℕ) (v : Fin (n + 2)) (i : ZMod 480) :
    (cubicExpander n).Adj (gadgetCycleVert n v i) (gadgetCycleVert n v (i + 1)) := by
  have hi : i.val < 480 := i.val_lt
  have hmod : (i + 1).val = (i.val + 1) % 480 := by
    let _ : Fact (1 < 480) := ⟨by decide⟩
    rw [ZMod.val_add, ZMod.val_one]
  by_cases heven : i.val % 2 = 0
  · left
    have h1 : (i + 1).val = i.val + 1 := by rw [hmod, Nat.mod_eq_of_lt (by omega)]
    have hdiv : (i + 1).val / 2 = i.val / 2 := by omega
    have hodd : (i + 1).val % 2 = 1 := by omega
    have hne1 : ¬ (i.val % 2 = 1) := by omega
    simp [gadgetCycleVert, cubicStep1, hdiv, hodd, hne1]
  · right; left
    have hodd : i.val % 2 = 1 := by omega
    by_cases hlast : i.val = 479
    · have h0 : (i + 1).val = 0 := by rw [hmod, hlast]
      have hcast : ((479 / 2 : ℕ) : ZMod 240) + 1 = ((0 : ℕ) : ZMod 240) := by decide
      simp only [gadgetCycleVert, cubicStep2, hlast, h0, decide_true, hcast]
      rfl
    · have h1 : (i + 1).val = i.val + 1 := by rw [hmod, Nat.mod_eq_of_lt (by omega)]
      have hdiv : (i + 1).val / 2 = i.val / 2 + 1 := by omega
      have hne1 : ¬ ((i + 1).val % 2 = 1) := by omega
      simp [gadgetCycleVert, cubicStep2, hodd, hdiv, hne1, Nat.cast_add, Nat.cast_one]

/-- Every vertex `(v, p, b)` equals `gadgetCycleVert n v i` for some `i : ZMod 480`. -/
private theorem exists_gadgetCycleVert (n : ℕ) (v : Fin (n + 2)) (p : ZMod 240) (b : Bool) :
    ∃ i : ZMod 480, gadgetCycleVert n v i = (v, p, b) := by
  refine ⟨((2 * p.val + if b then 1 else 0 : ℕ) : ZMod 480), ?_⟩
  have hp : p.val < 240 := p.val_lt
  have hlt : 2 * p.val + (if b then 1 else 0) < 480 := by cases b <;> simp <;> omega
  have hval : (((2 * p.val + if b then 1 else 0 : ℕ) : ZMod 480)).val =
      2 * p.val + if b then 1 else 0 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  cases b
  · dsimp only [gadgetCycleVert]
    rw [hval]
    simp
  · dsimp only [gadgetCycleVert]
    rw [hval]
    have hd : (2 * p.val + 1) / 2 = p.val := by omega
    have hm : (2 * p.val + 1) % 2 = 1 := by omega
    simp [hd, hm]

/-- In `cubicExpander n` minus a single vertex `x₀`, any two remaining vertices in the same
gadget `H_v` are reachable from each other. -/
private theorem gadget_reachable_induce_compl (n : ℕ) (x₀ : CubicExpanderVert n)
    (v : Fin (n + 2)) (y z : ({x₀}ᶜ : Set (CubicExpanderVert n)))
    (hy : y.1.1 = v) (hz : z.1.1 = v) :
    ((cubicExpander n).induce ({x₀}ᶜ : Set (CubicExpanderVert n))).Reachable y z := by
  -- Walk forward along `gadgetCycleVert n v` from `i` to `j` avoiding `x₀` (either forward or
  -- backward around the 480-cycle avoids any single vertex!).
  obtain ⟨i, hi⟩ := exists_gadgetCycleVert n v y.1.2.1 y.1.2.2
  obtain ⟨j, hj⟩ := exists_gadgetCycleVert n v z.1.2.1 z.1.2.2
  have hy_eq : gadgetCycleVert n v i = y.1 := by
    rcases y with ⟨⟨vy, py, by_⟩, _⟩; dsimp only at hy hi; subst hy; exact hi
  have hz_eq : gadgetCycleVert n v j = z.1 := by
    rcases z with ⟨⟨vz, pz, bz_⟩, _⟩; dsimp only at hz hj; subst hz; exact hj
  have hstep : ∀ (a : ZMod 480) (m : ℕ),
      (∀ t : ℕ, t ≤ m → gadgetCycleVert n v (a + t) ≠ x₀) →
      ∀ (ha : gadgetCycleVert n v a ∈ ({x₀}ᶜ : Set _))
        (hm : gadgetCycleVert n v (a + m) ∈ ({x₀}ᶜ : Set _)),
        ((cubicExpander n).induce ({x₀}ᶜ : Set _)).Reachable
          ⟨gadgetCycleVert n v a, ha⟩ ⟨gadgetCycleVert n v (a + m), hm⟩ := by
    intro a m
    induction m with
    | zero =>
      intro _ ha hm
      have hEq : (⟨gadgetCycleVert n v a, ha⟩ : ({x₀}ᶜ : Set _)) =
          ⟨gadgetCycleVert n v (a + (0 : ℕ)), hm⟩ := Subtype.ext (by simp)
      rw [hEq]
    | succ m ih =>
      intro havoid ha hm
      have hmid : gadgetCycleVert n v (a + m) ∈ ({x₀}ᶜ : Set _) := havoid m (Nat.le_succ m)
      have h1 := ih (fun t ht ↦ havoid t (ht.trans (Nat.le_succ m))) ha hmid
      have hadj : ((cubicExpander n).induce ({x₀}ᶜ : Set _)).Adj
          ⟨gadgetCycleVert n v (a + m), hmid⟩ ⟨gadgetCycleVert n v (a + (m + 1 : ℕ)), hm⟩ := by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using gadgetCycleVert_adj_succ n v (a + m)
      exact h1.trans hadj.reachable
  have hstep_rev : ∀ (a : ZMod 480) (m : ℕ),
      (∀ t : ℕ, t ≤ m → gadgetCycleVert n v (a - t) ≠ x₀) →
      ∀ (ha : gadgetCycleVert n v a ∈ ({x₀}ᶜ : Set _))
        (hm : gadgetCycleVert n v (a - m) ∈ ({x₀}ᶜ : Set _)),
        ((cubicExpander n).induce ({x₀}ᶜ : Set _)).Reachable
          ⟨gadgetCycleVert n v a, ha⟩ ⟨gadgetCycleVert n v (a - m), hm⟩ := by
    intro a m havoid ha hm
    have hfwd := hstep (a - m) m (fun t ht ↦ by
      have : a - (m : ZMod 480) + (t : ZMod 480) = a - ((m - t : ℕ) : ZMod 480) := by
        rw [Nat.cast_sub ht]; ring
      rw [this]
      exact havoid (m - t) (Nat.sub_le m t)) hm (by simpa using ha)
    have hEq : (⟨gadgetCycleVert n v (a - (m : ZMod 480) + (m : ZMod 480)), by simpa using ha⟩ :
        ({x₀}ᶜ : Set _)) = ⟨gadgetCycleVert n v a, ha⟩ := Subtype.ext (by simp)
    rw [hEq] at hfwd
    exact hfwd.symm
  let d : ℕ := (j - i).val
  have hdi : i + (d : ZMod 480) = j := by
    dsimp only [d]; rw [ZMod.natCast_zmod_val]; ring
  have hsub : i - ((480 - d : ℕ) : ZMod 480) = j := by
    have hd : d ≤ 480 := (j - i).val_lt.le
    rw [Nat.cast_sub hd]
    have h480 : ((480 : ℕ) : ZMod 480) = 0 := by decide
    rw [h480, zero_sub, sub_neg_eq_add, hdi]
  by_cases hhit : ∃ t ≤ d, gadgetCycleVert n v (i + t) = x₀
  · obtain ⟨t₀, ht₀_le, ht₀_eq⟩ := hhit
    have hne_i : t₀ ≠ 0 := by
      rintro rfl; simp only [Nat.cast_zero, add_zero] at ht₀_eq
      exact y.2 (hy_eq.symm.trans ht₀_eq)
    have hne_j : t₀ ≠ d := by
      rintro rfl; rw [hdi] at ht₀_eq
      exact z.2 (hz_eq.symm.trans ht₀_eq)
    have hy_mem : gadgetCycleVert n v i ∈ ({x₀}ᶜ : Set _) := by rw [hy_eq]; exact y.2
    have hz_mem : gadgetCycleVert n v (i - ((480 - d : ℕ) : ZMod 480)) ∈ ({x₀}ᶜ : Set _) := by
      rw [hsub, hz_eq]; exact z.2
    have hback := hstep_rev i (480 - d) (fun t ht hcontra ↦ by
      have hinj : Function.Injective (gadgetCycleVert n v) := by
        intro a b hab
        have h1 : (a.val / 2 : ℕ) = (b.val / 2 : ℕ) := by
          have := congrArg (fun u ↦ (u.2.1).val) hab
          dsimp only [gadgetCycleVert] at this
          rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by have := a.val_lt; omega),
            Nat.mod_eq_of_lt (by have := b.val_lt; omega)] at this
          exact this
        have h2 : a.val % 2 = b.val % 2 := by
          have := congrArg (fun u ↦ u.2.2) hab
          dsimp only [gadgetCycleVert] at this
          have := decide_eq_decide.mp this
          omega
        exact ZMod.val_injective 480 (by omega)
      have heq := hinj (hcontra.trans ht₀_eq.symm)
      have hzero : ((t₀ + t : ℕ) : ZMod 480) = 0 := by
        push_cast; linear_combination -heq
      have hd_lt : d < 480 := (j - i).val_lt
      have hsum_pos : 0 < t₀ + t := by omega
      have hsum_lt : t₀ + t < 480 := by omega
      have hval := congrArg ZMod.val hzero
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt, ZMod.val_zero] at hval
      omega) hy_mem hz_mem
    have h1 : (⟨gadgetCycleVert n v i, hy_mem⟩ : ({x₀}ᶜ : Set _)) = y := Subtype.ext hy_eq
    have h2 : (⟨gadgetCycleVert n v (i - ((480 - d : ℕ) : ZMod 480)), hz_mem⟩ : ({x₀}ᶜ : Set _)) =
        z := Subtype.ext (by dsimp only; rw [hsub, hz_eq])
    rwa [h1, h2] at hback
  · push Not at hhit
    have hy_mem : gadgetCycleVert n v i ∈ ({x₀}ᶜ : Set _) := by rw [hy_eq]; exact y.2
    have hz_mem : gadgetCycleVert n v (i + (d : ZMod 480)) ∈ ({x₀}ᶜ : Set _) := by
      rw [hdi, hz_eq]; exact z.2
    have hfwd := hstep i d hhit hy_mem hz_mem
    have h1 : (⟨gadgetCycleVert n v i, hy_mem⟩ : ({x₀}ᶜ : Set _)) = y := Subtype.ext hy_eq
    have h2 : (⟨gadgetCycleVert n v (i + (d : ZMod 480)), hz_mem⟩ : ({x₀}ᶜ : Set _)) = z :=
      Subtype.ext (by dsimp only; rw [hdi, hz_eq])
    rwa [h1, h2] at hfwd

/-- `cubicExpander n` is `2`-vertex-connected (`IsVertexConnected 2`). -/
theorem cubicExpander_isVertexConnected_two (n : ℕ) :
    (cubicExpander n).IsVertexConnected 2 := by
  classical
  rw [SimpleGraph.isVertexConnected_iff]
  refine ⟨?_, ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, card_cubicExpanderVert]
    exact_mod_cast (show 2 + 1 ≤ 480 * (n + 2) by omega)
  · intro s hs
    have hcard : s.encard ≤ 1 := by
      have hlt : s.encard < (2 : ℕ) := hs
      exact Order.le_of_lt_add_one hlt
    have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp hcard
    -- Pick a single excluded vertex `x₀` covering `s` (any vertex if `s = ∅`).
    have hex : ∃ x₀ : CubicExpanderVert n, s ⊆ {x₀} := by
      by_cases hne : s.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        exact ⟨x₀, fun y hy ↦ Set.mem_singleton_iff.mpr (hsub hy hx₀)⟩
      · exact ⟨(0, 0, false), by
          rw [Set.not_nonempty_iff_eq_empty.mp hne]
          exact Set.empty_subset _⟩
    obtain ⟨x₀, hx₀⟩ := hex
    -- It suffices to show `(cubicExpander n).induce {x₀}ᶜ` is preconnected (for `s = ∅`, any
    -- vertex is adjacent to a vertex in `{x₀}ᶜ`).
    have hconn_compl : ((cubicExpander n).induce ({x₀}ᶜ : Set _)).Preconnected := by
      intro y z
      let S : Finset (Fin (n + 2)) := Finset.univ.filter fun v ↦
        ∃ w : ({x₀}ᶜ : Set (CubicExpanderVert n)), w.1.1 = v ∧
          ((cubicExpander n).induce ({x₀}ᶜ : Set _)).Reachable y w
      have hmem_S : ∀ v : Fin (n + 2), v ∈ S →
          ∀ w : ({x₀}ᶜ : Set (CubicExpanderVert n)), w.1.1 = v →
            ((cubicExpander n).induce ({x₀}ᶜ : Set _)).Reachable y w := by
        intro v hv w hw
        obtain ⟨w₀, hw₀v, hreach⟩ := (Finset.mem_filter.mp hv).2
        exact hreach.trans (gadget_reachable_induce_compl n x₀ v w₀ w hw₀v hw)
      have hyS : y.1.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, rfl, .refl y⟩
      by_cases hzS : z.1.1 ∈ S
      · exact hmem_S z.1.1 hzS z rfl
      · exfalso
        have hSc : Sᶜ.Nonempty := ⟨z.1.1, Finset.mem_compl.mpr hzS⟩
        have h2 := two_le_card_interedges_doubledExpander n ⟨y.1.1, hyS⟩ hSc
        obtain ⟨d₁, hd₁, d₂, hd₂, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_succ_le h2)
        -- The two crossing edges `{(dᵢ.1, dᵢ.2, false), (rot dᵢ, false)}` are vertex-disjoint!
        let u₁ : CubicExpanderVert n := (d₁.1, d₁.2, false)
        let w₁ : CubicExpanderVert n := ((doubledExpander n).rot d₁ |>.1,
          (doubledExpander n).rot d₁ |>.2, false)
        let u₂ : CubicExpanderVert n := (d₂.1, d₂.2, false)
        let w₂ : CubicExpanderVert n := ((doubledExpander n).rot d₂ |>.1,
          (doubledExpander n).rot d₂ |>.2, false)
        have hd₁' := (Cslib.RotationMap.mem_interedges (G := doubledExpander n)).mp hd₁
        have hd₂' := (Cslib.RotationMap.mem_interedges (G := doubledExpander n)).mp hd₂
        have hreach_edge : ∀ (d : Fin (n + 2) × ZMod 240),
            d ∈ (doubledExpander n).interedges S Sᶜ →
            (d.1, d.2, false) ≠ x₀ →
            ((doubledExpander n).rot d |>.1, (doubledExpander n).rot d |>.2, false) ≠ x₀ →
            False := by
          intro d hd hu hw
          have hd' := (Cslib.RotationMap.mem_interedges (G := doubledExpander n)).mp hd
          let u' : ({x₀}ᶜ : Set _) := ⟨(d.1, d.2, false), hu⟩
          let w' : ({x₀}ᶜ : Set _) :=
            ⟨((doubledExpander n).rot d |>.1, (doubledExpander n).rot d |>.2, false), hw⟩
          have hadj : ((cubicExpander n).induce ({x₀}ᶜ : Set _)).Adj u' w' :=
            Or.inr (Or.inr rfl)
          have hreach : ((cubicExpander n).induce ({x₀}ᶜ : Set _)).Reachable y w' :=
            (hmem_S d.1 hd'.1 u' rfl).trans hadj.reachable
          have hwS : w'.1.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, w', rfl, hreach⟩
          exact (Finset.mem_compl.mp hd'.2) hwS
        by_cases h1 : u₁ ≠ x₀ ∧ w₁ ≠ x₀
        · exact hreach_edge d₁ hd₁ h1.1 h1.2
        · apply hreach_edge d₂ hd₂
          · intro hu₂
            have hnot1 : u₁ = x₀ ∨ w₁ = x₀ := by tauto
            rcases hnot1 with hu₁ | hw₁
            · apply hne
              have heq := hu₁.trans hu₂.symm
              dsimp only [u₁, u₂] at heq
              exact Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).1
            · have hv : ((doubledExpander n).rot d₁).1 = d₂.1 := by
                have heq := hw₁.trans hu₂.symm
                dsimp only [w₁, u₂] at heq
                exact (Prod.mk.inj heq).1
              have hmem : (doubledExpander n).neighbor d₁.1 d₁.2 ∈ S := by
                change ((doubledExpander n).rot d₁).1 ∈ S
                rw [hv]; exact hd₂'.1
              exact (Finset.mem_compl.mp hd₁'.2) hmem
          · intro hw₂
            have hnot1 : u₁ = x₀ ∨ w₁ = x₀ := by tauto
            rcases hnot1 with hu₁ | hw₁
            · have hv : d₁.1 = ((doubledExpander n).rot d₂).1 := by
                have heq := hu₁.trans hw₂.symm
                dsimp only [u₁, w₂] at heq
                exact (Prod.mk.inj heq).1
              have hmem : (doubledExpander n).neighbor d₂.1 d₂.2 ∈ S := by
                change ((doubledExpander n).rot d₂).1 ∈ S
                rw [← hv]; exact hd₁'.1
              exact (Finset.mem_compl.mp hd₂'.2) hmem
            · apply hne
              have heq := hw₁.trans hw₂.symm
              dsimp only [w₁, w₂] at heq
              have hrot : (doubledExpander n).rot d₁ = (doubledExpander n).rot d₂ :=
                Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).1
              have h1' := (doubledExpander n).rot_rot d₁
              have h2' := (doubledExpander n).rot_rot d₂
              rw [← h1', ← h2', hrot]
    intro y z
    have hlift : ∀ a b : ({x₀}ᶜ : Set _),
        ((cubicExpander n).induce ({x₀}ᶜ : Set _)).Reachable a b →
        ∀ (ha : a.1 ∈ sᶜ) (hb : b.1 ∈ sᶜ),
          ((cubicExpander n).induce sᶜ).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
      intro a b hr
      rcases hr with ⟨w⟩
      induction w with
      | nil => intro ha hb; exact .refl _
      | @cons u v c hadj _ ih =>
        intro ha hc
        have hv : v.1 ∈ sᶜ := fun hcs ↦ v.2 (hx₀ hcs)
        have hadj' : ((cubicExpander n).induce sᶜ).Adj ⟨u.1, ha⟩ ⟨v.1, hv⟩ := hadj
        exact hadj'.reachable.trans (ih hv hc)
    by_cases hy : y.1 = x₀
    · by_cases hz : z.1 = x₀
      · have : y = z := Subtype.ext (hy.trans hz.symm); rw [this]
      · have hx1 : cubicStep1 n x₀ ≠ x₀ := (cubicSteps_distinct n x₀).1.symm
        have hx1s : cubicStep1 n x₀ ∈ sᶜ := fun h ↦ hx1 (hx₀ h)
        have hadj : ((cubicExpander n).induce sᶜ).Adj y ⟨cubicStep1 n x₀, hx1s⟩ := by
          change (cubicExpander n).Adj y.1 (cubicStep1 n x₀)
          rw [hy]; exact Or.inl rfl
        exact hadj.reachable.trans (hlift ⟨cubicStep1 n x₀, hx1⟩ ⟨z.1, hz⟩
          (hconn_compl _ _) hx1s z.2)
    · by_cases hz : z.1 = x₀
      · have hx1 : cubicStep1 n x₀ ≠ x₀ := (cubicSteps_distinct n x₀).1.symm
        have hx1s : cubicStep1 n x₀ ∈ sᶜ := fun h ↦ hx1 (hx₀ h)
        have hadj : ((cubicExpander n).induce sᶜ).Adj ⟨cubicStep1 n x₀, hx1s⟩ z := by
          change (cubicExpander n).Adj (cubicStep1 n x₀) z.1
          rw [hz]; exact Or.inl (cubicStep1_involutive n x₀).symm
        exact (hlift ⟨y.1, hy⟩ ⟨cubicStep1 n x₀, hx1⟩ (hconn_compl _ _) y.2 hx1s).trans
          hadj.reachable
      · exact hlift ⟨y.1, hy⟩ ⟨z.1, hz⟩ (hconn_compl _ _) y.2 z.2

/-- Uniform positive expansion ratio for `cubicExpander n`: `h(cubicExpander n) ≥ 1 / 10^9`. -/
theorem cubicExpander_isoperimetricNum_ge (n : ℕ) :
    let _ : DecidableEq (CubicExpanderVert n) := Classical.decEq _
    let _ : DecidableRel (cubicExpander n).Adj := Classical.decRel _
    (1 / 1000000000 : ℝ) ≤ (cubicExpander n).isoperimetricNum := by
  let _ : DecidableEq (CubicExpanderVert n) := Classical.decEq _
  let _ : DecidableRel (cubicExpander n).Adj := Classical.decRel _
  dsimp only
  have _ : Nontrivial (CubicExpanderVert n) :=
    ⟨⟨(0, 0, false), (0, 0, true), by simp⟩⟩
  rw [SimpleGraph.le_isoperimetricNum_iff]
  intro W hW h2W
  let _ : DecidablePred (fun v : Fin (n + 2) ↦ ∀ (p : ZMod 240) (b : Bool), (v, p, b) ∈ W) :=
    Classical.decPred _
  let _ : DecidablePred (fun v : Fin (n + 2) ↦
      (∃ p b, (v, p, b) ∈ W) ∧ (∃ p b, (v, p, b) ∉ W)) := Classical.decPred _
  let Full : Finset (Fin (n + 2)) := Finset.univ.filter fun v ↦
    ∀ (p : ZMod 240) (b : Bool), (v, p, b) ∈ W
  let Part : Finset (Fin (n + 2)) := Finset.univ.filter fun v ↦
    (∃ p b, (v, p, b) ∈ W) ∧ (∃ p b, (v, p, b) ∉ W)
  have hW_le : #W ≤ 480 * (#Full + #Part) := by
    have himg : W.image Prod.fst ⊆ Full ∪ Part := by
      intro v hv
      obtain ⟨⟨v', p, b⟩, hmem, rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_union.mpr ?_
      by_cases hall : ∀ p' b', (v', p', b') ∈ W
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      · push Not at hall
        exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, b, hmem⟩, hall⟩)
    have hfiber : ∀ v ∈ W.image Prod.fst, #(W.filter (fun x ↦ x.1 = v)) ≤ 480 := by
      intro v _
      have hcard : #(W.filter (fun x ↦ x.1 = v)) ≤ Fintype.card (ZMod 240 × Bool) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_le_of_injective (fun x ↦ x.1.2) fun x y hEq ↦ Subtype.ext ?_
        have hx' := (Finset.mem_filter.mp x.2).2
        have hy' := (Finset.mem_filter.mp y.2).2
        exact Prod.ext (hx'.trans hy'.symm) hEq
      rw [Fintype.card_prod, ZMod.card, Fintype.card_bool] at hcard
      exact hcard
    calc #W = ∑ v ∈ W.image Prod.fst, #(W.filter (fun x ↦ x.1 = v)) := by
          rw [Finset.card_eq_sum_card_image Prod.fst W]
      _ ≤ ∑ _v ∈ W.image Prod.fst, 480 := Finset.sum_le_sum hfiber
      _ = #(W.image Prod.fst) * 480 := by simp
      _ ≤ #(Full ∪ Part) * 480 := Nat.mul_le_mul_right 480 (Finset.card_le_card himg)
      _ ≤ (#Full + #Part) * 480 := Nat.mul_le_mul_right 480 (Finset.card_union_le _ _)
      _ = 480 * (#Full + #Part) := mul_comm _ _
  have hFull_le : 480 * #Full ≤ #W := by
    have hfiber : ∀ v ∈ Full, 480 ≤ #(W.filter (fun x ↦ x.1 = v)) := by
      intro v hv
      have hmem : ∀ q : ZMod 240 × Bool, (v, q) ∈ W.filter (fun x ↦ x.1 = v) := fun ⟨p, b⟩ ↦
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).2 p b, rfl⟩
      have hcard : Fintype.card (ZMod 240 × Bool) ≤ #(W.filter (fun x ↦ x.1 = v)) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_le_of_injective (fun q ↦ ⟨(v, q), hmem q⟩) fun q₁ q₂ hEq ↦ ?_
        exact (Prod.mk.inj (congrArg Subtype.val hEq)).2
      rw [Fintype.card_prod, ZMod.card, Fintype.card_bool] at hcard
      exact hcard
    have hsub : Full ⊆ W.image Prod.fst := fun v hv ↦
      Finset.mem_image.mpr ⟨(v, 0, false), (Finset.mem_filter.mp hv).2 0 false, rfl⟩
    calc 480 * #Full = #Full * 480 := mul_comm _ _
      _ = ∑ _v ∈ Full, 480 := by simp
      _ ≤ ∑ v ∈ Full, #(W.filter (fun x ↦ x.1 = v)) := Finset.sum_le_sum hfiber
      _ ≤ ∑ v ∈ W.image Prod.fst, #(W.filter (fun x ↦ x.1 = v)) :=
          Finset.sum_le_sum_of_subset hsub
      _ = #W := (Finset.card_eq_sum_card_image Prod.fst W).symm
  have h2Full : 2 * #Full ≤ n + 2 := by
    rw [card_cubicExpanderVert] at h2W
    omega
  -- Every partial gadget contributes at least one internal crossing edge to `interedges W Wᶜ`.
  have hPart_le : #Part ≤ #((cubicExpander n).interedges W Wᶜ) := by
    have hex_edge : ∀ v ∈ Part, ∃ x ∈ W, ∃ y ∈ Wᶜ,
        x.1 = v ∧ y.1 = v ∧ (cubicExpander n).Adj x y := by
      intro v hv
      obtain ⟨⟨p₁, b₁, h1⟩, ⟨p₂, b₂, h2⟩⟩ := (Finset.mem_filter.mp hv).2
      obtain ⟨i₁, hi₁⟩ := exists_gadgetCycleVert n v p₁ b₁
      obtain ⟨i₂, hi₂⟩ := exists_gadgetCycleVert n v p₂ b₂
      let d : ℕ := (i₂ - i₁).val
      have hstart : gadgetCycleVert n v (i₁ + (0 : ℕ)) ∈ W := by simpa [hi₁] using h1
      have hend : gadgetCycleVert n v (i₁ + (d : ℕ)) ∉ W := by
        have hEq : i₁ + (d : ZMod 480) = i₂ := by dsimp only [d]; rw [ZMod.natCast_zmod_val]; ring
        simpa [hEq, hi₂] using h2
      -- Discrete intermediate value along `0..d`:
      have hstep : ∀ m : ℕ, gadgetCycleVert n v (i₁ + (0 : ℕ)) ∈ W →
          gadgetCycleVert n v (i₁ + (m : ℕ)) ∉ W →
          ∃ t < m, gadgetCycleVert n v (i₁ + (t : ℕ)) ∈ W ∧
            gadgetCycleVert n v (i₁ + ((t + 1 : ℕ) : ZMod 480)) ∉ W := by
        intro m
        induction m with
        | zero => intro h0 h0'; exact absurd h0 h0'
        | succ m ih =>
          intro h0 hms
          by_cases hm : gadgetCycleVert n v (i₁ + (m : ℕ)) ∈ W
          · exact ⟨m, Nat.lt_succ_self m, hm, hms⟩
          · obtain ⟨t, ht, ht1, ht2⟩ := ih h0 hm
            exact ⟨t, ht.trans (Nat.lt_succ_self m), ht1, ht2⟩
      obtain ⟨t, _, ht1, ht2⟩ := hstep d hstart hend
      refine ⟨gadgetCycleVert n v (i₁ + t), ht1,
        gadgetCycleVert n v (i₁ + ((t + 1 : ℕ) : ZMod 480)), Finset.mem_compl.mpr ht2,
        rfl, rfl, ?_⟩
      simpa [Nat.cast_add, Nat.cast_one, add_assoc] using gadgetCycleVert_adj_succ n v (i₁ + t)
    choose fx hfx fy hfy hfxv hfyv hadj using fun v (hv : v ∈ Part) ↦ hex_edge v hv
    refine Finset.card_le_card_of_injOn (fun v ↦ if hv : v ∈ Part then (fx v hv, fy v hv) else
      ((0, 0, false), (0, 0, false))) ?_ ?_
    · intro v hv
      simp only [Finset.mem_coe] at hv ⊢
      rw [dite_eq_left_of_eq_true (eq_true hv)]
      exact ((cubicExpander n).mk_mem_interedges_iff).mpr ⟨hfx v hv, hfy v hv, hadj v hv⟩
    · intro v₁ hv₁ v₂ hv₂ hEq
      simp only [Finset.mem_coe] at hv₁ hv₂
      simp only [dite_eq_left_of_eq_true (eq_true hv₁), dite_eq_left_of_eq_true (eq_true hv₂),
        Prod.mk.injEq] at hEq
      have := congrArg Prod.fst hEq.1
      rw [hfxv v₁ hv₁, hfxv v₂ hv₂] at this
      exact this
  by_cases hcase : 1440000 * #Part ≥ #Full
  · have hW_bound : (#W : ℝ) ≤ 691200480 * (#Part : ℝ) := by
      have : #W ≤ 480 * (1440000 * #Part + #Part) :=
        hW_le.trans (Nat.mul_le_mul_left 480 (Nat.add_le_add_right hcase #Part))
      have : #W ≤ 691200480 * #Part := by omega
      exact_mod_cast this
    have hPart_real : (#Part : ℝ) ≤ (#((cubicExpander n).interedges W Wᶜ) : ℝ) :=
      Nat.cast_le.mpr hPart_le
    have hPart_nn : (0 : ℝ) ≤ (#Part : ℝ) := Nat.cast_nonneg _
    linarith
  · push Not at hcase
    have hFull_ne : Full.Nonempty := Finset.card_pos.mp (by omega)
    have hM2_cut := doubledExpander_cut_ge n hFull_ne h2Full
    -- Darts of `doubledExpander n` from `Full` to `Fullᶜ \ Part` map injectively into
    -- `(cubicExpander n).interedges W Wᶜ`.
    let EmptyG : Finset (Fin (n + 2)) := Fullᶜ \ Part
    have hsplit : #((doubledExpander n).interedges Full Fullᶜ) ≤
        #((doubledExpander n).interedges Full EmptyG) +
        #((doubledExpander n).interedges Full Part) := by
      have hsub : (doubledExpander n).interedges Full Fullᶜ ⊆
          (doubledExpander n).interedges Full EmptyG ∪
          (doubledExpander n).interedges Full Part := by
        intro d hd
        rw [Cslib.RotationMap.mem_interedges] at hd
        rw [Finset.mem_union, Cslib.RotationMap.mem_interedges, Cslib.RotationMap.mem_interedges]
        by_cases hp : (doubledExpander n).neighbor d.1 d.2 ∈ Part
        · exact Or.inr ⟨hd.1, hp⟩
        · exact Or.inl ⟨hd.1, Finset.mem_sdiff.mpr ⟨hd.2, hp⟩⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hFull_Part_le : #((doubledExpander n).interedges Full Part) ≤ 240 * #Part := by
      rw [(doubledExpander n).card_interedges_comm]
      have hsub : (doubledExpander n).interedges Part Full ⊆
          Part ×ˢ (Finset.univ : Finset (ZMod 240)) := by
        intro d hd
        exact Finset.mem_product.mpr
          ⟨((Cslib.RotationMap.mem_interedges).mp hd).1, Finset.mem_univ _⟩
      calc #((doubledExpander n).interedges Part Full)
          ≤ #(Part ×ˢ (Finset.univ : Finset (ZMod 240))) := Finset.card_le_card hsub
        _ = #Part * 240 := by rw [Finset.card_product]; simp
        _ = 240 * #Part := mul_comm _ _
    have hEmptyG_le : #((doubledExpander n).interedges Full EmptyG) ≤
        #((cubicExpander n).interedges W Wᶜ) := by
      refine Finset.card_le_card_of_injOn
        (fun d ↦ ((d.1, d.2, false),
          (((doubledExpander n).rot d).1, ((doubledExpander n).rot d).2, false))) ?_ ?_
      · intro d hd
        simp only [Finset.mem_coe, Cslib.RotationMap.mem_interedges] at hd
        apply ((cubicExpander n).mk_mem_interedges_iff).mpr
        refine ⟨(Finset.mem_filter.mp hd.1).2 d.2 false, ?_, Or.inr (Or.inr rfl)⟩
        rw [Finset.mem_compl]
        intro hmemW
        have hnotFull : ((doubledExpander n).rot d).1 ∉ Full :=
          Finset.mem_compl.mp (Finset.mem_sdiff.mp hd.2).1
        have hnotPart : ((doubledExpander n).rot d).1 ∉ Part :=
          (Finset.mem_sdiff.mp hd.2).2
        have hall : ¬ ∀ p b, (((doubledExpander n).rot d).1, p, b) ∈ W := fun h ↦
          hnotFull (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        push Not at hall
        exact hnotPart (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, false, hmemW⟩, hall⟩)
      · intro d₁ _ d₂ _ hEq
        simp only [Prod.mk.injEq] at hEq
        exact Prod.ext hEq.1.1 hEq.1.2.1
    have hW_full : (#W : ℝ) ≤ 960 * (#Full : ℝ) := by
      have : #W ≤ 480 * (#Full + #Full) :=
        hW_le.trans (Nat.mul_le_mul_left 480 (Nat.add_le_add_left (by omega) #Full))
      have : #W ≤ 960 * #Full := by omega
      exact_mod_cast this
    have hsplit_r : (#((doubledExpander n).interedges Full Fullᶜ) : ℝ) ≤
        (#((cubicExpander n).interedges W Wᶜ) : ℝ) + 240 * (#Part : ℝ) := by
      have hnat : #((doubledExpander n).interedges Full Fullᶜ) ≤
          #((cubicExpander n).interedges W Wᶜ) + 240 * #Part :=
        hsplit.trans (Nat.add_le_add hEmptyG_le hFull_Part_le)
      exact_mod_cast hnat
    have hPart_small : (1440000 : ℝ) * (#Part : ℝ) ≤ (#Full : ℝ) := by
      exact_mod_cast hcase.le
    have hFull_nn : (0 : ℝ) ≤ (#Full : ℝ) := Nat.cast_nonneg _
    have hPart_nn : (0 : ℝ) ≤ (#Part : ℝ) := Nat.cast_nonneg _
    linarith

/-- **Lemma 4.2 (`lem:existenceOfExpanders`)**: There exists a family `(G_n)_{n ∈ ℕ}` of
`3`-regular `2`-connected expander graphs such that `|V(G_n)| ∈ Θ(n)` (specifically
`|V(G_n)| = 480 * (n + 2)`). -/
theorem lem_existenceOfExpanders :
    ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (G : ∀ n, SimpleGraph (V n)),
      (∀ n, let _ : DecidableRel (G n).Adj := Classical.decRel _
        (G n).IsRegularOfDegree 3) ∧
      (∀ n, (G n).IsVertexConnected 2) ∧
      IsExpanderFamily G ∧
      ∃ c₁ c₂ : ℕ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ n : ℕ, c₁ * (n + 1) ≤ Fintype.card (V n) ∧ Fintype.card (V n) ≤ c₂ * (n + 1) := by
  refine ⟨CubicExpanderVert, fun _ ↦ inferInstance, cubicExpander,
    cubicExpander_isRegularOfDegree_three, cubicExpander_isVertexConnected_two,
    ⟨1 / 1000000000, by norm_num, fun n ↦ cubicExpander_isoperimetricNum_ge n⟩,
    480, 960, by omega, by omega, fun n ↦ ?_⟩
  rw [card_cubicExpanderVert]
  omega

/-! ### Definition 4.3: `c`-Closed and Weakly `c`-Closed Graph Families -/

/-- `E(G) \ Xhat` is empty or the edge set of a `2`-connected subgraph of `G`. -/
def LeavesEmptyOrTwoConnected {V : Type*} [Fintype V] (G : SimpleGraph V)
    (Xhat : Finset (Sym2 V)) : Prop :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  G.edgeFinset \ Xhat = ∅ ∨
    ∃ B : Finset V, B.Nonempty ∧
      ((G.deleteEdges (Xhat : Set (Sym2 V))).induce (B : Set V)).IsVertexConnected 2 ∧
      ∀ u v : V, (G.deleteEdges (Xhat : Set (Sym2 V))).Adj u v → u ∈ B ∧ v ∈ B

/-- A single `2`-connected graph `G` is `c`-closed with additive slack `slack` if every
`X ⊆ E(G)` extends to `Xhat ⊆ E(G)` with `|Xhat| ≤ c * |X| + slack` leaving empty or a
`2`-connected subgraph. -/
def IsClosedWithSlack {V : Type*} [Fintype V] (G : SimpleGraph V) (c slack : ℝ) : Prop :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ∀ X : Finset (Sym2 V), X ⊆ G.edgeFinset →
    ∃ Xhat : Finset (Sym2 V), X ⊆ Xhat ∧ Xhat ⊆ G.edgeFinset ∧
      (Xhat.card : ℝ) ≤ c * (X.card : ℝ) + slack ∧
      LeavesEmptyOrTwoConnected G Xhat

/-- **Definition 4.3 (part 1)**: A family `(G_n)` of `2`-connected graphs is `c`-closed if
`c > 0` and every `G_n` satisfies `IsClosedWithSlack (G_n) c 0`. -/
def IsCClosedFamily {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (c : ℝ) : Prop :=
  0 < c ∧ (∀ n, (G n).IsVertexConnected 2) ∧ ∀ n, IsClosedWithSlack (G n) c 0

/-- **Definition 4.3 (part 2)**: A family `(G_n)` of `2`-connected graphs is weakly `c`-closed if
there exists a sublinear function `f ∈ o(n)` (`IsSublinear f`) such that every `G_n` satisfies
`IsClosedWithSlack (G_n) c (f |E(G_n)|)`. -/
def IsWeaklyCClosedFamily {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (G : ∀ n, SimpleGraph (V n)) (c : ℝ) : Prop :=
  0 < c ∧ (∀ n, (G n).IsVertexConnected 2) ∧
    ∃ f : ℕ → ℕ, IsSublinear f ∧ ∀ n,
      let _ : DecidableEq (V n) := Classical.decEq (V n)
      let _ : DecidableRel (G n).Adj := Classical.decRel (G n).Adj
      IsClosedWithSlack (G n) c (f (G n).edgeFinset.card : ℝ)

/-- Characterization of `IsExpanderFamily`. -/
theorem isExpanderFamily_iff {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} :
    IsExpanderFamily G ↔
      ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ,
        let _ : DecidableEq (V n) := Classical.decEq (V n)
        let _ : DecidableRel (G n).Adj := Classical.decRel (G n).Adj
        ε ≤ (G n).isoperimetricNum := Iff.rfl

/-- Characterization of `HasBoundedDegree`. -/
theorem hasBoundedDegree_iff {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} {Δ : ℕ} :
    HasBoundedDegree G Δ ↔
      ∀ n : ℕ, let _ : DecidableRel (G n).Adj := Classical.decRel (G n).Adj
        ∀ v : V n, (G n).degree v ≤ Δ := Iff.rfl

/-- Characterization of `LeavesEmptyOrTwoConnected`. -/
theorem leavesEmptyOrTwoConnected_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {Xhat : Finset (Sym2 V)} :
    LeavesEmptyOrTwoConnected G Xhat ↔
      let _ : DecidableEq V := Classical.decEq V
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      G.edgeFinset \ Xhat = ∅ ∨
        ∃ B : Finset V, B.Nonempty ∧
          ((G.deleteEdges (Xhat : Set (Sym2 V))).induce (B : Set V)).IsVertexConnected 2 ∧
          ∀ u v : V, (G.deleteEdges (Xhat : Set (Sym2 V))).Adj u v → u ∈ B ∧ v ∈ B := Iff.rfl

/-- Characterization of `IsClosedWithSlack`. -/
theorem isClosedWithSlack_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {c slack : ℝ} :
    IsClosedWithSlack G c slack ↔
      let _ : DecidableEq V := Classical.decEq V
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      ∀ X : Finset (Sym2 V), X ⊆ G.edgeFinset →
        ∃ Xhat : Finset (Sym2 V), X ⊆ Xhat ∧ Xhat ⊆ G.edgeFinset ∧
          (Xhat.card : ℝ) ≤ c * (X.card : ℝ) + slack ∧
          LeavesEmptyOrTwoConnected G Xhat := Iff.rfl

/-- Characterization of `IsCClosedFamily`. -/
theorem isCClosedFamily_iff {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} {c : ℝ} :
    IsCClosedFamily G c ↔
      0 < c ∧ (∀ n, (G n).IsVertexConnected 2) ∧ ∀ n, IsClosedWithSlack (G n) c 0 := Iff.rfl

/-- Characterization of `IsWeaklyCClosedFamily`. -/
theorem isWeaklyCClosedFamily_iff {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {G : ∀ n, SimpleGraph (V n)} {c : ℝ} :
    IsWeaklyCClosedFamily G c ↔
      0 < c ∧ (∀ n, (G n).IsVertexConnected 2) ∧
        ∃ f : ℕ → ℕ, IsSublinear f ∧ ∀ n,
          let _ : DecidableEq (V n) := Classical.decEq (V n)
          let _ : DecidableRel (G n).Adj := Classical.decRel (G n).Adj
          IsClosedWithSlack (G n) c (f (G n).edgeFinset.card : ℝ) := Iff.rfl

end Papers.arxiv_2407_09097
