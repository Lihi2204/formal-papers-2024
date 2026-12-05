module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van-Giang Trinh, Belaid Benhamou, "Static
   Analysis of Logic Programs via Boolean Networks", arXiv:2407.09015,
   https://arxiv.org/abs/2407.09015. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2407_09015.SignedDigraph
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Logic.Function.Basic
import Papers.arxiv_2407_09015.SignedCycleGraph

/-!
# Boolean Networks and Fixed-Point Theorems

This module defines finite Boolean networks, their synchronous update maps, fixed points, and
signed influence graphs (`BooleanNetwork.influenceGraph`), and proves from first principles
(under standard Lean axioms) all Boolean-network fixed-point theorems cited in `arXiv:2407.09015`:

* Robert (1980) / Richard (2019), Theorem 1: acyclic influence graph implies a unique fixed point.
* Remy, Ruet, and Thieffry (2003): positive-cycle networks have two complementary fixed points;
  negative-cycle networks have no fixed points.
* Richard (2019), Lemma 1 (Thomas's first rule): two distinct fixed points `x ≠ y` yield a
  positive cycle in `ig(f)` contained in `{v | x v ≠ y v}`.
* Aracena (2004), Theorem 2: no positive cycle and no constant local function implies no fixed
  point.
* Aracena (2008), Theorem 9: for any PFVS `U`, `|fix(f)| ≤ 2 ^ |U|`.
* Aracena (2008), Theorem 6: no negative cycle implies existence of at least one fixed point.
-/

public section

namespace Papers.arxiv_2407_09015

/-- A Boolean network on variable type `V`, assigning to each variable `v : V` a Boolean update
function `(V → Bool) → Bool`. -/
@[ext]
structure BooleanNetwork (V : Type*) where
  /-- Local Boolean update function `f_v : (V → Bool) → Bool` for each variable `v`. -/
  eval : V → (V → Bool) → Bool

namespace BooleanNetwork

variable {V : Type*}

/-- Simultaneous (synchronous) update map of a Boolean network `f`. -/
@[expose] def step (f : BooleanNetwork V) (x : V → Bool) : V → Bool :=
  fun v ↦ f.eval v x

/-- A state `x : V → Bool` is a fixed point of `f` if `f.eval v x = x v` for every `v`. -/
def IsFixedPoint (f : BooleanNetwork V) (x : V → Bool) : Prop :=
  ∀ v : V, f.eval v x = x v

theorem isFixedPoint_iff (f : BooleanNetwork V) (x : V → Bool) :
    f.IsFixedPoint x ↔ ∀ v : V, f.eval v x = x v := Iff.rfl

theorem isFixedPoint_iff_step_eq (f : BooleanNetwork V) (x : V → Bool) :
    f.IsFixedPoint x ↔ f.step x = x :=
  ⟨fun h ↦ funext h, fun h v ↦ congrFun h v⟩

/-- The set of all fixed points of `f` (`fix(f)`). -/
def fixedPoints (f : BooleanNetwork V) : Set (V → Bool) :=
  {x | f.IsFixedPoint x}

@[simp] theorem mem_fixedPoints (f : BooleanNetwork V) (x : V → Bool) :
    x ∈ f.fixedPoints ↔ f.IsFixedPoint x :=
  Iff.rfl

/-- Local function `f_v` is constant if it takes the same Boolean value on all states. -/
def IsConstantAt (f : BooleanNetwork V) (v : V) : Prop :=
  ∀ x y : V → Bool, f.eval v x = f.eval v y

theorem isConstantAt_iff (f : BooleanNetwork V) (v : V) :
    f.IsConstantAt v ↔ ∀ x y : V → Bool, f.eval v x = f.eval v y := Iff.rfl

/-- The signed Influence Graph `ig(f)` of a Boolean network `f`:
`(u, v, ⊕)` is an arc iff there is a state `x` with `f_v(x[u ← 0]) < f_v(x[u ← 1])`,
and `(u, v, ⊖)` is an arc iff there is a state `x` with `f_v(x[u ← 0]) > f_v(x[u ← 1])`. -/
def influenceGraph (f : BooleanNetwork V) : SignedDigraph V where
  pos :=
    ⟨fun u v ↦ ∃ x y : V → Bool, (∀ w, w ≠ u → x w = y w) ∧
      x u = false ∧ y u = true ∧ f.eval v x = false ∧ f.eval v y = true⟩
  neg :=
    ⟨fun u v ↦ ∃ x y : V → Bool, (∀ w, w ≠ u → x w = y w) ∧
      x u = false ∧ y u = true ∧ f.eval v x = true ∧ f.eval v y = false⟩

theorem influenceGraph_pos_iff_update [DecidableEq V] (f : BooleanNetwork V) (u v : V) :
    f.influenceGraph.pos.Adj u v ↔
      ∃ x : V → Bool,
        f.eval v (Function.update x u false) = false ∧
        f.eval v (Function.update x u true) = true := by
  constructor
  · rintro ⟨x, y, hagree, hxu, hyu, hfx, hfy⟩
    refine ⟨x, ?_, ?_⟩
    · have hx : Function.update x u false = x := by
        funext w; by_cases hw : w = u <;> simp [Function.update, hw, hxu]
      rw [hx, hfx]
    · have hy : Function.update x u true = y := by
        funext w; by_cases hw : w = u
        · subst hw; simp [Function.update, hyu]
        · simp [Function.update, hw, hagree w hw]
      rw [hy, hfy]
  · rintro ⟨x, h0, h1⟩
    refine ⟨Function.update x u false, Function.update x u true, ?_, ?_, ?_, h0, h1⟩
    · intro w hw; simp [Function.update, hw]
    · simp
    · simp

theorem influenceGraph_neg_iff_update [DecidableEq V] (f : BooleanNetwork V) (u v : V) :
    f.influenceGraph.neg.Adj u v ↔
      ∃ x : V → Bool,
        f.eval v (Function.update x u false) = true ∧
        f.eval v (Function.update x u true) = false := by
  constructor
  · rintro ⟨x, y, hagree, hxu, hyu, hfx, hfy⟩
    refine ⟨x, ?_, ?_⟩
    · have hx : Function.update x u false = x := by
        funext w; by_cases hw : w = u <;> simp [Function.update, hw, hxu]
      rw [hx, hfx]
    · have hy : Function.update x u true = y := by
        funext w; by_cases hw : w = u
        · subst hw; simp [Function.update, hyu]
        · simp [Function.update, hw, hagree w hw]
      rw [hy, hfy]
  · rintro ⟨x, h0, h1⟩
    refine ⟨Function.update x u false, Function.update x u true, ?_, ?_, ?_, h0, h1⟩
    · intro w hw; simp [Function.update, hw]
    · simp
    · simp

/-! ### Dependence on in-neighbors and Robert's theorem -/

/-- On a finite variable set, `f.eval v x` depends only on the values of `x` at vertices with
an incoming arc to `v` in `ig(f)`. -/
theorem eval_eq_of_eq_on_inNeighbors [Finite V] (f : BooleanNetwork V) (v : V)
    {x y : V → Bool} (h : ∀ u, f.influenceGraph.underlying.Adj u v → x u = y u) :
    f.eval v x = f.eval v y := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  suffices ∀ n, ∀ x y : V → Bool,
      (Finset.univ.filter (fun u ↦ x u ≠ y u)).card ≤ n →
      (∀ u, f.influenceGraph.underlying.Adj u v → x u = y u) →
      f.eval v x = f.eval v y from
    this (Finset.univ.filter (fun u ↦ x u ≠ y u)).card x y le_rfl h
  intro n
  induction n with
  | zero =>
    intro x y hcard _
    have hxy : x = y := by
      funext u
      by_contra hne
      have hmem : u ∈ Finset.univ.filter (fun w ↦ x w ≠ y w) := by simp [hne]
      have hpos : 0 < (Finset.univ.filter (fun w ↦ x w ≠ y w)).card :=
        Finset.card_pos.mpr ⟨u, hmem⟩
      omega
    rw [hxy]
  | succ n ih =>
    intro x y hcard hagree
    let diff := Finset.univ.filter (fun u ↦ x u ≠ y u)
    by_cases hempty : diff = ∅
    · have hxy : x = y := by
        funext u
        by_contra hne
        have : u ∈ diff := by simp [diff, hne]
        rw [hempty] at this
        exact Finset.notMem_empty u this
      rw [hxy]
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hxu_ne : x u ≠ y u := (Finset.mem_filter.mp hu).2
      let x' := Function.update x u (y u)
      have hcard' : (Finset.univ.filter (fun w ↦ x' w ≠ y w)).card ≤ n := by
        have hsub : Finset.univ.filter (fun w ↦ x' w ≠ y w) ⊆ diff.erase u := by
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro hwu; subst hwu; simp [x'] at hw
          · have hwu : w ≠ u := fun hwu ↦ by subst hwu; simp [x'] at hw
            simp only [diff, Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [x', hwu] using hw
        have hlt : (diff.erase u).card < diff.card := Finset.card_erase_lt_of_mem hu
        have hle := Finset.card_le_card hsub
        change diff.card ≤ n + 1 at hcard
        omega
      have hagree' : ∀ w, f.influenceGraph.underlying.Adj w v → x' w = y w := by
        intro w hw
        by_cases hwu : w = u
        · subst hwu; simp [x']
        · simp [x', hwu, hagree w hw]
      have hstep : f.eval v x = f.eval v x' := by
        by_contra hne_eval
        have hadj : f.influenceGraph.underlying.Adj u v := by
          rw [SignedDigraph.underlying_adj]
          have hfx01 : f.eval v (Function.update x u false) ≠
              f.eval v (Function.update x u true) := by
            cases hxu : x u <;> cases hyu : y u
            · exact (hxu_ne (hxu.trans hyu.symm)).elim
            · have hx0 : Function.update x u false = x := by
                funext w; by_cases hw : w = u <;> simp [Function.update, hw, hxu]
              have hx1 : Function.update x u true = x' := by
                funext w; by_cases hw : w = u <;> simp [x', Function.update, hw, hyu]
              rw [hx0, hx1]; exact hne_eval
            · have hx1 : Function.update x u true = x := by
                funext w; by_cases hw : w = u <;> simp [Function.update, hw, hxu]
              have hx0 : Function.update x u false = x' := by
                funext w; by_cases hw : w = u <;> simp [x', Function.update, hw, hyu]
              rw [hx0, hx1]; exact Ne.symm hne_eval
            · exact (hxu_ne (hxu.trans hyu.symm)).elim
          cases h0 : f.eval v (Function.update x u false) <;>
          cases h1 : f.eval v (Function.update x u true)
          · exact (hfx01 (h0.trans h1.symm)).elim
          · exact ⟨.pos, (f.influenceGraph_pos_iff_update u v).mpr ⟨x, h0, h1⟩⟩
          · exact ⟨.neg, (f.influenceGraph_neg_iff_update u v).mpr ⟨x, h0, h1⟩⟩
          · exact (hfx01 (h0.trans h1.symm)).elim
        exact hxu_ne (hagree u hadj)
      exact hstep.trans (ih x' y hcard' hagree')

/-- On a finite variable set, `f_v` is non-constant iff `v` has in-degree at least one in
`ig(f)`. -/
theorem not_isConstantAt_iff_exists_inNeighbor [Finite V] (f : BooleanNetwork V) (v : V) :
    ¬f.IsConstantAt v ↔ ∃ u s, f.influenceGraph.Adj u v s := by
  constructor
  · intro hnc
    by_contra hno
    apply hnc
    intro x y
    apply f.eval_eq_of_eq_on_inNeighbors v
    intro u hu
    obtain ⟨s, hs⟩ := (f.influenceGraph.underlying_adj u v).mp hu
    exact (hno ⟨u, s, hs⟩).elim
  · rintro ⟨u, s, hs⟩ hconst
    cases s with
    | pos =>
      obtain ⟨x, y, _, _, _, hfx, hfy⟩ := hs
      have := hconst x y
      rw [hfx, hfy] at this
      cases this
    | neg =>
      obtain ⟨x, y, _, _, _, hfx, hfy⟩ := hs
      have := hconst x y
      rw [hfx, hfy] at this
      cases this

/-- **Robert (1980) / Richard (2019), Theorem 1**: if the influence graph of a finite Boolean
network has no cycle, then `f` has a unique fixed point. -/
theorem existsUnique_fixedPoint_of_not_hasCycle [Finite V] {f : BooleanNetwork V}
    (hacyc : ¬f.influenceGraph.HasCycle) : ∃! x : V → Bool, f.IsFixedPoint x := by
  classical
  have hwf : WellFounded f.influenceGraph.underlying.Adj :=
    SignedDigraph.wellFounded_underlying_of_not_hasCycle hacyc
  let x0 : V → Bool :=
    hwf.fix fun v rec ↦
      f.eval v (fun u ↦ if hu : f.influenceGraph.underlying.Adj u v then rec u hu else false)
  have hx0 : f.IsFixedPoint x0 := by
    intro v
    conv_rhs => rw [show x0 v = f.eval v (fun u ↦
      if hu : f.influenceGraph.underlying.Adj u v then x0 u else false) from hwf.fix_eq _ v]
    apply f.eval_eq_of_eq_on_inNeighbors v
    intro u hu
    simp [hu]
  refine ⟨x0, hx0, ?_⟩
  intro y hy
  funext v
  refine hwf.induction v (C := fun v ↦ y v = x0 v) ?_
  intro w ih
  rw [← hy w, ← hx0 w]
  exact f.eval_eq_of_eq_on_inNeighbors w (fun u hu ↦ ih u hu)

/-! ### Conjugation lemma, Thomas's first rule (Richard 2019 Lemma 1), and Aracena 2004 Theorem 2 -/

/-- If a Boolean function on a finite cube maps `false` to `false` and takes value `true` at some
input, then flipping some single coordinate from `false` to `true` flips the output from `false`
to `true`. -/
private theorem exists_pos_flip_of_eval_false_true [Finite V] [DecidableEq V]
    (g : (V → Bool) → Bool) (h0 : g (fun _ ↦ false) = false) (h1 : ∃ z, g z = true) :
    ∃ (u : V) (s : V → Bool),
      g (Function.update s u false) = false ∧ g (Function.update s u true) = true := by
  let _ : Fintype V := Fintype.ofFinite V
  suffices ∀ n, ∀ z : V → Bool,
      (Finset.univ.filter (fun w ↦ z w = true)).card ≤ n →
      g z = true →
      ∃ (u : V) (s : V → Bool),
        g (Function.update s u false) = false ∧ g (Function.update s u true) = true by
    obtain ⟨z, hz⟩ := h1
    exact this _ z le_rfl hz
  intro n
  induction n with
  | zero =>
    intro z hcard hz
    have hz0 : z = fun _ ↦ false := by
      funext w
      cases hzw : z w
      · rfl
      · have hmem : w ∈ Finset.univ.filter (fun u ↦ z u = true) := by simp [hzw]
        have := Finset.card_pos.mpr ⟨w, hmem⟩
        omega
    rw [hz0, h0] at hz
    cases hz
  | succ n ih =>
    intro z hcard hz
    let ones := Finset.univ.filter (fun w ↦ z w = true)
    by_cases hempty : ones = ∅
    · have hz0 : z = fun _ ↦ false := by
        funext w
        cases hzw : z w
        · rfl
        · have : w ∈ ones := by simp [ones, hzw]
          rw [hempty] at this
          exact (Finset.notMem_empty w this).elim
      rw [hz0, h0] at hz
      cases hz
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hzu : z u = true := (Finset.mem_filter.mp hu).2
      let z' := Function.update z u false
      cases hgz' : g z' with
      | false =>
        refine ⟨u, z, hgz', ?_⟩
        have hz1 : Function.update z u true = z := by
          funext w; by_cases hw : w = u <;> simp [Function.update, hw, hzu]
        rw [hz1, hz]
      | true =>
        have hcard' : (Finset.univ.filter (fun w ↦ z' w = true)).card ≤ n := by
          have hsub : Finset.univ.filter (fun w ↦ z' w = true) ⊆ ones.erase u := by
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            refine Finset.mem_erase.mpr ⟨?_, ?_⟩
            · intro hwu; subst hwu; simp [z'] at hw
            · have hwu : w ≠ u := fun hwu ↦ by subst hwu; simp [z'] at hw
              simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and]
              simpa [z', hwu] using hw
          have hlt : (ones.erase u).card < ones.card := Finset.card_erase_lt_of_mem hu
          have hle := Finset.card_le_card hsub
          change ones.card ≤ n + 1 at hcard
          omega
        exact ih z' hcard' hgz'

/-- Telescoping XOR parity around a closed loop of signs `Sign.ofBool (xor (b i) (b (i + 1)))`. -/
private theorem isNeg_foldr_xor_telescope (b : ℕ → Bool) :
    ∀ m : ℕ,
      ((List.ofFn (fun t : Fin m ↦
        Sign.ofBool (xor (b t.1) (b (t.1 + 1))))).foldr Sign.mul .pos).isNeg =
      xor (b 0) (b m) := by
  intro m
  induction m generalizing b with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.foldr_cons, Sign.isNeg_mul, Sign.isNeg_ofBool]
    have htail := ih (fun t ↦ b (t + 1))
    simp only [Fin.val_zero, Fin.val_succ] at *
    have hfn : (fun t : Fin m ↦ Sign.ofBool (xor (b (t.1 + 1)) (b (t.1 + 1 + 1)))) =
        (fun t : Fin m ↦ Sign.ofBool (xor (b (t.1 + 1)) (b (t.1 + 2)))) := rfl
    rw [htail]
    cases b 0 <;> cases b 1 <;> cases b (m + 1) <;> rfl

/-- Core conjugation lemma: if a finite nonempty Boolean network `f` has a fixed point `x` and
no local function `f_v` is constantly equal to `x v`, then `ig(f)` contains a positive simple
cycle. -/
theorem exists_posCycle_of_fixedPoint_and_exists_ne [Finite V] [Nonempty V]
    {f : BooleanNetwork V} {x : V → Bool} (hfix : f.IsFixedPoint x)
    (hne : ∀ v : V, ∃ z : V → Bool, f.eval v z ≠ x v) :
    f.influenceGraph.HasPosCycle := by
  classical
  have hpred_exists : ∀ v : V, ∃ u : V,
      f.influenceGraph.Adj u v (Sign.ofBool (xor (x u) (x v))) := by
    intro v
    let g : (V → Bool) → Bool := fun s ↦ xor (f.eval v (fun w ↦ xor (s w) (x w))) (x v)
    have hg0 : g (fun _ ↦ false) = false := by
      dsimp only [g]
      have harg : (fun w ↦ xor false (x w)) = x := by funext w; simp
      rw [harg, hfix v, Bool.xor_self]
    have hg1 : ∃ s, g s = true := by
      obtain ⟨z, hz⟩ := hne v
      refine ⟨fun w ↦ xor (z w) (x w), ?_⟩
      dsimp only [g]
      have harg : (fun w ↦ xor (xor (z w) (x w)) (x w)) = z := by
        funext w; cases z w <;> cases x w <;> rfl
      rw [harg]
      cases hfz : f.eval v z <;> cases hxv : x v <;> simp_all
    obtain ⟨u, s, hs0, hs1⟩ := exists_pos_flip_of_eval_false_true g hg0 hg1
    refine ⟨u, ?_⟩
    let t : V → Bool := fun w ↦ xor (s w) (x w)
    have hupd : ∀ b : Bool,
        (fun w ↦ xor (Function.update s u b w) (x w)) =
        Function.update t u (xor b (x u)) := by
      intro b; funext w; by_cases hw : w = u
      · subst hw; simp [Function.update]
      · simp [t, Function.update, hw]
    dsimp only [g] at hs0 hs1
    rw [hupd false, Bool.false_xor] at hs0
    rw [hupd true, Bool.true_xor] at hs1
    cases hxu : x u <;> cases hxv : x v
    · simp only [hxu, hxv, Bool.xor_false] at hs0 hs1 ⊢
      exact (f.influenceGraph_pos_iff_update u v).mpr ⟨t, hs0, hs1⟩
    · simp only [hxu, hxv, Bool.xor_true] at hs0 hs1 ⊢
      have h0 : f.eval v (Function.update t u false) = true := by
        cases h : f.eval v (Function.update t u false) <;> simp_all
      have h1 : f.eval v (Function.update t u true) = false := by
        cases h : f.eval v (Function.update t u true) <;> simp_all
      exact (f.influenceGraph_neg_iff_update u v).mpr ⟨t, h0, h1⟩
    · simp only [hxu, hxv, Bool.xor_false] at hs0 hs1 ⊢
      exact (f.influenceGraph_neg_iff_update u v).mpr ⟨t, hs1, hs0⟩
    · simp only [hxu, hxv, Bool.xor_true, Bool.not_true] at hs0 hs1 ⊢
      have h1 : f.eval v (Function.update t u true) = true := by
        cases h : f.eval v (Function.update t u true) <;> simp_all
      have h0 : f.eval v (Function.update t u false) = false := by
        cases h : f.eval v (Function.update t u false) <;> simp_all
      exact (f.influenceGraph_pos_iff_update u v).mpr ⟨t, h0, h1⟩
  choose pred hpred using hpred_exists
  obtain ⟨u, w, hw, k, seq, _, hseq_step, _, hwsign⟩ :=
    f.influenceGraph.exists_simpleCycle_of_pred pred
      (fun v ↦ Sign.ofBool (xor (x (pred v)) (x v))) hpred
  rw [SignedDigraph.hasPosCycle_iff]
  refine ⟨u, w, hw, ?_⟩
  -- Rewrite the cycle sign as a telescoping XOR around `seq`.
  let b : ℕ → Bool := fun t ↦ x (seq ⟨t % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)
  have hlist :
      List.ofFn (fun i : Fin (k + 1) ↦
        Sign.ofBool (xor (x (pred (seq ⟨(i.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)))
          (x (seq ⟨(i.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)))) =
      List.ofFn (fun i : Fin (k + 1) ↦ Sign.ofBool (xor (b i.1) (b (i.1 + 1)))) := by
    congr 1; funext i
    rw [hseq_step i]
    dsimp only [b]
    have hi : (⟨i.1 % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) = i := by
      ext; exact Nat.mod_eq_of_lt i.2
    rw [hi]
  have hneg : w.sign.isNeg = false := by
    rw [hwsign, hlist, isNeg_foldr_xor_telescope b (k + 1)]
    simp [b]
  cases hs : w.sign with
  | pos => rfl
  | neg => rw [hs] at hneg; cases hneg

/-- **Richard (2019), Lemma 1** (Thomas's first rule for fixed points): if a finite Boolean
network `f` has two distinct fixed points `x ≠ y`, then `ig(f)` has a positive simple cycle
whose vertices all satisfy `x v ≠ y v`. -/
theorem exists_posCycle_of_two_fixedPoints [Finite V] {f : BooleanNetwork V} {x y : V → Bool}
    (hx : f.IsFixedPoint x) (hy : f.IsFixedPoint y) (hne : x ≠ y) :
    ∃ (u : V) (w : f.influenceGraph.SignedWalk u u),
      w.IsSimpleCycle ∧ w.sign = .pos ∧ ∀ v ∈ w.support, x v ≠ y v := by
  classical
  let D : Set V := {v | x v ≠ y v}
  have hDne : Nonempty D := by
    by_contra hemp
    apply hne; funext v
    by_contra hvn
    exact hemp ⟨⟨v, hvn⟩⟩
  let ext (z : D → Bool) : V → Bool := fun v ↦ if hv : v ∈ D then z ⟨v, hv⟩ else x v
  let fD : BooleanNetwork D := ⟨fun v z ↦ f.eval v.1 (ext z)⟩
  let xD : D → Bool := fun v ↦ x v.1
  let yD : D → Bool := fun v ↦ y v.1
  have hext_x : ext xD = x := by
    funext v; dsimp only [ext, xD]; split_ifs <;> rfl
  have hext_y : ext yD = y := by
    funext v; dsimp only [ext, yD]
    split_ifs with hv
    · rfl
    · exact Classical.not_not.mp hv
  have hxD : fD.IsFixedPoint xD := by
    intro v; dsimp only [fD, xD]; rw [hext_x]; exact hx v.1
  have hneD : ∀ v : D, ∃ z : D → Bool, fD.eval v z ≠ xD v := by
    intro v
    refine ⟨yD, ?_⟩
    dsimp only [fD, xD]
    rw [hext_y, hy v.1]
    exact Ne.symm v.2
  obtain ⟨u, w, hw, hwpos⟩ :=
    SignedDigraph.hasPosCycle_iff.mp (exists_posCycle_of_fixedPoint_and_exists_ne hxD hneD)
  have hmap : ∀ (a b : D) (s : Sign),
      fD.influenceGraph.Adj a b s → f.influenceGraph.Adj a.1 b.1 s := by
    intro a b s hab
    cases s with
    | pos =>
      obtain ⟨z1, z2, hagree, hz1, hz2, hf1, hf2⟩ := hab
      refine ⟨ext z1, ext z2, ?_, ?_, ?_, hf1, hf2⟩
      · intro w hwa
        dsimp only [ext]
        split_ifs with hwd
        · exact hagree ⟨w, hwd⟩ (fun h ↦ hwa (congrArg Subtype.val h))
        · rfl
      · simp [ext, a.2, hz1]
      · simp [ext, a.2, hz2]
    | neg =>
      obtain ⟨z1, z2, hagree, hz1, hz2, hf1, hf2⟩ := hab
      refine ⟨ext z1, ext z2, ?_, ?_, ?_, hf1, hf2⟩
      · intro w hwa
        dsimp only [ext]
        split_ifs with hwd
        · exact hagree ⟨w, hwd⟩ (fun h ↦ hwa (congrArg Subtype.val h))
        · rfl
      · simp [ext, a.2, hz1]
      · simp [ext, a.2, hz2]
  refine ⟨u.1, w.map Subtype.val hmap,
    hw.map_injective Subtype.val hmap Subtype.val_injective, by simpa using hwpos, ?_⟩
  intro v hv
  rw [SignedDigraph.SignedWalk.support_map, List.mem_map] at hv
  obtain ⟨⟨v', hv'⟩, _, rfl⟩ := hv
  exact hv'

/-- **Aracena (2004), Theorem 2**: if `ig(f)` has no positive cycle and no local function `f_v`
is constant (equivalently, minimum in-degree is at least one) on a finite nonempty variable set,
then `f` has no fixed point. -/
theorem fixedPoints_eq_empty_of_not_hasPosCycle [Finite V] [Nonempty V] {f : BooleanNetwork V}
    (hnoPos : ¬f.influenceGraph.HasPosCycle) (hnc : ∀ v : V, ¬f.IsConstantAt v) :
    f.fixedPoints = ∅ := by
  ext x
  simp only [mem_fixedPoints, Set.mem_empty_iff_false, iff_false]
  intro hfix
  apply hnoPos
  refine exists_posCycle_of_fixedPoint_and_exists_ne hfix ?_
  intro v
  by_contra hall
  push Not at hall
  exact hnc v (fun z1 z2 ↦ (hall z1).trans (hall z2).symm)

/-- **Aracena (2008), Theorem 9**: for any Positive Feedback Vertex Set `U` of `ig(f)`, the
number of fixed points of `f` is at most `2 ^ |U|`. -/
theorem ncard_fixedPoints_le_two_pow_pfvs [Finite V] {f : BooleanNetwork V}
    {U : Finset V} (hpfvs : f.influenceGraph.IsPFVS (U : Set V)) :
    f.fixedPoints.ncard ≤ 2 ^ U.card := by
  classical
  let restrict : (V → Bool) → (U → Bool) := fun x u ↦ x u.1
  have hinj : Set.InjOn restrict f.fixedPoints := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨u, w, hw, hwpos, hdiff⟩ := exists_posCycle_of_two_fixedPoints hx hy hne
    obtain ⟨v, hv_sup, hv_U⟩ := (SignedDigraph.isPFVS_iff.mp hpfvs) u w hw hwpos
    have hv_eq : x v = y v := congrFun hxy ⟨v, hv_U⟩
    exact hdiff v hv_sup hv_eq
  have hle := Set.ncard_le_ncard_of_injOn restrict (fun _ _ ↦ Set.mem_univ _) hinj
    (Set.toFinite _)
  calc f.fixedPoints.ncard
      ≤ (Set.univ : Set (U → Bool)).ncard := hle
    _ = Nat.card (U → Bool) := Set.ncard_univ _
    _ = Fintype.card (U → Bool) := Nat.card_eq_fintype_card
    _ = 2 ^ U.card := by simp

/-! ### Aracena (2008), Theorem 6: no negative cycle implies fixed point existence -/

/-- Variable elimination preserving absence of negative cycles when `(v, v, ⊖) ∉ ig(f)`. -/
private theorem exists_fixedPoint_of_not_hasNegCycle_card :
    ∀ (n : ℕ) {W : Type*} [Fintype W], Fintype.card W = n →
      ∀ (f : BooleanNetwork W), ¬f.influenceGraph.HasNegCycle → f.fixedPoints.Nonempty := by
  intro n
  induction n with
  | zero =>
    intro W _ hcard f _
    have _ : IsEmpty W := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨fun w ↦ isEmptyElim w, fun w ↦ isEmptyElim w⟩
  | succ n ih =>
    intro W _ hcard f hnoNeg
    classical
    have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := hne
    have hno_neg_loop : ¬f.influenceGraph.neg.Adj v v := by
      intro hloop
      exact hnoNeg (SignedDigraph.hasNegCycle_iff.mpr
        ⟨v, .cons (s := .neg) hloop .nil,
          SignedDigraph.SignedWalk.isSimpleCycle_iff.mpr ⟨Nat.succ_pos 0, List.nodup_singleton v⟩,
          rfl⟩)
    let W' := {u : W // u ≠ v}
    have hcard' : Fintype.card W' = n := by
      have := Fintype.card_subtype_compl (fun u : W ↦ u = v)
      simp only [Fintype.card_unique] at this
      change Fintype.card {u : W // ¬u = v} = n
      omega
    -- Extend `z : W' → Bool` by setting `v ↦ b`.
    let ext (z : W' → Bool) (b : Bool) : W → Bool :=
      fun w ↦ if hw : w = v then b else z ⟨w, hw⟩
    -- Define `g(z) := f_v(ext z false)`, which is always a local fixed point at `v`.
    let g (z : W' → Bool) : Bool := f.eval v (ext z false)
    have hg_fix : ∀ z : W' → Bool, f.eval v (ext z (g z)) = g z := by
      intro z
      cases hgz : g z with
      | false => exact hgz
      | true =>
        by_contra hne_fv
        have hfv1 : f.eval v (ext z true) = false := by
          cases h : f.eval v (ext z true) <;> simp_all
        apply hno_neg_loop
        refine ⟨ext z false, ext z true, ?_, ?_, ?_, hgz, hfv1⟩
        · intro w hw; simp [ext, hw]
        · simp [ext]
        · simp [ext]
    let f' : BooleanNetwork W' := ⟨fun u z ↦ f.eval u.1 (ext z (g z))⟩
    -- Every arc `(a, b, s)` in `ig(f')` lifts to a walk in `ig(f)` from `a.1` to `b.1` of sign `s`.
    have lift_arc : ∀ (a b : W') (s : Sign),
        f'.influenceGraph.Adj a b s →
        ∃ p : f.influenceGraph.SignedWalk a.1 b.1, 0 < p.length ∧ p.sign = s := by
      intro a b s hab
      have hpair : ∃ z : W' → Bool,
          (s = .pos ∧ f'.eval b (Function.update z a false) = false ∧
            f'.eval b (Function.update z a true) = true) ∨
          (s = .neg ∧ f'.eval b (Function.update z a false) = true ∧
            f'.eval b (Function.update z a true) = false) := by
        cases s with
        | pos =>
          obtain ⟨z, h0, h1⟩ := (f'.influenceGraph_pos_iff_update a b).mp hab
          exact ⟨z, Or.inl ⟨rfl, h0, h1⟩⟩
        | neg =>
          obtain ⟨z, h0, h1⟩ := (f'.influenceGraph_neg_iff_update a b).mp hab
          exact ⟨z, Or.inr ⟨rfl, h0, h1⟩⟩
      obtain ⟨z, hcase⟩ := hpair
      let z0 := Function.update z a false
      let z1 := Function.update z a true
      let gv0 := g z0
      let gv1 := g z1
      have hext_upd : ∀ (b1 b2 : Bool),
          ext (Function.update z a b1) b2 =
          Function.update (ext z b2) a.1 b1 := by
        intro b1 b2; funext w
        by_cases hwv : w = v
        · subst hwv; simp [ext, Function.update, a.2.symm]
        · by_cases hwa : w = a.1
          · subst hwa; simp [ext, hwv, Function.update]
          · have hne_sub : (⟨w, hwv⟩ : W') ≠ a := fun h ↦ hwa (congrArg Subtype.val h)
            simp [ext, hwv, Function.update, hwa, hne_sub]
      -- Helper to produce a length-1 walk when `f.eval b.1` jumps across one coordinate.
      have mk_direct : ∀ (base : W → Bool) (r0 r1 : Bool),
          f.eval b.1 (Function.update base a.1 false) = r0 →
          f.eval b.1 (Function.update base a.1 true) = r1 →
          ((s = .pos ∧ r0 = false ∧ r1 = true) ∨ (s = .neg ∧ r0 = true ∧ r1 = false)) →
          ∃ p : f.influenceGraph.SignedWalk a.1 b.1, 0 < p.length ∧ p.sign = s := by
        intro base r0 r1 hr0 hr1 hsign
        rcases hsign with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨.cons (s := .pos) ((f.influenceGraph_pos_iff_update a.1 b.1).mpr ⟨base, hr0, hr1⟩)
            .nil, Nat.succ_pos 0, rfl⟩
        · exact ⟨.cons (s := .neg) ((f.influenceGraph_neg_iff_update a.1 b.1).mpr ⟨base, hr0, hr1⟩)
            .nil, Nat.succ_pos 0, rfl⟩
      by_cases hgv : gv0 = gv1
      · -- Case 1: `g z0 = g z1`, so direct arc `(a.1, b.1, s)` in `ig(f)`.
        refine mk_direct (ext z gv0) (f'.eval b z0) (f'.eval b z1) ?_ ?_ hcase
        · dsimp only [f', z0, gv0]; rw [← hext_upd]
        · dsimp only [f', z1]; rw [hgv, ← hext_upd]
      · -- Case 2: `g z0 ≠ g z1`, giving an arc `(a.1, v, s1)` in `ig(f)`.
        have hstep1 : ∃ s1 : Sign, f.influenceGraph.Adj a.1 v s1 ∧
            ((s1 = .pos ∧ gv0 = false ∧ gv1 = true) ∨
             (s1 = .neg ∧ gv0 = true ∧ gv1 = false)) := by
          cases h0 : gv0 <;> cases h1 : gv1
          · exact (hgv (h0.trans h1.symm)).elim
          · refine ⟨.pos, ?_, Or.inl ⟨rfl, rfl, rfl⟩⟩
            apply (f.influenceGraph_pos_iff_update a.1 v).mpr
            refine ⟨ext z false, ?_, ?_⟩
            · rw [← hext_upd]; exact h0
            · rw [← hext_upd]; exact h1
          · refine ⟨.neg, ?_, Or.inr ⟨rfl, rfl, rfl⟩⟩
            apply (f.influenceGraph_neg_iff_update a.1 v).mpr
            refine ⟨ext z false, ?_, ?_⟩
            · rw [← hext_upd]; exact h0
            · rw [← hext_upd]; exact h1
          · exact (hgv (h0.trans h1.symm)).elim
        obtain ⟨s1, hadj1, hs1⟩ := hstep1
        -- Intermediate state `sMid = ext z1 gv0` (has `a.1 = true`, `v = gv0`).
        let sMid := ext z1 gv0
        by_cases hmid : f.eval b.1 sMid = f'.eval b z1
        · -- Jump happened between `ext z0 gv0` and `sMid` (differing only at `a.1`).
          refine mk_direct (ext z gv0) (f'.eval b z0) (f'.eval b z1) ?_ ?_ hcase
          · dsimp only [f', z0, gv0]; rw [← hext_upd]
          · rw [← hmid]; dsimp only [sMid, z1]; rw [← hext_upd]
        · -- Jump happened between `sMid = ext z1 gv0` and `ext z1 gv1` (differing only at `v`).
          have hmid0 : f.eval b.1 sMid = f'.eval b z0 := by
            rcases hcase with ⟨_, h0, h1⟩ | ⟨_, h0, h1⟩
            · change f'.eval b z0 = false at h0
              change f'.eval b z1 = true at h1
              cases h : f.eval b.1 sMid <;> simp_all
            · change f'.eval b z0 = true at h0
              change f'.eval b z1 = false at h1
              cases h : f.eval b.1 sMid <;> simp_all
          have hupd_v : ∀ c : Bool, Function.update (ext z1 false) v c = ext z1 c := by
            intro c; funext w; by_cases hw : w = v <;> simp [ext, Function.update, hw]
          rcases hcase with ⟨rfl, h0, h1⟩ | ⟨rfl, h0, h1⟩ <;>
          rcases hs1 with ⟨rfl, hg0, hg1⟩ | ⟨rfl, hg0, hg1⟩
          · -- s = pos, s1 = pos => s2 = pos
            have h0' : f.eval b.1 (ext z1 false) = false := by
              have := hmid0.trans h0
              simpa [sMid, hg0] using this
            have h1' : f.eval b.1 (ext z1 true) = true := by
              simpa [f', z1, gv1, hg1] using h1
            have hadj2 : f.influenceGraph.pos.Adj v b.1 :=
              (f.influenceGraph_pos_iff_update v b.1).mpr ⟨ext z1 false,
                by rw [hupd_v]; exact h0', by rw [hupd_v]; exact h1'⟩
            exact ⟨.cons (s := .pos) hadj1 (.cons (s := .pos) hadj2 .nil), Nat.succ_pos _, rfl⟩
          · -- s = pos, s1 = neg => s2 = neg
            have h0' : f.eval b.1 (ext z1 false) = true := by
              simpa [f', z1, gv1, hg1] using h1
            have h1' : f.eval b.1 (ext z1 true) = false := by
              have := hmid0.trans h0
              simpa [sMid, hg0] using this
            have hadj2 : f.influenceGraph.neg.Adj v b.1 :=
              (f.influenceGraph_neg_iff_update v b.1).mpr ⟨ext z1 false,
                by rw [hupd_v]; exact h0', by rw [hupd_v]; exact h1'⟩
            exact ⟨.cons (s := .neg) hadj1 (.cons (s := .neg) hadj2 .nil), Nat.succ_pos _, rfl⟩
          · -- s = neg, s1 = pos => s2 = neg
            have h0' : f.eval b.1 (ext z1 false) = true := by
              have := hmid0.trans h0
              simpa [sMid, hg0] using this
            have h1' : f.eval b.1 (ext z1 true) = false := by
              simpa [f', z1, gv1, hg1] using h1
            have hadj2 : f.influenceGraph.neg.Adj v b.1 :=
              (f.influenceGraph_neg_iff_update v b.1).mpr ⟨ext z1 false,
                by rw [hupd_v]; exact h0', by rw [hupd_v]; exact h1'⟩
            exact ⟨.cons (s := .pos) hadj1 (.cons (s := .neg) hadj2 .nil), Nat.succ_pos _, rfl⟩
          · -- s = neg, s1 = neg => s2 = pos
            have h0' : f.eval b.1 (ext z1 false) = false := by
              simpa [f', z1, gv1, hg1] using h1
            have h1' : f.eval b.1 (ext z1 true) = true := by
              have := hmid0.trans h0
              simpa [sMid, hg0] using this
            have hadj2 : f.influenceGraph.pos.Adj v b.1 :=
              (f.influenceGraph_pos_iff_update v b.1).mpr ⟨ext z1 false,
                by rw [hupd_v]; exact h0', by rw [hupd_v]; exact h1'⟩
            exact ⟨.cons (s := .neg) hadj1 (.cons (s := .pos) hadj2 .nil), Nat.succ_pos _, rfl⟩
    -- Lift any walk in `ig(f')` to a walk in `ig(f)` with the same total sign.
    have lift_walk : ∀ {a b : W'} (p : f'.influenceGraph.SignedWalk a b),
        ∃ q : f.influenceGraph.SignedWalk a.1 b.1, q.sign = p.sign := by
      intro a b p
      induction p with
      | nil => exact ⟨.nil, rfl⟩
      | @cons a1 a2 a3 s h _ ih =>
        obtain ⟨q1, _, hq1⟩ := lift_arc a1 a2 s h
        obtain ⟨q2, hq2⟩ := ih
        exact ⟨q1.append q2, by rw [SignedDigraph.SignedWalk.sign_append, hq1, hq2]; rfl⟩
    have hnoNeg' : ¬f'.influenceGraph.HasNegCycle := by
      intro hneg'
      obtain ⟨u, w, _, hwneg⟩ := SignedDigraph.hasNegCycle_iff.mp hneg'
      obtain ⟨q, hqsign⟩ := lift_walk w
      obtain ⟨x, c, hc, hcneg, _⟩ := q.exists_neg_simpleCycle_of_closed_walk (hqsign.trans hwneg)
      exact hnoNeg (SignedDigraph.hasNegCycle_iff.mpr ⟨x, c, hc, hcneg⟩)
    obtain ⟨z, hz⟩ := ih hcard' f' hnoNeg'
    refine ⟨ext z (g z), ?_⟩
    intro w
    by_cases hwv : w = v
    · subst hwv
      simpa [ext] using hg_fix z
    · simpa [ext, hwv] using hz ⟨w, hwv⟩

/-- **Aracena (2008), Theorem 6**: if the influence graph of a finite Boolean network `f` has no
negative cycle, then `f` has at least one fixed point. -/
theorem exists_fixedPoint_of_not_hasNegCycle [Finite V] {f : BooleanNetwork V}
    (hnoNeg : ¬f.influenceGraph.HasNegCycle) : f.fixedPoints.Nonempty := by
  let _ : Fintype V := Fintype.ofFinite V
  exact exists_fixedPoint_of_not_hasNegCycle_card (Fintype.card V) rfl f hnoNeg

/-! ### Cycle Boolean networks (Remy, Ruet, and Thieffry 2003) -/

/-- Prefix sign product of a function `Fin (k + 1) → Sign` on steps `1, ..., m`. -/
private def cyclePrefixSign {k : ℕ} (signAt : Fin (k + 1) → Sign) (m : ℕ) : Sign :=
  (List.ofFn (fun t : Fin m ↦
    signAt ⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)).foldr Sign.mul .pos

private theorem cyclePrefixSign_zero {k : ℕ} (signAt : Fin (k + 1) → Sign) :
    cyclePrefixSign signAt 0 = .pos := rfl

private theorem foldr_ofFn_succ_last :
    ∀ {n : ℕ} (g : Fin (n + 1) → Sign),
      (List.ofFn g).foldr Sign.mul .pos =
        ((List.ofFn (fun t : Fin n ↦ g t.castSucc)).foldr Sign.mul .pos).mul (g (Fin.last n)) := by
  intro n
  induction n with
  | zero => intro g; simp [List.ofFn_succ]
  | succ n ih =>
    intro g
    calc (List.ofFn g).foldr Sign.mul .pos
        = (g 0).mul ((List.ofFn (fun t : Fin (n + 1) ↦ g t.succ)).foldr Sign.mul .pos) := by
            rw [List.ofFn_succ, List.foldr_cons]
      _ = (g 0).mul (((List.ofFn (fun t : Fin n ↦ g t.succ.castSucc)).foldr Sign.mul .pos).mul
            (g (Fin.last (n + 1)))) := by rw [ih (fun t ↦ g t.succ)]; rfl
      _ = ((g 0).mul ((List.ofFn (fun t : Fin n ↦ g t.succ.castSucc)).foldr Sign.mul .pos)).mul
            (g (Fin.last (n + 1))) := (Sign.mul_assoc _ _ _).symm
      _ = ((List.ofFn (fun t : Fin (n + 1) ↦ g t.castSucc)).foldr Sign.mul .pos).mul
            (g (Fin.last (n + 1))) := by rw [List.ofFn_succ, List.foldr_cons]; rfl

private theorem cyclePrefixSign_succ {k : ℕ} (signAt : Fin (k + 1) → Sign) (m : ℕ) :
    cyclePrefixSign signAt (m + 1) =
      (cyclePrefixSign signAt m).mul
        (signAt ⟨(m + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) := by
  unfold cyclePrefixSign
  exact foldr_ofFn_succ_last (fun t : Fin (m + 1) ↦
    signAt ⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)

private theorem cyclePrefixSign_full {k : ℕ} (signAt : Fin (k + 1) → Sign) :
    cyclePrefixSign signAt (k + 1) = (List.ofFn signAt).foldr Sign.mul .pos := by
  unfold cyclePrefixSign
  -- Compare counts of `.neg` via a bijection on `Fin (k + 1)`.
  suffices h : Even ((List.ofFn (fun t : Fin (k + 1) ↦
      signAt ⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)).count .neg) ↔
      Even ((List.ofFn signAt).count .neg) by
    cases h1 : (List.ofFn (fun t : Fin (k + 1) ↦
        signAt ⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)).foldr Sign.mul .pos <;>
    cases h2 : (List.ofFn signAt).foldr Sign.mul .pos
    · rfl
    · exact absurd ((Sign.foldr_mul_eq_pos_iff _).mpr (h.mp ((Sign.foldr_mul_eq_pos_iff _).mp h1)))
        (by rw [h2]; decide)
    · exact absurd ((Sign.foldr_mul_eq_pos_iff _).mpr (h.mpr ((Sign.foldr_mul_eq_pos_iff _).mp h2)))
        (by rw [h1]; decide)
    · rfl
  -- Cyclic shift `t ↦ (t + 1) % (k + 1)` preserves `List.count`.
  have hcount : ∀ {n : ℕ} (f : Fin n → Sign),
      (List.ofFn f).count .neg = (Finset.univ.filter (fun i : Fin n ↦ f i = .neg)).card := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.ofFn_succ, List.count_cons, ih]
      have hcard := Fin.sum_univ_succ (fun i : Fin (n + 1) ↦ if f i = .neg then 1 else 0)
      simp only [Finset.sum_boole, Nat.cast_id] at hcard
      by_cases h0 : f 0 = .neg <;> simp [h0] at hcard ⊢ <;> omega
  rw [hcount, hcount]
  have hbij : (Finset.univ.filter (fun t : Fin (k + 1) ↦
      signAt ⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ = .neg)).card =
      (Finset.univ.filter (fun i : Fin (k + 1) ↦ signAt i = .neg)).card := by
    refine Finset.card_bij (fun t _ ↦ ⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)
      ?_ ?_ ?_
    · intro t ht; simpa using ht
    · intro a _ b _ hab
      have hval : (a.1 + 1) % (k + 1) = (b.1 + 1) % (k + 1) := congrArg Fin.val hab
      have ha := a.2; have hb := b.2
      by_cases hal : a.1 = k <;> by_cases hbl : b.1 = k
      · exact Fin.ext (by omega)
      · rw [hal, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [hbl, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      let t : Fin (k + 1) := ⟨(j.1 + k) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
      have ht_eq : (⟨(t.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) = j := by
        ext; dsimp [t]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j.1 + k + 1 = j.1 + 1 * (k + 1) by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
      exact ⟨t, by simp [ht_eq, hj], ht_eq⟩
  rw [hbij]

/-- **Remy, Ruet, and Thieffry (2003)** (positive cycle case): if `f` is a Boolean network whose
local functions are single-literal projections along a positive cycle graph `G`, then `f` has
exactly two fixed points, and they are bitwise complements of each other. -/
theorem fixedPoints_of_cycle_bn_pos [Finite V] {G : SignedDigraph V} {f : BooleanNetwork V}
    (hpos : G.IsPosCycleGraph)
    (heval : ∀ u v s x, G.Adj u v s →
      f.eval v x = match s with | .pos => x u | .neg => !x u) :
    ∃ x y : V → Bool, x ≠ y ∧ (∀ v, x v = !y v) ∧ f.fixedPoints = {x, y} := by
  obtain ⟨hcyc, hhasPos⟩ := SignedDigraph.isPosCycleGraph_iff.mp hpos
  obtain ⟨k, seq, signAt, hadj, hcycle⟩ := hcyc.exists_cycle_equiv
  obtain ⟨u0, w0, hw0, hw0pos⟩ := SignedDigraph.hasPosCycle_iff.mp hhasPos
  have hfull : cyclePrefixSign signAt (k + 1) = .pos := by
    rw [cyclePrefixSign_full, ← (hcycle u0 w0 hw0).1, hw0pos]
  let mkState (b : Bool) : V → Bool := fun v ↦ xor b (cyclePrefixSign signAt (seq.symm v).1).isNeg
  have hstep_adj : ∀ i : Fin (k + 1),
      G.Adj (seq i) (seq ⟨(i.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)
        (signAt ⟨(i.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) :=
    fun i ↦ (hadj _ _ _).mpr ⟨i, rfl, rfl, rfl⟩
  have hmk_fix : ∀ b : Bool, f.IsFixedPoint (mkState b) := by
    intro b v
    let j := seq.symm v
    let i : Fin (k + 1) := ⟨(j.1 + k) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
    have hni : (⟨(i.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) = j := by
      ext; dsimp [i]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j.1 + k + 1 = j.1 + 1 * (k + 1) by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
    have hadj_v : G.Adj (seq i) v (signAt j) := by
      have h1 := hstep_adj i
      rw [hni, seq.apply_symm_apply] at h1
      exact h1
    rw [heval (seq i) v (signAt j) (mkState b) hadj_v]
    dsimp only [mkState]
    rw [seq.symm_apply_apply]
    have hsign_step : (cyclePrefixSign signAt i.1).mul (signAt j) = cyclePrefixSign signAt j.1 := by
      have h1 := cyclePrefixSign_succ signAt i.1
      have hi1 : (⟨(i.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) = j := hni
      rw [hi1] at h1
      rw [← h1]
      by_cases hj0 : j.1 = 0
      · have hik : i.1 = k := by
          dsimp [i]; rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        rw [hik, hj0, hfull, cyclePrefixSign_zero]
      · have hij : i.1 + 1 = j.1 := by
          have hj := j.2
          dsimp [i]
          have hge : k + 1 ≤ j.1 + k := by omega
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hij]
    cases hs : signAt j with
    | pos =>
      have h2 := congrArg Sign.isNeg hsign_step
      rw [hs, Sign.mul_pos] at h2
      rw [h2]
    | neg =>
      have h2 := congrArg Sign.isNeg hsign_step
      rw [hs, Sign.isNeg_mul] at h2
      change xor (cyclePrefixSign signAt i.1).isNeg true = (cyclePrefixSign signAt j.1).isNeg at h2
      change (!(xor b (cyclePrefixSign signAt i.1).isNeg)) =
        xor b (cyclePrefixSign signAt j.1).isNeg
      rw [← h2]
      cases b <;> cases (cyclePrefixSign signAt i.1).isNeg <;> rfl
  -- Every fixed point `x` equals `mkState (x (seq 0))`.
  have huniq : ∀ x : V → Bool, f.IsFixedPoint x → x = mkState (x (seq ⟨0, Nat.succ_pos k⟩)) := by
    intro x hx
    have hind : ∀ m (hm : m < k + 1),
        x (seq ⟨m, hm⟩) = xor (x (seq ⟨0, Nat.succ_pos k⟩)) (cyclePrefixSign signAt m).isNeg := by
      intro m
      induction m with
      | zero => intro _; simp [cyclePrefixSign_zero]
      | succ m ih =>
        intro hm
        let i : Fin (k + 1) := ⟨m, by omega⟩
        have hni : (⟨(i.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) =
            ⟨m + 1, hm⟩ := by
          ext; exact Nat.mod_eq_of_lt hm
        have hadj_m : G.Adj (seq i) (seq ⟨m + 1, hm⟩) (signAt ⟨m + 1, hm⟩) := by
          have h1 := hstep_adj i
          rw [hni] at h1; exact h1
        have hxstep := (hx (seq ⟨m + 1, hm⟩)).symm.trans (heval _ _ _ x hadj_m)
        rw [hxstep, ih (by omega), cyclePrefixSign_succ]
        have hmod : (⟨(m + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) =
            ⟨m + 1, hm⟩ := by
          ext; exact Nat.mod_eq_of_lt hm
        rw [hmod, Sign.isNeg_mul]
        cases signAt ⟨m + 1, hm⟩ <;>
        cases x (seq ⟨0, Nat.succ_pos k⟩) <;>
        cases (cyclePrefixSign signAt m).isNeg <;> rfl
    funext v
    have hv := hind (seq.symm v).1 (seq.symm v).2
    simpa [mkState] using hv
  refine ⟨mkState false, mkState true, ?_, ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq (seq ⟨0, Nat.succ_pos k⟩)
    simp [mkState, cyclePrefixSign_zero] at h0
  · intro v
    dsimp only [mkState]
    cases (cyclePrefixSign signAt (seq.symm v).1).isNeg <;> rfl
  · ext x
    simp only [mem_fixedPoints, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have heq := huniq x hx
      cases h0 : x (seq ⟨0, Nat.succ_pos k⟩) with
      | false => rw [h0] at heq; exact Or.inl heq
      | true => rw [h0] at heq; exact Or.inr heq
    · rintro (rfl | rfl)
      · exact hmk_fix false
      · exact hmk_fix true

/-- **Remy, Ruet, and Thieffry (2003)** (negative cycle case): if `f` is a Boolean network whose
local functions are single-literal projections along a negative cycle graph `G`, then `f` has no
fixed point. -/
theorem fixedPoints_of_cycle_bn_neg [Finite V] {G : SignedDigraph V} {f : BooleanNetwork V}
    (hneg : G.IsNegCycleGraph)
    (heval : ∀ u v s x, G.Adj u v s →
      f.eval v x = match s with | .pos => x u | .neg => !x u) :
    f.fixedPoints = ∅ := by
  obtain ⟨hcyc, hhasNeg⟩ := SignedDigraph.isNegCycleGraph_iff.mp hneg
  obtain ⟨k, seq, signAt, hadj, hcycle⟩ := hcyc.exists_cycle_equiv
  obtain ⟨u0, w0, hw0, hw0neg⟩ := SignedDigraph.hasNegCycle_iff.mp hhasNeg
  have hfull : cyclePrefixSign signAt (k + 1) = .neg := by
    rw [cyclePrefixSign_full, ← (hcycle u0 w0 hw0).1, hw0neg]
  have hstep_adj : ∀ i : Fin (k + 1),
      G.Adj (seq i) (seq ⟨(i.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)
        (signAt ⟨(i.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) :=
    fun i ↦ (hadj _ _ _).mpr ⟨i, rfl, rfl, rfl⟩
  ext x
  simp only [mem_fixedPoints, Set.mem_empty_iff_false, iff_false]
  intro hx
  have hind : ∀ m : ℕ,
      x (seq ⟨m % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) =
        xor (x (seq ⟨0, Nat.succ_pos k⟩)) (cyclePrefixSign signAt m).isNeg := by
    intro m
    induction m with
    | zero => simp [cyclePrefixSign_zero]
    | succ m ih =>
      let i : Fin (k + 1) := ⟨m % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
      let j : Fin (k + 1) := ⟨(m + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
      have hni : (⟨(i.1 + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) = j := by
        ext; dsimp [i, j]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hadj_m : G.Adj (seq i) (seq j) (signAt j) := by
        have h1 := hstep_adj i; rw [hni] at h1; exact h1
      have hxstep := (hx (seq j)).symm.trans (heval _ _ _ x hadj_m)
      change x (seq j) = _
      rw [hxstep, ih, cyclePrefixSign_succ, Sign.isNeg_mul]
      cases signAt j <;>
      cases x (seq ⟨0, Nat.succ_pos k⟩) <;>
      cases (cyclePrefixSign signAt m).isNeg <;> rfl
  have hcontra := hind (k + 1)
  rw [hfull] at hcontra
  have h0 : (⟨(k + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ : Fin (k + 1)) =
      ⟨0, Nat.succ_pos k⟩ := by
    ext; exact Nat.mod_self _
  rw [h0] at hcontra
  cases x (seq ⟨0, Nat.succ_pos k⟩) <;> simp at hcontra

end BooleanNetwork

end Papers.arxiv_2407_09015
