module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Moritz Lichter, Harry
   Vinall-Smeeth, "Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph
   Isomorphism", arXiv:2407.17947, https://arxiv.org/abs/2407.17947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2407_17947.TorusDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Converting Rectangle Walks to `PeriodicCycle`s and In-End Twistings

This module converts unblocked `Nodup` 4-neighbor rectangle walks (from `TorusDuality`) into:

- `q`-periodic `PeriodicCycle`s (`rectWalk_to_periodicCycle`), closing a walk across a cyclic row
  block `I_B × [c₀ + 1, c₀ + q - 1]` vertically along the free column `c₀`, and
- in-end `gridComp`-compressible twistings (`inEndWalk_to_twisting`), capping a walk between two
  free columns `j₁ < j₂` inside one end of `cylGrid k P.totalLen` via `prefixXor`.

## Main definitions

- `Papers.arxiv_2407_17947.inEndWalkTwisting`

## Main results

- `Papers.arxiv_2407_17947.rectWalk_to_periodicCycle`
- `Papers.arxiv_2407_17947.inEndWalk_to_twisting`
-/

public section

namespace Papers.arxiv_2407_17947

/-! ### Converting unblocked rectangle walks to `PeriodicCycle`s and in-end twistings -/

section WalkToTwisting

/-- Helper: folding `xor` over a finset where `f` is constantly `false` yields `false`. -/
private theorem fold_xor_eq_false {α : Type*} (s : Finset α) (f : α → Bool)
    (hf : ∀ a ∈ s, f a = false) : s.fold xor false f = false := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.fold_insert hat, hf a (Finset.mem_insert_self _ _), Bool.false_xor]
    exact ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)

/-- Helper: `Finset.fold xor false` splits over a disjoint union. -/
private theorem fold_xor_disj_union {α : Type*} [DecidableEq α] (s t : Finset α)
    (hd : Disjoint s t) (f : α → Bool) :
    (s ∪ t).fold xor false f = xor (s.fold xor false f) (t.fold xor false f) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have hdisj : Disjoint s t := Disjoint.mono_left (Finset.subset_insert a s) hd
    have hat : a ∉ t := Finset.disjoint_left.1 hd (Finset.mem_insert_self a s)
    have hasu : a ∉ s ∪ t := by simp [has, hat]
    rw [Finset.insert_union, Finset.fold_insert hasu, Finset.fold_insert has,
      ih hdisj, Bool.xor_assoc]

/-- Helper: folding `xor` of a single point indicator `fun v ↦ decide (v = b)` over `Finset.univ`
yields `true`. -/
private theorem fold_xor_decide_eq {α : Type*} [Fintype α] [DecidableEq α] (b : α) :
    (Finset.univ : Finset α).fold xor false (fun v ↦ decide (v = b)) = true := by
  rw [← Finset.insert_erase (Finset.mem_univ b), Finset.fold_insert (Finset.notMem_erase _ _)]
  have hrest : (Finset.univ.erase b).fold xor false (fun v ↦ decide (v = b)) = false :=
    fold_xor_eq_false _ _ fun v hv ↦ by simp [(Finset.mem_erase.1 hv).1]
  simp [hrest]

/-- Helper: XOR over `List (α × α)` of undirected step indicators of a `Nodup` walk. -/
private def walkEdges {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: walkEdges (b :: rest)

/-- Count (parity) of incident edges of `walkEdges L` at vertex `v`: `true` iff `v` is an endpoint
(and `head ≠ last`) of a `Nodup` walk `L`! -/
private def walkEdgeUsed {α : Type*} [DecidableEq α] (L : List α) (u v : α) : Bool :=
  decide ((u, v) ∈ walkEdges L ∨ (v, u) ∈ walkEdges L)

private theorem walkEdgeUsed_symm {α : Type*} [DecidableEq α] (L : List α) (u v : α) :
    walkEdgeUsed L u v = walkEdgeUsed L v u := by
  simp [walkEdgeUsed, or_comm]

private theorem walkEdges_mem_imp {α : Type*} {L : List α} {u v : α}
    (h : (u, v) ∈ walkEdges L) : u ∈ L ∧ v ∈ L := by
  induction L with
  | nil => simp [walkEdges] at h
  | cons a rest ih =>
    cases rest with
    | nil => simp [walkEdges] at h
    | cons b tail =>
      simp only [walkEdges, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h'
      · exact ⟨by simp, by simp⟩
      · obtain ⟨h1, h2⟩ := ih h'
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩

private theorem walkEdges_adj {α : Type*} {R : α → α → Prop} {L : List α}
    (hch : L.IsChain R) {u v : α} (h : (u, v) ∈ walkEdges L) : R u v := by
  induction L with
  | nil => simp [walkEdges] at h
  | cons a rest ih =>
    cases rest with
    | nil => simp [walkEdges] at h
    | cons b tail =>
      simp only [walkEdges, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h'
      · exact (List.isChain_cons_cons.1 hch).1
      · exact ih (List.isChain_cons_cons.1 hch).2 h'

/-- At every vertex `u`, the parity (XOR over all `v` in a `Fintype`) of `walkEdgeUsed L u v` for a
`Nodup` walk `L` from `s` to `t` equals `decide (u = s) ^^ decide (u = t)`! -/
private theorem fold_xor_walkEdgeUsed {α : Type*} [Fintype α] [DecidableEq α]
    {L : List α} {s t : α} (hnd : L.Nodup) (hhd : L.head? = some s) (hlt : L.getLast? = some t)
    (u : α) :
    (Finset.univ : Finset α).fold xor false (fun v ↦ walkEdgeUsed L u v) =
      xor (decide (u = s)) (decide (u = t)) := by
  induction L generalizing s with
  | nil => simp at hhd
  | cons a rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlt
      subst hlt
      have : (fun v : α ↦ walkEdgeUsed [a] u v) = fun _ ↦ false := funext fun v ↦ by
        simp [walkEdgeUsed, walkEdges]
      rw [this, fold_xor_const_false, Bool.xor_self]
    | cons b tail =>
      have hnd' : (b :: tail).Nodup := (List.nodup_cons.1 hnd).2
      have ha_not : a ∉ b :: tail := (List.nodup_cons.1 hnd).1
      have hlt' : (b :: tail).getLast? = some t := by simpa using hlt
      have hab : a ≠ b := fun h ↦ ha_not (h ▸ by simp)
      -- Split `walkEdgeUsed (a :: b :: tail) u v = xor (edge {a,b}) (walkEdgeUsed (b :: tail) u
      -- v)`!
      -- Disjointness holds because `a ∉ b :: tail`!
      have hsplit : ∀ v : α, walkEdgeUsed (a :: b :: tail) u v =
          xor (decide ((u = a ∧ v = b) ∨ (u = b ∧ v = a))) (walkEdgeUsed (b :: tail) u v) := by
        intro v
        have hdisj : ¬ (((u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∧
            ((u, v) ∈ walkEdges (b :: tail) ∨ (v, u) ∈ walkEdges (b :: tail))) := by
          rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h1 | h2⟩
          · exact ha_not (walkEdges_mem_imp h1).1
          · exact ha_not (walkEdges_mem_imp h2).2
          · exact ha_not (walkEdges_mem_imp h1).2
          · exact ha_not (walkEdges_mem_imp h2).1
        simp only [walkEdgeUsed, walkEdges, List.mem_cons, Prod.mk.injEq]
        by_cases h1 : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
        · have h2 : ¬ ((u, v) ∈ walkEdges (b :: tail) ∨ (v, u) ∈ walkEdges (b :: tail)) :=
            fun h ↦ hdisj ⟨h1, h⟩
          have h1' : (u = a ∧ v = b ∨ (u, v) ∈ walkEdges (b :: tail)) ∨
              (v = a ∧ u = b ∨ (v, u) ∈ walkEdges (b :: tail)) := by
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
            · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          rw [decide_eq_true_iff.2 h1', decide_eq_true_iff.2 h1, decide_eq_false_iff_not.2 h2]
          rfl
        · have h1' : ¬ (u = a ∧ v = b) ∧ ¬ (v = a ∧ u = b) :=
            ⟨fun ⟨h, h'⟩ ↦ h1 (Or.inl ⟨h, h'⟩), fun ⟨h, h'⟩ ↦ h1 (Or.inr ⟨h', h⟩)⟩
          rw [decide_eq_false_iff_not.2 h1, Bool.false_xor]
          congr 1
          simp only [h1'.1, h1'.2, false_or]
      have hfn : (fun v : α ↦ walkEdgeUsed (a :: b :: tail) u v) =
          fun v ↦ xor (decide ((u = a ∧ v = b) ∨ (u = b ∧ v = a)))
            (walkEdgeUsed (b :: tail) u v) := funext hsplit
      rw [hfn, fold_xor_xor, ih hnd' rfl hlt']
      -- Evaluate `∑_v decide ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) = decide (u = a) ^^ decide (u =
      -- b)`!
      have hsingle : (Finset.univ : Finset α).fold xor false
          (fun v ↦ decide ((u = a ∧ v = b) ∨ (u = b ∧ v = a))) =
          xor (decide (u = a)) (decide (u = b)) := by
        by_cases hua : u = a
        · subst hua
          have hfn' : (fun v : α ↦ decide ((u = u ∧ v = b) ∨ (u = b ∧ v = u))) =
              fun v ↦ decide (v = b) := funext fun v ↦ by simp [hab]
          rw [hfn', fold_xor_decide_eq b]
          simp [hab]
        · by_cases hub : u = b
          · subst hub
            have hfn' : (fun v : α ↦ decide ((u = a ∧ v = u) ∨ (u = u ∧ v = a))) =
                fun v ↦ decide (v = a) := funext fun v ↦ by simp [hua]
            rw [hfn', fold_xor_decide_eq a]
            simp [hua]
          · have hfn' : (fun v : α ↦ decide ((u = a ∧ v = b) ∨ (u = b ∧ v = a))) =
                fun _ ↦ false := funext fun v ↦ by simp [hua, hub]
            rw [hfn', fold_xor_const_false]
            simp [hua, hub]
      rw [hsingle]
      cases decide (u = a) <;> cases decide (u = b) <;> cases decide (u = t) <;> rfl

/-- Helper: build a `q`-periodic `PeriodicCycle` from a `Nodup` 4-neighbor walk `L` across a
contiguous cyclic strip of `h` rows (`1 ≤ h ≤ k`) and `q - 1` columns (`c₀ + 1, ..., c₀ + q - 1`),
closing it vertically along the `B`-free column `c₀`! -/
theorem rectWalk_to_periodicCycle {k h q : ℕ} (hk : 3 ≤ k) (_hh : 1 ≤ h) (hhk : h ≤ k)
    (hq : 3 ≤ q) (startRow : Fin k) (c₀ : ℕ) (hc₀ : c₀ < q)
    {B : Fin h → Fin (q - 1) → Prop} {rL rR : Fin h} {L : List (Fin h × Fin (q - 1))}
    (hL : IsRectWalk B L (rL, ⟨0, by omega⟩) (rR, ⟨q - 2, by omega⟩)) :
    ∃ C : PeriodicCycle k q hk,
      (∀ i : Fin k, ∀ z : ℤ,
        (C.hEdge i z = true ∨ C.vEdge i z = true ∨ C.vEdge (rowUp (by omega) i) z = true) →
        ∃ r : Fin h, i.val = (startRow.val + r.val) % k) ∧
      (∀ (r : Fin h) (j : Fin (q - 1)), B r j →
        let i : Fin k := ⟨(startRow.val + r.val) % k, Nat.mod_lt _ (by omega)⟩
        let col : ℤ := ((c₀ + 1 + j.val : ℕ) : ℤ)
        C.hEdge i (col - 1) = false ∧ C.hEdge i col = false ∧
        C.vEdge (rowUp (by omega) i) col = false ∧ C.vEdge i col = false) := by
  classical
  let rowOf : Fin h → Fin k := fun r ↦ ⟨(startRow.val + r.val) % k, Nat.mod_lt _ (by omega)⟩
  have hrowOf_inj : Function.Injective rowOf := by
    intro a b hab
    have hv := congrArg Fin.val hab
    simp only [rowOf] at hv
    have ha : a.val < k := by omega
    have hb : b.val < k := by omega
    by_cases h1 : startRow.val + a.val < k <;> by_cases h2 : startRow.val + b.val < k
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
    · have hm : (startRow.val + b.val) % k = startRow.val + b.val - k := by
        have heq : startRow.val + b.val = (startRow.val + b.val - k) + k := by omega
        calc (startRow.val + b.val) % k
            = ((startRow.val + b.val - k) + k) % k := congrArg (· % k) heq
          _ = (startRow.val + b.val - k) % k := Nat.add_mod_right _ _
          _ = startRow.val + b.val - k := Nat.mod_eq_of_lt (by omega)
      rw [Nat.mod_eq_of_lt h1, hm] at hv; omega
    · have hm : (startRow.val + a.val) % k = startRow.val + a.val - k := by
        have heq : startRow.val + a.val = (startRow.val + a.val - k) + k := by omega
        calc (startRow.val + a.val) % k
            = ((startRow.val + a.val - k) + k) % k := congrArg (· % k) heq
          _ = (startRow.val + a.val - k) % k := Nat.add_mod_right _ _
          _ = startRow.val + a.val - k := Nat.mod_eq_of_lt (by omega)
      rw [hm, Nat.mod_eq_of_lt h2] at hv; omega
    · have hma : (startRow.val + a.val) % k = startRow.val + a.val - k := by
        have heq : startRow.val + a.val = (startRow.val + a.val - k) + k := by omega
        calc (startRow.val + a.val) % k
            = ((startRow.val + a.val - k) + k) % k := congrArg (· % k) heq
          _ = (startRow.val + a.val - k) % k := Nat.add_mod_right _ _
          _ = startRow.val + a.val - k := Nat.mod_eq_of_lt (by omega)
      have hmb : (startRow.val + b.val) % k = startRow.val + b.val - k := by
        have heq : startRow.val + b.val = (startRow.val + b.val - k) + k := by omega
        calc (startRow.val + b.val) % k
            = ((startRow.val + b.val - k) + k) % k := congrArg (· % k) heq
          _ = (startRow.val + b.val - k) % k := Nat.add_mod_right _ _
          _ = startRow.val + b.val - k := Nat.mod_eq_of_lt (by omega)
      rw [hma, hmb] at hv; exact Fin.ext (by omega)
  have hrowOf_succ : ∀ r : Fin h, (hr : r.val + 1 < h) →
      rowDown (by omega) (rowOf r) = rowOf ⟨r.val + 1, hr⟩ := by
    intro r hr
    apply Fin.ext
    rw [rowDown_val]
    simp only [rowOf]
    rw [Nat.mod_add_mod, add_assoc]
  -- Offset `off z := ((z - c₀) mod q).toNat ∈ [0, q)`:
  -- `off = 0` is column `c₀`, `off = 1 .. q - 1` corresponds to rectangle column `off - 1 ∈ Fin (q
  -- - 1)`!
  let off : ℤ → ℕ := fun z ↦ ((z - (c₀ : ℤ)) % (q : ℤ)).toNat
  have hoff_lt : ∀ z : ℤ, off z < q := by
    intro z
    have h1 := Int.emod_nonneg (z - (c₀ : ℤ)) (by omega : (q : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (z - (c₀ : ℤ)) (by omega : (0 : ℤ) < q)
    dsimp [off]; omega
  have hoff_per : ∀ z : ℤ, off (z + (q : ℤ)) = off z := by
    intro z; dsimp [off]
    have : z + (q : ℤ) - (c₀ : ℤ) = (z - (c₀ : ℤ)) + (q : ℤ) := by ring
    rw [this, Int.add_emod_right]
  have hoff_pred : ∀ z : ℤ,
      off (z - 1) = if off z = 0 then q - 1 else off z - 1 := by
    intro z
    have h1 := Int.emod_nonneg (z - (c₀ : ℤ)) (by omega : (q : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (z - (c₀ : ℤ)) (by omega : (0 : ℤ) < q)
    have hsub : z - 1 - (c₀ : ℤ) = (z - (c₀ : ℤ)) - 1 := by ring
    dsimp [off] at *
    rw [hsub]
    split_ifs with h0
    · have hm0 : (z - (c₀ : ℤ)) % (q : ℤ) = 0 := by omega
      have hmod : (z - (c₀ : ℤ) - 1) % (q : ℤ) = (q : ℤ) - 1 := by
        calc (z - (c₀ : ℤ) - 1) % (q : ℤ)
            = ((z - (c₀ : ℤ)) % (q : ℤ) + ((q : ℤ) - 1)) % (q : ℤ) := by
              rw [Int.sub_eq_add_neg, Int.add_emod]
              have hneg : (-1 : ℤ) % (q : ℤ) = (q : ℤ) - 1 := by
                have : (-1 : ℤ) = ((q : ℤ) - 1) + (-1) * (q : ℤ) := by ring
                rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
              rw [hneg, Int.add_emod, Int.emod_emod, ← Int.add_emod]
          _ = ((q : ℤ) - 1) % (q : ℤ) := by rw [hm0, zero_add]
          _ = (q : ℤ) - 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod]; omega
    · have hpos : 0 < (z - (c₀ : ℤ)) % (q : ℤ) := by omega
      have hmod : (z - (c₀ : ℤ) - 1) % (q : ℤ) = (z - (c₀ : ℤ)) % (q : ℤ) - 1 := by
        have hdiv := Int.emod_add_mul_ediv (z - (c₀ : ℤ)) (q : ℤ)
        have heq : z - (c₀ : ℤ) - 1 =
          ((z - (c₀ : ℤ)) % (q : ℤ) - 1) + (q : ℤ) * ((z - (c₀ : ℤ)) / (q : ℤ)) := by
          linarith
        rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hmod]; omega
  -- Define `hEdge i z` and `vEdge i z` via `off z`!
  let hEdge : Fin k → ℤ → Bool := fun i z ↦
    if hrow : ∃ r : Fin h, rowOf r = i then
      let r := Classical.choose hrow
      let o := off z
      if o = 0 then decide (r = rL)
      else if ho : o + 1 < q then
        walkEdgeUsed L (r, ⟨o - 1, by omega⟩) (r, ⟨o, by omega⟩)
      else decide (r = rR)
    else false
  let vEdge : Fin k → ℤ → Bool := fun i z ↦
    if hrow : ∃ r : Fin h, rowOf r = i then
      let r := Classical.choose hrow
      if hr1 : r.val + 1 < h then
        let o := off z
        if o = 0 then
          decide (min rL.val rR.val ≤ r.val ∧ r.val < max rL.val rR.val)
        else
          walkEdgeUsed L (r, ⟨o - 1, by have := hoff_lt z; omega⟩)
            (⟨r.val + 1, hr1⟩, ⟨o - 1, by have := hoff_lt z; omega⟩)
      else false
    else false
  -- Clean evaluation lemmas at `i = rowOf r`:
  have hchoose : ∀ r : Fin h,
      Classical.choose (⟨r, rfl⟩ : ∃ r' : Fin h, rowOf r' = rowOf r) = r :=
    fun r ↦ hrowOf_inj (Classical.choose_spec (⟨r, rfl⟩ : ∃ r' : Fin h, rowOf r' = rowOf r))
  have hh_row : ∀ (r : Fin h) (z : ℤ),
      hEdge (rowOf r) z =
        let o := off z
        if o = 0 then decide (r = rL)
        else if ho : o + 1 < q then
          walkEdgeUsed L (r, ⟨o - 1, by omega⟩) (r, ⟨o, by omega⟩)
        else decide (r = rR) := by
    intro r z
    dsimp [hEdge]
    have hex : ∃ r' : Fin h, rowOf r' = rowOf r := ⟨r, rfl⟩
    simp only [hex, ↓reduceDIte, hchoose r]
  have hv_row : ∀ (r : Fin h) (z : ℤ),
      vEdge (rowOf r) z =
        if hr1 : r.val + 1 < h then
          let o := off z
          if o = 0 then decide (min rL.val rR.val ≤ r.val ∧ r.val < max rL.val rR.val)
          else walkEdgeUsed L (r, ⟨o - 1, by have := hoff_lt z; omega⟩)
            (⟨r.val + 1, hr1⟩, ⟨o - 1, by have := hoff_lt z; omega⟩)
        else false := by
    intro r z
    dsimp [vEdge]
    have hex : ∃ r' : Fin h, rowOf r' = rowOf r := ⟨r, rfl⟩
    simp only [hex, ↓reduceDIte, hchoose r]
  -- Helper: if `i` is not in the image of `rowOf`, `hEdge i z = false` and `vEdge i z = false`
  -- AND `vEdge (rowUp i) z = false`!
  have hnot_img_vUp : ∀ (i : Fin k) (z : ℤ), (¬ ∃ r : Fin h, rowOf r = i) →
      vEdge (rowUp (by omega) i) z = false := by
    intro i z hno
    dsimp [vEdge]
    by_cases hrow : ∃ r : Fin h, rowOf r = rowUp (by omega) i
    · simp only [hrow, ↓reduceDIte]
      by_cases hr1 : (Classical.choose hrow).val + 1 < h
      · exfalso
        let r := Classical.choose hrow
        have hre : rowOf r = rowUp (by omega) i := Classical.choose_spec hrow
        have hdown := congrArg (rowDown (by omega)) hre
        rw [rowDown_rowUp, hrowOf_succ r hr1] at hdown
        exact hno ⟨⟨r.val + 1, hr1⟩, hdown⟩
      · simp only [hr1, ↓reduceDIte]
    · simp only [hrow, ↓reduceDIte]
  -- Helper: at `i = rowOf r`, what is `vEdge (rowUp i) z`?
  have hvUp_row : ∀ (r : Fin h) (z : ℤ),
      vEdge (rowUp (by omega) (rowOf r)) z =
        if hr0 : 0 < r.val then
          let o := off z
          if o = 0 then decide (min rL.val rR.val ≤ r.val - 1 ∧ r.val - 1 < max rL.val rR.val)
          else walkEdgeUsed L (⟨r.val - 1, by omega⟩, ⟨o - 1, by have := hoff_lt z; omega⟩)
            (r, ⟨o - 1, by have := hoff_lt z; omega⟩)
        else false := by
    intro r z
    by_cases hr0 : 0 < r.val
    · have hup : rowUp (by omega) (rowOf r) = rowOf ⟨r.val - 1, by omega⟩ := by
        have h1 := hrowOf_succ ⟨r.val - 1, by omega⟩ (by dsimp; omega)
        have hfin : (⟨(⟨r.val - 1, by omega⟩ : Fin h).val + 1, by dsimp; omega⟩ : Fin h) = r :=
          Fin.ext (by dsimp; omega)
        rw [hfin] at h1
        have h2 := congrArg (rowUp (by omega)) h1.symm
        rwa [rowUp_rowDown] at h2
      have hr1 : (⟨r.val - 1, by omega⟩ : Fin h).val + 1 < h := by dsimp; omega
      rw [hup, hv_row]
      simp only [hr0, hr1, ↓reduceDIte]
      split_ifs with ho
      · rfl
      · congr 1
        exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
    · simp only [hr0, ↓reduceDIte]
      dsimp [vEdge]
      by_cases hrow : ∃ r' : Fin h, rowOf r' = rowUp (by omega) (rowOf r)
      · simp only [hrow, ↓reduceDIte]
        by_cases hr1 : (Classical.choose hrow).val + 1 < h
        · exfalso
          let r' := Classical.choose hrow
          have hre : rowOf r' = rowUp (by omega) (rowOf r) := Classical.choose_spec hrow
          have hdown := congrArg (rowDown (by omega)) hre
          rw [rowDown_rowUp, hrowOf_succ r' hr1] at hdown
          have := congrArg Fin.val (hrowOf_inj hdown)
          dsimp at this; omega
        · simp only [hr1, ↓reduceDIte]
      · simp only [hrow, ↓reduceDIte]
  -- Offset-specialized evaluation helpers (avoid dependent-motive rewrites on `off z`):
  have hh_row_zero : ∀ (r : Fin h) {z : ℤ}, off z = 0 → hEdge (rowOf r) z = decide (r = rL) := by
    intro r z hz; rw [hh_row]; dsimp only; simp only [hz, ↓reduceIte]
  have hh_row_last : ∀ (r : Fin h) {z : ℤ}, off z = q - 1 →
      hEdge (rowOf r) z = decide (r = rR) := by
    intro r z hz
    rw [hh_row]; dsimp only
    have h0 : off z ≠ 0 := by omega
    have hlt : ¬ off z + 1 < q := by omega
    simp only [h0, ↓reduceIte, hlt, ↓reduceDIte]
  have hh_row_mid : ∀ (r : Fin h) {z : ℤ} {m : ℕ}, off z = m → (hm0 : m ≠ 0) → (hmq : m + 1 < q) →
      hEdge (rowOf r) z =
        walkEdgeUsed L (r, ⟨m - 1, by omega⟩) (r, ⟨m, by omega⟩) := by
    intro r z m hz hm0 hmq
    rw [hh_row]; dsimp only
    have h0 : off z ≠ 0 := by omega
    have hlt : off z + 1 < q := by omega
    simp only [h0, ↓reduceIte, hlt, ↓reduceDIte]
    congr 1 <;> exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  have hv_row_zero : ∀ (r : Fin h) {z : ℤ}, off z = 0 →
      vEdge (rowOf r) z =
        if r.val + 1 < h then
          decide (min rL.val rR.val ≤ r.val ∧ r.val < max rL.val rR.val)
        else false := by
    intro r z hz; rw [hv_row]; split_ifs with hr1 <;> simp [hz]
  have hv_row_pos : ∀ (r : Fin h) {z : ℤ} {m : ℕ}, off z = m → (hm0 : 0 < m) → (hmq : m < q) →
      vEdge (rowOf r) z =
        if hr1 : r.val + 1 < h then
          walkEdgeUsed L (r, ⟨m - 1, by omega⟩) (⟨r.val + 1, hr1⟩, ⟨m - 1, by omega⟩)
        else false := by
    intro r z m hz hm0 hmq
    rw [hv_row]
    by_cases hr1 : r.val + 1 < h
    · simp only [hr1, ↓reduceDIte]
      have h0 : off z ≠ 0 := by omega
      simp only [h0, ↓reduceIte]
      congr 1 <;> exact Prod.ext rfl (Fin.ext (by dsimp; omega))
    · simp only [hr1, ↓reduceDIte]
  have hvUp_row_zero : ∀ (r : Fin h) {z : ℤ}, off z = 0 →
      vEdge (rowUp (by omega) (rowOf r)) z =
        if 0 < r.val then
          decide (min rL.val rR.val ≤ r.val - 1 ∧ r.val - 1 < max rL.val rR.val)
        else false := by
    intro r z hz; rw [hvUp_row]; split_ifs with hr0 <;> simp [hz]
  have hvUp_row_pos : ∀ (r : Fin h) {z : ℤ} {m : ℕ}, off z = m → (hm0 : 0 < m) → (hmq : m < q) →
      vEdge (rowUp (by omega) (rowOf r)) z =
        if hr0 : 0 < r.val then
          walkEdgeUsed L (⟨r.val - 1, by omega⟩, ⟨m - 1, by omega⟩) (r, ⟨m - 1, by omega⟩)
        else false := by
    intro r z m hz hm0 hmq
    rw [hvUp_row]
    by_cases hr0 : 0 < r.val
    · simp only [hr0, ↓reduceDIte]
      have h0 : off z ≠ 0 := by omega
      simp only [h0, ↓reduceIte]
      congr 1 <;> exact Prod.ext rfl (Fin.ext (by dsimp; omega))
    · simp only [hr0, ↓reduceDIte]
  -- Verify `even_deg` at EVERY `(i, z)`!
  have heven : ∀ i z,
      xor (xor (hEdge i (z - 1)) (hEdge i z))
          (xor (vEdge (rowUp (by omega) i) z) (vEdge i z)) = false := by
    intro i z
    by_cases hrow : ∃ r : Fin h, rowOf r = i
    · obtain ⟨r, rfl⟩ := hrow
      have ho_lt := hoff_lt z
      by_cases ho0 : off z = 0
      · -- Column `c₀` (`off z = 0`, `off (z - 1) = q - 1`):
        have hpred : off (z - 1) = q - 1 := by rw [hoff_pred z, ho0]; rfl
        rw [hh_row_last r hpred, hh_row_zero r ho0, hvUp_row_zero r ho0, hv_row_zero r ho0]
        have heqL : (r = rL) ↔ r.val = rL.val := ⟨congrArg Fin.val, Fin.ext⟩
        have heqR : (r = rR) ↔ r.val = rR.val := ⟨congrArg Fin.val, Fin.ext⟩
        have hvU_eq : (if 0 < r.val then
            decide (min rL.val rR.val ≤ r.val - 1 ∧ r.val - 1 < max rL.val rR.val) else false) =
            decide (0 < r.val ∧ min rL.val rR.val ≤ r.val - 1 ∧ r.val - 1 < max rL.val rR.val) := by
          by_cases hr0 : 0 < r.val <;> simp [hr0]
        have hvD_eq : (if r.val + 1 < h then
            decide (min rL.val rR.val ≤ r.val ∧ r.val < max rL.val rR.val) else false) =
            decide (min rL.val rR.val ≤ r.val ∧ r.val < max rL.val rR.val) := by
          by_cases hr1 : r.val + 1 < h
          · simp [hr1]
          · simp only [hr1, ↓reduceIte, Bool.false_eq, decide_eq_false_iff_not]
            have := rL.isLt; have := rR.isLt; omega
        rw [hvU_eq, hvD_eq]
        simp only [heqL, heqR]
        have hcol0_xor : ∀ a b c : ℕ,
            xor (xor (decide (c = b)) (decide (c = a)))
              (xor (decide (0 < c ∧ min a b ≤ c - 1 ∧ c - 1 < max a b))
                (decide (min a b ≤ c ∧ c < max a b))) = false := by
          have hord : ∀ lo hi c : ℕ, lo ≤ hi →
              xor (xor (decide (c = hi)) (decide (c = lo)))
                (xor (decide (0 < c ∧ lo ≤ c - 1 ∧ c - 1 < hi))
                  (decide (lo ≤ c ∧ c < hi))) = false := by
            intro lo hi c hle
            rcases lt_trichotomy c lo with hlt | rfl | hgt
            · have h1 : c ≠ hi := by omega
              have h2 : c ≠ lo := by omega
              have h3 : ¬ (0 < c ∧ lo ≤ c - 1 ∧ c - 1 < hi) := by omega
              have h4 : ¬ (lo ≤ c ∧ c < hi) := by omega
              rw [decide_eq_false_iff_not.2 h1, decide_eq_false_iff_not.2 h2,
                decide_eq_false_iff_not.2 h3, decide_eq_false_iff_not.2 h4]; rfl
            · rcases eq_or_lt_of_le hle with rfl | hlt
              · have h3 : ¬ (0 < c ∧ c ≤ c - 1 ∧ c - 1 < c) := by omega
                have h4 : ¬ (c ≤ c ∧ c < c) := by omega
                rw [decide_eq_true_iff.2 rfl, decide_eq_false_iff_not.2 h3,
                  decide_eq_false_iff_not.2 h4]; rfl
              · have h1 : c ≠ hi := by omega
                have h3 : ¬ (0 < c ∧ c ≤ c - 1 ∧ c - 1 < hi) := by omega
                have h4 : c ≤ c ∧ c < hi := ⟨le_rfl, hlt⟩
                rw [decide_eq_false_iff_not.2 h1, decide_eq_true_iff.2 rfl,
                  decide_eq_false_iff_not.2 h3, decide_eq_true_iff.2 h4]; rfl
            · rcases lt_trichotomy c hi with hlt | rfl | hgt2
              · have h1 : c ≠ hi := by omega
                have h2 : c ≠ lo := by omega
                have h3 : 0 < c ∧ lo ≤ c - 1 ∧ c - 1 < hi := by omega
                have h4 : lo ≤ c ∧ c < hi := by omega
                rw [decide_eq_false_iff_not.2 h1, decide_eq_false_iff_not.2 h2,
                  decide_eq_true_iff.2 h3, decide_eq_true_iff.2 h4]; rfl
              · have h2 : c ≠ lo := by omega
                have h3 : 0 < c ∧ lo ≤ c - 1 ∧ c - 1 < c := by omega
                have h4 : ¬ (lo ≤ c ∧ c < c) := by omega
                rw [decide_eq_true_iff.2 rfl, decide_eq_false_iff_not.2 h2,
                  decide_eq_true_iff.2 h3, decide_eq_false_iff_not.2 h4]; rfl
              · have h1 : c ≠ hi := by omega
                have h2 : c ≠ lo := by omega
                have h3 : ¬ (0 < c ∧ lo ≤ c - 1 ∧ c - 1 < hi) := by omega
                have h4 : ¬ (lo ≤ c ∧ c < hi) := by omega
                rw [decide_eq_false_iff_not.2 h1, decide_eq_false_iff_not.2 h2,
                  decide_eq_false_iff_not.2 h3, decide_eq_false_iff_not.2 h4]; rfl
          intro a b c
          by_cases hab : a ≤ b
          · simp only [min_eq_left hab, max_eq_right hab]
            exact hord a b c hab
          · have hba : b ≤ a := Nat.le_of_not_le hab
            simp only [min_eq_right hba, max_eq_left hba]
            rw [Bool.xor_comm (decide (c = b)) (decide (c = a))]
            exact hord b a c hba
        exact hcol0_xor rL.val rR.val r.val
      · -- Rectangle column `c = off z - 1 ∈ Fin (q - 1)`: use `fold_xor_walkEdgeUsed`!
        let m := off z
        have hm0 : 0 < m := by omega
        have hmq : m < q := ho_lt
        have hpred : off (z - 1) = m - 1 := by rw [hoff_pred z]; simp [ho0, m]
        let u : Fin h × Fin (q - 1) := (r, ⟨m - 1, by omega⟩)
        have hfold := fold_xor_walkEdgeUsed hL.1 hL.2.1 hL.2.2.1 u
        -- Every neighbor `v` with `walkEdgeUsed L u v = true` satisfies `RectAdj u v`!
        have honly4 : ∀ v : Fin h × Fin (q - 1), walkEdgeUsed L u v = true → RectAdj u v := by
          intro v hv
          simp only [walkEdgeUsed, decide_eq_true_eq] at hv
          rcases hv with h1 | h2
          · exact walkEdges_adj hL.2.2.2.2 h1
          · have hba := walkEdges_adj hL.2.2.2.2 h2
            rcases hba with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
            · exact Or.inl ⟨hr.symm, Or.inr hc⟩
            · exact Or.inl ⟨hr.symm, Or.inl hc⟩
            · exact Or.inr ⟨hc.symm, Or.inr hr⟩
            · exact Or.inr ⟨hc.symm, Or.inl hr⟩
        -- The 4 cardinal neighbors of `u` in `Fin h × Fin (q - 1)` give the exact 4 edge terms!
        let fL : Bool := if hc : 0 < u.2.val then
          walkEdgeUsed L u (r, ⟨u.2.val - 1, by omega⟩) else false
        let fR : Bool := if hc : u.2.val + 1 < q - 1 then
          walkEdgeUsed L u (r, ⟨u.2.val + 1, hc⟩) else false
        let fU : Bool := if hr : 0 < r.val then
          walkEdgeUsed L u (⟨r.val - 1, by omega⟩, u.2) else false
        let fD : Bool := if hr : r.val + 1 < h then
          walkEdgeUsed L u (⟨r.val + 1, hr⟩, u.2) else false
        have hfold4 : (Finset.univ : Finset (Fin h × Fin (q - 1))).fold xor false
            (fun v ↦ walkEdgeUsed L u v) = xor (xor fL fR) (xor fU fD) := by
          let N4 : Finset (Fin h × Fin (q - 1)) :=
            (if hc : 0 < u.2.val then {(r, ⟨u.2.val - 1, by omega⟩)} else ∅) ∪
            (if hc : u.2.val + 1 < q - 1 then {(r, ⟨u.2.val + 1, hc⟩)} else ∅) ∪
            (if hr : 0 < r.val then {(⟨r.val - 1, by omega⟩, u.2)} else ∅) ∪
            (if hr : r.val + 1 < h then {(⟨r.val + 1, hr⟩, u.2)} else ∅)
          have hrest : ∀ v ∉ N4, walkEdgeUsed L u v = false := by
            intro v hv
            cases hvu : walkEdgeUsed L u v
            · rfl
            · exfalso; apply hv
              have hu2 := u.2.isLt; have hv2 := v.2.isLt; have hr_lt := r.isLt; have hv1 := v.1.isLt
              rcases honly4 v hvu with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
              · have hlt : u.2.val + 1 < q - 1 := by omega
                have : v = (r, ⟨u.2.val + 1, hlt⟩) := Prod.ext hr.symm (Fin.ext (by dsimp; omega))
                simp only [N4, Finset.mem_union]
                left; left; right; simp only [hlt, ↓reduceDIte, Finset.mem_singleton]; exact this
              · have hpos : 0 < u.2.val := by omega
                have : v = (r, ⟨u.2.val - 1, by omega⟩) :=
                  Prod.ext hr.symm (Fin.ext (by dsimp; omega))
                simp only [N4, Finset.mem_union]
                left; left; left; simp only [hpos, ↓reduceDIte, Finset.mem_singleton]; exact this
              · dsimp only [u] at hr
                have hlt : r.val + 1 < h := by omega
                have : v = (⟨r.val + 1, hlt⟩, u.2) := Prod.ext (Fin.ext (by dsimp; omega)) hc.symm
                simp only [N4, Finset.mem_union]
                right; simp only [hlt, ↓reduceDIte, Finset.mem_singleton]; exact this
              · dsimp only [u] at hr
                have hpos : 0 < r.val := by omega
                have : v = (⟨r.val - 1, by omega⟩, u.2) :=
                  Prod.ext (Fin.ext (by dsimp; omega)) hc.symm
                simp only [N4, Finset.mem_union]
                left; right; simp only [hpos, ↓reduceDIte, Finset.mem_singleton]; exact this
          have hsub_fold : (Finset.univ : Finset _).fold xor false (fun v ↦ walkEdgeUsed L u v) =
              N4.fold xor false (fun v ↦ walkEdgeUsed L u v) := by
            have huniv : (Finset.univ : Finset _) = N4 ∪ (Finset.univ \ N4) := by
              ext v; simp
            rw [huniv, fold_xor_disj_union _ _ Finset.disjoint_sdiff]
            have h0 : (Finset.univ \ N4).fold xor false (fun v ↦ walkEdgeUsed L u v) = false :=
              fold_xor_eq_false _ _ fun v hv ↦ hrest v (Finset.mem_sdiff.1 hv).2
            rw [h0, Bool.xor_false]
          rw [hsub_fold]
          have hd1 : Disjoint
              (if hc : 0 < u.2.val then
                  ({(r, ⟨u.2.val - 1, by omega⟩)} : Finset (Fin h × Fin (q - 1)))
                else ∅)
              (if hc : u.2.val + 1 < q - 1 then {(r, ⟨u.2.val + 1, hc⟩)} else ∅) := by
            rw [Finset.disjoint_left]; intro v h1 h2
            split_ifs at h1 h2
            · rw [Finset.mem_singleton] at h1 h2; subst h1
              have := congrArg (fun p : Fin h × Fin (q - 1) ↦ p.2.val) h2; dsimp at this; omega
            all_goals simp at h1 h2
          have hd2 : Disjoint
              ((if hc : 0 < u.2.val then
                  ({(r, ⟨u.2.val - 1, by omega⟩)} : Finset (Fin h × Fin (q - 1)))
                else ∅) ∪
               (if hc : u.2.val + 1 < q - 1 then {(r, ⟨u.2.val + 1, hc⟩)} else ∅))
              (if hr : 0 < r.val then {(⟨r.val - 1, by omega⟩, u.2)} else ∅) := by
            refine Finset.disjoint_union_left.2 ⟨?_, ?_⟩
            · rw [Finset.disjoint_left]; intro v h1 h2
              split_ifs at h1 h2
              · rw [Finset.mem_singleton] at h1 h2; subst h1
                have := congrArg (fun p : Fin h × Fin (q - 1) ↦ p.1.val) h2; dsimp at this; omega
              all_goals simp at h1 h2
            · rw [Finset.disjoint_left]; intro v h1 h2
              split_ifs at h1 h2
              · rw [Finset.mem_singleton] at h1 h2; subst h1
                have := congrArg (fun p : Fin h × Fin (q - 1) ↦ p.1.val) h2; dsimp at this; omega
              all_goals simp at h1 h2
          have hd3 : Disjoint
              (((if hc : 0 < u.2.val then
                    ({(r, ⟨u.2.val - 1, by omega⟩)} : Finset (Fin h × Fin (q - 1)))
                  else ∅) ∪
                (if hc : u.2.val + 1 < q - 1 then {(r, ⟨u.2.val + 1, hc⟩)} else ∅)) ∪
               (if hr : 0 < r.val then {(⟨r.val - 1, by omega⟩, u.2)} else ∅))
              (if hr : r.val + 1 < h then {(⟨r.val + 1, hr⟩, u.2)} else ∅) := by
            refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨?_, ?_⟩, ?_⟩
            · rw [Finset.disjoint_left]; intro v h1 h2
              split_ifs at h1 h2
              · rw [Finset.mem_singleton] at h1 h2; subst h1
                have := congrArg (fun p : Fin h × Fin (q - 1) ↦ p.1.val) h2; dsimp at this; omega
              all_goals simp at h1 h2
            · rw [Finset.disjoint_left]; intro v h1 h2
              split_ifs at h1 h2
              · rw [Finset.mem_singleton] at h1 h2; subst h1
                have := congrArg (fun p : Fin h × Fin (q - 1) ↦ p.1.val) h2; dsimp at this; omega
              all_goals simp at h1 h2
            · rw [Finset.disjoint_left]; intro v h1 h2
              split_ifs at h1 h2
              · rw [Finset.mem_singleton] at h1 h2; subst h1
                have := congrArg (fun p : Fin h × Fin (q - 1) ↦ p.1.val) h2; dsimp at this; omega
              all_goals simp at h1 h2
          simp only [N4]
          rw [fold_xor_disj_union _ _ hd3, fold_xor_disj_union _ _ hd2,
            fold_xor_disj_union _ _ hd1]
          have hsf : ∀ (P : Prop) [Decidable P] (a : P → Fin h × Fin (q - 1)),
              (if h : P then ({a h} : Finset _) else ∅).fold xor false
                  (fun v ↦ walkEdgeUsed L u v) =
                if h : P then walkEdgeUsed L u (a h) else false := by
            intro P _ a; split_ifs <;> simp
          rw [hsf, hsf, hsf, hsf]
          simp only [fL, fR, fU, fD, Bool.xor_assoc]
        rw [hfold4] at hfold
        have heq_hL : hEdge (rowOf r) (z - 1) = xor fL (decide (u = (rL, ⟨0, by omega⟩))) := by
          dsimp only [fL, u]
          by_cases h1 : m - 1 = 0
          · rw [hh_row_zero r (by omega)]
            have hnot : ¬ (0 < m - 1) := by omega
            simp only [hnot, ↓reduceDIte, Bool.false_xor]
            have : ((r, (⟨m - 1, by omega⟩ : Fin (q - 1))) = (rL, ⟨0, by omega⟩)) ↔ r = rL := by
              simp [Prod.mk.injEq, Fin.ext_iff, h1]
            simp [this]
          · rw [hh_row_mid r hpred h1 (by omega)]
            have hpos : 0 < m - 1 := by omega
            have hne : (r, (⟨m - 1, by omega⟩ : Fin (q - 1))) ≠ (rL, ⟨0, by omega⟩) := by
              intro heq; have :=
                congrArg (fun p : Fin h × Fin (q - 1) ↦ p.2.val) heq; dsimp at this; omega
            simp only [hpos, hne, ↓reduceDIte, decide_false, Bool.xor_false]
            rw [walkEdgeUsed_symm]
        have heq_hR : hEdge (rowOf r) z = xor fR (decide (u = (rR, ⟨q - 2, by omega⟩))) := by
          dsimp only [fR, u]
          by_cases hlast : m + 1 < q
          · rw [hh_row_mid r rfl (by omega) hlast]
            have hlt2 : m - 1 + 1 < q - 1 := by omega
            have hne : (r, (⟨m - 1, by omega⟩ : Fin (q - 1))) ≠ (rR, ⟨q - 2, by omega⟩) := by
              intro heq; have :=
                congrArg (fun p : Fin h × Fin (q - 1) ↦ p.2.val) heq; dsimp at this; omega
            simp only [hlt2, hne, ↓reduceDIte, decide_false, Bool.xor_false]
            congr 2; exact Fin.ext (by dsimp; omega)
          · rw [hh_row_last r (by omega)]
            have hnot : ¬ (m - 1 + 1 < q - 1) := by omega
            have hval : m - 1 = q - 2 := by omega
            simp only [hnot, ↓reduceDIte, Bool.false_xor]
            have : ((r, (⟨m - 1, by omega⟩ : Fin (q - 1))) = (rR, ⟨q - 2, by omega⟩)) ↔
              r = rR := by
              simp [Prod.mk.injEq, Fin.ext_iff, hval]
            simp [this]
        have heq_vU : vEdge (rowUp (by omega) (rowOf r)) z = fU := by
          rw [hvUp_row_pos r rfl hm0 hmq]
          dsimp only [fU, u]
          split_ifs with hr0
          · rw [walkEdgeUsed_symm]
          · rfl
        have heq_vD : vEdge (rowOf r) z = fD := by
          rw [hv_row_pos r rfl hm0 hmq]
        rw [heq_hL, heq_hR, heq_vU, heq_vD]
        have hbx : ∀ a b c d e f : Bool,
            xor (xor a b) (xor c d) = xor e f →
            xor (xor (xor a e) (xor b f)) (xor c d) = false := by decide
        exact hbx fL fR fU fD _ _ hfold
    · simp only [hEdge, vEdge, hrow, ↓reduceDIte, hnot_img_vUp i z hrow]; rfl
  -- Verify `odd_cut` at column `0` by showing cut `c₀` is `true` and shifting to `0`!
  have hcut_c0 : (Finset.univ : Finset (Fin k)).fold xor false (fun i ↦ hEdge i (c₀ : ℤ)) =
    true := by
    have hoff0 : off (c₀ : ℤ) = 0 := by simp [off]
    have hfn : (fun i : Fin k ↦ hEdge i (c₀ : ℤ)) = fun i ↦ decide (i = rowOf rL) := by
      ext i
      by_cases hrow : ∃ r : Fin h, rowOf r = i
      · obtain ⟨r, rfl⟩ := hrow
        rw [hh_row_zero r hoff0]
        simp [hrowOf_inj.eq_iff]
      · have hne : i ≠ rowOf rL := fun h ↦ hrow ⟨rL, h.symm⟩
        simp [hEdge, hrow, hne]
    rw [hfn, fold_xor_decide_eq (rowOf rL)]
  -- Shift cut parity from `c₀` down to `0` using `heven`!
  have hcut_step : ∀ z : ℤ,
      (Finset.univ : Finset (Fin k)).fold xor false (fun i ↦ hEdge i z) =
      (Finset.univ : Finset (Fin k)).fold xor false (fun i ↦ hEdge i (z - 1)) := by
    intro z
    have hv : (Finset.univ : Finset (Fin k)).fold xor false
        (fun i ↦ xor (vEdge (rowUp (by omega) i) z) (vEdge i z)) = false := by
      rw [fold_xor_xor]
      have hsh := fold_xor_fin_rowDown (by omega : 0 < k) (fun i ↦ vEdge (rowUp (by omega) i) z)
      rw [← hsh]
      have hfn : (fun i : Fin k ↦ vEdge (rowUp (by omega) (rowDown (by omega) i)) z) =
          (fun i : Fin k ↦ vEdge i z) := funext fun i ↦ by rw [rowUp_rowDown]
      rw [hfn, Bool.xor_self]
    have hdeg : (Finset.univ : Finset (Fin k)).fold xor false
        (fun i ↦ xor (hEdge i (z - 1)) (hEdge i z)) = false := by
      have hfn : (fun i : Fin k ↦ xor (hEdge i (z - 1)) (hEdge i z)) =
          (fun i : Fin k ↦ xor (vEdge (rowUp (by omega) i) z) (vEdge i z)) := by
        ext i
        exact (by decide : ∀ a b c d : Bool,
          xor (xor a b) (xor c d) = false → xor a b = xor c d) _ _ _ _ (heven i z)
      rw [hfn, hv]
    rw [fold_xor_xor] at hdeg
    exact (by decide : ∀ a b : Bool, xor a b = false → b = a) _ _ hdeg
  have hcut0 : (Finset.univ : Finset (Fin k)).fold xor false (fun i ↦ hEdge i 0) = true := by
    have hback : ∀ n : ℕ,
        (Finset.univ : Finset (Fin k)).fold xor false (fun i ↦ hEdge i (n : ℤ)) =
        (Finset.univ : Finset (Fin k)).fold xor false (fun i ↦ hEdge i 0) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have := hcut_step ((n + 1 : ℕ) : ℤ)
        have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
        rw [hsub] at this
        exact this.trans ih
    rw [← hback c₀, hcut_c0]
  let C : PeriodicCycle k q hk :=
    { hq := by omega
      hEdge := hEdge
      vEdge := vEdge
      hEdge_periodic := fun i z ↦ by
        by_cases hrow : ∃ r : Fin h, rowOf r = i
        · obtain ⟨r, rfl⟩ := hrow
          have hlt := hoff_lt z
          by_cases h0 : off z = 0
          · rw [hh_row_zero r (by rw [hoff_per, h0]), hh_row_zero r h0]
          · by_cases h1 : off z + 1 < q
            · rw [hh_row_mid r (hoff_per z) h0 h1, hh_row_mid r rfl h0 h1]
            · rw [hh_row_last r (by rw [hoff_per]; omega), hh_row_last r (by omega)]
        · simp only [hEdge, hrow, ↓reduceDIte]
      vEdge_periodic := fun i z ↦ by
        by_cases hrow : ∃ r : Fin h, rowOf r = i
        · obtain ⟨r, rfl⟩ := hrow
          have hlt := hoff_lt z
          by_cases h0 : off z = 0
          · rw [hv_row_zero r (by rw [hoff_per, h0]), hv_row_zero r h0]
          · rw [hv_row_pos r (hoff_per z) (by omega) hlt, hv_row_pos r rfl (by omega) hlt]
        · simp only [vEdge, hrow, ↓reduceDIte]
      even_deg := heven
      odd_cut := hcut0 }
  refine ⟨C, ?_, ?_⟩
  · -- Support only in `rowOf` image!
    intro i z hact
    by_contra hno
    push Not at hno
    have hno' : ¬ ∃ r : Fin h, rowOf r = i := fun ⟨r, hr⟩ ↦ hno r (congrArg Fin.val hr.symm)
    have h1 : C.hEdge i z = false := by simp only [C, hEdge, hno', ↓reduceDIte]
    have h2 : C.vEdge i z = false := by simp only [C, vEdge, hno', ↓reduceDIte]
    have h3 : C.vEdge (rowUp (by omega) i) z = false := hnot_img_vUp i z hno'
    rcases hact with h | h | h
    · exact Bool.false_ne_true (h1.symm.trans h)
    · exact Bool.false_ne_true (h2.symm.trans h)
    · exact Bool.false_ne_true (h3.symm.trans h)
  · -- Avoids every blocked `(r, j)`!
    intro r j hB
    have hnotL : (r, j) ∉ L := fun hm ↦ hL.2.2.2.1 (r, j) hm hB
    have hcol_off : off ((c₀ + 1 + j.val : ℕ) : ℤ) = j.val + 1 := by
      dsimp [off]
      have h1 : (c₀ : ℤ) + 1 + (j.val : ℤ) - (c₀ : ℤ) = (j.val : ℤ) + 1 := by ring
      rw [h1, Int.emod_eq_of_lt (by omega) (by have := j.isLt; omega)]
      omega
    have hpred_off : off (((c₀ + 1 + j.val : ℕ) : ℤ) - 1) = j.val := by
      rw [hoff_pred, hcol_off]
      simp
    have hnot_used : ∀ v : Fin h × Fin (q - 1), walkEdgeUsed L (r, j) v = false := by
      intro v
      simp only [walkEdgeUsed, decide_eq_false_iff_not, not_or]
      exact ⟨fun h ↦ hnotL (walkEdges_mem_imp h).1, fun h ↦ hnotL (walkEdges_mem_imp h).2⟩
    have hnot_used' : ∀ v : Fin h × Fin (q - 1), walkEdgeUsed L v (r, j) = false := fun v ↦ by
      rw [walkEdgeUsed_symm]; exact hnot_used v
    have hne_start : (r, j) ≠ (rL, ⟨0, by omega⟩) := fun heq ↦
      hnotL (heq ▸ List.mem_of_head? hL.2.1)
    have hne_end : (r, j) ≠ (rR, ⟨q - 2, by omega⟩) := fun heq ↦
      hnotL (heq ▸ List.mem_of_getLast? hL.2.2.1)
    dsimp only [C]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hj0 : j.val = 0
      · rw [hh_row_zero r (by omega)]
        simp only [decide_eq_false_iff_not]
        intro hreq; exact hne_start (Prod.ext hreq (Fin.ext hj0))
      · rw [hh_row_mid r hpred_off hj0 (by have := j.isLt; omega)]
        exact hnot_used' (r, ⟨j.val - 1, by omega⟩)
    · by_cases hlt : j.val + 1 + 1 < q
      · rw [hh_row_mid r hcol_off (by omega) hlt]
        have heq1 : (⟨j.val + 1 - 1, by omega⟩ : Fin (q - 1)) = j := Fin.ext rfl
        rw [heq1]
        exact hnot_used (r, ⟨j.val + 1, by omega⟩)
      · rw [hh_row_last r (by have := j.isLt; omega)]
        simp only [decide_eq_false_iff_not]
        intro hreq; exact hne_end (Prod.ext hreq (Fin.ext (by dsimp; have := j.isLt; omega)))
    · rw [hvUp_row_pos r hcol_off (by omega) (by have := j.isLt; omega)]
      split_ifs with hr0
      · have heq1 : (⟨j.val + 1 - 1, by omega⟩ : Fin (q - 1)) = j := Fin.ext rfl
        rw [heq1]
        exact hnot_used' (⟨r.val - 1, by omega⟩, j)
      · rfl
    · rw [hv_row_pos r hcol_off (by omega) (by have := j.isLt; omega)]
      split_ifs with hr1
      · have heq1 : (⟨j.val + 1 - 1, by omega⟩ : Fin (q - 1)) = j := Fin.ext rfl
        rw [heq1]
        exact hnot_used (⟨r.val + 1, hr1⟩, j)
      · rfl

/-- In-end twisting built from a `Nodup` 4-neighbor walk `L` in `Fin k × Fin (j₂ - j₁ + 1)`
between two columns `j₁ < j₂` (`0 < j₁ < j₂ < totalLen - 1`) in the SAME end (left or right):
- Edges of `L` (mapped to column `j₁ + c`) are included symmetrically (`(u, v)` and `(v, u)`).
- Column `j₁` is capped by `prefixXor (fun i ↦ decide (i = rL))` (twisting `colCapEdge j₁`).
- Column `j₂` is capped by `prefixXor (fun i ↦ decide (i = rR))` (twisting `colCapEdge j₂`). -/
def inEndWalkTwisting {k Llen : ℕ} (_hk : 3 ≤ k) (j₁ j₂ : Fin Llen) (hj : j₁.val < j₂.val)
    (rL rR : Fin k) (walk : List (Fin k × Fin (j₂.val - j₁.val + 1))) :
    Finset (GridPos k Llen × GridPos k Llen) :=
  let walkE : Finset (GridPos k Llen × GridPos k Llen) :=
    Finset.univ.filter fun e ↦
      (cylGrid k Llen).Adj e.1 e.2 ∧
      ∃ (h1 : j₁.val ≤ e.1.col.val ∧ e.1.col.val ≤ j₂.val)
        (h2 : j₁.val ≤ e.2.col.val ∧ e.2.col.val ≤ j₂.val),
        walkEdgeUsed walk
          (e.1.row, ⟨e.1.col.val - j₁.val, by omega⟩)
          (e.2.row, ⟨e.2.col.val - j₁.val, by omega⟩) = true
  let capCol : Fin Llen → Fin k → Finset (GridPos k Llen × GridPos k Llen) := fun j r₀ ↦
    let d : Fin k → Bool := fun i ↦ decide (i = r₀)
    Finset.univ.filter fun e ↦
      (cylGrid k Llen).Adj e.1 e.2 ∧ e.1.col = j ∧ e.2.col = j ∧
      ((e.1.row.val + 1 = e.2.row.val ∧ prefixXor d e.1.row.val = true) ∨
       (e.2.row.val + 1 = e.1.row.val ∧ prefixXor d e.2.row.val = true) ∨
       (e.1.row.val + 1 = k ∧ e.2.row.val = 0))
  symmDiff walkE (symmDiff (capCol j₁ rL) (capCol j₂ rR))

/-- **In-End Path-to-Twisting Lemma**:
Given `j₁ < j₂` both strictly inside the left end (`0 < j₁ < j₂ < fLen`) OR both strictly inside
the right end (`fLen + intLen ≤ j₁ < j₂ < totalLen - 1`), and a `Nodup` 4-neighbor walk `walk`
from `(rL, 0)` to `(rR, j₂ - j₁)` avoiding `B`, if columns `j₁` and `j₂` are completely `B`-free,
then `T := inEndWalkTwisting P.hk j₁ j₂ hj rL rR walk` is a `P.gridComp`-compressible twisting
that:
1. twists ONLY `colCapEdge P.hk j₁` and `colCapEdge P.hk j₂`,
2. fixes every vertex outside `[j₁, j₂]`, and
3. fixes every vertex `(i, c)` inside `[j₁, j₂]` with `B i (c - j₁)`. -/
theorem inEndWalk_to_twisting {k t : ℕ} (P : GridCompParams k t)
    (j₁ j₂ : Fin P.totalLen) (hj : j₁.val < j₂.val)
    (hEnd : (0 < j₁.val ∧ j₂.val < P.fLen) ∨
            (P.fLen + P.intLen ≤ j₁.val ∧ j₂.val + 1 < P.totalLen))
    {B : Fin k → Fin (j₂.val - j₁.val + 1) → Prop}
    (hfree₁ : ∀ i : Fin k, ¬ B i ⟨0, by omega⟩)
    (hfree₂ : ∀ i : Fin k, ¬ B i ⟨j₂.val - j₁.val, by omega⟩)
    {rL rR : Fin k} {walk : List (Fin k × Fin (j₂.val - j₁.val + 1))}
    (hwalk : IsRectWalk B walk (rL, ⟨0, by omega⟩) (rR, ⟨j₂.val - j₁.val, by omega⟩)) :
    let T := inEndWalkTwisting P.hk j₁ j₂ hj rL rR walk
    IsCompressibleTwisting (cylGrid k P.totalLen) P.gridComp T ∧
    (∀ u v : GridPos k P.totalLen, (cylGrid k P.totalLen).Adj u v →
      (TwistsEdge T u v ↔
        s(u, v) = colCapEdge P.hk j₁ ∨ s(u, v) = colCapEdge P.hk j₂)) ∧
    (∀ u : GridPos k P.totalLen, u.col.val < j₁.val ∨ j₂.val < u.col.val → FixesVertex T u) ∧
    (∀ (u : GridPos k P.totalLen) (h1 : j₁.val ≤ u.col.val) (h2 : u.col.val ≤ j₂.val),
      B u.row ⟨u.col.val - j₁.val, by omega⟩ → FixesVertex T u) := by
  classical
  intro T
  have hk := P.hk
  let W := j₂.val - j₁.val + 1
  let walkE : Finset (GridPos k P.totalLen × GridPos k P.totalLen) :=
    Finset.univ.filter fun e ↦
      (cylGrid k P.totalLen).Adj e.1 e.2 ∧
      ∃ (h1 : j₁.val ≤ e.1.col.val ∧ e.1.col.val ≤ j₂.val)
        (h2 : j₁.val ≤ e.2.col.val ∧ e.2.col.val ≤ j₂.val),
        walkEdgeUsed walk
          (e.1.row, ⟨e.1.col.val - j₁.val, by omega⟩)
          (e.2.row, ⟨e.2.col.val - j₁.val, by omega⟩) = true
  let capCol : Fin P.totalLen → Fin k → Finset (GridPos k P.totalLen × GridPos k P.totalLen) :=
    fun j r₀ ↦
      let d : Fin k → Bool := fun i ↦ decide (i = r₀)
      Finset.univ.filter fun e ↦
        (cylGrid k P.totalLen).Adj e.1 e.2 ∧ e.1.col = j ∧ e.2.col = j ∧
        ((e.1.row.val + 1 = e.2.row.val ∧ prefixXor d e.1.row.val = true) ∨
         (e.2.row.val + 1 = e.1.row.val ∧ prefixXor d e.2.row.val = true) ∨
         (e.1.row.val + 1 = k ∧ e.2.row.val = 0))
  have hT_eq : T = symmDiff walkE (symmDiff (capCol j₁ rL) (capCol j₂ rR)) := rfl
  -- Helper: even cardinality via XOR over `Finset.univ`!
  have heven_of_xor : ∀ (s : Finset (GridPos k P.totalLen)) (p : GridPos k P.totalLen → Bool),
      s.fold xor false p = false → Even (s.filter fun a ↦ p a = true).card := by
    intro s p hfold
    have hpar : ∀ t : Finset (GridPos k P.totalLen),
        t.fold xor false p = decide (Odd (t.filter fun a ↦ p a = true).card) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        rw [Finset.fold_insert hat, ih, Finset.filter_insert]
        cases hp : p a
        · simp
        · simp only [↓reduceIte]
          rw [Finset.card_insert_of_notMem (fun h ↦ hat (Finset.mem_filter.1 h).1)]
          by_cases hodd : Odd (t.filter fun x ↦ p x = true).card
          · have hev' : ¬ Odd ((t.filter fun x ↦ p x = true).card + 1) := by
              obtain ⟨m, hm⟩ := hodd; intro ⟨n, hn⟩; omega
            simp [hodd, hev']
          · have hodd' : Odd ((t.filter fun x ↦ p x = true).card + 1) := by
              obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.1 hodd; exact ⟨m, by omega⟩
            simp [hodd, hodd']
    rw [hpar] at hfold
    exact Nat.not_odd_iff_even.1 (of_decide_eq_false hfold)
  -- Helper: XOR parity of `walkE` outgoing degree at `u`!
  have hwalkE_xor : ∀ u : GridPos k P.totalLen,
      (Finset.univ : Finset (GridPos k P.totalLen)).fold xor false (fun v ↦ decide ((u,
        v) ∈ walkE)) =
        xor (decide (u = ⟨rL, j₁⟩)) (decide (u = ⟨rR, j₂⟩)) := by
    intro u
    by_cases hu : j₁.val ≤ u.col.val ∧ u.col.val ≤ j₂.val
    · let u' : Fin k × Fin W := (u.row, ⟨u.col.val - j₁.val, by omega⟩)
      have hfold := fold_xor_walkEdgeUsed hwalk.1 hwalk.2.1 hwalk.2.2.1 u'
      -- Biject `{v | (u, v) ∈ walkE}` with `{v' | walkEdgeUsed walk u' v' = true}`!
      have hbij : (Finset.univ : Finset (GridPos k P.totalLen)).fold xor false
            (fun v ↦ decide ((u, v) ∈ walkE)) =
          (Finset.univ : Finset (Fin k × Fin W)).fold xor false (fun v' ↦ walkEdgeUsed walk u' v')
            := by
        let emb : Fin k × Fin W ↪ GridPos k P.totalLen :=
          ⟨fun p ↦ ⟨p.1, ⟨j₁.val + p.2.val, by have := p.2.isLt; have := j₂.isLt; omega⟩⟩,
           fun a b h ↦ by
             have h1 := congrArg GridPos.row h
             have h2 := congrArg (fun z : GridPos k P.totalLen ↦ z.col.val) h
             dsimp at h1 h2
             exact Prod.ext h1 (Fin.ext (by omega))⟩
        let img := Finset.univ.map emb
        have hout : ∀ v ∉ img, decide ((u, v) ∈ walkE) = false := by
          intro v hv
          simp only [decide_eq_false_iff_not, walkE, Finset.mem_filter, Finset.mem_univ, true_and]
          intro ⟨_, _, hv2, _⟩
          apply hv
          simp only [img, Finset.mem_map, Finset.mem_univ, true_and]
          exact ⟨(v.row, ⟨v.col.val - j₁.val, by dsimp only [W]; omega⟩),
            GridPos.ext rfl (Fin.ext (by change j₁.val + (v.col.val - j₁.val) = v.col.val; omega))⟩
        have huniv : (Finset.univ : Finset (GridPos k P.totalLen)) = img ∪ (Finset.univ \ img) := by
          ext v; simp
        rw [huniv, fold_xor_disj_union _ _ Finset.disjoint_sdiff]
        have h0 : (Finset.univ \ img).fold xor false (fun v ↦ decide ((u, v) ∈ walkE)) = false :=
          fold_xor_eq_false _ _ fun v hv ↦ hout v (Finset.mem_sdiff.1 hv).2
        rw [h0, Bool.xor_false, Finset.fold_map]
        congr 1; ext v'
        simp only [Function.comp_apply, walkE, Finset.mem_filter, Finset.mem_univ, true_and]
        have hemb_col : j₁.val ≤ (emb v').col.val ∧ (emb v').col.val ≤ j₂.val := by
          change j₁.val ≤ j₁.val + v'.2.val ∧ j₁.val + v'.2.val ≤ j₂.val
          have := v'.2.isLt; dsimp only [W] at this; omega
        have hemb_back : ((emb v').row, (⟨(emb v').col.val - j₁.val, by omega⟩ : Fin W)) = v' :=
          Prod.ext rfl (Fin.ext (by change j₁.val + v'.2.val - j₁.val = v'.2.val; omega))
        cases huse : walkEdgeUsed walk u' v'
        · rw [decide_eq_false_iff_not]
          rintro ⟨_, _, _, hw⟩
          have : walkEdgeUsed walk u' v' = true := by
            convert hw using 2; exact hemb_back.symm
          rw [huse] at this; exact Bool.false_ne_true this
        · rw [decide_eq_true_eq]
          refine ⟨?_, hu, hemb_col, ?_⟩
          · -- `walkEdgeUsed walk u' v' = true → RectAdj u' v' → (cylGrid).Adj u (emb v')`!
            have hadjR : RectAdj u' v' := by
              simp only [walkEdgeUsed, decide_eq_true_eq] at huse
              rcases huse with h1 | h2
              · exact walkEdges_adj hwalk.2.2.2.2 h1
              · rcases walkEdges_adj hwalk.2.2.2.2 h2 with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
                · exact Or.inl ⟨hr.symm, Or.inr hc⟩
                · exact Or.inl ⟨hr.symm, Or.inl hc⟩
                · exact Or.inr ⟨hc.symm, Or.inr hr⟩
                · exact Or.inr ⟨hc.symm, Or.inl hr⟩
            rw [cylGrid_adj_iff]
            have hemb_row : (emb v').row = v'.1 := rfl
            have hemb_col_val : (emb v').col.val = j₁.val + v'.2.val := rfl
            rcases hadjR with ⟨hr, hc | hc⟩ | ⟨hc, hr⟩
            · left; exact ⟨hr, Or.inl (by dsimp only [u'] at hc; omega)⟩
            · left; exact ⟨hr, Or.inr (by dsimp only [u'] at hc; omega)⟩
            · right
              have hceq : u.col = (emb v').col := Fin.ext (by
                have hcv := congrArg Fin.val hc; dsimp only [u'] at hcv; omega)
              refine ⟨hceq, fun h ↦ by
                have hrv := congrArg Fin.val h; rw [hemb_row] at hrv
                dsimp only [u'] at hr; rcases hr with hr | hr <;> omega, ?_⟩
              rw [hemb_row]
              dsimp only [u'] at hr
              rcases hr with hr | hr
              · left; rw [hr, Nat.mod_eq_of_lt v'.1.isLt]
              · right; rw [hr, Nat.mod_eq_of_lt u.row.isLt]
          · convert huse using 2
      rw [hbij, hfold]
      have h1 : (u' = (rL, ⟨0, by omega⟩)) ↔ u = ⟨rL, j₁⟩ := by
        constructor
        · intro h; exact GridPos.ext (congrArg Prod.fst h) (Fin.ext (by
            have := congrArg (fun p : Fin k × Fin W ↦ p.2.val) h
            dsimp [u', W] at this ⊢; omega))
        · rintro rfl; exact Prod.ext rfl (Fin.ext (by dsimp [u']; omega))
      have h2 : (u' = (rR, ⟨j₂.val - j₁.val, by omega⟩)) ↔ u = ⟨rR, j₂⟩ := by
        constructor
        · intro h; exact GridPos.ext (congrArg Prod.fst h) (Fin.ext (by
            have := congrArg (fun p : Fin k × Fin W ↦ p.2.val) h
            dsimp [u', W] at this ⊢; omega))
        · rintro rfl; exact Prod.ext rfl (Fin.ext (by dsimp [u']))
      simp only [h1, h2]
    · have hfn : (fun v : GridPos k P.totalLen ↦ decide ((u, v) ∈ walkE)) = fun _ ↦ false :=
        funext fun v ↦ by simp only [decide_eq_false_iff_not, walkE, Finset.mem_filter,
          Finset.mem_univ, true_and]; rintro ⟨_, h1, _⟩; exact hu h1
      have hne1 : u ≠ ⟨rL, j₁⟩ := fun h ↦ hu (by rw [h]; exact ⟨le_rfl, le_of_lt hj⟩)
      have hne2 : u ≠ ⟨rR, j₂⟩ := fun h ↦ hu (by rw [h]; exact ⟨le_of_lt hj, le_rfl⟩)
      rw [hfn, fold_xor_const_false]
      simp [hne1, hne2]
  -- Helper: XOR parity of `capCol j r₀` outgoing degree at `u` equals `decide (u = ⟨r₀, j⟩)`!
  have hcap_xor : ∀ (j : Fin P.totalLen) (r₀ : Fin k) (u : GridPos k P.totalLen),
      (Finset.univ : Finset (GridPos k P.totalLen)).fold xor false
        (fun v ↦ decide ((u, v) ∈ capCol j r₀)) = decide (u = ⟨r₀, j⟩) := by
    intro j r₀ u
    let d : Fin k → Bool := fun i ↦ decide (i = r₀)
    have hd_odd : (Finset.univ : Finset (Fin k)).fold xor false d = true :=
      fold_xor_decide_eq r₀
    by_cases huj : u.col = j
    · let vU : GridPos k P.totalLen := ⟨rowUp (by omega) u.row, u.col⟩
      let vD : GridPos k P.totalLen := ⟨rowDown (by omega) u.row, u.col⟩
      have hUD : vU ≠ vD := fun h ↦ rowUp_ne_rowDown hk u.row (congrArg GridPos.row h)
      have hout : ∀ v ∉ ({vU, vD} : Finset _), decide ((u, v) ∈ capCol j r₀) = false := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp only [decide_eq_false_iff_not, capCol, Finset.mem_filter, Finset.mem_univ, true_and]
        intro ⟨hadj, _, hvj, _⟩
        rcases (cylGrid_vert_adj_iff hk u v (huj.trans hvj.symm)).1 hadj with hd | hu
        · exact hv.2 (GridPos.ext hd (hvj.trans huj.symm))
        · exact hv.1 (GridPos.ext hu (hvj.trans huj.symm))
      have huniv : (Finset.univ : Finset (GridPos k P.totalLen)) =
          {vU, vD} ∪ (Finset.univ \ {vU, vD}) := by
        ext v; simp
      rw [huniv, fold_xor_disj_union _ _ Finset.disjoint_sdiff]
      have h0 : (Finset.univ \ {vU, vD}).fold xor false (fun v ↦ decide ((u, v) ∈ capCol j r₀)) =
          false :=
        fold_xor_eq_false _ _ fun v hv ↦ hout v (Finset.mem_sdiff.1 hv).2
      rw [h0, Bool.xor_false, Finset.fold_insert (by simp [hUD]), Finset.fold_singleton,
        Bool.xor_false]
      have hmemD : ((u, vD) ∈ capCol j r₀) ↔
          (if u.row.val + 1 < k then prefixXor d u.row.val = true else True) := by
        have hadj : (cylGrid k P.totalLen).Adj u vD :=
          (cylGrid_vert_adj_iff hk u vD rfl).2 (Or.inl rfl)
        simp only [capCol, Finset.mem_filter, Finset.mem_univ, true_and, hadj]
        simp only [huj, vD, rowDown_val, true_and]
        by_cases hlast : u.row.val + 1 < k
        · simp only [hlast, ↓reduceIte, Nat.mod_eq_of_lt hlast]
          have h1 : ¬ (u.row.val + 1) + 1 = u.row.val := by omega
          have h2 : ¬ u.row.val + 1 = k := by omega
          simp [h1, h2, d]
        · have hk1 : u.row.val + 1 = k := by omega
          simp [hk1, Nat.mod_self]
      have hmemU : ((u, vU) ∈ capCol j r₀) ↔
          (if u.row.val = 0 then False else prefixXor d (u.row.val - 1) = true) := by
        have hadj : (cylGrid k P.totalLen).Adj u vU :=
          (cylGrid_vert_adj_iff hk u vU rfl).2 (Or.inr rfl)
        simp only [capCol, Finset.mem_filter, Finset.mem_univ, true_and, hadj]
        simp only [huj, vU, rowUp_val, true_and]
        by_cases h0 : u.row.val = 0
        · simp only [h0, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
          have h1 : ¬ 0 + 1 = k - 1 := by omega
          have h3 : ¬ 0 + 1 = k := by omega
          simp [h1, h3]
        · have hmod : (u.row.val + k - 1) % k = u.row.val - 1 := by
            have : u.row.val + k - 1 = (u.row.val - 1) + k := by omega
            calc (u.row.val + k - 1) % k = ((u.row.val - 1) + k) % k := congrArg (· % k) this
              _ = (u.row.val - 1) % k := Nat.add_mod_right _ _
              _ = u.row.val - 1 := Nat.mod_eq_of_lt (by omega)
          simp only [h0, ↓reduceIte, hmod]
          have h1 : ¬ u.row.val + 1 = u.row.val - 1 := by omega
          have h2 : u.row.val - 1 + 1 = u.row.val := by omega
          have h3 : ¬ (u.row.val + 1 = k ∧ u.row.val - 1 = 0) := by omega
          simp [h1, h2, h3, d]
      have hu_eq : (u = ⟨r₀, j⟩) ↔ u.row = r₀ := by
        constructor
        · rintro rfl; rfl
        · intro hr; exact GridPos.ext hr huj
      simp only [hmemU, hmemD, hu_eq]
      by_cases h0 : u.row.val = 0
      · have hrow0 : u.row = ⟨0, by omega⟩ := Fin.ext h0
        simp only [h0, show 0 + 1 < k by omega, ↓reduceIte, decide_false, Bool.false_xor,
          Bool.decide_eq_true]
        rw [prefixXor_zero (by omega), hrow0]
      · by_cases hlast : u.row.val + 1 < k
        · simp only [h0, hlast, ↓reduceIte, Bool.decide_eq_true]
          have hstep := prefixXor_succ d (r := u.row.val - 1) (by omega)
          have hsub1 : u.row.val - 1 + 1 = u.row.val := by omega
          have hfin : (⟨u.row.val - 1 + 1, by omega⟩ : Fin k) = u.row := Fin.ext (by dsimp; omega)
          rw [hfin, hsub1] at hstep
          rw [hstep]
          exact (by decide : ∀ a b : Bool, xor a (xor a b) = b) _ _
        · simp only [h0, hlast, ↓reduceIte, decide_true, Bool.decide_eq_true]
          have hstep := prefixXor_succ d (r := u.row.val - 1) (by omega)
          have hsub1 : u.row.val - 1 + 1 = k - 1 := by omega
          have hfin : (⟨u.row.val - 1 + 1, by omega⟩ : Fin k) = u.row := Fin.ext (by dsimp; omega)
          rw [hfin, hsub1, prefixXor_last (by omega), hd_odd] at hstep
          exact (by decide : ∀ a b : Bool, true = xor a b → xor a true = b) _ _ hstep
    · have hfn : (fun v : GridPos k P.totalLen ↦ decide ((u, v) ∈ capCol j r₀)) = fun _ ↦ false :=
        funext fun v ↦ by simp only [decide_eq_false_iff_not, capCol, Finset.mem_filter,
          Finset.mem_univ, true_and]; rintro ⟨_, hc, _⟩; exact huj hc
      have hne : u ≠ ⟨r₀, j⟩ := fun h ↦ huj (congrArg GridPos.col h)
      rw [hfn, fold_xor_const_false]; simp [hne]
  -- 1. Prove `IsTwisting`: every edge in `T` is in `cylGrid`, and every vertex has even out-degree!
  have hTwist : @IsTwisting _ LinearOrder.toDecidableEq (cylGrid k P.totalLen) T := by
    rw [@isTwisting_iff _ LinearOrder.toDecidableEq]
    refine ⟨?_, ?_⟩
    · intro e he
      rw [hT_eq, Finset.mem_symmDiff] at he
      rcases he with ⟨he, _⟩ | ⟨he, _⟩
      · exact (Finset.mem_filter.1 he).2.1
      · rw [Finset.mem_symmDiff] at he
        rcases he with ⟨he, _⟩ | ⟨he, _⟩
        · exact (Finset.mem_filter.1 he).2.1
        · exact (Finset.mem_filter.1 he).2.1
    · intro u
      have hdec : (@Finset.filter _ (fun e ↦ e.1 = u)
            (fun e ↦ LinearOrder.toDecidableEq e.1 u) T) = T.filter (fun e ↦ e.1 = u) := by
        congr
      rw [hdec]
      have hout_card : (T.filter fun e ↦ e.1 = u).card =
          (Finset.univ.filter fun v ↦ decide ((u, v) ∈ T) = true).card := by
        refine Finset.card_bij (fun e _ ↦ e.2) ?_ ?_ ?_
        · rintro ⟨a, b⟩ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at h ⊢
          exact h.2 ▸ h.1
        · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ h
          simp only [Finset.mem_filter] at h₁ h₂
          exact Prod.ext (h₁.2.trans h₂.2.symm) h
        · intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hv
          exact ⟨(u, v), Finset.mem_filter.2 ⟨hv, rfl⟩, rfl⟩
      rw [hout_card]
      apply heven_of_xor
      have hfn : (fun v ↦ decide ((u, v) ∈ T)) =
          fun v ↦ xor (decide ((u, v) ∈ walkE))
            (xor (decide ((u, v) ∈ capCol j₁ rL)) (decide ((u, v) ∈ capCol j₂ rR))) := by
        ext v
        simp only [hT_eq, Finset.mem_symmDiff]
        by_cases h1 : (u, v) ∈ walkE <;> by_cases h2 : (u, v) ∈ capCol j₁ rL <;>
          by_cases h3 : (u, v) ∈ capCol j₂ rR <;> simp [h1, h2, h3]
      rw [hfn, fold_xor_xor, fold_xor_xor, hwalkE_xor, hcap_xor, hcap_xor]
      cases decide (u = ⟨rL, j₁⟩) <;> cases decide (u = ⟨rR, j₂⟩) <;> rfl
  -- 2. Prove `IsCompressibleTwisting`: `T` is supported strictly inside a SINGLE end (where every
  -- `gridComp` equivalence class is a singleton, so interior vertices all have `twistingLocalSet =
  -- ∅`!)
  have hComp : IsCompressibleTwisting (cylGrid k P.totalLen) P.gridComp T := by
    refine ⟨hTwist, ?_⟩
    intro u u' huu'
    rcases (P.gridComp_iff u u').1 huu' with rfl | ⟨_, hui, hu'i, _⟩
    · rfl
    · have hnot_T : ∀ x : GridPos k P.totalLen, P.isInterior x.col → FixesVertex T x := by
        intro x hxi
        rw [fixesVertex_iff]
        intro v hv
        have hcol : j₁.val ≤ x.col.val ∧ x.col.val ≤ j₂.val := by
          rw [hT_eq, Finset.mem_symmDiff] at hv
          rcases hv with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact (Finset.mem_filter.1 h1).2.2.choose
          · rw [Finset.mem_symmDiff] at h2
            rcases h2 with ⟨h2, _⟩ | ⟨h2, _⟩
            · have hc := (Finset.mem_filter.1 h2).2.2.1; rw [hc]; exact ⟨le_rfl, le_of_lt hj⟩
            · have hc := (Finset.mem_filter.1 h2).2.2.1; rw [hc]; exact ⟨le_of_lt hj, le_rfl⟩
        rw [P.isInterior_iff] at hxi
        rcases hEnd with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
      rw [(twistingLocalSet_eq_empty_iff hTwist u).2 (hnot_T u hui),
          (twistingLocalSet_eq_empty_iff hTwist u').2 (hnot_T u' hu'i)]
  -- 3. `TwistsEdge T u v ↔ s(u, v) = colCapEdge j₁ ∨ s(u, v) = colCapEdge j₂`!
  -- Because `walkE` is symmetric, and `capCol j r₀` is symmetric EXCEPT on `colCapEdge j`!
  have hTwists : ∀ u v : GridPos k P.totalLen, (cylGrid k P.totalLen).Adj u v →
      (TwistsEdge T u v ↔ s(u, v) = colCapEdge P.hk j₁ ∨ s(u, v) = colCapEdge P.hk j₂) := by
    intro u v hadj
    have hwalk_symm : (u, v) ∈ walkE ↔ (v, u) ∈ walkE := by
      simp only [walkE, Finset.mem_filter, Finset.mem_univ, true_and, hadj,
        (cylGrid k P.totalLen).symm.symm _ _ hadj]
      constructor <;> rintro ⟨h1, h2, hw⟩
      · exact ⟨h2, h1, by rw [walkEdgeUsed_symm]; exact hw⟩
      · exact ⟨h2, h1, by rw [walkEdgeUsed_symm]; exact hw⟩
    have hcap_xor_edge : ∀ (j : Fin P.totalLen) (r₀ : Fin k),
        xor (decide ((u, v) ∈ capCol j r₀)) (decide ((v, u) ∈ capCol j r₀)) =
          decide (s(u, v) = colCapEdge P.hk j) := by
      intro j r₀
      by_cases hcap : s(u, v) = colCapEdge P.hk j
      · simp only [hcap, decide_true]
        rcases Sym2.eq_iff.1 hcap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h1 : (⟨⟨k - 1, by omega⟩, j⟩, ⟨⟨0, by omega⟩, j⟩) ∈ capCol j r₀ := by
            simp only [capCol, Finset.mem_filter, Finset.mem_univ, true_and, hadj]
            exact Or.inr (Or.inr ⟨by omega, trivial⟩)
          have h2 : (⟨⟨0, by omega⟩, j⟩, ⟨⟨k - 1, by omega⟩, j⟩) ∉ capCol j r₀ := by
            simp only [capCol, Finset.mem_filter, Finset.mem_univ, true_and]
            rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
          simp [h1, h2]
        · have h1 : (⟨⟨k - 1, by omega⟩, j⟩, ⟨⟨0, by omega⟩, j⟩) ∈ capCol j r₀ := by
            simp only [capCol, Finset.mem_filter, Finset.mem_univ, true_and,
              (cylGrid k P.totalLen).symm.symm _ _ hadj]
            exact Or.inr (Or.inr ⟨by omega, trivial⟩)
          have h2 : (⟨⟨0, by omega⟩, j⟩, ⟨⟨k - 1, by omega⟩, j⟩) ∉ capCol j r₀ := by
            simp only [capCol, Finset.mem_filter, Finset.mem_univ, true_and]
            rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
          simp [h1, h2]
      · simp only [hcap, decide_false]
        have hsymm : (u, v) ∈ capCol j r₀ ↔ (v, u) ∈ capCol j r₀ := by
          have hnot : ¬ (u.col = j ∧ v.col = j ∧ u.row.val + 1 = k ∧ v.row.val = 0) := by
            rintro ⟨hu, hv, hr1, hr2⟩
            exact hcap (by rw [colCapEdge_eq, Sym2.eq_iff]; left
                           exact ⟨GridPos.ext (Fin.ext (by dsimp; omega)) hu,
                             GridPos.ext (Fin.ext hr2) hv⟩)
          have hnot' : ¬ (v.col = j ∧ u.col = j ∧ v.row.val + 1 = k ∧ u.row.val = 0) := by
            rintro ⟨hv, hu, hr1, hr2⟩
            exact hcap (by rw [colCapEdge_eq, Sym2.eq_iff]; right
                           exact ⟨GridPos.ext (Fin.ext hr2) hu,
                             GridPos.ext (Fin.ext (by dsimp; omega)) hv⟩)
          simp only [capCol, Finset.mem_filter, Finset.mem_univ, true_and, hadj,
            (cylGrid k P.totalLen).symm.symm _ _ hadj]
          constructor
          · rintro ⟨hu, hv, h1 | h2 | ⟨h3, h4⟩⟩
            · exact ⟨hv, hu, Or.inr (Or.inl h1)⟩
            · exact ⟨hv, hu, Or.inl h2⟩
            · exact absurd ⟨hu, hv, h3, h4⟩ hnot
          · rintro ⟨hv, hu, h1 | h2 | ⟨h3, h4⟩⟩
            · exact ⟨hu, hv, Or.inr (Or.inl h1)⟩
            · exact ⟨hu, hv, Or.inl h2⟩
            · exact absurd ⟨hv, hu, h3, h4⟩ hnot'
        simp [hsymm]
    have hne_caps : colCapEdge P.hk j₁ ≠ colCapEdge P.hk j₂ := by
      intro h
      rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        (have := congrArg (fun p : GridPos k P.totalLen ↦ p.col.val) h1; dsimp at this; omega)
    rw [twistsEdge_iff]
    have hlhs : xor (decide ((u, v) ∈ T)) (decide ((v, u) ∈ T)) =
        xor (decide (s(u, v) = colCapEdge P.hk j₁)) (decide (s(u, v) = colCapEdge P.hk j₂)) := by
      have hm : ∀ a b : GridPos k P.totalLen, decide ((a, b) ∈ T) =
          xor (decide ((a, b) ∈ walkE))
            (xor (decide ((a, b) ∈ capCol j₁ rL)) (decide ((a, b) ∈ capCol j₂ rR))) := fun a b ↦ by
        simp only [hT_eq, Finset.mem_symmDiff]
        by_cases h1 : (a, b) ∈ walkE <;> by_cases h2 : (a, b) ∈ capCol j₁ rL <;>
          by_cases h3 : (a, b) ∈ capCol j₂ rR <;> simp [h1, h2, h3]
      rw [hm u v, hm v u]
      have hx1 := hcap_xor_edge j₁ rL
      have hx2 := hcap_xor_edge j₂ rR
      have hws : decide ((u, v) ∈ walkE) = decide ((v, u) ∈ walkE) := by simp [hwalk_symm]
      rw [hws]
      have hbx : ∀ w a₁ b₁ a₂ b₂ : Bool,
          xor (xor w (xor a₁ a₂)) (xor w (xor b₁ b₂)) = xor (xor a₁ b₁) (xor a₂ b₂) := by decide
      rw [hbx, hx1, hx2]
    rw [hlhs]
    by_cases h1 : s(u, v) = colCapEdge P.hk j₁
    · have h2 : s(u, v) ≠ colCapEdge P.hk j₂ := fun h ↦ hne_caps (h1.symm.trans h)
      rw [decide_eq_true_iff.2 h1, decide_eq_false_iff_not.2 h2]
      exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ rfl⟩
    · by_cases h2 : s(u, v) = colCapEdge P.hk j₂
      · rw [decide_eq_false_iff_not.2 h1, decide_eq_true_iff.2 h2]
        exact ⟨fun _ ↦ Or.inr h2, fun _ ↦ rfl⟩
      · rw [decide_eq_false_iff_not.2 h1, decide_eq_false_iff_not.2 h2]
        exact ⟨fun h ↦ absurd h Bool.false_ne_true, fun h ↦ False.elim (h.elim h1 h2)⟩
  -- 4. Outside `[j₁, j₂]`, `T` fixes every vertex!
  have hout : ∀ u : GridPos k P.totalLen, u.col.val < j₁.val ∨ j₂.val < u.col.val →
      FixesVertex T u := by
    intro u hu
    rw [fixesVertex_iff]
    intro v hv
    rw [hT_eq, Finset.mem_symmDiff] at hv
    rcases hv with ⟨h1, _⟩ | ⟨h2, _⟩
    · obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.1 h1).2.2.choose; dsimp at h1a h1b; omega
    · rw [Finset.mem_symmDiff] at h2
      rcases h2 with ⟨h2, _⟩ | ⟨h2, _⟩
      · have := congrArg Fin.val (Finset.mem_filter.1 h2).2.2.1; dsimp at this; omega
      · have := congrArg Fin.val (Finset.mem_filter.1 h2).2.2.1; dsimp at this; omega
  -- 5. Inside `[j₁, j₂]`, `B u.row (u.col - j₁)` implies `FixesVertex T u`!
  have hfixB : ∀ (u : GridPos k P.totalLen) (h1 : j₁.val ≤ u.col.val) (h2 : u.col.val ≤ j₂.val),
      B u.row ⟨u.col.val - j₁.val, by omega⟩ → FixesVertex T u := by
    intro u h1 h2 hB
    rw [fixesVertex_iff]
    intro v hv
    have hne1 : u.col ≠ j₁ := fun h ↦ by
      have hv0 : (⟨u.col.val - j₁.val, by omega⟩ : Fin W) = ⟨0, by omega⟩ :=
        Fin.ext (by simp [h])
      exact hfree₁ u.row (hv0 ▸ hB)
    have hne2 : u.col ≠ j₂ := fun h ↦ by
      have hvn : (⟨u.col.val - j₁.val, by omega⟩ : Fin W) = ⟨j₂.val - j₁.val, by omega⟩ :=
        Fin.ext (by simp [h])
      exact hfree₂ u.row (hvn ▸ hB)
    have hnot_cap1 : (u, v) ∉ capCol j₁ rL := fun h ↦ hne1 (Finset.mem_filter.1 h).2.2.1
    have hnot_cap2 : (u, v) ∉ capCol j₂ rR := fun h ↦ hne2 (Finset.mem_filter.1 h).2.2.1
    have hnot_walk : (u, v) ∉ walkE := by
      simp only [walkE, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨_, _, _, hw⟩
      simp only [walkEdgeUsed, decide_eq_true_eq] at hw
      have hmem : (u.row, (⟨u.col.val - j₁.val, by omega⟩ : Fin W)) ∈ walk :=
        hw.elim (fun h ↦ (walkEdges_mem_imp h).1) (fun h ↦ (walkEdges_mem_imp h).2)
      exact hwalk.2.2.2.1 _ hmem hB
    rw [hT_eq, Finset.mem_symmDiff] at hv
    rcases hv with ⟨h, _⟩ | ⟨h, _⟩
    · exact hnot_walk h
    · rw [Finset.mem_symmDiff] at h
      rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · exact hnot_cap1 h
      · exact hnot_cap2 h
  exact ⟨hComp, hTwists, hout, hfixB⟩

end WalkToTwisting

end Papers.arxiv_2407_17947
