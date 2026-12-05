module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Fraigniaud, Maël Luce, Frédéric
   Magniez, Ioan Todinca, "Deterministic Even-Cycle Detection in Broadcast CONGEST",
   arXiv:2412.11195, https://arxiv.org/abs/2412.11195. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11195.BipartitePeeling
public import Papers.arxiv_2412_11195.BroadcastCongest
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Even-Cycle Path Bridge and Algorithm 1 ($C_4$-Freeness)

Bidirectional conversion between `SimpleGraph.Copy (cycleGraph (2 * k)) G` and pairs of internally
disjoint `k`-vertex simple paths, together with **Algorithm 1 (`alg:C4`)** of Fraigniaud, Luce,
Magniez, and Todinca (*Deterministic Even-Cycle Detection in Broadcast CONGEST*, arXiv:2412.11195)
deciding $C_4$-freeness in $O(\sqrt{n})$ Broadcast CONGEST rounds.

## Main definitions

* `Papers.arxiv_2412_11195.c4Thresh`, `c4Rounds`: exact threshold `⌊√(2n)⌋` and round count
  `2 + 2 * ⌊√(2n)⌋`.
* `Papers.arxiv_2412_11195.c4Phase1`, `c4Phase2`, `c4DetectionProtocol`: Algorithm 1 (`alg:C4`)
  compiled to `BitVec (congestBitWidth B n)` messages on `BroadcastProtocol`.

## Main results

* `Papers.arxiv_2412_11195.exists_cycleGraph_copy_of_two_paths`,
  `cycleGraph_isContained_of_two_paths`, `exists_two_paths_of_cycleGraph_copy`: bidirectional
  bridge between `cycleGraph (2 * k)` copies and internally disjoint path pairs.
* `Papers.arxiv_2412_11195.c4Rounds_le`, `c4DetectionProtocol_decides`: correctness and
  $O(\sqrt{n})$ round complexity of Algorithm 1.
-/

public section

namespace Papers.arxiv_2412_11195

open Cslib.Distributed.LocalGraph
open SimpleGraph

/-! ### Bidirectional bridge between `cycleGraph (2 * k)` and internally disjoint paths -/

/-- Two `k`-vertex simple paths `P₁, P₂` (`k ≥ 2`) starting at the same vertex `w`, avoiding `v`,
ending at neighbors of `v`, and meeting only at `w`, assemble into a `SimpleGraph.Copy` of
`cycleGraph (2 * k)` whose vertices lie in `{v} ∪ P₁ ∪ P₂`. -/
theorem exists_cycleGraph_copy_of_two_paths {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    {w v : V} {P₁ P₂ : List V}
    (hP₁ : IsSimplePathList G P₁) (hP₂ : IsSimplePathList G P₂)
    (hlen₁ : P₁.length = k) (hlen₂ : P₂.length = k)
    (hhead₁ : P₁.head hP₁.ne_nil = w) (hhead₂ : P₂.head hP₂.ne_nil = w)
    (hadj₁ : G.Adj (P₁.getLast hP₁.ne_nil) v) (hadj₂ : G.Adj (P₂.getLast hP₂.ne_nil) v)
    (hv₁ : v ∉ P₁) (hv₂ : v ∉ P₂)
    (hinter : ∀ x, x ∈ P₁ → x ∈ P₂ → x = w) :
    ∃ f : SimpleGraph.Copy (cycleGraph (2 * k)) G,
      (∀ i : Fin (2 * k), f i = v ∨ f i ∈ P₁ ∨ f i ∈ P₂) ∧ w ∈ Set.range f := by
  let R : List V := P₂.tail.reverse
  let C : List V := P₁ ++ [v] ++ R
  have hR_len : R.length = k - 1 := by
    simp [R, hlen₂]
  have hC_len : C.length = 2 * k := by
    simp only [C, List.length_append, List.length_singleton, hlen₁, hR_len]
    omega
  have hP₂_cons : P₂ = w :: P₂.tail := by
    cases P₂ with
    | nil => exact absurd rfl hP₂.ne_nil
    | cons a t =>
      simp only [List.head_cons] at hhead₂
      simp [hhead₂]
  have hw_not_tail : w ∉ P₂.tail := by
    have hnd := hP₂.nodup
    rw [hP₂_cons, List.nodup_cons] at hnd
    exact hnd.1
  have hR_nodup : R.Nodup := by
    have hnd := hP₂.nodup
    rw [hP₂_cons, List.nodup_cons] at hnd
    exact List.nodup_reverse.mpr hnd.2
  have hR_mem : ∀ x, x ∈ R → x ∈ P₂ ∧ x ≠ w := by
    intro x hx
    have hxt : x ∈ P₂.tail := List.mem_reverse.mp hx
    refine ⟨List.mem_of_mem_tail hxt, ?_⟩
    intro hxw
    subst hxw
    exact hw_not_tail hxt
  have hC_nodup : C.Nodup := by
    have h1 : (P₁ ++ [v]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hP₁.nodup, List.nodup_singleton v, fun a ha b hb hEq => ?_⟩
      rw [List.mem_singleton] at hb
      subst hb; subst hEq
      exact hv₁ ha
    rw [show C = (P₁ ++ [v]) ++ R from rfl, List.nodup_append]
    refine ⟨h1, hR_nodup, fun a ha b hb hEq => ?_⟩
    subst hEq
    rcases hR_mem a hb with ⟨haP₂, haw⟩
    rw [List.mem_append, List.mem_singleton] at ha
    rcases ha with haP₁ | rfl
    · exact haw (hinter a haP₁ haP₂)
    · exact hv₂ haP₂
  have hR_get : ∀ (j : ℕ) (hj : j < k - 1),
      R[j]'(by omega) = P₂[k - 1 - j]'(by omega) := by
    intro j hj
    have h1 : R[j]'(by omega) = P₂.tail[P₂.tail.length - 1 - j]'(by simp [hlen₂]; omega) :=
      List.getElem_reverse (by simp [hlen₂]; omega)
    rw [h1, List.getElem_tail]
    congr 1
    simp only [List.length_tail, hlen₂]
    omega
  have hC_adj : ∀ (i : ℕ) (hi : i + 1 < C.length),
      G.Adj (C[i]'(by omega)) (C[i + 1]'hi) := by
    intro i hi
    have hP₁v_len : (P₁ ++ [v]).length = k + 1 := by simp [hlen₁]
    by_cases hi1 : i + 1 < k
    · have ha : C[i]'(by omega) = P₁[i]'(by omega) := by
        simp only [C, List.append_assoc]
        rw [List.getElem_append_left (by omega)]
      have hb : C[i + 1]'hi = P₁[i + 1]'(by omega) := by
        simp only [C, List.append_assoc]
        rw [List.getElem_append_left (by omega)]
      rw [ha, hb]
      exact hP₁.adj i (by omega)
    · by_cases hi2 : i + 1 = k
      · have hi_eq : i = k - 1 := by omega
        have ha : C[i]'(by omega) = P₁.getLast hP₁.ne_nil := by
          simp only [C, List.append_assoc]
          rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
          congr 1; omega
        have hb : C[i + 1]'hi = v := by
          dsimp only [C]
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp [hlen₁, hi2]
        rw [ha, hb]
        exact hadj₁
      · by_cases hi3 : i = k
        · have ha : C[i]'(by omega) = v := by
            dsimp only [C]
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp [hlen₁, hi3]
          have hb : C[i + 1]'hi = P₂.getLast hP₂.ne_nil := by
            dsimp only [C]
            rw [List.getElem_append_right (by omega)]
            have hidx : i + 1 - (P₁ ++ [v]).length = 0 := by omega
            simp only [hidx]
            rw [hR_get 0 (by omega), List.getLast_eq_getElem]
            congr 1; omega
          rw [ha, hb]
          exact hadj₂.symm
        · have hj : i - (k + 1) + 1 < k - 1 := by omega
          have ha : C[i]'(by omega) = P₂[k - 1 - (i - (k + 1))]'(by omega) := by
            dsimp only [C]
            rw [List.getElem_append_right (by omega)]
            have hidx : i - (P₁ ++ [v]).length = i - (k + 1) := by omega
            simp only [hidx]
            exact hR_get (i - (k + 1)) (by omega)
          have hb : C[i + 1]'hi = P₂[k - 1 - (i - (k + 1) + 1)]'(by omega) := by
            dsimp only [C]
            rw [List.getElem_append_right (by omega)]
            have hidx : i + 1 - (P₁ ++ [v]).length = i - (k + 1) + 1 := by omega
            simp only [hidx]
            exact hR_get (i - (k + 1) + 1) hj
          rw [ha, hb]
          have hstep := hP₂.adj (k - 1 - (i - (k + 1) + 1)) (by omega)
          have hadd : k - 1 - (i - (k + 1) + 1) + 1 = k - 1 - (i - (k + 1)) := by omega
          simpa [hadd] using hstep.symm
  have hC_wrap : G.Adj (C[C.length - 1]'(by omega)) (C[0]'(by omega)) := by
    have hP₁v_len : (P₁ ++ [v]).length = k + 1 := by simp [hlen₁]
    have hClen' : (P₁ ++ [v] ++ R).length = 2 * k := hC_len
    have hlast : C[C.length - 1]'(by omega) = P₂[1]'(by omega) := by
      dsimp only [C]
      rw [List.getElem_append_right (by omega)]
      have hidx : (P₁ ++ [v] ++ R).length - 1 - (P₁ ++ [v]).length = k - 2 := by omega
      simp only [hidx]
      rw [hR_get (k - 2) (by omega)]
      congr 1; omega
    have hfirst : C[0]'(by omega) = P₂[0]'(by omega) := by
      simp only [C, List.append_assoc]
      rw [List.getElem_append_left (by omega)]
      have h1 : P₁[0]'(by omega) = w := by rw [← List.head_eq_getElem_zero hP₁.ne_nil, hhead₁]
      have h2 : P₂[0]'(by omega) = w := by rw [← List.head_eq_getElem_zero hP₂.ne_nil, hhead₂]
      rw [h1, h2]
    rw [hlast, hfirst]
    exact (hP₂.adj 0 (by omega)).symm
  -- Build the `SimpleGraph.Copy (cycleGraph (2 * k)) G` explicitly via `C`.
  refine ⟨⟨⟨fun i : Fin (2 * k) => C[i.val]'(by omega), ?_⟩, ?_⟩, ?_, ?_⟩
  · intro a b hab
    rw [cycleGraph_adj'] at hab
    have hstep : ∀ x y : Fin (2 * k), (y - x).val = 1 →
        G.Adj (C[x.val]'(by omega)) (C[y.val]'(by omega)) := by
      intro x y hdiff
      have hmod : (y.val + (2 * k - x.val)) % (2 * k) = 1 := by
        simpa [Fin.val_sub, Nat.add_comm] using hdiff
      by_cases hx : x.val + 1 < 2 * k
      · have hy : y.val = x.val + 1 := by
          have hxlt := x.isLt; have hylt := y.isLt
          by_cases hle : x.val ≤ y.val
          · have h1 : y.val + (2 * k - x.val) = 2 * k + (y.val - x.val) := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · have h1 : y.val + (2 * k - x.val) < 2 * k := by omega
            rw [Nat.mod_eq_of_lt h1] at hmod; omega
        simpa [hy] using hC_adj x.val (by omega)
      · have hxlast : x.val = C.length - 1 := by omega
        have hy0 : y.val = 0 := by
          have hylt := y.isLt
          have h1 : y.val + (2 * k - x.val) = y.val + 1 := by omega
          rw [h1] at hmod
          by_cases hyl : y.val + 1 < 2 * k
          · rw [Nat.mod_eq_of_lt hyl] at hmod; omega
          · have : y.val + 1 = 2 * k := by omega
            rw [this, Nat.mod_self] at hmod; omega
        simpa [hxlast, hy0] using hC_wrap
    rcases hab with h1 | h2
    · exact (hstep b a h1).symm
    · exact hstep a b h2
  · intro i j hEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hC_nodup).mp hEq)
  · intro i
    have hmem : C[i.val]'(by omega) ∈ C := List.getElem_mem _
    simp only [C, List.mem_append, List.mem_singleton] at hmem
    rcases hmem with (h1 | h2) | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (hR_mem _ h3).1)
  · refine ⟨⟨0, by omega⟩, ?_⟩
    change C[0]'(by omega) = w
    simp only [C, List.append_assoc]
    rw [List.getElem_append_left (by omega), ← List.head_eq_getElem_zero hP₁.ne_nil, hhead₁]

/-- Corollary: two internally disjoint `k`-vertex paths from `w` to neighbors of `v` give
`cycleGraph (2 * k) ⊑ G`. -/
theorem cycleGraph_isContained_of_two_paths {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    {w v : V} {P₁ P₂ : List V}
    (hP₁ : IsSimplePathList G P₁) (hP₂ : IsSimplePathList G P₂)
    (hlen₁ : P₁.length = k) (hlen₂ : P₂.length = k)
    (hhead₁ : P₁.head hP₁.ne_nil = w) (hhead₂ : P₂.head hP₂.ne_nil = w)
    (hadj₁ : G.Adj (P₁.getLast hP₁.ne_nil) v) (hadj₂ : G.Adj (P₂.getLast hP₂.ne_nil) v)
    (hv₁ : v ∉ P₁) (hv₂ : v ∉ P₂)
    (hinter : ∀ x, x ∈ P₁ → x ∈ P₂ → x = w) :
    cycleGraph (2 * k) ⊑ G :=
  ⟨(exists_cycleGraph_copy_of_two_paths hk hP₁ hP₂ hlen₁ hlen₂ hhead₁ hhead₂
    hadj₁ hadj₂ hv₁ hv₂ hinter).choose⟩

/-- Converse decomposition: given a `SimpleGraph.Copy` `f` of `cycleGraph (2 * k)` (`k ≥ 2`) and
any cycle index `j₀ : Fin (2 * k)`, splitting the cycle at `w = f j₀` and its antipode
`v = f (j₀ + k)` produces two `k`-vertex simple paths `P₁, P₂` starting at `w`, ending at
neighbors of `v`, avoiding `v`, meeting only at `w`, and contained in `Set.range f`. -/
theorem exists_two_paths_of_cycleGraph_copy {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k)
    (f : SimpleGraph.Copy (cycleGraph (2 * k)) G) (j₀ : Fin (2 * k)) :
    let w : V := f j₀
    let v : V := f (j₀ + ⟨k, by omega⟩)
    ∃ P₁ P₂ : List V,
      ∃ (hP₁ : IsSimplePathList G P₁) (hP₂ : IsSimplePathList G P₂),
        P₁.length = k ∧ P₂.length = k ∧
        P₁.head hP₁.ne_nil = w ∧ P₂.head hP₂.ne_nil = w ∧
        G.Adj (P₁.getLast hP₁.ne_nil) v ∧ G.Adj (P₂.getLast hP₂.ne_nil) v ∧
        v ∉ P₁ ∧ v ∉ P₂ ∧
        (∀ x, x ∈ P₁ → x ∈ P₂ → x = w) ∧
        (∀ x ∈ P₁, x ∈ Set.range f) ∧ (∀ x ∈ P₂, x ∈ Set.range f) ∧ v ∈ Set.range f := by
  let g : Fin (2 * k) → V := fun i => f (j₀ + i)
  have hg_inj : Function.Injective g := fun a b h => by
    have := f.injective' h
    exact add_left_cancel this
  have : NeZero (2 * k) := ⟨by omega⟩
  have hg_adj : ∀ a b : Fin (2 * k), (b - a).val = 1 → G.Adj (g a) (g b) := by
    intro a b hdiff
    apply f.toHom.map_rel
    rw [cycleGraph_adj']
    right
    have hsub : j₀ + b - (j₀ + a) = b - a := by
      rw [add_sub_add_left_eq_sub]
    rw [hsub]
    exact hdiff
  let P₁ : List V := (List.finRange k).map fun i => g ⟨i.val, by have := i.isLt; omega⟩
  let P₂ : List V :=
    (List.finRange k).map fun i =>
      g (if hi0 : i.val = 0 then ⟨0, by omega⟩ else ⟨2 * k - i.val, by have := i.isLt; omega⟩)
  have hP₁_len : P₁.length = k := by simp [P₁]
  have hP₂_len : P₂.length = k := by simp [P₂]
  have hP₁_ne : P₁ ≠ [] := by
    intro h; have := congrArg List.length h; simp [hP₁_len] at this; omega
  have hP₂_ne : P₂ ≠ [] := by
    intro h; have := congrArg List.length h; simp [hP₂_len] at this; omega
  have hidx₁ : ∀ (i : ℕ) (hi : i < k), P₁[i]'(by omega) = g ⟨i, by omega⟩ := by
    intro i hi; simp [P₁]
  have hidx₂ : ∀ (i : ℕ) (hi : i < k),
      P₂[i]'(by omega) = g (if hi0 : i = 0 then ⟨0, by omega⟩ else ⟨2 * k - i, by omega⟩) := by
    intro i hi; simp [P₂]
  have hP₁_nodup : P₁.Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_finRange k)]
    intro a _ b _ hEq
    have hfin := congrArg Fin.val (hg_inj hEq)
    exact Fin.ext hfin
  have hP₂_nodup : P₂.Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_finRange k)]
    intro a _ b _ hEq
    have hfin := congrArg Fin.val (hg_inj hEq)
    split_ifs at hfin with ha hb <;> dsimp at hfin <;> apply Fin.ext <;> omega
  have hP₁_adj : ∀ (i : ℕ) (hi : i + 1 < P₁.length),
      G.Adj (P₁[i]'(by omega)) (P₁[i + 1]'hi) := by
    intro i hi
    rw [hidx₁ i (by omega), hidx₁ (i + 1) (by omega)]
    apply hg_adj
    rw [Fin.val_sub]
    have hval : (2 * k - i + (i + 1)) = 2 * k + 1 := by omega
    change (2 * k - i + (i + 1)) % (2 * k) = 1
    rw [hval, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hP₂_adj : ∀ (i : ℕ) (hi : i + 1 < P₂.length),
      G.Adj (P₂[i]'(by omega)) (P₂[i + 1]'hi) := by
    intro i hi
    rw [hidx₂ i (by omega), hidx₂ (i + 1) (by omega)]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      apply (hg_adj _ _ _).symm
      rw [Fin.val_sub]
      change (2 * k - (2 * k - 1) + 0) % (2 * k) = 1
      have h1 : 2 * k - (2 * k - 1) + 0 = 1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    · simp only [hi0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      apply (hg_adj _ _ _).symm
      rw [Fin.val_sub]
      change (2 * k - (2 * k - (i + 1)) + (2 * k - i)) % (2 * k) = 1
      have h1 : 2 * k - (2 * k - (i + 1)) + (2 * k - i) = 2 * k + 1 := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hP₁ : IsSimplePathList G P₁ := ⟨hP₁_ne, hP₁_nodup, hP₁_adj⟩
  have hP₂ : IsSimplePathList G P₂ := ⟨hP₂_ne, hP₂_nodup, hP₂_adj⟩
  refine ⟨P₁, P₂, hP₁, hP₂, hP₁_len, hP₂_len, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.head_eq_getElem_zero, hidx₁ 0 (by omega)]
    change f (j₀ + ⟨0, _⟩) = f j₀
    congr 1
    exact Fin.ext (by change (j₀.val + 0) % (2 * k) = j₀.val; simp [Nat.mod_eq_of_lt j₀.isLt])
  · rw [List.head_eq_getElem_zero, hidx₂ 0 (by omega)]
    simp only [↓reduceDIte]
    change f (j₀ + ⟨0, _⟩) = f j₀
    congr 1
    exact Fin.ext (by change (j₀.val + 0) % (2 * k) = j₀.val; simp [Nat.mod_eq_of_lt j₀.isLt])
  · rw [List.getLast_eq_getElem]
    have hidx : P₁.length - 1 = k - 1 := by omega
    simp only [hidx]
    rw [hidx₁ (k - 1) (by omega)]
    apply hg_adj
    rw [Fin.val_sub]
    change (2 * k - (k - 1) + k) % (2 * k) = 1
    have h1 : 2 * k - (k - 1) + k = 2 * k + 1 := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · rw [List.getLast_eq_getElem]
    have hidx : P₂.length - 1 = k - 1 := by omega
    simp only [hidx]
    rw [hidx₂ (k - 1) (by omega)]
    have hne : k - 1 ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
    apply (hg_adj _ _ _).symm
    rw [Fin.val_sub]
    change (2 * k - k + (2 * k - (k - 1))) % (2 * k) = 1
    have h1 : 2 * k - k + (2 * k - (k - 1)) = 2 * k + 1 := by omega
    rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  · intro hv
    simp only [P₁, List.mem_map, List.mem_finRange, true_and] at hv
    rcases hv with ⟨i, hi⟩
    have hfin := congrArg Fin.val (hg_inj hi)
    dsimp at hfin
    omega
  · intro hv
    simp only [P₂, List.mem_map, List.mem_finRange, true_and] at hv
    rcases hv with ⟨i, hi⟩
    have hfin := congrArg Fin.val (hg_inj hi)
    split_ifs at hfin <;> dsimp at hfin <;> omega
  · intro x hx₁ hx₂
    simp only [P₁, List.mem_map, List.mem_finRange, true_and] at hx₁
    simp only [P₂, List.mem_map, List.mem_finRange, true_and] at hx₂
    rcases hx₁ with ⟨i₁, rfl⟩
    rcases hx₂ with ⟨i₂, hEq⟩
    have hfin := congrArg Fin.val (hg_inj hEq)
    split_ifs at hfin with h0
    · dsimp at hfin
      change f (j₀ + ⟨i₁.val, _⟩) = f j₀
      congr 1
      exact Fin.ext (by
        change (j₀.val + i₁.val) % (2 * k) = j₀.val
        rw [← hfin, Nat.add_zero, Nat.mod_eq_of_lt j₀.isLt])
    · dsimp at hfin; omega
  · intro x hx
    simp only [P₁, List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with ⟨i, rfl⟩
    exact ⟨j₀ + ⟨i.val, by omega⟩, rfl⟩
  · intro x hx
    simp only [P₂, List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with ⟨i, rfl⟩
    exact ⟨_, rfl⟩
  · exact ⟨j₀ + ⟨k, by omega⟩, rfl⟩

/-! ### Algorithm 1 (`alg:C4`): Deterministic $O(\sqrt{n})$-round $C_4$-freeness -/

/-- Local state for Algorithm 1 (`alg:C4`). -/
structure C4State (B : ℕ) where
  /-- Neighborhood degree table from the initial 2-round degree exchange. -/
  info : DegreeInfo B
  /-- Rejection latch set if Phase 1 or Phase 2 detects a 4-cycle or exceeds the heavy threshold. -/
  rejected : Bool

/-- Exact integer threshold `⌊√(2n)⌋` for Algorithm 1 (`alg:C4`, `main.tex:161-172`). -/
def c4Thresh (n : ℕ) : ℕ :=
  Nat.sqrt (2 * n)

/-- Round complexity of Algorithm 1 (`alg:C4`): `2` degree-exchange rounds plus two `⌊√(2n)⌋`-round
streaming phases (`O(√n)` rounds). -/
def c4Rounds (n : ℕ) : ℕ :=
  2 + c4Thresh n + c4Thresh n

private def c4LightNbrs {B : ℕ} (n : ℕ) (info : DegreeInfo B) : Finset (Fin B) :=
  (info.nbrInfo.filter fun p => p.2 ≤ c4Thresh n).image Prod.fst

private def c4HeavyNbrs {B : ℕ} (n : ℕ) (info : DegreeInfo B) : Finset (Fin B) :=
  (info.nbrInfo.filter fun p => c4Thresh n < p.2).image Prod.fst

private def hasCommonNbrRecv {B : ℕ} (myId : Fin B) (allowed : Finset (Fin B))
    (rec : Finset (Fin B × List (Fin B))) : Bool :=
  decide (∃ p1 ∈ rec, ∃ p2 ∈ rec,
    p1.1 ∈ allowed ∧ p2.1 ∈ allowed ∧ p1.1 ≠ p2.1 ∧
    ∃ w : Fin B, p1.2 = [w] ∧ p2.2 = [w] ∧ w ≠ myId ∧ w ≠ p1.1 ∧ w ≠ p2.1)

/-- Phase 1 of Algorithm 1 (`alg:C4`, lines 2–10): every light vertex streams its light neighbors
in `⌊√(2n)⌋` rounds and rejects if it receives the same third vertex `w` from two distinct light
neighbors. -/
noncomputable def c4Phase1 (B n : ℕ) :
    BroadcastProtocol (C4State B) (StreamPhaseState B (C4State B)) (CongestMsg B n) (C4State B) :=
  singleStreamPhase B n 1 (C4State B)
    (fun st => st.info.myId)
    (fun st =>
      if st.info.myDeg ≤ c4Thresh n then
        (c4LightNbrs n st.info).toList.map fun x => [x]
      else [])
    (fun st rec =>
      let det :=
        st.info.myDeg ≤ c4Thresh n ∧
        hasCommonNbrRecv st.info.myId (c4LightNbrs n st.info) rec = true
      { st with rejected := st.rejected || decide det })

private noncomputable def c4Phase2Prep (n : ℕ) {B : ℕ} (st : C4State B) : List (List (Fin B)) :=
  let hvy := c4HeavyNbrs n st.info
  if c4Thresh n < hvy.card then [] else hvy.toList.map fun x => [x]

private def c4Phase2Upd (n : ℕ) {B : ℕ} (st : C4State B)
    (rec : Finset (Fin B × List (Fin B))) : C4State B :=
  let hvy := c4HeavyNbrs n st.info
  let det :=
    c4Thresh n < hvy.card ∨
    hasCommonNbrRecv st.info.myId st.info.nbrIds rec = true
  { st with rejected := st.rejected || decide det }

/-- Phase 2 of Algorithm 1 (`alg:C4`, lines 11–22): if `|heavy(v)| > ⌊√(2n)⌋` then `v` rejects;
otherwise `v` streams its heavy neighbors in `⌊√(2n)⌋` rounds and rejects if it receives a common
third vertex `w` from two distinct neighbors. -/
noncomputable def c4Phase2 (B n : ℕ) :
    BroadcastProtocol (C4State B) (StreamPhaseState B (C4State B)) (CongestMsg B n) (C4State B) :=
  singleStreamPhase B n 1 (C4State B) (fun st => st.info.myId) (c4Phase2Prep n) (c4Phase2Upd n)

/-- Algorithm 1 (`alg:C4`, `main.tex:155-185`) compiled to `BitVec (congestBitWidth B n)` messages
over `Cslib.Distributed.LocalGraph.BroadcastProtocol`. -/
noncomputable def c4DetectionProtocol (B n : ℕ) :
    BroadcastProtocol (Fin B)
      ((DegreeInfo B × StreamPhaseState B (C4State B)) × StreamPhaseState B (C4State B))
      (BitVec (congestBitWidth B n)) Decision :=
  let raw :=
    (seqSameMsg
      (seqSameMsg
        ((degreeExchangeProtocol B n).mapOutput fun info =>
          ({ info, rejected := false } : C4State B))
        2 (c4Phase1 B n))
      (2 + c4Thresh n) (c4Phase2 B n)).mapOutput fun st =>
        if st.rejected then Decision.reject else Decision.accept
  mapMsg raw CongestMsg.encode CongestMsg.decode

/-- Round bound for Algorithm 1 (`alg:C4`): `c4Rounds n ≤ 2 + 2 * √(2n)`. -/
theorem c4Rounds_le (n : ℕ) :
    (c4Rounds n : ℝ) ≤ 2 + 2 * Real.sqrt (2 * (n : ℝ)) := by
  have hsq : (c4Thresh n : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
    have hnat : c4Thresh n ^ 2 ≤ 2 * n := by
      rw [sq]
      exact Nat.sqrt_le (2 * n)
    exact_mod_cast hnat
  unfold c4Rounds
  push_cast
  linarith

/-- Correctness of Algorithm 1 (`alg:C4`, `main.tex:155-185`): for every finite `n`-vertex graph
`G` and injective ID assignment `id : V → Fin B`, `c4DetectionProtocol B n` decides
`(cycleGraph 4).Free G` in `c4Rounds n = 2 + 2 * ⌊√(2n)⌋` Broadcast CONGEST rounds. -/
theorem c4DetectionProtocol_decides {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B n : ℕ} (hn : Fintype.card V = n)
    (id : V → Fin B) (hid : Function.Injective id) :
    DecidesHFree (cycleGraph 4) G ((c4DetectionProtocol B n).run G id (c4Rounds n)) := by
  classical
  rw [decidesHFree_iff_contained]
  -- Evaluate the 3 sequential stages via `mapMsg_run`, `seqSameMsg_run`, `singleStreamPhase_run`.
  let degInfo : V → DegreeInfo B := fun v =>
    { myId := id v
      myDeg := G.degree v
      nbrIds := (G.neighborFinset v).image id
      nbrInfo := (G.neighborFinset v).image fun w => (id w, G.degree w) }
  let s0 : V → C4State B := fun v => { info := degInfo v, rejected := false }
  have hdeg0 : ((degreeExchangeProtocol B n).mapOutput fun info =>
      ({ info, rejected := false } : C4State B)).run G id 2 = s0 := by
    funext v
    rw [BroadcastProtocol.mapOutput_run, degreeExchangeProtocol_run G hn id hid v]
  have hlight_eq : ∀ v : V,
      c4LightNbrs n (degInfo v) =
        ((G.neighborFinset v).filter fun u => G.degree u ≤ c4Thresh n).image id := by
    intro v
    ext x
    simp only [c4LightNbrs, degInfo, Finset.mem_image, Finset.mem_filter, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨⟨u, hu, hEq⟩, hb⟩, rfl⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨u, ⟨hu, hb⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hdu⟩, rfl⟩
      exact ⟨id u, G.degree u, ⟨⟨u, hu, rfl⟩, hdu⟩, rfl⟩
  have hheavy_eq : ∀ v : V,
      c4HeavyNbrs n (degInfo v) =
        ((G.neighborFinset v).filter fun u => c4Thresh n < G.degree u).image id := by
    intro v
    ext x
    simp only [c4HeavyNbrs, degInfo, Finset.mem_image, Finset.mem_filter, Prod.exists]
    constructor
    · rintro ⟨a, b, ⟨⟨u, hu, hEq⟩, hb⟩, rfl⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨u, ⟨hu, hb⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hdu⟩, rfl⟩
      exact ⟨id u, G.degree u, ⟨⟨u, hu, rfl⟩, hdu⟩, rfl⟩
  let rec1 : V → Finset (Fin B × List (Fin B)) := fun v =>
    (G.neighborFinset v).biUnion fun u =>
      (if G.degree u ≤ c4Thresh n then
        (c4LightNbrs n (degInfo u)).toList.map fun x => [x]
      else []).toFinset.image fun lst => (id u, lst)
  let s1 : V → C4State B := fun v =>
    { info := degInfo v
      rejected := decide (G.degree v ≤ c4Thresh n ∧
        hasCommonNbrRecv (id v) (c4LightNbrs n (degInfo v)) (rec1 v) = true) }
  have hrun1 : ∀ v : V, (c4Phase1 B n).run G s0 (c4Thresh n) v = s1 v := by
    intro v
    have hmul : c4Thresh n = c4Thresh n * 1 := (Nat.mul_one _).symm
    rw [hmul]
    have hlen : ∀ u : V, (if (s0 u).info.myDeg ≤ c4Thresh n then
        (c4LightNbrs n (s0 u).info).toList.map fun x => [x] else []).length ≤ c4Thresh n := by
      intro u
      split_ifs with hdu
      · rw [List.length_map, Finset.length_toList, hlight_eq u,
          Finset.card_image_of_injective _ hid]
        have hsub : (G.neighborFinset u).filter (fun w => G.degree w ≤ c4Thresh n) ⊆
            G.neighborFinset u := Finset.filter_subset _ _
        have hcard := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard
        exact hcard.trans hdu
      · exact Nat.zero_le _
    have hEach : ∀ u : V, ∀ lst ∈ (if (s0 u).info.myDeg ≤ c4Thresh n then
        (c4LightNbrs n (s0 u).info).toList.map fun x => [x] else []), lst.length = 1 := by
      intro u lst hlst
      split_ifs at hlst
      · rcases List.mem_map.mp hlst with ⟨x, _, rfl⟩; rfl
      · simp at hlst
    have hr := singleStreamPhase_run (n := n) (L := c4Thresh n) (len := 1) G le_rfl
      (fun st => st.info.myId)
      (fun st => if st.info.myDeg ≤ c4Thresh n then
        (c4LightNbrs n st.info).toList.map fun x => [x] else [])
      (fun st rec =>
        let det := st.info.myDeg ≤ c4Thresh n ∧
          hasCommonNbrRecv st.info.myId (c4LightNbrs n st.info) rec = true
        { st with rejected := st.rejected || decide det })
      s0 hid hlen hEach v
    change (singleStreamPhase B n 1 (C4State B) _ _ _).run G s0 (c4Thresh n * 1) v = s1 v
    rw [hr]
    simp only [s0, s1, Bool.false_or]
    rfl
  let rec2 : V → Finset (Fin B × List (Fin B)) := fun v =>
    (G.neighborFinset v).biUnion fun u =>
      (if c4Thresh n < (c4HeavyNbrs n (degInfo u)).card then []
      else (c4HeavyNbrs n (degInfo u)).toList.map fun x => [x]).toFinset.image fun lst =>
        (id u, lst)
  let s2 : V → C4State B := fun v =>
    { info := degInfo v
      rejected := (s1 v).rejected || decide (c4Thresh n < (c4HeavyNbrs n (degInfo v)).card ∨
        hasCommonNbrRecv (id v) (degInfo v).nbrIds (rec2 v) = true) }
  have hrun2 : ∀ v : V, (c4Phase2 B n).run G s1 (c4Thresh n) v = s2 v := by
    intro v
    have hmul : c4Thresh n = c4Thresh n * 1 := (Nat.mul_one _).symm
    rw [hmul]
    have hlen : ∀ u : V, (c4Phase2Prep n (s1 u)).length ≤ c4Thresh n := by
      intro u
      dsimp only [c4Phase2Prep]
      split_ifs with hgt
      · exact Nat.zero_le _
      · rw [List.length_map, Finset.length_toList]; omega
    have hEach : ∀ u : V, ∀ lst ∈ c4Phase2Prep n (s1 u), lst.length = 1 := by
      intro u lst hlst
      dsimp only [c4Phase2Prep] at hlst
      split_ifs at hlst
      · simp at hlst
      · rcases List.mem_map.mp hlst with ⟨x, _, rfl⟩; rfl
    have hid1 : Function.Injective fun u => (s1 u).info.myId := fun a b h =>
      hid (by simpa [s1, degInfo] using h)
    have hr := singleStreamPhase_run (n := n) (L := c4Thresh n) (len := 1) G le_rfl
      (fun st => st.info.myId) (c4Phase2Prep n) (c4Phase2Upd n) s1 hid1 hlen hEach v
    change (singleStreamPhase B n 1 (C4State B) (fun st => st.info.myId)
      (c4Phase2Prep n) (c4Phase2Upd n)).run G s1 (c4Thresh n * 1) v = s2 v
    rw [hr]
    rfl
  have hrun_all : ∀ v : V,
      (c4DetectionProtocol B n).run G id (c4Rounds n) v =
        if (s2 v).rejected then Decision.reject else Decision.accept := by
    intro v
    unfold c4DetectionProtocol c4Rounds
    rw [mapMsg_run _ _ _ CongestMsg.decode_encode, BroadcastProtocol.mapOutput_run,
      seqSameMsg_run, show (seqSameMsg _ 2 (c4Phase1 B n)).run G id (2 + c4Thresh n) = s1 by
        funext w; rw [seqSameMsg_run, hdeg0, hrun1 w], hrun2 v]
  -- Membership characterization of `rec1` and `rec2`.
  have hmem_rec1 : ∀ v u w, (id u, [id w]) ∈ rec1 v ↔
      G.Adj v u ∧ G.degree u ≤ c4Thresh n ∧ G.Adj u w ∧ G.degree w ≤ c4Thresh n := by
    intro v u w
    simp only [rec1, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨u', hu', lst, hlst, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hidU, rfl⟩
      have huu : u' = u := hid hidU
      subst huu
      split_ifs at hlst with hdu
      · rcases List.mem_map.mp hlst with ⟨x, hx, hEqL⟩
        have hxw : x = id w := List.cons.inj hEqL |>.1
        subst hxw
        rw [Finset.mem_toList, hlight_eq u', Finset.mem_image] at hx
        rcases hx with ⟨w', hw', hidW⟩
        have hww : w' = w := hid hidW
        subst hww
        rcases Finset.mem_filter.mp hw' with ⟨hnu, hdw⟩
        exact ⟨hu', hdu, (G.mem_neighborFinset _ _).mp hnu, hdw⟩
      · simp at hlst
    · rintro ⟨hvu, hdu, huw, hdw⟩
      refine ⟨u, hvu, [id w], ?_, rfl⟩
      simp only [hdu, ↓reduceIte, List.mem_map]
      refine ⟨id w, ?_, rfl⟩
      rw [Finset.mem_toList, hlight_eq u, Finset.mem_image]
      exact ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr huw, hdw⟩, rfl⟩
  have hmem_rec2 : ∀ v u w, (id u, [id w]) ∈ rec2 v ↔
      G.Adj v u ∧ (c4HeavyNbrs n (degInfo u)).card ≤ c4Thresh n ∧
      G.Adj u w ∧ c4Thresh n < G.degree w := by
    intro v u w
    simp only [rec2, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨u', hu', lst, hlst, hEq⟩
      rcases Prod.mk.inj hEq with ⟨hidU, rfl⟩
      have huu : u' = u := hid hidU
      subst huu
      split_ifs at hlst with hgt
      · simp at hlst
      · rcases List.mem_map.mp hlst with ⟨x, hx, hEqL⟩
        have hxw : x = id w := List.cons.inj hEqL |>.1
        subst hxw
        rw [Finset.mem_toList, hheavy_eq u', Finset.mem_image] at hx
        rcases hx with ⟨w', hw', hidW⟩
        have hww : w' = w := hid hidW
        subst hww
        rcases Finset.mem_filter.mp hw' with ⟨hnu, hdw⟩
        exact ⟨hu', by omega, (G.mem_neighborFinset _ _).mp hnu, hdw⟩
    · rintro ⟨hvu, hle, huw, hdw⟩
      refine ⟨u, hvu, [id w], ?_, rfl⟩
      have hnot : ¬ c4Thresh n < (c4HeavyNbrs n (degInfo u)).card := by omega
      simp only [hnot, ↓reduceIte, List.mem_map]
      refine ⟨id w, ?_, rfl⟩
      rw [Finset.mem_toList, hheavy_eq u, Finset.mem_image]
      exact ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr huw, hdw⟩, rfl⟩
  -- Helper: any 4 distinct vertices `v, u1, w, u2` forming a 4-cycle give `cycleGraph 4 ⊑ G`.
  have hC4_of_quad : ∀ v u1 w u2 : V,
      v ≠ u1 → v ≠ w → v ≠ u2 → u1 ≠ w → u1 ≠ u2 → w ≠ u2 →
      G.Adj v u1 → G.Adj u1 w → G.Adj w u2 → G.Adj u2 v → cycleGraph 4 ⊑ G := by
    intro v u1 w u2 h1 h2 h3 h4 h5 h6 ha1 ha2 ha3 ha4
    refine cycleGraph_isContained_of_list (L := [v, u1, w, u2]) (by simp) ?_ ?_ ?_
    · simp [h1, h2, h3, h4, h5, h6]
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      have hi3 : i < 3 := by omega
      interval_cases i
      · exact ha1
      · exact ha2
      · exact ha3
    · exact ha4
  constructor
  · -- Completeness: `cycleGraph 4 ⊑ G → ∃ v, run v = reject`.
    rintro ⟨f⟩
    obtain ⟨P₁, P₂, hP₁, hP₂, hlen₁, hlen₂, hhd₁, hhd₂, hadj₁, hadj₂, hv₁, hv₂, hinter,
      hrg₁, hrg₂, hrgv⟩ :=
      exists_two_paths_of_cycleGraph_copy (k := 2) le_rfl f ⟨0, by decide⟩
    -- Check if any vertex on the 4-cycle is heavy (`c4Thresh n < deg`).
    by_cases hheavy : ∃ i : Fin 4, c4Thresh n < G.degree (f i)
    · -- Heavy 4-cycle: rotate so `w = f i₀` is heavy; either some neighbor triggers threshold or
      -- antipode `v` detects `w` from its two neighbors on the cycle.
      rcases hheavy with ⟨i₀, hi₀⟩
      by_cases hthr : ∃ u : V, c4Thresh n < (c4HeavyNbrs n (degInfo u)).card
      · rcases hthr with ⟨u, hu⟩
        refine ⟨u, ?_⟩
        rw [hrun_all u]
        simp [s2, hu]
      · push Not at hthr
        obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hql₁, hql₂, qhd₁, qhd₂, qadj₁, qadj₂, qv₁, qv₂, qint, _, _, _⟩ :=
          exists_two_paths_of_cycleGraph_copy (k := 2) le_rfl f i₀
        let w : V := f i₀
        let v : V := f (i₀ + ⟨2, by decide⟩)
        let u1 : V := Q₁.getLast hQ₁.ne_nil
        let u2 : V := Q₂.getLast hQ₂.ne_nil
        have hQ₁_eq : Q₁ = [w, u1] := by
          cases Q₁ with
          | nil => exact absurd rfl hQ₁.ne_nil
          | cons a t =>
            cases t with
            | nil => simp at hql₁
            | cons b t' =>
              cases t' with
              | nil =>
                simp only [List.head_cons] at qhd₁
                simp only [u1, List.getLast_cons_cons, List.getLast_singleton]
                rw [qhd₁]
              | cons _ _ => simp at hql₁
        have hQ₂_eq : Q₂ = [w, u2] := by
          cases Q₂ with
          | nil => exact absurd rfl hQ₂.ne_nil
          | cons a t =>
            cases t with
            | nil => simp at hql₂
            | cons b t' =>
              cases t' with
              | nil =>
                simp only [List.head_cons] at qhd₂
                simp only [u2, List.getLast_cons_cons, List.getLast_singleton]
                rw [qhd₂]
              | cons _ _ => simp at hql₂
        have hadj_wu1 : G.Adj w u1 := by
          have := hQ₁.adj 0 (by omega)
          simpa [hQ₁_eq] using this
        have hadj_wu2 : G.Adj w u2 := by
          have := hQ₂.adj 0 (by omega)
          simpa [hQ₂_eq] using this
        have hu1u2 : u1 ≠ u2 := by
          intro hEq
          have hu1_in_Q₂ : u1 ∈ Q₂ := by rw [hEq, hQ₂_eq]; simp
          have hu1_in_Q₁ : u1 ∈ Q₁ := by rw [hQ₁_eq]; simp
          have hwu1 : u1 = w := qint u1 hu1_in_Q₁ hu1_in_Q₂
          exact G.loopless.irrefl w (hwu1 ▸ hadj_wu1)
        have hwv : w ≠ v := fun h => qv₁ (by change v ∈ Q₁; rw [← h, hQ₁_eq]; simp)
        have hwu1 : w ≠ u1 := fun h => G.loopless.irrefl w (h ▸ hadj_wu1)
        have hwu2 : w ≠ u2 := fun h => G.loopless.irrefl w (h ▸ hadj_wu2)
        refine ⟨v, ?_⟩
        rw [hrun_all v]
        have hdet : hasCommonNbrRecv (id v) (degInfo v).nbrIds (rec2 v) = true := by
          unfold hasCommonNbrRecv
          rw [decide_eq_true_eq]
          refine ⟨(id u1, [id w]), (hmem_rec2 v u1 w).mpr ⟨qadj₁.symm, hthr u1, hadj_wu1.symm, hi₀⟩,
            (id u2, [id w]), (hmem_rec2 v u2 w).mpr ⟨qadj₂.symm, hthr u2, hadj_wu2.symm, hi₀⟩,
            Finset.mem_image_of_mem id ((G.mem_neighborFinset _ _).mpr qadj₁.symm),
            Finset.mem_image_of_mem id ((G.mem_neighborFinset _ _).mpr qadj₂.symm),
            fun h => hu1u2 (hid h),
            id w, rfl, rfl, fun h => hwv (hid h), fun h => hwu1 (hid h), fun h => hwu2 (hid h)⟩
        simp [s2, hdet]
    · -- Light 4-cycle: every vertex on `f` has degree `≤ c4Thresh n`.
      push Not at hheavy
      let w : V := f ⟨0, by decide⟩
      let v : V := f (⟨0, by decide⟩ + ⟨2, by decide⟩)
      let u1 : V := P₁.getLast hP₁.ne_nil
      let u2 : V := P₂.getLast hP₂.ne_nil
      have hP₁_eq : P₁ = [w, u1] := by
        cases P₁ with
        | nil => exact absurd rfl hP₁.ne_nil
        | cons a t =>
          cases t with
          | nil => simp at hlen₁
          | cons b t' =>
            cases t' with
            | nil =>
              simp only [List.head_cons] at hhd₁
              simp only [u1, List.getLast_cons_cons, List.getLast_singleton]
              rw [hhd₁]
            | cons _ _ => simp at hlen₁
      have hP₂_eq : P₂ = [w, u2] := by
        cases P₂ with
        | nil => exact absurd rfl hP₂.ne_nil
        | cons a t =>
          cases t with
          | nil => simp at hlen₂
          | cons b t' =>
            cases t' with
            | nil =>
              simp only [List.head_cons] at hhd₂
              simp only [u2, List.getLast_cons_cons, List.getLast_singleton]
              rw [hhd₂]
            | cons _ _ => simp at hlen₂
      have hadj_wu1 : G.Adj w u1 := by simpa [hP₁_eq] using hP₁.adj 0 (by omega)
      have hadj_wu2 : G.Adj w u2 := by simpa [hP₂_eq] using hP₂.adj 0 (by omega)
      have hu1u2 : u1 ≠ u2 := by
        intro hEq
        have hwu1 : u1 = w := hinter u1 (by rw [hP₁_eq]; simp) (by rw [hEq, hP₂_eq]; simp)
        exact G.loopless.irrefl w (hwu1 ▸ hadj_wu1)
      have hwv : w ≠ v := fun h => hv₁ (by change v ∈ P₁; rw [← h, hP₁_eq]; simp)
      have hwu1 : w ≠ u1 := fun h => G.loopless.irrefl w (h ▸ hadj_wu1)
      have hwu2 : w ≠ u2 := fun h => G.loopless.irrefl w (h ▸ hadj_wu2)
      -- All four vertices lie in `Set.range f`, hence have degree `≤ c4Thresh n`.
      have hdeg_range : ∀ x ∈ Set.range f, G.degree x ≤ c4Thresh n := by
        rintro x ⟨i, rfl⟩; exact hheavy i
      have hdv : G.degree v ≤ c4Thresh n := hdeg_range v hrgv
      have hdw : G.degree w ≤ c4Thresh n := hdeg_range w ⟨⟨0, by decide⟩, rfl⟩
      have hdu1 : G.degree u1 ≤ c4Thresh n :=
        hdeg_range u1 (hrg₁ u1 (List.getLast_mem hP₁.ne_nil))
      have hdu2 : G.degree u2 ≤ c4Thresh n :=
        hdeg_range u2 (hrg₂ u2 (List.getLast_mem hP₂.ne_nil))
      refine ⟨v, ?_⟩
      rw [hrun_all v]
      have hu1_light : id u1 ∈ c4LightNbrs n (degInfo v) := by
        rw [hlight_eq v]
        exact Finset.mem_image_of_mem id
          (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj₁.symm, hdu1⟩)
      have hu2_light : id u2 ∈ c4LightNbrs n (degInfo v) := by
        rw [hlight_eq v]
        exact Finset.mem_image_of_mem id
          (Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj₂.symm, hdu2⟩)
      have hdet : hasCommonNbrRecv (id v) (c4LightNbrs n (degInfo v)) (rec1 v) = true := by
        unfold hasCommonNbrRecv
        rw [decide_eq_true_eq]
        refine ⟨(id u1, [id w]),
          (hmem_rec1 v u1 w).mpr ⟨hadj₁.symm, hdu1, hadj_wu1.symm, hdw⟩,
          (id u2, [id w]),
          (hmem_rec1 v u2 w).mpr ⟨hadj₂.symm, hdu2, hadj_wu2.symm, hdw⟩,
          hu1_light, hu2_light, fun h => hu1u2 (hid h),
          id w, rfl, rfl, fun h => hwv (hid h), fun h => hwu1 (hid h), fun h => hwu2 (hid h)⟩
      simp [s2, s1, hdv, hdet]
  · -- Soundness: `(∃ v, run v = reject) → cycleGraph 4 ⊑ G`.
    rintro ⟨v, hv⟩
    rw [hrun_all v] at hv
    have hrej : (s2 v).rejected = true := by
      split_ifs at hv with h
      exact h
    simp only [s2, s1, Bool.or_eq_true, decide_eq_true_eq] at hrej
    rcases hrej with ⟨_, hdet1⟩ | (hgt | hdet2)
    · -- Rejected in Phase 1.
      unfold hasCommonNbrRecv at hdet1
      rw [decide_eq_true_eq] at hdet1
      rcases hdet1 with
        ⟨⟨s1', l1⟩, hm1, ⟨s2', l2⟩, hm2, hs1, hs2, hne, wId, rfl, rfl, hwv, hwu1, hwu2⟩
      rw [hlight_eq v, Finset.mem_image] at hs1 hs2
      rcases hs1 with ⟨u1, hu1, rfl⟩
      rcases hs2 with ⟨u2, hu2, rfl⟩
      simp only [rec1, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset,
        SimpleGraph.mem_neighborFinset] at hm1 hm2
      rcases hm1 with ⟨u1', hu1', _, hlst1, hEq1⟩
      rcases Prod.mk.inj hEq1 with ⟨hid1, hlst1_eq⟩
      have hu1eq : u1' = u1 := hid hid1; subst hu1eq
      split_ifs at hlst1 with hdu1
      · rcases List.mem_map.mp hlst1 with ⟨x1, hx1, hx1_eq⟩
        have hx1w : x1 = wId := (List.cons.inj (hx1_eq.trans hlst1_eq)).1
        subst hx1w
        rw [Finset.mem_toList, hlight_eq u1', Finset.mem_image] at hx1
        rcases hx1 with ⟨w, hw1, rfl⟩
        rcases hm2 with ⟨u2', hu2', _, hlst2, hEq2⟩
        rcases Prod.mk.inj hEq2 with ⟨hid2, hlst2_eq⟩
        have hu2eq : u2' = u2 := hid hid2; subst hu2eq
        split_ifs at hlst2 with hdu2
        · rcases List.mem_map.mp hlst2 with ⟨x2, hx2, hx2_eq⟩
          have hx2w : x2 = id w := (List.cons.inj (hx2_eq.trans hlst2_eq)).1
          subst hx2w
          rw [Finset.mem_toList, hlight_eq u2', Finset.mem_image] at hx2
          rcases hx2 with ⟨w2, hw2, hidW⟩
          have hww : w2 = w := hid hidW
          rw [hww] at hw2
          have hadj_u1w : G.Adj u1' w := (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hw1).1
          have hadj_u2w : G.Adj u2' w := (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hw2).1
          exact hC4_of_quad v u1' w u2'
            (fun h => G.loopless.irrefl v (h ▸ hu1'))
            (fun h => hwv (congrArg id h.symm))
            (fun h => G.loopless.irrefl v (h ▸ hu2'))
            (fun h => hwu1 (congrArg id h.symm))
            (fun h => hne (congrArg id h))
            (fun h => hwu2 (congrArg id h))
            hu1' hadj_u1w hadj_u2w.symm hu2'.symm
        · simp at hlst2
      · simp at hlst1
    · -- Rejected by heavy threshold `|heavy(v)| > ⌊√(2n)⌋` → Lemma 1!
      rw [hheavy_eq v, Finset.card_image_of_injective _ hid] at hgt
      let H := (G.neighborFinset v).filter fun u => c4Thresh n < G.degree u
      have hHsub : H ⊆ G.neighborFinset v := Finset.filter_subset _ _
      have hsum : 2 * Fintype.card V < ∑ u ∈ G.neighborFinset v, G.degree u := by
        have hlt_sq : 2 * n < (c4Thresh n + 1) * (c4Thresh n + 1) := by
          simpa [c4Thresh] using Nat.lt_succ_sqrt (2 * n)
        have hcardH : c4Thresh n + 1 ≤ H.card := hgt
        have hHsum : H.card * (c4Thresh n + 1) ≤ ∑ u ∈ H, G.degree u := by
          calc H.card * (c4Thresh n + 1)
              = ∑ _u ∈ H, (c4Thresh n + 1) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ u ∈ H, G.degree u := Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
        have hmono : ∑ u ∈ H, G.degree u ≤ ∑ u ∈ G.neighborFinset v, G.degree u :=
          Finset.sum_le_sum_of_subset hHsub
        have hmul : (c4Thresh n + 1) * (c4Thresh n + 1) ≤ H.card * (c4Thresh n + 1) :=
          Nat.mul_le_mul_right _ hcardH
        omega
      exact exists_cycle4_of_sum_neighbor_degree_gt G hsum
    · -- Rejected in Phase 2 detection.
      unfold hasCommonNbrRecv at hdet2
      rw [decide_eq_true_eq] at hdet2
      rcases hdet2 with
        ⟨⟨s1', l1⟩, hm1, ⟨s2', l2⟩, hm2, hs1, hs2, hne, wId, rfl, rfl, hwv, hwu1, hwu2⟩
      simp only [degInfo, Finset.mem_image] at hs1 hs2
      rcases hs1 with ⟨u1, _, rfl⟩
      rcases hs2 with ⟨u2, _, rfl⟩
      simp only [rec2, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset,
        SimpleGraph.mem_neighborFinset] at hm1 hm2
      rcases hm1 with ⟨u1', hu1', _, hlst1, hEq1⟩
      rcases Prod.mk.inj hEq1 with ⟨hid1, hlst1_eq⟩
      have hu1eq : u1' = u1 := hid hid1; subst hu1eq
      split_ifs at hlst1 with hgt1
      · simp at hlst1
      · rcases List.mem_map.mp hlst1 with ⟨x1, hx1, hx1_eq⟩
        have hx1w : x1 = wId := (List.cons.inj (hx1_eq.trans hlst1_eq)).1
        subst hx1w
        rw [Finset.mem_toList, hheavy_eq u1', Finset.mem_image] at hx1
        rcases hx1 with ⟨w, hw1, rfl⟩
        rcases hm2 with ⟨u2', hu2', _, hlst2, hEq2⟩
        rcases Prod.mk.inj hEq2 with ⟨hid2, hlst2_eq⟩
        have hu2eq : u2' = u2 := hid hid2; subst hu2eq
        split_ifs at hlst2 with hgt2
        · simp at hlst2
        · rcases List.mem_map.mp hlst2 with ⟨x2, hx2, hx2_eq⟩
          have hx2w : x2 = id w := (List.cons.inj (hx2_eq.trans hlst2_eq)).1
          subst hx2w
          rw [Finset.mem_toList, hheavy_eq u2', Finset.mem_image] at hx2
          rcases hx2 with ⟨w2, hw2, hidW⟩
          have hww : w2 = w := hid hidW
          rw [hww] at hw2
          have hadj_u1w : G.Adj u1' w := (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hw1).1
          have hadj_u2w : G.Adj u2' w := (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hw2).1
          exact hC4_of_quad v u1' w u2'
            (fun h => G.loopless.irrefl v (h ▸ hu1'))
            (fun h => hwv (congrArg id h.symm))
            (fun h => G.loopless.irrefl v (h ▸ hu2'))
            (fun h => hwu1 (congrArg id h.symm))
            (fun h => hne (congrArg id h))
            (fun h => hwu2 (congrArg id h))
            hu1' hadj_u1w hadj_u2w.symm hu2'.symm


end Papers.arxiv_2412_11195
