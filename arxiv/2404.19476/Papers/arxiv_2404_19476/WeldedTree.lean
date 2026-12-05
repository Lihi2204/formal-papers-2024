module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandrs Belovs, "Global Phase Helps in
   Quantum Search: Yet Another Look at the Welded Tree Problem", arXiv:2404.19476,
   https://arxiv.org/abs/2404.19476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19476.Hierarchical

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Welded Tree Graphs and Linear-Time Quantum Search

This module formalizes Section 2.3 ("Welded Tree Problem", `sec:weldedPrelim`,
`main.tex:541-576`), Section 4 ("Welded Trees", `sec:welded`, `main.tex:672-826`), the even-depth
welded-tree application of Section 5 (`main.tex:1065-1122`), and the main informal theorem of
Section 1 (`thm:mainInformal`, `main.tex:271-274`) of Aleksandrs Belovs, *Global Phase Helps in
Quantum Search: Yet Another Look at the Welded Tree Problem* (`arXiv:2404.19476`).

## Main definitions

- `Papers.arxiv_2404_19476.WeldedTreeCycle`: an arbitrary alternating Hamiltonian cycle
  connecting the `2^n` leaves of the left complete binary tree and the `2^n` leaves of the right
  complete binary tree (`main.tex:544-546`).
- `Papers.arxiv_2404_19476.weldedTreeHierarchical`: the welded tree graph `G_n` of arbitrary
  depth `n` as a length-`(2n + 1)` 1-dimensional hierarchical graph.
- `Papers.arxiv_2404_19476.weldedTreeGraph`: the extended welded tree graph `G_n'` with
  dangling weights `w0, wLast` (`w0 = wLast = 1` for odd `n`; `w0 = 1, wLast = 4` for even `n`).

## Main results

- `Papers.arxiv_2404_19476.weldedTree_totalWeight`,
  `Papers.arxiv_2404_19476.weldedTree_effectiveResistance`: exact evaluation of `‖v_0‖^2` and
  `‖v_1‖^2` (`eqn:v0 and v1`, `main.tex:707-713`), showing `W = 6 · 2^n - 4` (exponential) while
  `R_{s,t} = 2 - 3 / (2 · 2^n) < 2`.
- `Papers.arxiv_2404_19476.weldedTree_odd_transduces`: Theorem 6 (`thm:welded`,
  `main.tex:747-751`), proving that `-U` on the odd-depth welded tree graph transduces `|s⟩` into
  `|t⟩` with transduction complexity at most `(9n + 5)/4 ≤ 3(n + 1)`.
- `Papers.arxiv_2404_19476.weldedTree_even_transduces`: even-depth welded tree transduction
  (`main.tex:1067-1122`, Figure 6), proving that with `W_0 = 1, W_{2n+2} = 4`, `-U` transduces
  `|s⟩` into `-|t⟩` with transduction complexity at most `(45n + 20)/16 ≤ 3(n + 1)`.
- `Papers.arxiv_2404_19476.weldedTree_search_linear_iterations`: rigorous formalization of
  Theorem 1 (`thm:mainInformal`, `main.tex:271-274`) for all depths `n`, combining transduction
  with Theorem 3 (`transducerAlgorithm`) to find `t` in `O(n)` controlled iterations of `-U`.
- Concrete non-degenerate joint-hypothesis witnesses for depths `n = 3` (Figures 2–5), `n = 2`
  (Figure 6), and a general weighted bipartite graph with unequal edge weights.
-/

public section

namespace Papers.arxiv_2404_19476

open scoped InnerProductSpace

/-! ### Welded tree graph construction (`sec:weldedPrelim`, `main.tex:541-555`) -/

/-- Tree depth of layer `i ∈ {0, …, 2n + 1}` in a depth-`n` welded tree: layers `0, …, n`
descend the left tree (`depth = i`), and layers `n + 1, …, 2n + 1` ascend the right tree
(`depth = 2n + 1 - i`). -/
def weldedDepth (n i : ℕ) : ℕ :=
  if i ≤ n then i else 2 * n + 1 - i

/-- Vertex set `S_i` at layer `i : Fin (2n + 2)` of a depth-`n` welded tree: binary strings of
length `weldedDepth n i` (`|S_i| = 2^{weldedDepth n i}`). -/
public abbrev WeldedVertexLayer (n : ℕ) (i : Fin (2 * n + 2)) : Type :=
  Fin (weldedDepth n i.val) → Bool

/-- Edge set `L_{k+1}` at edge layer `k : Fin (2n + 1)` of a depth-`n` welded tree:
- `k < n`: left tree layer `k + 1` (`Fin (k + 1) → Bool`, size `2^{k+1}`);
- `k = n`: middle alternating-cycle layer `M` (`Fin (2^n) × Bool`, size `2^{n+1}`);
- `k > n`: right tree layer `2n + 1 - k` (`Fin (2n + 1 - k) → Bool`, size `2^{2n+1-k}`). -/
inductive WeldedEdgeLayer (n : ℕ) (k : Fin (2 * n + 1)) : Type
  /-- Edge in the left complete binary tree (`k < n`). -/
  | left (h : k.val < n) (bits : Fin (k.val + 1) → Bool)
  /-- Edge in the middle alternating Hamiltonian cycle (`k = n`). -/
  | mid (h : k.val = n) (idx : Fin (2 ^ n)) (side : Bool)
  /-- Edge in the right complete binary tree (`n < k`). -/
  | right (h : n < k.val) (bits : Fin (2 * n + 1 - k.val) → Bool)
  deriving DecidableEq

/-- Equivalence between `WeldedEdgeLayer n k` and `Fin (k + 1) → Bool` on the left tree
(`k < n`). -/
def weldedEdgeLayerEquivLeft {n : ℕ} {k : Fin (2 * n + 1)} (h : k.val < n) :
    WeldedEdgeLayer n k ≃ (Fin (k.val + 1) → Bool) where
  toFun
    | .left _ b => b
    | .mid hm _ _ => (Nat.ne_of_lt h hm).elim
    | .right hr _ => (Nat.not_lt.mpr h.le hr).elim
  invFun := .left h
  left_inv
    | .left _ _ => rfl
    | .mid hm _ _ => (Nat.ne_of_lt h hm).elim
    | .right hr _ => (Nat.not_lt.mpr h.le hr).elim
  right_inv _ := rfl

/-- Equivalence between `WeldedEdgeLayer n k` and `Fin (2^n) × Bool` on the middle cycle
(`k = n`). -/
def weldedEdgeLayerEquivMid {n : ℕ} {k : Fin (2 * n + 1)} (h : k.val = n) :
    WeldedEdgeLayer n k ≃ Fin (2 ^ n) × Bool where
  toFun
    | .left hl _ => (Nat.ne_of_lt hl h).elim
    | .mid _ j s => (j, s)
    | .right hr _ => (Nat.ne_of_gt hr h).elim
  invFun p := .mid h p.1 p.2
  left_inv
    | .left hl _ => (Nat.ne_of_lt hl h).elim
    | .mid _ _ _ => rfl
    | .right hr _ => (Nat.ne_of_gt hr h).elim
  right_inv _ := rfl

/-- Equivalence between `WeldedEdgeLayer n k` and `Fin (2n + 1 - k) → Bool` on the right tree
(`n < k`). -/
def weldedEdgeLayerEquivRight {n : ℕ} {k : Fin (2 * n + 1)} (h : n < k.val) :
    WeldedEdgeLayer n k ≃ (Fin (2 * n + 1 - k.val) → Bool) where
  toFun
    | .left hl _ => (Nat.lt_asymm hl h).elim
    | .mid hm _ _ => (Nat.ne_of_gt h hm).elim
    | .right _ b => b
  invFun := .right h
  left_inv
    | .left hl _ => (Nat.lt_asymm hl h).elim
    | .mid hm _ _ => (Nat.ne_of_gt h hm).elim
    | .right _ _ => rfl
  right_inv _ := rfl

instance (n : ℕ) (k : Fin (2 * n + 1)) : Fintype (WeldedEdgeLayer n k) :=
  if h1 : k.val < n then Fintype.ofEquiv _ (weldedEdgeLayerEquivLeft h1).symm
  else if h2 : k.val = n then Fintype.ofEquiv _ (weldedEdgeLayerEquivMid h2).symm
  else Fintype.ofEquiv _ (weldedEdgeLayerEquivRight (by omega)).symm

/-- Exact cardinality of each edge layer of the depth-`n` welded tree:
`2^{k+1}` for `k < n`, `2^{n+1}` for `k = n`, and `2^{2n+1-k}` for `k > n`. -/
theorem card_weldedEdgeLayer (n : ℕ) (k : Fin (2 * n + 1)) :
    Fintype.card (WeldedEdgeLayer n k) =
      if k.val < n then 2 ^ (k.val + 1)
      else if k.val = n then 2 ^ (n + 1)
      else 2 ^ (2 * n + 1 - k.val) := by
  by_cases h1 : k.val < n
  · rw [Fintype.card_congr (weldedEdgeLayerEquivLeft h1)]
    simp [h1]
  · by_cases h2 : k.val = n
    · rw [Fintype.card_congr (weldedEdgeLayerEquivMid h2)]
      simp [h2, pow_succ]
    · rw [Fintype.card_congr (weldedEdgeLayerEquivRight (by omega))]
      simp [h1, h2]

/-- An alternating Hamiltonian cycle joining the `2^n` leaves of the left complete binary tree
and the `2^n` leaves of the right complete binary tree (`main.tex:544-546`). The cycle visits
`leftOrder 0 — rightOrder 0 — leftOrder 1 — rightOrder 1 — ⋯ — leftOrder (2^n - 1) —
rightOrder (2^n - 1) — leftOrder 0`. -/
@[ext]
structure WeldedTreeCycle (n : ℕ) where
  /-- Cyclic ordering of the `2^n` leaves of the left tree. -/
  leftOrder : Fin (2 ^ n) ≃ (Fin n → Bool)
  /-- Cyclic ordering of the `2^n` leaves of the right tree. -/
  rightOrder : Fin (2 ^ n) ≃ (Fin n → Bool)

/-- Cyclic successor permutation on `Fin (2^n)`. -/
private def cycleStep (n : ℕ) : Equiv.Perm (Fin (2 ^ n)) where
  toFun j := ⟨(j.val + 1) % (2 ^ n), Nat.mod_lt _ (Nat.two_pow_pos n)⟩
  invFun j := ⟨(j.val + (2 ^ n - 1)) % (2 ^ n), Nat.mod_lt _ (Nat.two_pow_pos n)⟩
  left_inv j := by
    ext
    have hp : 0 < 2 ^ n := Nat.two_pow_pos n
    change ((j.val + 1) % 2 ^ n + (2 ^ n - 1)) % 2 ^ n = j.val
    rw [Nat.mod_add_mod, show j.val + 1 + (2 ^ n - 1) = j.val + 2 ^ n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  right_inv j := by
    ext
    have hp : 0 < 2 ^ n := Nat.two_pow_pos n
    change ((j.val + (2 ^ n - 1)) % 2 ^ n + 1) % 2 ^ n = j.val
    rw [Nat.mod_add_mod, show j.val + (2 ^ n - 1) + 1 = j.val + 2 ^ n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- Canonical alternating Hamiltonian cycle on the `2^n + 2^n` leaves of a depth-`n` welded tree. -/
noncomputable def canonicalWeldedTreeCycle (n : ℕ) : WeldedTreeCycle n where
  leftOrder := (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Bool) = 2 ^ n)).symm
  rightOrder := (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Bool) = 2 ^ n)).symm

private theorem card_fiber_finInit (d : ℕ) (u : Fin d → Bool) :
    Nat.card { e : Fin (d + 1) → Bool // Fin.init e = u } = 2 := by
  let equiv : { e : Fin (d + 1) → Bool // Fin.init e = u } ≃ Bool :=
    { toFun := fun e ↦ e.1 (Fin.last d)
      invFun := fun b ↦
        ⟨fun i ↦ if h : i.val < d then u ⟨i.val, h⟩ else b, by
          ext i
          simp [Fin.init, i.isLt]⟩
      left_inv := fun ⟨e, he⟩ ↦ by
        ext i
        by_cases hi : i.val < d
        · have := congrFun he ⟨i.val, hi⟩
          simpa [Fin.init, hi] using this.symm
        · have hlast : i = Fin.last d := Fin.ext (by dsimp; omega)
          subst hlast
          simp
      right_inv := fun b ↦ by simp }
  rw [Nat.card_congr equiv]
  simp

private theorem card_fiber_id {α : Type*} (x : α) :
    Nat.card { e : α // e = x } = 1 := by
  have : Unique { e : α // e = x } :=
    { default := ⟨x, rfl⟩
      uniq := fun ⟨_, h⟩ ↦ Subtype.ext h }
  exact Nat.card_unique

private theorem weldedDepth_castSucc_of_lt {n : ℕ} {k : Fin (2 * n + 1)} (h : k.val < n) :
    weldedDepth n k.castSucc.val = k.val := by
  unfold weldedDepth
  have : k.val ≤ n := h.le
  simp [this]

private theorem weldedDepth_succ_of_lt {n : ℕ} {k : Fin (2 * n + 1)} (h : k.val < n) :
    weldedDepth n k.succ.val = k.val + 1 := by
  unfold weldedDepth
  have : k.val + 1 ≤ n := h
  simp [this]

private theorem weldedDepth_castSucc_of_eq {n : ℕ} {k : Fin (2 * n + 1)} (h : k.val = n) :
    weldedDepth n k.castSucc.val = n := by
  unfold weldedDepth
  simp [h]

private theorem weldedDepth_succ_of_eq {n : ℕ} {k : Fin (2 * n + 1)} (h : k.val = n) :
    weldedDepth n k.succ.val = n := by
  unfold weldedDepth
  simp [h]
  omega

private theorem weldedDepth_castSucc_of_gt {n : ℕ} {k : Fin (2 * n + 1)} (h : n < k.val) :
    weldedDepth n k.castSucc.val = 2 * n + 1 - k.val := by
  unfold weldedDepth
  have hnot : ¬ (k.val ≤ n) := by omega
  simp [hnot]

private theorem weldedDepth_succ_of_gt {n : ℕ} {k : Fin (2 * n + 1)} (h : n < k.val) :
    weldedDepth n k.succ.val + 1 = 2 * n + 1 - k.val := by
  unfold weldedDepth
  have hnot : ¬ (k.val + 1 ≤ n) := by omega
  simp [hnot]
  omega

/-- Cast a binary string along a length equality. -/
private def castBits {a b : ℕ} (h : a = b) : (Fin a → Bool) ≃ (Fin b → Bool) :=
  Equiv.arrowCongr (finCongr h) (Equiv.refl Bool)

private theorem castBits_symm_apply {a b : ℕ} (h : a = b) (x : Fin a → Bool) :
    castBits h.symm (castBits h x) = x := by
  subst h; rfl

private theorem castBits_eq_iff {a b : ℕ} (h : a = b) (x : Fin a → Bool) (y : Fin b → Bool) :
    castBits h x = y ↔ x = castBits h.symm y := by
  subst h; rfl

/-- The welded tree graph `G_n` of depth `n` (with arbitrary alternating leaf cycle `C`) as a
1-dimensional hierarchical graph of length `2n + 1` (`main.tex:544-555, 831`). -/
def weldedTreeHierarchical (n : ℕ) (C : WeldedTreeCycle n) :
    HierarchicalGraph (WeldedVertexLayer n) (WeldedEdgeLayer n) where
  edge_nonempty k :=
    if h1 : k.val < n then ⟨.left h1 (fun _ ↦ false)⟩
    else if h2 : k.val = n then ⟨.mid h2 ⟨0, Nat.two_pow_pos n⟩ false⟩
    else ⟨.right (by omega) (fun _ ↦ false)⟩
  card_zero := by
    have h0 : weldedDepth n (0 : Fin (2 * n + 2)).val = 0 := by simp [weldedDepth]
    change Fintype.card (Fin (weldedDepth n (0 : Fin (2 * n + 2)).val) → Bool) = 1
    rw [h0]
    simp
  card_last := by
    have hl : weldedDepth n (Fin.last (2 * n + 1)).val = 0 := by
      unfold weldedDepth
      have hnot : ¬ (2 * n + 1 ≤ n) := by omega
      simp [hnot]
    change Fintype.card (Fin (weldedDepth n (Fin.last (2 * n + 1)).val) → Bool) = 1
    rw [hl]
    simp
  leftEnd k
    | .left h1 e => castBits (weldedDepth_castSucc_of_lt h1).symm (Fin.init e)
    | .mid h2 j s => castBits (weldedDepth_castSucc_of_eq h2).symm
        (if s then C.leftOrder (cycleStep n j) else C.leftOrder j)
    | .right h3 e => castBits (weldedDepth_castSucc_of_gt h3).symm e
  rightEnd k
    | .left h1 e => castBits (weldedDepth_succ_of_lt h1).symm e
    | .mid h2 j _ => castBits (weldedDepth_succ_of_eq h2).symm (C.rightOrder j)
    | .right h3 e =>
        castBits (by have := weldedDepth_succ_of_gt h3; omega :
            2 * n + 1 - k.val - 1 = weldedDepth n k.succ.val)
          (Fin.init (castBits (by have := weldedDepth_succ_of_gt h3; omega :
            2 * n + 1 - k.val = (2 * n + 1 - k.val - 1) + 1) e))
  degPlus k := if k.val ≤ n then 2 else 1
  degMinus k := if k.val < n then 1 else 2
  card_leftEnd k u := by
    by_cases h1 : k.val < n
    · have hle : k.val ≤ n := h1.le
      simp only [hle, ↓reduceIte]
      let u' : Fin k.val → Bool := castBits (weldedDepth_castSucc_of_lt h1) u
      refine (Nat.card_congr (β := { b : Fin (k.val + 1) → Bool // Fin.init b = u' })
        { toFun := fun ⟨e, he⟩ ↦ match e, he with
            | .left _ b, he => ⟨b, by
                have he' : castBits (weldedDepth_castSucc_of_lt h1).symm (Fin.init b) = u := he
                exact (Equiv.symm_apply_eq (castBits (weldedDepth_castSucc_of_lt h1))).mp he'⟩
            | .mid hm _ _, _ => (Nat.ne_of_lt h1 hm).elim
            | .right hr _, _ => (Nat.not_lt.mpr h1.le hr).elim
          invFun := fun ⟨b, hb⟩ ↦ ⟨.left h1 b, by
            change castBits (weldedDepth_castSucc_of_lt h1).symm (Fin.init b) = u
            rw [hb]
            exact (castBits (weldedDepth_castSucc_of_lt h1)).symm_apply_apply u⟩
          left_inv := fun ⟨e, _⟩ ↦ match e with
            | .left _ _ => rfl
            | .mid hm _ _ => (Nat.ne_of_lt h1 hm).elim
            | .right hr _ => (Nat.not_lt.mpr h1.le hr).elim
          right_inv := fun ⟨_, _⟩ ↦ rfl }).trans (card_fiber_finInit k.val u')
    · by_cases h2 : k.val = n
      · have hle : k.val ≤ n := h2.le
        simp only [hle, ↓reduceIte]
        let u' : Fin n → Bool := castBits (weldedDepth_castSucc_of_eq h2) u
        let j₀ : Fin (2 ^ n) := C.leftOrder.symm u'
        have hinv : ∀ s : Bool,
            castBits (weldedDepth_castSucc_of_eq h2).symm
              (if s then C.leftOrder (cycleStep n (if s then (cycleStep n).symm j₀ else j₀))
                else C.leftOrder (if s then (cycleStep n).symm j₀ else j₀)) = u := fun s ↦ by
          cases s <;> simp [j₀, u', castBits_symm_apply]
        refine (Nat.card_congr (β := Bool)
          { toFun := fun ⟨e, _⟩ ↦ match e with
              | .left hl _ => (h1 hl).elim
              | .mid _ _ s => s
              | .right hr _ => (Nat.ne_of_gt hr h2).elim
            invFun := fun s ↦ ⟨.mid h2 (if s then (cycleStep n).symm j₀ else j₀) s, hinv s⟩
            left_inv := fun ⟨e, he⟩ ↦ match e, he with
              | .left hl _, _ => (h1 hl).elim
              | .mid _ j s, he => by
                have hb' : (if s then C.leftOrder (cycleStep n j) else C.leftOrder j) = u' :=
                  (castBits_eq_iff (weldedDepth_castSucc_of_eq h2).symm _ _).mp he
                apply Subtype.ext
                cases s
                · simp only [Bool.false_eq_true, ↓reduceIte] at hb' ⊢
                  have hj : j = j₀ := by
                    rw [show j₀ = C.leftOrder.symm u' from rfl, ← hb', Equiv.symm_apply_apply]
                  subst hj
                  rfl
                · simp only [↓reduceIte] at hb' ⊢
                  have hj : cycleStep n j = j₀ := by
                    rw [show j₀ = C.leftOrder.symm u' from rfl, ← hb', Equiv.symm_apply_apply]
                  have hj' : j = (cycleStep n).symm j₀ := by
                    rw [← hj, Equiv.symm_apply_apply]
                  subst hj'
                  rfl
              | .right hr _, _ => (Nat.ne_of_gt hr h2).elim
            right_inv := fun _ ↦ rfl }).trans (by simp)
      · have h3 : n < k.val := by omega
        have hnot : ¬ k.val ≤ n := by omega
        simp only [hnot, ↓reduceIte]
        let u' : Fin (2 * n + 1 - k.val) → Bool := castBits (weldedDepth_castSucc_of_gt h3) u
        refine (Nat.card_congr (β := { b : Fin (2 * n + 1 - k.val) → Bool // b = u' })
          { toFun := fun ⟨e, he⟩ ↦ match e, he with
              | .left hl _, _ => (h1 hl).elim
              | .mid hm _ _, _ => (h2 hm).elim
              | .right _ b, he => ⟨b,
                  (Equiv.symm_apply_eq (castBits (weldedDepth_castSucc_of_gt h3))).mp he⟩
            invFun := fun ⟨b, hb⟩ ↦ ⟨.right h3 b, by
              change castBits (weldedDepth_castSucc_of_gt h3).symm b = u
              rw [hb]
              exact (castBits (weldedDepth_castSucc_of_gt h3)).symm_apply_apply u⟩
            left_inv := fun ⟨e, _⟩ ↦ match e with
              | .left hl _ => (h1 hl).elim
              | .mid hm _ _ => (h2 hm).elim
              | .right _ _ => rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }).trans (card_fiber_id u')
  card_rightEnd k v := by
    by_cases h1 : k.val < n
    · simp only [h1, ↓reduceIte]
      let v' : Fin (k.val + 1) → Bool := castBits (weldedDepth_succ_of_lt h1) v
      refine (Nat.card_congr (β := { b : Fin (k.val + 1) → Bool // b = v' })
        { toFun := fun ⟨e, he⟩ ↦ match e, he with
            | .left _ b, he => ⟨b,
                (Equiv.symm_apply_eq (castBits (weldedDepth_succ_of_lt h1))).mp he⟩
            | .mid hm _ _, _ => (Nat.ne_of_lt h1 hm).elim
            | .right hr _, _ => (Nat.not_lt.mpr h1.le hr).elim
          invFun := fun ⟨b, hb⟩ ↦ ⟨.left h1 b, by
            change castBits (weldedDepth_succ_of_lt h1).symm b = v
            rw [hb]
            exact (castBits (weldedDepth_succ_of_lt h1)).symm_apply_apply v⟩
          left_inv := fun ⟨e, _⟩ ↦ match e with
            | .left _ _ => rfl
            | .mid hm _ _ => (Nat.ne_of_lt h1 hm).elim
            | .right hr _ => (Nat.not_lt.mpr h1.le hr).elim
          right_inv := fun ⟨_, _⟩ ↦ rfl }).trans (card_fiber_id v')
    · simp only [h1, ↓reduceIte]
      by_cases h2 : k.val = n
      · let v' : Fin n → Bool := castBits (weldedDepth_succ_of_eq h2) v
        let j₀ : Fin (2 ^ n) := C.rightOrder.symm v'
        refine (Nat.card_congr (β := Bool)
          { toFun := fun ⟨e, _⟩ ↦ match e with
              | .left hl _ => (h1 hl).elim
              | .mid _ _ s => s
              | .right hr _ => (Nat.ne_of_gt hr h2).elim
            invFun := fun s ↦ ⟨.mid h2 j₀ s, by
              change castBits (weldedDepth_succ_of_eq h2).symm (C.rightOrder j₀) = v
              simp [j₀, v', castBits_symm_apply]⟩
            left_inv := fun ⟨e, he⟩ ↦ match e, he with
              | .left hl _, _ => (h1 hl).elim
              | .mid _ j s, he => by
                have hb' : C.rightOrder j = v' :=
                  (castBits_eq_iff (weldedDepth_succ_of_eq h2).symm _ _).mp he
                apply Subtype.ext
                have hj : j = j₀ := by
                  rw [show j₀ = C.rightOrder.symm v' from rfl, ← hb', Equiv.symm_apply_apply]
                subst hj
                rfl
              | .right hr _, _ => (Nat.ne_of_gt hr h2).elim
            right_inv := fun _ ↦ rfl }).trans (by simp)
      · have h3 : n < k.val := by omega
        have hgt := weldedDepth_succ_of_gt h3
        let d := 2 * n + 1 - k.val - 1
        have hd1 : d = weldedDepth n k.succ.val := by omega
        have hd2 : 2 * n + 1 - k.val = d + 1 := by omega
        let v' : Fin d → Bool := castBits hd1.symm v
        let eCast : (Fin (2 * n + 1 - k.val) → Bool) ≃ (Fin (d + 1) → Bool) := castBits hd2
        have hinv : ∀ (b : Fin (d + 1) → Bool), Fin.init b = v' →
            castBits hd1 (Fin.init (eCast (eCast.symm b))) = v := fun b hb ↦ by
          rw [Equiv.apply_symm_apply, hb]
          exact castBits_symm_apply hd1.symm v
        refine (Nat.card_congr (β := { b : Fin (d + 1) → Bool // Fin.init b = v' })
          { toFun := fun ⟨e, he⟩ ↦ match e, he with
              | .left hl _, _ => (h1 hl).elim
              | .mid hm _ _, _ => (h2 hm).elim
              | .right _ b, he => ⟨eCast b, (castBits_eq_iff hd1 _ _).mp he⟩
            invFun := fun ⟨b, hb⟩ ↦ ⟨.right h3 (eCast.symm b), hinv b hb⟩
            left_inv := fun ⟨e, _⟩ ↦ match e with
              | .left hl _ => (h1 hl).elim
              | .mid hm _ _ => (h2 hm).elim
              | .right _ b => Subtype.ext (by simp)
            right_inv := fun ⟨b, _⟩ ↦ Subtype.ext (by simp) }).trans (card_fiber_finInit d v')

/-- The extended welded tree graph `G_n'` of depth `n` with alternating leaf cycle `C` and
dangling weights `w0, wLast` (`main.tex:544-555, 749, 1102`). -/
noncomputable def weldedTreeGraph (n : ℕ) (C : WeldedTreeCycle n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast) :
    WeightedBipartiteGraph
      (HierarchicalGraph.PartA (WeldedVertexLayer n))
      (HierarchicalGraph.PartB (WeldedVertexLayer n))
      (HierarchicalGraph.TotalEdge (WeldedEdgeLayer n)) :=
  (weldedTreeHierarchical n C).toExtendedBipartite ⟨n, rfl⟩ w0 wLast hw0 hwLast

/-! ### Section 4 comparison: `‖v₀‖² = 6 · 2^n - 4` and `‖v₁‖² =
  2 - 3 / (2 · 2^n)` (`eqn:v0 and v1`) -/

private theorem sum_two_pow_range (n : ℕ) :
    ∑ i ∈ Finset.range n, (2 : ℝ) ^ (i + 1) = 2 * ((2 : ℝ) ^ n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private theorem sum_inv_two_pow_range (n : ℕ) :
    ∑ i ∈ Finset.range n, ((2 : ℝ) ^ (i + 1))⁻¹ = 1 - ((2 : ℝ) ^ n)⁻¹ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, mul_inv]
    ring

/-- Exact total weight of the depth-`n` welded tree (`eqn:v0 and v1`, `main.tex:709`):
`W = 2 ∑_{i=1}^n 2^i + 2^{n+1} = 6 · 2^n - 4`. -/
theorem weldedTree_totalWeight (n : ℕ) (C : WeldedTreeCycle n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast) :
    (weldedTreeGraph n C w0 wLast hw0 hwLast).totalWeight = 6 * (2 : ℝ) ^ n - 4 := by
  have hw : ∀ e, (weldedTreeGraph n C w0 wLast hw0 hwLast).weight e = 1 :=
    fun e ↦ (weldedTreeHierarchical n C).toExtendedBipartite_weight ⟨n, rfl⟩ w0 wLast hw0 hwLast e
  rw [WeightedBipartiteGraph.totalWeight_eq_sum, Finset.sum_congr rfl fun e _ ↦ hw e,
    Fintype.sum_sigma]
  have hlayer : ∀ k : Fin (2 * n + 1),
      ∑ _e : WeldedEdgeLayer n k, (1 : ℝ) = (Fintype.card (WeldedEdgeLayer n k) : ℝ) := by
    intro k
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  simp_rw [hlayer]
  have hcard : ∀ k : Fin (2 * n + 1), (Fintype.card (WeldedEdgeLayer n k) : ℝ) =
      if k.val < n then (2 : ℝ) ^ (k.val + 1)
      else if k.val = n then (2 : ℝ) ^ (n + 1)
      else (2 : ℝ) ^ (2 * n + 1 - k.val) := by
    intro k
    rw [card_weldedEdgeLayer]
    split_ifs <;> norm_cast
  simp_rw [hcard]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    if k < n then (2 : ℝ) ^ (k + 1)
    else if k = n then (2 : ℝ) ^ (n + 1)
    else (2 : ℝ) ^ (2 * n + 1 - k)),
    show Finset.range (2 * n + 1) = Finset.range ((n + 1) + n) by congr 1; omega,
    Finset.sum_range_add, Finset.sum_range_succ]
  have hleft : ∑ k ∈ Finset.range n,
      (if k < n then (2 : ℝ) ^ (k + 1)
        else if k = n then (2 : ℝ) ^ (n + 1)
        else (2 : ℝ) ^ (2 * n + 1 - k)) =
      ∑ k ∈ Finset.range n, (2 : ℝ) ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp [hk]
  have hmid : (if n < n then (2 : ℝ) ^ (n + 1)
      else if n = n then (2 : ℝ) ^ (n + 1)
      else (2 : ℝ) ^ (2 * n + 1 - n)) = (2 : ℝ) ^ (n + 1) := by
    simp
  have hright : ∑ j ∈ Finset.range n,
      (if (n + 1) + j < n then (2 : ℝ) ^ ((n + 1) + j + 1)
        else if (n + 1) + j = n then (2 : ℝ) ^ (n + 1)
        else (2 : ℝ) ^ (2 * n + 1 - ((n + 1) + j))) =
      ∑ k ∈ Finset.range n, (2 : ℝ) ^ (k + 1) := by
    refine Finset.sum_bij (fun j _ ↦ n - 1 - j)
      (fun j hj ↦ by rw [Finset.mem_range] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
      (fun k hk ↦ by
        rw [Finset.mem_range] at hk
        exact ⟨n - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        have h1 : ¬ (n + 1) + j < n := by omega
        have h2 : (n + 1) + j ≠ n := by omega
        simp only [h1, h2, ↓reduceIte]
        congr 1
        omega)
  rw [hleft, hmid, hright, sum_two_pow_range, pow_succ]
  ring

/-- The uniform layer unit flow on `G_n` (`main.tex:684, 711`) has exact energy
`2 - 3 / (2 · 2^n)`, establishing `R_{s,t} ≤ 2 - 3 / (2 · 2^n) = O(1)` (`eqn:v0 and v1`). -/
theorem weldedTree_uniformFlow_energy (n : ℕ) (C : WeldedTreeCycle n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast) :
    let G' := weldedTreeGraph n C w0 wLast hw0 hwLast
    ∃ p : HierarchicalGraph.TotalEdge (WeldedEdgeLayer n) → ℝ,
      G'.IsUnitFlow p ∧
      G'.flowEnergy p = 2 - 3 / (2 * (2 : ℝ) ^ n) := by
  classical
  intro G'
  let H := weldedTreeHierarchical n C
  let p : HierarchicalGraph.TotalEdge (WeldedEdgeLayer n) → ℝ := fun ⟨k, _⟩ ↦
    ((-1 : ℝ) ^ k.val) / (Fintype.card (WeldedEdgeLayer n k) : ℝ)
  have hcard_pos : ∀ k : Fin (2 * n + 1), (0 : ℝ) < Fintype.card (WeldedEdgeLayer n k) := fun k ↦
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (H.edge_nonempty k))
  have hflow : G'.IsUnitFlow p := by
    rw [G'.isUnitFlow_iff]
    refine ⟨fun e hw ↦ by
      rw [show G'.weight e =
        1 from H.toExtendedBipartite_weight ⟨n, rfl⟩ w0 wLast hw0 hwLast e] at hw
      exact absurd hw one_ne_zero, ?_, ?_⟩
    · rintro ⟨i, u⟩
      rw [Fintype.sum_sigma]
      have hlayer : ∀ k : Fin (2 * n + 1),
          ∑ e : WeldedEdgeLayer n k, (if G'.src ⟨k, e⟩ = ⟨i, u⟩ then p ⟨k, e⟩ else 0) =
          if hk : Even k.val then
            if (⟨k.castSucc, hk⟩ : EvenLayer (2 * n + 1)) = i then
              (H.degPlus k : ℝ) * (1 / (Fintype.card (WeldedEdgeLayer n k) : ℝ))
            else 0
          else
            if (⟨k.succ, by
              rcases Nat.not_even_iff_odd.mp hk with ⟨j, hj⟩
              exact ⟨j + 1, by simp [hj]; omega⟩⟩ : EvenLayer (2 * n + 1)) = i then
              (H.degMinus k : ℝ) * ((-1) / (Fintype.card (WeldedEdgeLayer n k) : ℝ))
            else 0 := by
        intro k
        rw [← Finset.sum_filter]
        have hconst : ∀ e : WeldedEdgeLayer n k, p ⟨k, e⟩ =
            ((-1 : ℝ) ^ k.val) / (Fintype.card (WeldedEdgeLayer n k) : ℝ) := fun _ ↦ rfl
        simp_rw [hconst]
        rw [Finset.sum_const, nsmul_eq_mul]
        by_cases hk : Even k.val
        · have hsrc_eq : ∀ e : WeldedEdgeLayer n k,
              G'.src ⟨k, e⟩ = ⟨⟨k.castSucc, hk⟩, H.leftEnd k e⟩ :=
            fun e ↦ H.toExtendedBipartite_src_even ⟨n, rfl⟩ w0 wLast hw0 hwLast hk e
          simp_rw [hsrc_eq]
          simp only [hk, ↓reduceDIte]
          split_ifs with hmatch
          · subst hmatch
            have hpow : (-1 : ℝ) ^ k.val = 1 := Even.neg_one_pow hk
            have hfilt : (Finset.univ.filter fun e : WeldedEdgeLayer n k ↦
                (⟨⟨k.castSucc, hk⟩, H.leftEnd k e⟩ :
                  HierarchicalGraph.PartA (WeldedVertexLayer n)) = ⟨⟨k.castSucc, hk⟩, u⟩).card =
                H.degPlus k := by
              have : (Finset.univ.filter fun e : WeldedEdgeLayer n k ↦
                  (⟨⟨k.castSucc, hk⟩, H.leftEnd k e⟩ :
                    HierarchicalGraph.PartA (WeldedVertexLayer n)) = ⟨⟨k.castSucc, hk⟩, u⟩) =
                  (Finset.univ.filter fun e : WeldedEdgeLayer n k ↦ H.leftEnd k e = u) := by
                ext e; simp
              rw [this, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
              exact H.card_leftEnd k u
            rw [hfilt, hpow]
          · have hne : ∀ e : WeldedEdgeLayer n k,
                (⟨⟨k.castSucc, hk⟩, H.leftEnd k e⟩ :
                  HierarchicalGraph.PartA (WeldedVertexLayer n)) ≠ ⟨i, u⟩ :=
              fun _ h ↦ hmatch (congrArg Sigma.fst h)
            simp [hne]
        · have hsrc_eq : ∀ e : WeldedEdgeLayer n k,
              G'.src ⟨k, e⟩ = ⟨⟨k.succ, by
                rcases Nat.not_even_iff_odd.mp hk with ⟨j, hj⟩
                exact ⟨j + 1, by simp [hj]; omega⟩⟩, H.rightEnd k e⟩ :=
            fun e ↦ H.toExtendedBipartite_src_odd ⟨n, rfl⟩ w0 wLast hw0 hwLast hk e
          simp_rw [hsrc_eq]
          simp only [hk, ↓reduceDIte]
          have hev : Even k.succ.val := by
            rcases Nat.not_even_iff_odd.mp hk with ⟨j, hj⟩
            exact ⟨j + 1, by simp [hj]; omega⟩
          split_ifs with hmatch
          · subst hmatch
            have hpow : (-1 : ℝ) ^ k.val = -1 := Odd.neg_one_pow (Nat.not_even_iff_odd.mp hk)
            have hfilt : (Finset.univ.filter fun e : WeldedEdgeLayer n k ↦
                (⟨⟨k.succ, hev⟩, H.rightEnd k e⟩ :
                  HierarchicalGraph.PartA (WeldedVertexLayer n)) = ⟨⟨k.succ, hev⟩, u⟩).card =
                H.degMinus k := by
              have : (Finset.univ.filter fun e : WeldedEdgeLayer n k ↦
                  (⟨⟨k.succ, hev⟩, H.rightEnd k e⟩ :
                    HierarchicalGraph.PartA (WeldedVertexLayer n)) = ⟨⟨k.succ, hev⟩, u⟩) =
                  (Finset.univ.filter fun e : WeldedEdgeLayer n k ↦ H.rightEnd k e = u) := by
                ext e; simp
              rw [this, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
              exact H.card_rightEnd k u
            rw [hfilt, hpow]
          · have hne : ∀ e : WeldedEdgeLayer n k,
                (⟨⟨k.succ, hev⟩, H.rightEnd k e⟩ :
                  HierarchicalGraph.PartA (WeldedVertexLayer n)) ≠ ⟨i, u⟩ :=
              fun _ h ↦ hmatch (congrArg Sigma.fst h)
            simp [hne]
      simp_rw [hlayer]
      -- Simplify each layer's ratio deg / |L_k| = 1 / |S_i|
      have hratio_plus : ∀ k : Fin (2 * n + 1),
          (H.degPlus k : ℝ) * (1 / (Fintype.card (WeldedEdgeLayer n k) : ℝ)) =
            (Fintype.card (WeldedVertexLayer n k.castSucc) : ℝ)⁻¹ := by
        intro k
        have hdc : (Fintype.card (WeldedVertexLayer n k.castSucc) : ℝ) * (H.degPlus k : ℝ) =
            (Fintype.card (WeldedEdgeLayer n k) : ℝ) := by
          exact_mod_cast H.card_vertex_mul_degPlus k
        have hSpos : (0 : ℝ) < Fintype.card (WeldedVertexLayer n k.castSucc) := by
          simp
        field_simp [(hcard_pos k).ne', hSpos.ne']
        linarith
      have hratio_minus : ∀ k : Fin (2 * n + 1),
          (H.degMinus k : ℝ) * ((-1) / (Fintype.card (WeldedEdgeLayer n k) : ℝ)) =
            -(Fintype.card (WeldedVertexLayer n k.succ) : ℝ)⁻¹ := by
        intro k
        have hdc : (Fintype.card (WeldedVertexLayer n k.succ) : ℝ) * (H.degMinus k : ℝ) =
            (Fintype.card (WeldedEdgeLayer n k) : ℝ) := by
          exact_mod_cast H.card_vertex_mul_degMinus k
        have hSpos : (0 : ℝ) < Fintype.card (WeldedVertexLayer n k.succ) := by
          simp
        field_simp [(hcard_pos k).ne', hSpos.ne']
        linarith
      rcases i.2 with ⟨j, hj⟩
      have hi_eq : i.1.val = 2 * j := by omega
      have hi_lt : 2 * j < 2 * n + 1 := by have := i.1.isLt; omega
      have hsplit : ∀ k : Fin (2 * n + 1),
          (if hk : Even k.val then
            if (⟨k.castSucc, hk⟩ : EvenLayer (2 * n + 1)) = i then
              (H.degPlus k : ℝ) * (1 / (Fintype.card (WeldedEdgeLayer n k) : ℝ))
            else 0
          else
            if (⟨k.succ, by
              rcases Nat.not_even_iff_odd.mp hk with ⟨m, hm⟩
              exact ⟨m + 1, by simp [hm]; omega⟩⟩ : EvenLayer (2 * n + 1)) = i then
              (H.degMinus k : ℝ) * ((-1) / (Fintype.card (WeldedEdgeLayer n k) : ℝ))
            else 0) =
          (if k = ⟨2 * j, hi_lt⟩ then (Fintype.card (WeldedVertexLayer n i.1) : ℝ)⁻¹ else 0) +
          (if hj0 : 0 < j then
            if k = ⟨2 * j - 1, by omega⟩ then
              -(Fintype.card (WeldedVertexLayer n i.1) : ℝ)⁻¹
            else 0
          else 0) := by
        intro k
        by_cases hk1 : k = ⟨2 * j, hi_lt⟩
        · subst hk1
          have hev : Even (2 * j) := ⟨j, by omega⟩
          have hmatch : (⟨(⟨2 * j, hi_lt⟩ : Fin (2 * n + 1)).castSucc, hev⟩ :
              EvenLayer (2 * n + 1)) = i := Subtype.ext (Fin.ext (by dsimp; omega))
          have hk2 : ∀ hj0 : 0 < j, (⟨2 * j, hi_lt⟩ : Fin (2 * n + 1)) ≠ ⟨2 * j - 1, by omega⟩ := by
            intro hj0 h
            have := congrArg Fin.val h
            dsimp at this
            omega
          simp only [hev, ↓reduceDIte, hmatch, ↓reduceIte]
          rw [hratio_plus ⟨2 * j, hi_lt⟩]
          have hcast : (⟨2 * j, hi_lt⟩ : Fin (2 * n + 1)).castSucc = i.1 :=
            Fin.ext (by dsimp; omega)
          rw [hcast]
          by_cases hj0 : 0 < j
          · simp [hj0, hk2 hj0]
          · simp [hj0]
        · by_cases hj0 : 0 < j
          · by_cases hk2 : k = ⟨2 * j - 1, by omega⟩
            · subst hk2
              have hne_ev : ¬ Even (2 * j - 1) := by
                rw [Nat.not_even_iff_odd]
                exact ⟨j - 1, by omega⟩
              have hmatch : (⟨(⟨2 * j - 1, by omega⟩ : Fin (2 * n + 1)).succ, by
                  rcases Nat.not_even_iff_odd.mp hne_ev with ⟨m, hm⟩
                  exact ⟨m + 1, by simp [hm]; omega⟩⟩ : EvenLayer (2 * n + 1)) = i :=
                Subtype.ext (Fin.ext (by dsimp; omega))
              simp only [hne_ev, ↓reduceDIte, hmatch, ↓reduceIte, hk1, hj0, zero_add]
              rw [hratio_minus ⟨2 * j - 1, by omega⟩]
              have hcast : (⟨2 * j - 1, by omega⟩ : Fin (2 * n + 1)).succ = i.1 :=
                Fin.ext (by dsimp; omega)
              rw [hcast]
            · simp only [hk1, ↓reduceIte, hj0, ↓reduceDIte, hk2, add_zero]
              split_ifs with hk hmatch hmatch2
              · exfalso
                have := congrArg (fun x : EvenLayer (2 * n + 1) ↦ x.1.val) hmatch
                exact hk1 (Fin.ext (by dsimp at this ⊢; omega))
              · rfl
              · exfalso
                have := congrArg (fun x : EvenLayer (2 * n + 1) ↦ x.1.val) hmatch2
                exact hk2 (Fin.ext (by dsimp at this ⊢; omega))
              · rfl
          · simp only [hk1, ↓reduceIte, hj0, ↓reduceDIte, add_zero]
            split_ifs with hk hmatch hmatch2
            · exfalso
              have := congrArg (fun x : EvenLayer (2 * n + 1) ↦ x.1.val) hmatch
              exact hk1 (Fin.ext (by dsimp at this ⊢; omega))
            · rfl
            · exfalso
              have := congrArg (fun x : EvenLayer (2 * n + 1) ↦ x.1.val) hmatch2
              dsimp at this
              omega
            · rfl
      rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_add_distrib]
      by_cases hj0 : 0 < j
      · have hne : (⟨i, u⟩ : HierarchicalGraph.PartA (WeldedVertexLayer n)) ≠ G'.source := by
          intro h
          rw [show G'.source = ⟨⟨0, Even.zero⟩, H.sourceVertex⟩ from
            H.toExtendedBipartite_source ⟨n, rfl⟩ w0 wLast hw0 hwLast] at h
          have := congrArg (fun x : HierarchicalGraph.PartA (WeldedVertexLayer n) ↦ x.1.1.val) h
          change i.1.val = 0 at this
          omega
        simp [hj0, hne]
      · have hj_eq0 : j = 0 := by omega
        subst hj_eq0
        have hi0 : i = ⟨0, Even.zero⟩ := Subtype.ext (Fin.ext (by dsimp; omega))
        subst hi0
        have hu : u = H.sourceVertex := H.eq_sourceVertex u
        subst hu
        have hsrc : (⟨⟨0, Even.zero⟩, H.sourceVertex⟩ :
            HierarchicalGraph.PartA (WeldedVertexLayer n)) = G'.source :=
          (H.toExtendedBipartite_source ⟨n, rfl⟩ w0 wLast hw0 hwLast).symm
        have hcard0 : Fintype.card (WeldedVertexLayer n 0) = 1 := H.card_zero
        simp [hsrc, hcard0]
    · rintro ⟨i, v⟩
      rw [Fintype.sum_sigma]
      have hlayer : ∀ k : Fin (2 * n + 1),
          ∑ e : WeldedEdgeLayer n k, (if G'.dst ⟨k, e⟩ = ⟨i, v⟩ then p ⟨k, e⟩ else 0) =
          if hk : Even k.val then
            if (⟨k.succ, by
              rcases hk with ⟨m, hm⟩
              exact ⟨m, by simp [hm]; omega⟩⟩ : OddLayer (2 * n + 1)) = i then
              (H.degMinus k : ℝ) * (1 / (Fintype.card (WeldedEdgeLayer n k) : ℝ))
            else 0
          else
            if (⟨k.castSucc, Nat.not_even_iff_odd.mp hk⟩ : OddLayer (2 * n + 1)) = i then
              (H.degPlus k : ℝ) * ((-1) / (Fintype.card (WeldedEdgeLayer n k) : ℝ))
            else 0 := by
        intro k
        rw [← Finset.sum_filter]
        have hconst : ∀ e : WeldedEdgeLayer n k, p ⟨k, e⟩ =
            ((-1 : ℝ) ^ k.val) / (Fintype.card (WeldedEdgeLayer n k) : ℝ) := fun _ ↦ rfl
        simp_rw [hconst]
        rw [Finset.sum_const, nsmul_eq_mul]
        by_cases hk : Even k.val
        · have hdst_eq : ∀ e : WeldedEdgeLayer n k,
              G'.dst ⟨k, e⟩ = ⟨⟨k.succ, by
                rcases hk with ⟨m, hm⟩
                exact ⟨m, by simp [hm]; omega⟩⟩, H.rightEnd k e⟩ :=
            fun e ↦ H.toExtendedBipartite_dst_even ⟨n, rfl⟩ w0 wLast hw0 hwLast hk e
          simp_rw [hdst_eq]
          simp only [hk, ↓reduceDIte]
          have hodd : Odd k.succ.val := by
            rcases hk with ⟨m, hm⟩
            exact ⟨m, by simp [hm]; omega⟩
          split_ifs with hmatch
          · subst hmatch
            have hpow : (-1 : ℝ) ^ k.val = 1 := Even.neg_one_pow hk
            have hfilt : (Finset.univ.filter fun e : WeldedEdgeLayer n k ↦
                (⟨⟨k.succ, hodd⟩, H.rightEnd k e⟩ :
                  HierarchicalGraph.PartB (WeldedVertexLayer n)) = ⟨⟨k.succ, hodd⟩, v⟩).card =
                H.degMinus k := by
              have : (Finset.univ.filter fun e : WeldedEdgeLayer n k ↦
                  (⟨⟨k.succ, hodd⟩, H.rightEnd k e⟩ :
                    HierarchicalGraph.PartB (WeldedVertexLayer n)) = ⟨⟨k.succ, hodd⟩, v⟩) =
                  (Finset.univ.filter fun e : WeldedEdgeLayer n k ↦ H.rightEnd k e = v) := by
                ext e; simp
              rw [this, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
              exact H.card_rightEnd k v
            rw [hfilt, hpow]
          · have hne : ∀ e : WeldedEdgeLayer n k,
                (⟨⟨k.succ, hodd⟩, H.rightEnd k e⟩ :
                  HierarchicalGraph.PartB (WeldedVertexLayer n)) ≠ ⟨i, v⟩ :=
              fun _ h ↦ hmatch (congrArg Sigma.fst h)
            simp [hne]
        · have hdst_eq : ∀ e : WeldedEdgeLayer n k,
              G'.dst ⟨k, e⟩ = ⟨⟨k.castSucc, Nat.not_even_iff_odd.mp hk⟩, H.leftEnd k e⟩ :=
            fun e ↦ H.toExtendedBipartite_dst_odd ⟨n, rfl⟩ w0 wLast hw0 hwLast hk e
          simp_rw [hdst_eq]
          simp only [hk, ↓reduceDIte]
          split_ifs with hmatch
          · subst hmatch
            have hpow : (-1 : ℝ) ^ k.val = -1 := Odd.neg_one_pow (Nat.not_even_iff_odd.mp hk)
            have hfilt : (Finset.univ.filter fun e : WeldedEdgeLayer n k ↦
                (⟨⟨k.castSucc, Nat.not_even_iff_odd.mp hk⟩, H.leftEnd k e⟩ :
                  HierarchicalGraph.PartB (WeldedVertexLayer n)) =
                  ⟨⟨k.castSucc, Nat.not_even_iff_odd.mp hk⟩, v⟩).card =
                H.degPlus k := by
              have : (Finset.univ.filter fun e : WeldedEdgeLayer n k ↦
                  (⟨⟨k.castSucc, Nat.not_even_iff_odd.mp hk⟩, H.leftEnd k e⟩ :
                    HierarchicalGraph.PartB (WeldedVertexLayer n)) =
                    ⟨⟨k.castSucc, Nat.not_even_iff_odd.mp hk⟩, v⟩) =
                  (Finset.univ.filter fun e : WeldedEdgeLayer n k ↦ H.leftEnd k e = v) := by
                ext e; simp
              rw [this, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
              exact H.card_leftEnd k v
            rw [hfilt, hpow]
          · have hne : ∀ e : WeldedEdgeLayer n k,
                (⟨⟨k.castSucc, Nat.not_even_iff_odd.mp hk⟩, H.leftEnd k e⟩ :
                  HierarchicalGraph.PartB (WeldedVertexLayer n)) ≠ ⟨i, v⟩ :=
              fun _ h ↦ hmatch (congrArg Sigma.fst h)
            simp [hne]
      simp_rw [hlayer]
      have hratio_minus : ∀ k : Fin (2 * n + 1),
          (H.degMinus k : ℝ) * (1 / (Fintype.card (WeldedEdgeLayer n k) : ℝ)) =
            (Fintype.card (WeldedVertexLayer n k.succ) : ℝ)⁻¹ := by
        intro k
        have hdc : (Fintype.card (WeldedVertexLayer n k.succ) : ℝ) * (H.degMinus k : ℝ) =
            (Fintype.card (WeldedEdgeLayer n k) : ℝ) := by
          exact_mod_cast H.card_vertex_mul_degMinus k
        have hSpos : (0 : ℝ) < Fintype.card (WeldedVertexLayer n k.succ) := by simp
        field_simp [(hcard_pos k).ne', hSpos.ne']
        linarith
      have hratio_plus : ∀ k : Fin (2 * n + 1),
          (H.degPlus k : ℝ) * ((-1) / (Fintype.card (WeldedEdgeLayer n k) : ℝ)) =
            -(Fintype.card (WeldedVertexLayer n k.castSucc) : ℝ)⁻¹ := by
        intro k
        have hdc : (Fintype.card (WeldedVertexLayer n k.castSucc) : ℝ) * (H.degPlus k : ℝ) =
            (Fintype.card (WeldedEdgeLayer n k) : ℝ) := by
          exact_mod_cast H.card_vertex_mul_degPlus k
        have hSpos : (0 : ℝ) < Fintype.card (WeldedVertexLayer n k.castSucc) := by simp
        field_simp [(hcard_pos k).ne', hSpos.ne']
        linarith
      rcases i.2 with ⟨j, hj⟩
      have hi_le : 2 * j + 1 ≤ 2 * n + 1 := by have := i.1.isLt; omega
      have hsplit : ∀ k : Fin (2 * n + 1),
          (if hk : Even k.val then
            if (⟨k.succ, by
              rcases hk with ⟨m, hm⟩
              exact ⟨m, by simp [hm]; omega⟩⟩ : OddLayer (2 * n + 1)) = i then
              (H.degMinus k : ℝ) * (1 / (Fintype.card (WeldedEdgeLayer n k) : ℝ))
            else 0
          else
            if (⟨k.castSucc, Nat.not_even_iff_odd.mp hk⟩ : OddLayer (2 * n + 1)) = i then
              (H.degPlus k : ℝ) * ((-1) / (Fintype.card (WeldedEdgeLayer n k) : ℝ))
            else 0) =
          (if k = ⟨2 * j, by omega⟩ then (Fintype.card (WeldedVertexLayer n i.1) : ℝ)⁻¹ else 0) +
          (if hlt : 2 * j + 1 < 2 * n + 1 then
            if k = ⟨2 * j + 1, hlt⟩ then
              -(Fintype.card (WeldedVertexLayer n i.1) : ℝ)⁻¹
            else 0
          else 0) := by
        intro k
        by_cases hk1 : k = ⟨2 * j, by omega⟩
        · subst hk1
          have hev : Even (2 * j) := ⟨j, by omega⟩
          have hmatch : (⟨(⟨2 * j, by omega⟩ : Fin (2 * n + 1)).succ, by
              rcases hev with ⟨m, hm⟩
              exact ⟨m, by simp [hm]; omega⟩⟩ : OddLayer (2 * n + 1)) = i :=
            Subtype.ext (Fin.ext (by dsimp; omega))
          have hk2 : ∀ hlt : 2 * j + 1 < 2 * n + 1,
              (⟨2 * j, by omega⟩ : Fin (2 * n + 1)) ≠ ⟨2 * j + 1, hlt⟩ := by
            intro hlt h
            have := congrArg Fin.val h
            dsimp at this
            omega
          simp only [hev, ↓reduceDIte, hmatch, ↓reduceIte]
          rw [hratio_minus ⟨2 * j, by omega⟩]
          have hcast : (⟨2 * j, by omega⟩ : Fin (2 * n + 1)).succ = i.1 :=
            Fin.ext (by dsimp; omega)
          rw [hcast]
          by_cases hlt : 2 * j + 1 < 2 * n + 1
          · simp [hlt, hk2 hlt]
          · simp [hlt]
        · by_cases hlt : 2 * j + 1 < 2 * n + 1
          · by_cases hk2 : k = ⟨2 * j + 1, hlt⟩
            · subst hk2
              have hne_ev : ¬ Even (2 * j + 1) := by
                rw [Nat.not_even_iff_odd]
                exact ⟨j, rfl⟩
              have hmatch : (⟨(⟨2 * j + 1, hlt⟩ : Fin (2 * n + 1)).castSucc,
                  Nat.not_even_iff_odd.mp hne_ev⟩ : OddLayer (2 * n + 1)) = i :=
                Subtype.ext (Fin.ext (by dsimp; omega))
              simp only [hne_ev, ↓reduceDIte, hmatch, ↓reduceIte, hk1, hlt, zero_add]
              rw [hratio_plus ⟨2 * j + 1, hlt⟩]
              have hcast : (⟨2 * j + 1, hlt⟩ : Fin (2 * n + 1)).castSucc = i.1 :=
                Fin.ext (by dsimp; omega)
              rw [hcast]
            · simp only [hk1, ↓reduceIte, hlt, ↓reduceDIte, hk2, add_zero]
              split_ifs with hk hmatch hmatch2
              · exfalso
                have := congrArg (fun x : OddLayer (2 * n + 1) ↦ x.1.val) hmatch
                exact hk1 (Fin.ext (by dsimp at this ⊢; omega))
              · rfl
              · exfalso
                have := congrArg (fun x : OddLayer (2 * n + 1) ↦ x.1.val) hmatch2
                exact hk2 (Fin.ext (by dsimp at this ⊢; omega))
              · rfl
          · simp only [hk1, ↓reduceIte, hlt, ↓reduceDIte, add_zero]
            split_ifs with hk hmatch hmatch2
            · exfalso
              have := congrArg (fun x : OddLayer (2 * n + 1) ↦ x.1.val) hmatch
              exact hk1 (Fin.ext (by dsimp at this ⊢; omega))
            · rfl
            · exfalso
              have := congrArg (fun x : OddLayer (2 * n + 1) ↦ x.1.val) hmatch2
              have hkl : k.val < 2 * n + 1 := k.isLt
              dsimp at this
              omega
            · rfl
      rw [Finset.sum_congr rfl fun k _ ↦ hsplit k, Finset.sum_add_distrib]
      by_cases hlt : 2 * j + 1 < 2 * n + 1
      · have hne : (⟨i, v⟩ : HierarchicalGraph.PartB (WeldedVertexLayer n)) ≠ G'.target := by
          intro h
          rw [show G'.target = ⟨⟨Fin.last (2 * n + 1), ⟨n, rfl⟩⟩, H.targetVertex⟩ from
            H.toExtendedBipartite_target ⟨n, rfl⟩ w0 wLast hw0 hwLast] at h
          have := congrArg (fun x : HierarchicalGraph.PartB (WeldedVertexLayer n) ↦ x.1.1.val) h
          change i.1.val = 2 * n + 1 at this
          omega
        simp [hlt, hne]
      · have hjn : j = n := by omega
        subst j
        have hil : i = ⟨Fin.last (2 * n + 1), ⟨n, rfl⟩⟩ :=
          Subtype.ext (Fin.ext (by dsimp; omega))
        subst hil
        have hv : v = H.targetVertex := H.eq_targetVertex v
        subst hv
        have htgt : (⟨⟨Fin.last (2 * n + 1), ⟨n, rfl⟩⟩, H.targetVertex⟩ :
            HierarchicalGraph.PartB (WeldedVertexLayer n)) = G'.target :=
          (H.toExtendedBipartite_target ⟨n, rfl⟩ w0 wLast hw0 hwLast).symm
        have hcardL : Fintype.card (WeldedVertexLayer n (Fin.last (2 * n + 1))) = 1 := H.card_last
        simp [htgt, hcardL]
  refine ⟨p, hflow, ?_⟩
  rw [WeightedBipartiteGraph.flowEnergy_eq_sum, Fintype.sum_sigma]
  have hlayer : ∀ k : Fin (2 * n + 1),
      ∑ e : WeldedEdgeLayer n k, p ⟨k, e⟩ ^ 2 / G'.weight ⟨k, e⟩ =
        (Fintype.card (WeldedEdgeLayer n k) : ℝ)⁻¹ := by
    intro k
    have hterm : ∀ e : WeldedEdgeLayer n k,
        p ⟨k, e⟩ ^ 2 / G'.weight ⟨k, e⟩ = ((Fintype.card (WeldedEdgeLayer n k) : ℝ) ^ 2)⁻¹ := by
      intro e
      rw [show G'.weight ⟨k, e⟩ =
        1 from H.toExtendedBipartite_weight ⟨n, rfl⟩ w0 wLast hw0 hwLast _]
      change (((-1 : ℝ) ^ k.val) / (Fintype.card (WeldedEdgeLayer n k) : ℝ)) ^ 2 / 1 = _
      rw [div_one, div_pow, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow, one_div]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hp := (hcard_pos k).ne'
    field_simp [hp]
  simp_rw [hlayer]
  have hcard : ∀ k : Fin (2 * n + 1), (Fintype.card (WeldedEdgeLayer n k) : ℝ)⁻¹ =
      if k.val < n then ((2 : ℝ) ^ (k.val + 1))⁻¹
      else if k.val = n then ((2 : ℝ) ^ (n + 1))⁻¹
      else ((2 : ℝ) ^ (2 * n + 1 - k.val))⁻¹ := by
    intro k
    rw [card_weldedEdgeLayer]
    split_ifs <;> norm_cast
  simp_rw [hcard]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
    if k < n then ((2 : ℝ) ^ (k + 1))⁻¹
    else if k = n then ((2 : ℝ) ^ (n + 1))⁻¹
    else ((2 : ℝ) ^ (2 * n + 1 - k))⁻¹),
    show Finset.range (2 * n + 1) = Finset.range ((n + 1) + n) by congr 1; omega,
    Finset.sum_range_add, Finset.sum_range_succ]
  have hleft : ∑ k ∈ Finset.range n,
      (if k < n then ((2 : ℝ) ^ (k + 1))⁻¹
        else if k = n then ((2 : ℝ) ^ (n + 1))⁻¹
        else ((2 : ℝ) ^ (2 * n + 1 - k))⁻¹) =
      ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (k + 1))⁻¹ := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp [hk]
  have hmid : (if n < n then ((2 : ℝ) ^ (n + 1))⁻¹
      else if n = n then ((2 : ℝ) ^ (n + 1))⁻¹
      else ((2 : ℝ) ^ (2 * n + 1 - n))⁻¹) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
    simp
  have hright : ∑ j ∈ Finset.range n,
      (if (n + 1) + j < n then ((2 : ℝ) ^ ((n + 1) + j + 1))⁻¹
        else if (n + 1) + j = n then ((2 : ℝ) ^ (n + 1))⁻¹
        else ((2 : ℝ) ^ (2 * n + 1 - ((n + 1) + j)))⁻¹) =
      ∑ k ∈ Finset.range n, ((2 : ℝ) ^ (k + 1))⁻¹ := by
    refine Finset.sum_bij (fun j _ ↦ n - 1 - j)
      (fun j hj ↦ by rw [Finset.mem_range] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
      (fun k hk ↦ by
        rw [Finset.mem_range] at hk
        exact ⟨n - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun j hj ↦ by
        rw [Finset.mem_range] at hj
        have h1 : ¬ (n + 1) + j < n := by omega
        have h2 : (n + 1) + j ≠ n := by omega
        simp only [h1, h2, ↓reduceIte]
        congr 2
        omega)
  rw [hleft, hmid, hright, sum_inv_two_pow_range, pow_succ]
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]
  ring

/-- Upper bound `R_{s,t} ≤ 2 - 3 / (2 · 2^n)` on the effective resistance of the welded tree
(`main.tex:711`). -/
theorem weldedTree_effectiveResistance_le (n : ℕ) (C : WeldedTreeCycle n)
    (w0 wLast : ℝ) (hw0 : 0 ≤ w0) (hwLast : 0 ≤ wLast) :
    (weldedTreeGraph n C w0 wLast hw0 hwLast).effectiveResistance ≤
      2 - 3 / (2 * (2 : ℝ) ^ n) := by
  rcases weldedTree_uniformFlow_energy n C w0 wLast hw0 hwLast with ⟨p, hp, hE⟩
  rw [← hE]
  exact (weldedTreeGraph n C w0 wLast hw0 hwLast).effectiveResistance_le_flowEnergy hp

/-! ### Exact alternating ratios `C_k` for welded trees, Theorem 6 (`thm:welded`), & even depth -/

private theorem weldedTree_layerWeight (n : ℕ) (C : WeldedTreeCycle n) (w0 wLast : ℝ) (i : ℕ) :
    (weldedTreeHierarchical n C).layerWeight w0 wLast i =
      if i = 0 then w0
      else if i ≤ n then (2 : ℝ) ^ i
      else if i = n + 1 then (2 : ℝ) ^ (n + 1)
      else if i ≤ 2 * n + 1 then (2 : ℝ) ^ (2 * n + 2 - i)
      else if i = 2 * n + 2 then wLast
      else 1 := by
  by_cases h0 : i = 0
  · subst h0; simp [HierarchicalGraph.layerWeight_zero]
  · by_cases hle : i ≤ 2 * n + 1
    · have hk : i = (⟨i - 1, by omega⟩ : Fin (2 * n + 1)).val + 1 := by dsimp; omega
      have hlw : (weldedTreeHierarchical n C).layerWeight w0 wLast i =
          (Fintype.card (WeldedEdgeLayer n ⟨i - 1, by omega⟩) : ℝ) := by
        conv_lhs => rw [hk]
        exact (weldedTreeHierarchical n C).layerWeight_layer w0 wLast ⟨i - 1, by omega⟩
      rw [hlw, card_weldedEdgeLayer]
      have hsub : (⟨i - 1, by omega⟩ : Fin (2 * n + 1)).val = i - 1 := rfl
      rw [hsub]
      by_cases h1 : i ≤ n
      · have hlt : i - 1 < n := by omega
        simp [h0, h1, hlt, show i - 1 + 1 = i by omega]
      · by_cases h2 : i = n + 1
        · subst h2
          simp [show ¬ n + 1 ≤ n by omega]
        · have hlt : ¬ i - 1 < n := by omega
          have hne : i - 1 ≠ n := by omega
          simp only [h0, h1, h2, hle, hlt, hne, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
          congr 1; omega
    · by_cases hlast : i = 2 * n + 2
      · subst hlast
        have h2 : ¬ 2 * n + 2 ≤ n := by omega
        have h3 : 2 * n + 2 ≠ n + 1 := by omega
        simp [h2, h3, hle, HierarchicalGraph.layerWeight_last]
      · have hgt : 2 * n + 1 + 1 < i := by omega
        have h1 : ¬ i ≤ n := by omega
        have h2 : i ≠ n + 1 := by omega
        simp [h0, h1, h2, hle, hlast, HierarchicalGraph.layerWeight_of_gt _ _ _ hgt]

/-- On any welded tree of depth `n`, for `W_0 = 1` and `k ≤ n + 1`, the alternating ratio is
`C_k = 1` if `k` is even and `C_k = 2` if `k` is odd. -/
private theorem weldedTree_ratioC_left (n : ℕ) (C : WeldedTreeCycle n) (wLast : ℝ)
    (k : ℕ) (hk : k ≤ n + 1) :
    ratioC ((weldedTreeHierarchical n C).layerWeight 1 wLast) k =
      if Even k then 1 else 2 := by
  set W := (weldedTreeHierarchical n C).layerWeight 1 wLast
  have hW : ∀ i ≤ n + 1, W i = (2 : ℝ) ^ i := by
    intro i hi
    rw [show W i = _ from weldedTree_layerWeight n C 1 wLast i]
    by_cases h0 : i = 0
    · subst h0; simp
    · by_cases hle : i ≤ n
      · simp [h0, hle]
      · have heq : i = n + 1 := by omega
        subst heq
        simp [show ¬ n + 1 ≤ n by omega]
  induction k with
  | zero => simp [ratioC_zero]
  | succ m ih =>
    rw [ratioC_succ, ih (by omega), hW m (by omega), hW (m + 1) hk, pow_succ]
    have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
    by_cases he : Even (m + 1)
    · have ho : ¬ Even m := by
        rcases he with ⟨a, ha⟩; rw [Nat.not_even_iff_odd]; exact ⟨a - 1, by omega⟩
      simp only [he, ho, ↓reduceIte]; field_simp [h2m]
    · have hev : Even m := by
        rcases Nat.not_even_iff_odd.mp he with ⟨a, ha⟩; exact ⟨a, by omega⟩
      simp only [he, hev, ↓reduceIte]; field_simp [h2m]

/-- For odd depth `n` and `W_0 = W_{2n+2} = 1`, for `n + 1 ≤ k ≤ 2n + 2`,
`C_k = 1` if `k` is even and `C_k = 1 / 2` if `k` is odd. -/
private theorem weldedTree_ratioC_right_odd {n : ℕ} (hn : Odd n) (C : WeldedTreeCycle n)
    (k : ℕ) (hk1 : n + 1 ≤ k) (hk2 : k ≤ 2 * n + 2) :
    ratioC ((weldedTreeHierarchical n C).layerWeight 1 1) k =
      if Even k then 1 else (2 : ℝ)⁻¹ := by
  set W := (weldedTreeHierarchical n C).layerWeight 1 1
  have hW : ∀ i, n + 1 ≤ i → i ≤ 2 * n + 2 → W i = (2 : ℝ) ^ (2 * n + 2 - i) := by
    intro i hi1 hi2
    rw [show W i = _ from weldedTree_layerWeight n C 1 1 i]
    have h0 : i ≠ 0 := by omega
    have hle : ¬ i ≤ n := by omega
    by_cases hmid : i = n + 1
    · subst hmid; simp only [h0, hle, ↓reduceIte]; congr 1; omega
    · by_cases hlast : i = 2 * n + 2
      · subst hlast
        have hnot : ¬ 2 * n + 2 ≤ 2 * n + 1 := by omega
        simp only [h0, hle, hmid, hnot, ↓reduceIte, Nat.sub_self, pow_zero]
      · have hle2 : i ≤ 2 * n + 1 := by omega
        simp only [h0, hle, hmid, hle2, ↓reduceIte]
  obtain ⟨d, rfl⟩ : ∃ d, k = n + 1 + d := ⟨k - (n + 1), by omega⟩
  induction d with
  | zero =>
    have hev : Even (n + 1) := by rcases hn with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩
    simpa [hev] using weldedTree_ratioC_left n C 1 (n + 1) (le_refl _)
  | succ d ih =>
    rw [show n + 1 + (d + 1) = (n + 1 + d) + 1 by omega, ratioC_succ, ih (by omega) (by omega),
      hW (n + 1 + d) (by omega) (by omega), hW (n + 1 + d + 1) (by omega) (by omega)]
    have hexp : 2 * n + 2 - (n + 1 + d) = (2 * n + 2 - (n + 1 + d + 1)) + 1 := by omega
    rw [hexp, pow_succ]
    have h2 : (2 : ℝ) ^ (2 * n + 2 - (n + 1 + d + 1)) ≠ 0 := by positivity
    by_cases he : Even (n + 1 + d + 1)
    · have ho : ¬ Even (n + 1 + d) := by
        rcases he with ⟨a, ha⟩; rw [Nat.not_even_iff_odd]; exact ⟨a - 1, by omega⟩
      simp only [he, ho, ↓reduceIte]; field_simp [h2]
    · have hev : Even (n + 1 + d) := by
        rcases Nat.not_even_iff_odd.mp he with ⟨a, ha⟩; exact ⟨a, by omega⟩
      simp only [he, hev, ↓reduceIte]; field_simp [h2]

/-- For even depth `n` and `W_0 = 1, W_{2n+2} = 4`, for `n + 1 ≤ k ≤ 2n + 1`,
`C_k = 4` if `k` is even and `C_k = 2` if `k` is odd; and `C_{2n+2} = 1` (Figure 6). -/
private theorem weldedTree_ratioC_right_even {n : ℕ} (hn : Even n) (C : WeldedTreeCycle n)
    (k : ℕ) (hk1 : n + 1 ≤ k) (hk2 : k ≤ 2 * n + 1) :
    ratioC ((weldedTreeHierarchical n C).layerWeight 1 4) k =
      if Even k then 4 else 2 := by
  set W := (weldedTreeHierarchical n C).layerWeight 1 4
  have hW : ∀ i, n + 1 ≤ i → i ≤ 2 * n + 1 → W i = (2 : ℝ) ^ (2 * n + 2 - i) := by
    intro i hi1 hi2
    rw [show W i = _ from weldedTree_layerWeight n C 1 4 i]
    have h0 : i ≠ 0 := by omega
    have hle : ¬ i ≤ n := by omega
    by_cases hmid : i = n + 1
    · subst hmid; simp only [h0, hle, ↓reduceIte]; congr 1; omega
    · simp only [h0, hle, hmid, hi2, ↓reduceIte]
  obtain ⟨d, rfl⟩ : ∃ d, k = n + 1 + d := ⟨k - (n + 1), by omega⟩
  induction d with
  | zero =>
    have hodd : ¬ Even (n + 1) := by
      rcases hn with ⟨m, rfl⟩; rw [Nat.not_even_iff_odd]; exact ⟨m, by omega⟩
    simpa [hodd] using weldedTree_ratioC_left n C 4 (n + 1) (le_refl _)
  | succ d ih =>
    rw [show n + 1 + (d + 1) = (n + 1 + d) + 1 by omega, ratioC_succ, ih (by omega) (by omega),
      hW (n + 1 + d) (by omega) (by omega), hW (n + 1 + d + 1) (by omega) (by omega)]
    have hexp : 2 * n + 2 - (n + 1 + d) = (2 * n + 2 - (n + 1 + d + 1)) + 1 := by omega
    rw [hexp, pow_succ]
    have h2 : (2 : ℝ) ^ (2 * n + 2 - (n + 1 + d + 1)) ≠ 0 := by positivity
    by_cases he : Even (n + 1 + d + 1)
    · have ho : ¬ Even (n + 1 + d) := by
        rcases he with ⟨a, ha⟩; rw [Nat.not_even_iff_odd]; exact ⟨a - 1, by omega⟩
      simp only [he, ho, ↓reduceIte]; field_simp [h2]; ring
    · have hev : Even (n + 1 + d) := by
        rcases Nat.not_even_iff_odd.mp he with ⟨a, ha⟩; exact ⟨a, by omega⟩
      simp only [he, hev, ↓reduceIte]; field_simp [h2]; ring

private theorem weldedTree_ratioC_last_even {n : ℕ} (hn : Even n) (C : WeldedTreeCycle n) :
    ratioC ((weldedTreeHierarchical n C).layerWeight 1 4) (2 * n + 2) = 1 := by
  set W := (weldedTreeHierarchical n C).layerWeight 1 4
  rw [ratioC_succ_even W n, weldedTree_ratioC_right_even hn C (2 * n + 1) (by omega) (le_refl _)]
  have hodd : ¬ Even (2 * n + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨n, rfl⟩
  have hW1 : W (2 * n + 1) = 2 := by
    rw [show W (2 * n + 1) = _ from weldedTree_layerWeight n C 1 4 (2 * n + 1)]
    by_cases h0 : n = 0
    · subst h0; norm_num
    · have h1 : 2 * n + 1 ≠ 0 := by omega
      have h2 : ¬ 2 * n + 1 ≤ n := by omega
      have h3 : 2 * n + 1 ≠ n + 1 := by omega
      have h4 : 2 * n + 1 ≤ 2 * n + 1 := le_refl _
      simp only [h1, h2, h3, h4, ↓reduceIte]
      have hexp : 2 * n + 2 - (2 * n + 1) = 1 := by omega
      rw [hexp, pow_one]
  have hW2 : W (2 * n + 2) = 4 := (weldedTreeHierarchical n C).layerWeight_last 1 4
  simp only [hodd, ↓reduceIte, hW1, hW2]
  norm_num

/-- **Theorem 6** (`thm:welded`, `main.tex:747-751`):
Let `U = R_B R_A` be one step of the quantum walk on the welded tree graph of odd depth `n`
(with arbitrary alternating leaf cycle `C` and unit dangling weights). Then `-U` transduces `|s⟩`
into `|t⟩` with transduction complexity at most `3(n + 1)`. -/
theorem weldedTree_odd_transduces {n : ℕ} (hn : Odd n) (C : WeldedTreeCycle n) :
    let G' := weldedTreeGraph n C 1 1 zero_le_one zero_le_one
    Transduces G'.negWalkStep ketS ketT ∧
      transductionComplexity G'.negWalkStep ketS ≤ 3 * ((n : ℝ) + 1) := by
  intro G'
  have hC : ratioC ((weldedTreeHierarchical n C).layerWeight 1 1) (2 * n + 1 + 1) = 1 := by
    have hev : Even (2 * n + 2) := ⟨n + 1, by omega⟩
    simpa [hev] using weldedTree_ratioC_right_odd hn C (2 * n + 2) (by omega) (le_refl _)
  have hhier := (weldedTreeHierarchical n C).hierarchical_negWalkStep_transduces
    ⟨n, rfl⟩ zero_lt_one zero_lt_one hC
  have hphase : ((-1 : ℂ) ^ ((2 * n + 1 + 1) / 2)) • ketT = ketT := by
    have hdiv : (2 * n + 1 + 1) / 2 = n + 1 := by omega
    have hev : Even (n + 1) := by rcases hn with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩
    rw [hdiv, Even.neg_one_pow hev, one_smul]
  dsimp only at hhier
  rw [hphase] at hhier
  refine ⟨hhier.1, hhier.2.trans ?_⟩
  -- Every term C_k + C_k⁻¹ is at most 5/2, so (1/2) ∑_{k=1}^{2n+1} (C_k + C_k⁻¹) ≤ 5(2n+1)/4 ≤
  -- 3(n+1)
  have hterm : ∀ k : Fin (2 * n + 1),
      ratioC ((weldedTreeHierarchical n C).layerWeight 1 1) (k.val + 1) +
        (ratioC ((weldedTreeHierarchical n C).layerWeight 1 1) (k.val + 1))⁻¹ ≤ (5 / 2 : ℝ) := by
    intro k
    by_cases hle : k.val + 1 ≤ n + 1
    · rw [weldedTree_ratioC_left n C 1 (k.val + 1) hle]
      split_ifs <;> norm_num
    · rw [weldedTree_ratioC_right_odd hn C (k.val + 1) (by omega) (by omega)]
      split_ifs <;> norm_num
  have hsum : ∑ k : Fin (2 * n + 1),
      (ratioC ((weldedTreeHierarchical n C).layerWeight 1 1) (k.val + 1) +
        (ratioC ((weldedTreeHierarchical n C).layerWeight 1 1) (k.val + 1))⁻¹) ≤
      ((2 * n + 1 : ℕ) : ℝ) * (5 / 2 : ℝ) := by
    calc
      ∑ k : Fin (2 * n + 1), _ ≤ ∑ _k : Fin (2 * n + 1), (5 / 2 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
      _ = ((2 * n + 1 : ℕ) : ℝ) * (5 / 2 : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast at hsum
  linarith

/-- Even-depth welded tree transduction (`main.tex:1067-1122`, Figure 6):
for even depth `n` with dangling weights `W_0 = 1` and `W_{2n+2} = 4`, `-U` transduces `|s⟩` into
`-|t⟩` with transduction complexity at most `3(n + 1)` (in fact `(45n + 20) / 16`). -/
theorem weldedTree_even_transduces {n : ℕ} (hn : Even n) (C : WeldedTreeCycle n) :
    let G' := weldedTreeGraph n C 1 4 zero_le_one (by norm_num)
    Transduces G'.negWalkStep ketS (-ketT) ∧
      transductionComplexity G'.negWalkStep ketS ≤ 3 * ((n : ℝ) + 1) := by
  intro G'
  have hC : ratioC ((weldedTreeHierarchical n C).layerWeight 1 4) (2 * n + 1 + 1) = 1 :=
    weldedTree_ratioC_last_even hn C
  have hhier := (weldedTreeHierarchical n C).hierarchical_negWalkStep_transduces
    ⟨n, rfl⟩ zero_lt_one (by norm_num : (0 : ℝ) < 4) hC
  have hphase : ((-1 : ℂ) ^ ((2 * n + 1 + 1) / 2)) • ketT = -ketT := by
    have hdiv : (2 * n + 1 + 1) / 2 = n + 1 := by omega
    have hodd : Odd (n + 1) := by rcases hn with ⟨m, rfl⟩; exact ⟨m, by omega⟩
    rw [hdiv, Odd.neg_one_pow hodd, neg_one_smul]
  dsimp only at hhier
  rw [hphase] at hhier
  refine ⟨hhier.1, hhier.2.trans ?_⟩
  -- Bound: left layers (k ≤ n+1) have C_k + C_k⁻¹ ≤ 5/2; right layers have 17/4 (even) and 5/2
  -- (odd)
  have hterm : ∀ k : Fin (2 * n + 1),
      ratioC ((weldedTreeHierarchical n C).layerWeight 1 4) (k.val + 1) +
        (ratioC ((weldedTreeHierarchical n C).layerWeight 1 4) (k.val + 1))⁻¹ ≤
      if k.val + 1 ≤ n + 1 then (5 / 2 : ℝ)
      else if Even (k.val + 1) then (17 / 4 : ℝ) else (5 / 2 : ℝ) := by
    intro k
    by_cases hle : k.val + 1 ≤ n + 1
    · rw [weldedTree_ratioC_left n C 4 (k.val + 1) hle]
      simp only [hle, ↓reduceIte]
      split_ifs <;> norm_num
    · rw [weldedTree_ratioC_right_even hn C (k.val + 1) (by omega) (by omega)]
      simp only [hle, ↓reduceIte]
      split_ifs <;> norm_num
  have hsum_le : ∑ k : Fin (2 * n + 1),
      (ratioC ((weldedTreeHierarchical n C).layerWeight 1 4) (k.val + 1) +
        (ratioC ((weldedTreeHierarchical n C).layerWeight 1 4) (k.val + 1))⁻¹) ≤
      6 * ((n : ℝ) + 1) := by
    rcases hn with ⟨m, rfl⟩
    have h1 : ∑ k : Fin (2 * (m + m) + 1),
        (ratioC ((weldedTreeHierarchical (m + m) C).layerWeight 1 4) (k.val + 1) +
          (ratioC ((weldedTreeHierarchical (m + m) C).layerWeight 1 4) (k.val + 1))⁻¹) ≤
        ∑ k ∈ Finset.range (2 * (m + m) + 1),
          (if k + 1 ≤ (m + m) + 1 then (5 / 2 : ℝ)
           else if Even (k + 1) then (17 / 4 : ℝ) else (5 / 2 : ℝ)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_le_sum fun k _ ↦ hterm k
    refine h1.trans ?_
    rw [show 2 * (m + m) + 1 = (2 * m + 1) + 2 * m by omega, Finset.sum_range_add]
    have hleft : ∑ k ∈ Finset.range (2 * m + 1),
        (if k + 1 ≤ (m + m) + 1 then (5 / 2 : ℝ)
         else if Even (k + 1) then (17 / 4 : ℝ) else (5 / 2 : ℝ)) =
        ((2 * m + 1 : ℕ) : ℝ) * (5 / 2 : ℝ) := by
      have hc : ∀ k ∈ Finset.range (2 * m + 1),
          (if k + 1 ≤ (m + m) + 1 then (5 / 2 : ℝ)
           else if Even (k + 1) then (17 / 4 : ℝ) else (5 / 2 : ℝ)) = (5 / 2 : ℝ) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hle : k + 1 ≤ m + m + 1 := by omega
        simp [hle]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hright : ∑ j ∈ Finset.range (2 * m),
        (if (2 * m + 1) + j + 1 ≤ (m + m) + 1 then (5 / 2 : ℝ)
         else if Even ((2 * m + 1) + j + 1) then (17 / 4 : ℝ) else (5 / 2 : ℝ)) =
        (m : ℝ) * (27 / 4 : ℝ) := by
      have hpair : ∀ d : ℕ, ∑ j ∈ Finset.range (2 * d),
          (if (2 * m + 1) + j + 1 ≤ (m + m) + 1 then (5 / 2 : ℝ)
           else if Even ((2 * m + 1) + j + 1) then (17 / 4 : ℝ) else (5 / 2 : ℝ)) =
          (d : ℝ) * (27 / 4 : ℝ) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [show 2 * (d + 1) = (2 * d + 1) + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ih]
          have h1' : ¬ (2 * m + 1) + 2 * d + 1 ≤ m + m + 1 := by omega
          have h2' : ¬ (2 * m + 1) + (2 * d + 1) + 1 ≤ m + m + 1 := by omega
          have hev1 : Even ((2 * m + 1) + 2 * d + 1) := ⟨m + d + 1, by omega⟩
          have hodd2 : ¬ Even ((2 * m + 1) + (2 * d + 1) + 1) := by
            rw [Nat.not_even_iff_odd]
            exact ⟨m + d + 1, by omega⟩
          simp only [h1', h2', hev1, hodd2, ↓reduceIte]
          push_cast
          ring
      exact hpair m
    rw [hleft, hright]
    push_cast
    linarith
  linarith

/-- **Theorem 1 (Main Result, `thm:mainInformal`, `main.tex:271-274`)**:
For any welded tree graph `G_n` of arbitrary depth `n` (odd or even) with any alternating leaf
cycle `C`, and any target error `ε ∈ (0, 1]`, setting dangling weight `W_{2n+2} = 1` (for odd `n`)
or `W_{2n+2} = 4` (for even `n`), executing `K` controlled applications of `-U` via the
transducer algorithm (`thm:transducer`) with `12 * (n + 1) / ε^2 ≤ K` (`K = O(n)` for constant
`ε`) prepares a quantum state within `ε` of `(-1)^{n+1} |t⟩`, so measuring the public register
detects the opposite root `t` with probability at least `(1 - ε)^2`. -/
theorem weldedTree_search_linear_iterations (n : ℕ) (C : WeldedTreeCycle n)
    {ε : ℝ} (hεpos : 0 < ε) (hε1 : ε ≤ 1)
    {K : ℕ} (hK : 0 < K) (hKge : 12 * ((n : ℝ) + 1) / ε ^ 2 ≤ (K : ℝ)) :
    let wLast : ℝ := if Odd n then 1 else 4
    let hwLast : 0 ≤ wLast := by dsimp [wLast]; split_ifs <;> norm_num
    let G' := weldedTreeGraph n C 1 wLast zero_le_one hwLast
    let out := transducerAlgorithm K hK G'.negWalkStep (embedPublic hK ketS)
    let targetState : PublicSpace := ((-1 : ℂ) ^ (n + 1)) • ketT
    ‖out - embedPublic hK targetState‖ ≤ ε ∧
      ‖projPublic hK out - targetState‖ ≤ ε ∧
      (1 - ε) ^ 2 ≤ Cslib.Quantum.measureProb (projPublic hK out) {.target} := by
  intro wLast hwLast G' out targetState
  have htrans : Transduces G'.negWalkStep ketS targetState ∧
      transductionComplexity G'.negWalkStep ketS ≤ 3 * ((n : ℝ) + 1) := by
    by_cases hn : Odd n
    · have hphase : targetState = ketT := by
        have hev : Even (n + 1) := by rcases hn with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩
        simp [targetState, Even.neg_one_pow hev]
      rw [hphase]
      have hodd := weldedTree_odd_transduces hn C
      simpa [G', wLast, hn] using hodd
    · have hev : Even n := Nat.not_odd_iff_even.mp hn
      have hphase : targetState = -ketT := by
        have hodd : Odd (n + 1) := by rcases hev with ⟨m, rfl⟩; exact ⟨m, by omega⟩
        simp [targetState, Odd.neg_one_pow hodd]
      rw [hphase]
      have heven := weldedTree_even_transduces hev C
      simpa [G', wLast, hn] using heven
  have htarget_eq : transduceEquiv G'.negWalkStep ketS = targetState := by
    rw [transduceEquiv_apply]
    exact ((transduces_iff_eq_transduce G'.negWalkStep ketS targetState).mp htrans.1).symm
  have hbound : 2 * Real.sqrt (transductionComplexity G'.negWalkStep ketS / K) ≤ ε := by
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hdiv : transductionComplexity G'.negWalkStep ketS / K ≤ ε ^ 2 / 4 := by
      rw [div_le_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 4)]
      have h1 : 12 * ((n : ℝ) + 1) ≤ (K : ℝ) * ε ^ 2 := by
        have := (div_le_iff₀ (sq_pos_of_pos hεpos)).mp hKge
        linarith
      linarith [htrans.2]
    calc
      2 * Real.sqrt (transductionComplexity G'.negWalkStep ketS / K)
          ≤ 2 * Real.sqrt (ε ^ 2 / 4) := by gcongr
      _ = 2 * (ε / 2) := by
          rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hεpos.le,
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      _ = ε := by ring
  have herr_full : ‖out - embedPublic hK targetState‖ ≤ ε := by
    rw [← htarget_eq]
    exact (transducer_compilation_error hK G'.negWalkStep ketS).trans hbound
  have herr_proj : ‖projPublic hK out - targetState‖ ≤ ε := by
    rw [← htarget_eq]
    exact (transducer_compilation_proj_error hK G'.negWalkStep ketS).trans hbound
  have hprob : (1 - ε) ^ 2 ≤ Cslib.Quantum.measureProb (projPublic hK out) {.target} := by
    have hnormc : ‖(-1 : ℂ) ^ (n + 1)‖ = 1 := by simp
    exact measureProb_target_ge_of_dist_le (projPublic hK out) hnormc herr_proj hε1
  exact ⟨herr_full, herr_proj, hprob⟩

/-! ### Unconditional non-degenerate joint-hypothesis witnesses -/

/-- Concrete non-degenerate weighted bipartite graph on `A = Fin 2`, `B = Fin 2`, `E = Fin 3`
with unequal positive weights `(1, 2, 3)` (`0 → 0` weight `1`, `0 → 1` weight `2`, `1 → 1`
weight `3`), witnessing joint satisfiability of Theorem 5 (`electricWalk_transduces`) and
`electricWalk_reweighted_transduction`. -/
def witnessBipartiteGraph : WeightedBipartiteGraph (Fin 2) (Fin 2) (Fin 3) :=
  WeightedBipartiteGraph.ofUnitDangling
    (fun e ↦ match e with | 0 => 0 | 1 => 0 | 2 => 1)
    (fun e ↦ match e with | 0 => 0 | 1 => 1 | 2 => 1)
    (fun e ↦ match e with | 0 => 1 | 1 => 2 | 2 => 3)
    (fun e ↦ by fin_cases e <;> norm_num)
    0 1

/-- Unconditional joint-hypothesis witness for Theorem 5 (`electricWalk_transduces`) on
`witnessBipartiteGraph` (total weight `6`, effective resistance `≤ 1/2`). -/
theorem witness_electricWalk_transduces :
    Transduces witnessBipartiteGraph.walkStep ketS ketT ∧
      transductionComplexity witnessBipartiteGraph.walkStep ketS ≤
        (witnessBipartiteGraph.totalWeight + witnessBipartiteGraph.effectiveResistance) / 2 ∧
      witnessBipartiteGraph.totalWeight = 6 ∧
      witnessBipartiteGraph.effectiveResistance ≤ (1 / 2 : ℝ) := by
  let p : Fin 3 → ℝ := fun e ↦ if e = 1 then 1 else 0
  have hp : witnessBipartiteGraph.IsUnitFlow p := by
    rw [witnessBipartiteGraph.isUnitFlow_iff]
    refine ⟨fun e hw ↦ by fin_cases e <;> norm_num [witnessBipartiteGraph] at hw,
      fun u ↦ by fin_cases u <;> simp [p, witnessBipartiteGraph, Fin.sum_univ_three],
      fun v ↦ by fin_cases v <;> simp [p, witnessBipartiteGraph, Fin.sum_univ_three]⟩
  have hmain := witnessBipartiteGraph.electricWalk_transduces
    (by simp [witnessBipartiteGraph]) (by simp [witnessBipartiteGraph]) ⟨p, hp⟩
  have hW : witnessBipartiteGraph.totalWeight = 6 := by
    rw [WeightedBipartiteGraph.totalWeight_eq_sum]
    simp [witnessBipartiteGraph, Fin.sum_univ_three]
    norm_num
  have hR : witnessBipartiteGraph.effectiveResistance ≤ (1 / 2 : ℝ) := by
    calc
      witnessBipartiteGraph.effectiveResistance ≤ witnessBipartiteGraph.flowEnergy p :=
        witnessBipartiteGraph.effectiveResistance_le_flowEnergy hp
      _ = (1 / 2 : ℝ) := by
        rw [WeightedBipartiteGraph.flowEnergy_eq_sum]
        simp [p, witnessBipartiteGraph, Fin.sum_univ_three]
  exact ⟨hmain.1, hmain.2, hW, hR⟩

/-- Unconditional joint-hypothesis witness at depth `n = 3` (matching Figures 2–5: 16 leaves,
44 original edges, odd depth, `K = 768` controlled iterations giving detection probability
`≥ 9 / 16 > 1 / 2`) instantiating Theorems 1, 2, 3, 6, 8, and Proposition 9. -/
theorem witness_weldedTree_depth3 :
    let C := canonicalWeldedTreeCycle 3
    let G' := weldedTreeGraph 3 C 1 1 zero_le_one zero_le_one
    let out := transducerAlgorithm 768 (by omega) G'.negWalkStep (embedPublic (by omega) ketS)
    G'.totalWeight = 44 ∧
      Transduces G'.negWalkStep ketS ketT ∧
      transductionComplexity G'.negWalkStep ketS ≤ 12 ∧
      (9 / 16 : ℝ) ≤ Cslib.Quantum.measureProb (projPublic (by omega) out) {.target} := by
  intro C G' out
  have hW : G'.totalWeight = 44 := by
    rw [weldedTree_totalWeight]
    norm_num
  have hodd := weldedTree_odd_transduces (⟨1, rfl⟩ : Odd 3) C
  dsimp only at hodd
  have hsearch := weldedTree_search_linear_iterations 3 C
    (ε := 1 / 4) (by norm_num) (by norm_num) (K := 768) (by omega) (by norm_num)
  refine ⟨hW, hodd.1, hodd.2.trans (by norm_num), ?_⟩
  have hodd3 : Odd 3 := ⟨1, rfl⟩
  have hprob := hsearch.2.2
  simp only [hodd3, ↓reduceIte] at hprob
  norm_num at hprob
  exact hprob

/-- Unconditional joint-hypothesis witness at even depth `n = 2` (matching Figure 6: `W_0 = 1`,
`W_6 = 4`, 8 leaves, 20 original edges) instantiating even-depth Theorem 8 and Theorem 1. -/
theorem witness_weldedTree_depth2 :
    let C := canonicalWeldedTreeCycle 2
    let G' := weldedTreeGraph 2 C 1 4 zero_le_one (by norm_num)
    G'.totalWeight = 20 ∧
      Transduces G'.negWalkStep ketS (-ketT) ∧
      transductionComplexity G'.negWalkStep ketS ≤ 9 := by
  intro C G'
  have hW : G'.totalWeight = 20 := by
    rw [weldedTree_totalWeight]
    norm_num
  have heven := weldedTree_even_transduces (⟨1, rfl⟩ : Even 2) C
  dsimp only at heven
  exact ⟨hW, heven.1, heven.2.trans (by norm_num)⟩

end Papers.arxiv_2404_19476

end
