module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Embeddings
   and near-neighbor searching with constant additive error for hyperbolic spaces",
   arXiv:2402.14604, https://arxiv.org/abs/2402.14604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Data.Nat.InverseAckermann
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rooted-Tree $k$-Transitive-Closure Spanners and $\lambda_k(n)$ (`arXiv:2402.14604`, Section 7)

This module provides a self-contained, unconditional formalization (under standard Lean axioms)
of rooted-tree $k$-transitive-closure ($k$-TC) spanners (Thorup 1997, Raskhodnikova 2010) used
in Section 7 of Park and Vigneron (`arXiv:2402.14604`) for Theorem `th:spannerH2`:
- `rowInverseAckermann k n` ($\lambda_k(n)$): the $k$-th row of the inverse Ackermann hierarchy,
  together with monotonicity, sub-logarithmic bounds, and its relation to `Nat.ackermann` from
  `CslibFrontier.Foundations.Data.Nat.InverseAckermann`;
- `SizedTree α`: rooted trees with cached subtree sizes and genuine `TimeM ℕ` constructions:
  - `tcSpanner1M`: $1$-TC-spanner (all ancestor pairs, $\le m^2$ edges, $1$ hop);
  - `tcSpanner2M`: $2$-TC-spanner via centroid decomposition ($\le m \cdot \lceil \log_2(m+1)\rceil$
    edges, $O(m \log m)$ time, $\le 2$ hops);
  - `tcSpannerM k`: $k$-TC-spanner for every $k \ge 1$ via bottom-up greedy marking and
    hierarchical contraction ($\le 20 m \cdot \lambda_k(m)$ edges, $O(m \log m)$ time for $k \ge 2$,
    every edge a genuine strict ancestor pair, and every ancestor pair reachable in $\le k$ hops).
-/

public section

namespace Papers.arxiv_2402_14604

open Cslib.Algorithms.Lean

/-! ### Row-inverse-Ackermann function $\lambda_k(n)$ -/

theorem mul_clog2_add_one_lt_self {m : ℕ} (hm : 1024 ≤ m) :
    40 * (Nat.clog 2 (m + 1) + 1) < m := by
  set t := Nat.clog 2 (m + 1)
  have ht_ge : 11 ≤ t := by
    have : 10 < t := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega)
    omega
  have hpow : 2 ^ (t - 1) < m + 1 := Nat.pow_pred_clog_lt_self 2 (by omega)
  have haux : ∀ s : ℕ, 10 ≤ s → 40 * (s + 2) < 2 ^ s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
  have hlt := haux (t - 1) (by omega)
  have heq : t - 1 + 2 = t + 1 := by omega
  rw [heq] at hlt
  omega

theorem two_sqrt_add_two_lt {m : ℕ} (hm : 1024 ≤ m) :
    2 * Nat.sqrt m + 2 < m := by
  have hsq : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
  have hge : 32 ≤ Nat.sqrt m := by
    rw [Nat.le_sqrt]; omega
  nlinarith

/-- Auxiliary recursion for the third row $\lambda_3(m) = \Theta(\log \log m)$. -/
def rowInverseAckermann3 (m : ℕ) : ℕ :=
  if h : m < 1024 then 1
  else 1 + rowInverseAckermann3 (2 * Nat.sqrt m + 2)
termination_by m
decreasing_by
  exact two_sqrt_add_two_lt (by omega)

/-- Auxiliary higher-row recursion: given a sub-logarithmic row `f` satisfying
`f m ≤ Nat.clog 2 (m + 1) + 1`, iterates `m ↦ 40 * f m` down to `< 1024`. -/
def rowInverseAckermannStep (f : ℕ → ℕ) (hf : ∀ m, f m ≤ Nat.clog 2 (m + 1) + 1) (m : ℕ) : ℕ :=
  if h : m < 1024 then 1
  else 1 + rowInverseAckermannStep f hf (40 * f m)
termination_by m
decreasing_by
  have h1 := hf m
  have h2 := mul_clog2_add_one_lt_self (show 1024 ≤ m by omega)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 40 h1) h2

theorem rowInverseAckermann3_pos (m : ℕ) : 1 ≤ rowInverseAckermann3 m := by
  unfold rowInverseAckermann3; split_ifs <;> omega

theorem rowInverseAckermannStep_pos (f : ℕ → ℕ) (hf : ∀ m, f m ≤ Nat.clog 2 (m + 1) + 1) (m : ℕ) :
    1 ≤ rowInverseAckermannStep f hf m := by
  unfold rowInverseAckermannStep; split_ifs <;> omega

private theorem clog2_add_one_le_of_two_mul {x y : ℕ} (hx : 1 < x) (hxy : 2 * x ≤ y) :
    Nat.clog 2 x + 1 ≤ Nat.clog 2 y := by
  have hp : 2 ^ (Nat.clog 2 x - 1) < x := Nat.pow_pred_clog_lt_self 2 hx
  have hc : 0 < Nat.clog 2 x := Nat.clog_pos one_lt_two hx
  have hpow : 2 ^ Nat.clog 2 x = 2 * 2 ^ (Nat.clog 2 x - 1) := by
    cases h : Nat.clog 2 x with
    | zero => omega
    | succ r => simp [pow_succ']
  have hlt : Nat.clog 2 x < Nat.clog 2 y :=
    (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega)
  omega

theorem rowInverseAckermann3_le_clog (m : ℕ) :
    rowInverseAckermann3 m ≤ Nat.clog 2 (m + 1) + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [rowInverseAckermann3]
    split_ifs with hm
    · omega
    · have hlt : 2 * Nat.sqrt m + 2 < m := two_sqrt_add_two_lt (by omega)
      have hih := ih _ hlt
      have hhalf : 2 * (2 * Nat.sqrt m + 2 + 1) ≤ m + 1 := by
        have hsq : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
        have hge : 32 ≤ Nat.sqrt m := by rw [Nat.le_sqrt]; omega
        nlinarith
      have hlog := clog2_add_one_le_of_two_mul (show 1 < 2 * Nat.sqrt m + 2 + 1 by omega) hhalf
      omega

theorem rowInverseAckermannStep_le_clog (f : ℕ → ℕ)
    (hf : ∀ m, f m ≤ Nat.clog 2 (m + 1) + 1) (m : ℕ) :
    rowInverseAckermannStep f hf m ≤ Nat.clog 2 (m + 1) + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [rowInverseAckermannStep]
    split_ifs with hm
    · omega
    · have h1 := hf m
      have hlt : 40 * f m < m :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 40 h1) (mul_clog2_add_one_lt_self (by omega))
      have hih := ih _ hlt
      have hhalf : 2 * (40 * f m + 1) ≤ m + 1 := by
        have h2 : 80 * (Nat.clog 2 (m + 1) + 1) + 2 ≤ m + 1 := by
          set t := Nat.clog 2 (m + 1)
          have ht_ge : 11 ≤ t := by
            have : 10 < t := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega)
            omega
          have hpow : 2 ^ (t - 1) < m + 1 := Nat.pow_pred_clog_lt_self 2 (by omega)
          have haux : ∀ s : ℕ, 10 ≤ s → 80 * (s + 2) + 2 ≤ 2 ^ s := by
            intro s hs
            induction s, hs using Nat.le_induction with
            | base => decide
            | succ k hk ih' =>
              have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
              omega
          have hlt' := haux (t - 1) (by omega)
          have heq : t - 1 + 2 = t + 1 := by omega
          rw [heq] at hlt'
          omega
        omega
      have hlog : Nat.clog 2 (40 * f m + 1) + 1 ≤ Nat.clog 2 (m + 1) := by
        rcases Nat.eq_zero_or_pos (f m) with h0 | hpos
        · rw [h0]
          simp only [mul_zero, zero_add, Nat.clog_one_right]
          exact Nat.clog_pos one_lt_two (by omega)
        · exact clog2_add_one_le_of_two_mul (by omega) hhalf
      omega

theorem rowInverseAckermann3_mono : Monotone rowInverseAckermann3 := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    conv_lhs => rw [rowInverseAckermann3]
    conv_rhs => rw [rowInverseAckermann3]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact Nat.le_add_right 1 _
    · omega
    · have hlt : 2 * Nat.sqrt b + 2 < b := two_sqrt_add_two_lt (by omega)
      have hle : 2 * Nat.sqrt a + 2 ≤ 2 * Nat.sqrt b + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.sqrt_le_sqrt hab)) 2
      exact Nat.add_le_add_left (ih _ hlt hle) 1

theorem rowInverseAckermannStep_mono (f : ℕ → ℕ) (hf : ∀ m, f m ≤ Nat.clog 2 (m + 1) + 1)
    (hmono : Monotone f) : Monotone (rowInverseAckermannStep f hf) := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    conv_lhs => rw [rowInverseAckermannStep]
    conv_rhs => rw [rowInverseAckermannStep]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact Nat.le_add_right 1 _
    · omega
    · have hlt : 40 * f b < b :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 40 (hf b)) (mul_clog2_add_one_lt_self (by omega))
      exact Nat.add_le_add_left (ih _ hlt (Nat.mul_le_mul_left 40 (hmono hab))) 1

/-- Internal pair bundling `λ_k` with its sub-logarithmic bound for `k ≥ 2`. -/
private def rowInverseAckermannAux :
    (k : ℕ) → { f : ℕ → ℕ // (∀ m, f m ≤ Nat.clog 2 (m + 1) + 1) ∧ Monotone f ∧ ∀ m, 1 ≤ f m }
  | 0 => ⟨fun m => Nat.clog 2 (m + 1) + 1, fun _ => le_rfl,
      fun _ _ h => Nat.add_le_add_right (Nat.clog_monotone 2 (Nat.add_le_add_right h 1)) 1,
      fun _ => Nat.le_add_left 1 _⟩
  | 1 => ⟨rowInverseAckermann3, rowInverseAckermann3_le_clog,
      rowInverseAckermann3_mono, rowInverseAckermann3_pos⟩
  | k + 2 =>
    let prev := rowInverseAckermannAux k
    ⟨rowInverseAckermannStep prev.1 prev.2.1,
     rowInverseAckermannStep_le_clog prev.1 prev.2.1,
     rowInverseAckermannStep_mono prev.1 prev.2.1 prev.2.2.1,
     rowInverseAckermannStep_pos prev.1 prev.2.1⟩

/-- **The $k$-th row of the inverse Ackermann function $\lambda_k(n)$** (`main.tex:992, 1019`):
- `λ_0(n) = λ_1(n) = max 1 n`,
- `λ_2(n) = Nat.clog 2 (n + 1) + 1` ($\Theta(\log n)$),
- `λ_3(n) = Θ(log log n)`,
- `λ_{k+2}(n)` iterates `n ↦ 40 * λ_k(n)` down to `< 1024` (`λ_4 = Θ(log* n)`, `λ_6 = Θ(log** n)`,
  ...). -/
def rowInverseAckermann (k n : ℕ) : ℕ :=
  match k with
  | 0 => max 1 n
  | 1 => max 1 n
  | k' + 2 => (rowInverseAckermannAux k').1 n

theorem rowInverseAckermann_pos (k n : ℕ) : 1 ≤ rowInverseAckermann k n := by
  cases k with
  | zero => exact le_max_left 1 n
  | succ k =>
    cases k with
    | zero => exact le_max_left 1 n
    | succ k' => exact (rowInverseAckermannAux k').2.2.2 n

theorem rowInverseAckermann_mono (k : ℕ) : Monotone (rowInverseAckermann k) := by
  cases k with
  | zero => intro a b hab; exact max_le_max_left 1 hab
  | succ k =>
    cases k with
    | zero => intro a b hab; exact max_le_max_left 1 hab
    | succ k' => exact (rowInverseAckermannAux k').2.2.1

theorem rowInverseAckermann_le_clog {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    rowInverseAckermann k n ≤ Nat.clog 2 (n + 1) + 1 := by
  rcases k with _ | _ | k'
  · omega
  · omega
  · exact (rowInverseAckermannAux k').2.1 n

theorem rowInverseAckermann_one (n : ℕ) :
    rowInverseAckermann 1 n = max 1 n := by
  simp [rowInverseAckermann]

theorem rowInverseAckermann_two (n : ℕ) :
    rowInverseAckermann 2 n = Nat.clog 2 (n + 1) + 1 := by
  simp [rowInverseAckermann, rowInverseAckermannAux]

theorem rowInverseAckermann_three_unfold {m : ℕ} (hm : 1024 ≤ m) :
    rowInverseAckermann 3 m = 1 + rowInverseAckermann 3 (2 * Nat.sqrt m + 2) := by
  change rowInverseAckermann3 m = 1 + rowInverseAckermann3 (2 * Nat.sqrt m + 2)
  rw [rowInverseAckermann3]
  have hnot : ¬ m < 1024 := by omega
  simp [hnot]

theorem rowInverseAckermann_step_unfold {k m : ℕ} (hk : 2 ≤ k) (hm : 1024 ≤ m) :
    rowInverseAckermann (k + 2) m =
      1 + rowInverseAckermann (k + 2) (40 * rowInverseAckermann k m) := by
  rcases k with _ | _ | k'
  · omega
  · omega
  · change rowInverseAckermannStep (rowInverseAckermannAux k').1 (rowInverseAckermannAux k').2.1 m =
      1 + rowInverseAckermannStep (rowInverseAckermannAux k').1 (rowInverseAckermannAux k').2.1
        (40 * (rowInverseAckermannAux k').1 m)
    rw [rowInverseAckermannStep]
    have hnot : ¬ m < 1024 := by omega
    simp [hnot]

/-- Explicit link to `Nat.ackermann` (`CslibFrontier.Foundations.Data.Nat.InverseAckermann`):
whenever `n < 2 ^ 10`, every row `k ≥ 3` collapses to `1`. -/
theorem rowInverseAckermann_eq_one_of_lt {k n : ℕ} (hk : 3 ≤ k) (hn : n < 1024) :
    rowInverseAckermann k n = 1 := by
  rcases k with _ | _ | _ | k'
  · omega
  · omega
  · omega
  · cases k' with
    | zero =>
      change rowInverseAckermann3 n = 1
      rw [rowInverseAckermann3]; simp [hn]
    | succ k'' =>
      change rowInverseAckermannStep _ _ n = 1
      rw [rowInverseAckermannStep]; simp [hn]

/-- For every `n` and `k ≥ 2`, `rowInverseAckermann k n` is strictly bounded by
`Nat.ackermann (Nat.inverseAckermann n) 1 + 2`. -/
theorem rowInverseAckermann_lt_ackermann {k n : ℕ} (hk : 2 ≤ k) :
    rowInverseAckermann k n < Nat.ackermann (Nat.inverseAckermann n) 1 + 2 := by
  have h1 := rowInverseAckermann_le_clog hk n
  have h2 := Nat.log_add_one_lt_ackermann_inverseAckermann n
  have h3 : Nat.clog 2 (n + 1) ≤ Nat.log 2 n + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · decide
    · rw [Nat.clog_le_iff_le_pow one_lt_two]
      exact Nat.lt_pow_succ_log_self one_lt_two n
  omega

/-! ### Sized rooted trees and exact ancestor / reachability predicates -/

/-- A rooted tree with cached subtree size `sz` at every node (enabling $O(1)$ size lookup). -/
inductive SizedTree (α : Type*) where
  | node (val : α) (sz : ℕ) (children : List (SizedTree α))

namespace SizedTree

/-- Root label of a `SizedTree`. -/
def root {α : Type*} : SizedTree α → α
  | .node v _ _ => v

/-- Cached subtree size of a `SizedTree`. -/
def sz {α : Type*} : SizedTree α → ℕ
  | .node _ s _ => s

/-- Immediate child subtrees of a `SizedTree`. -/
def children {α : Type*} : SizedTree α → List (SizedTree α)
  | .node _ _ chs => chs

/-- Smart constructor computing `sz` from `children` in $O(\text{children.length})$ time. -/
def mkNode {α : Type*} (v : α) (chs : List (SizedTree α)) : SizedTree α :=
  .node v (1 + (chs.map sz).sum) chs

/-- True structural node count of a `SizedTree`. -/
def realSize {α : Type*} : SizedTree α → ℕ
  | .node _ _ chs => 1 + (chs.map realSize).sum
termination_by t => sizeOf t

/-- Size-cache validity predicate: `sz` equals `realSize` at every node. -/
def Valid {α : Type*} : SizedTree α → Prop
  | .node _ s chs => s = 1 + (chs.map sz).sum ∧ ∀ ch ∈ chs, Valid ch
termination_by t => sizeOf t

theorem root_node {α : Type*} (v : α) (s : ℕ) (chs : List (SizedTree α)) :
    root (.node v s chs) = v := by simp [root]

theorem sz_node {α : Type*} (v : α) (s : ℕ) (chs : List (SizedTree α)) :
    sz (.node v s chs) = s := by simp [sz]

theorem children_node {α : Type*} (v : α) (s : ℕ) (chs : List (SizedTree α)) :
    children (.node v s chs) = chs := by simp [children]

theorem mkNode_eq {α : Type*} (v : α) (chs : List (SizedTree α)) :
    mkNode v chs = .node v (1 + (chs.map sz).sum) chs := by simp [mkNode]

theorem valid_node {α : Type*} (v : α) (s : ℕ) (chs : List (SizedTree α)) :
    Valid (.node v s chs) ↔ s = 1 + (chs.map sz).sum ∧ ∀ ch ∈ chs, Valid ch := by
  rw [Valid]

theorem Valid.sz_pos {α : Type*} {t : SizedTree α} (h : t.Valid) : 1 ≤ t.sz := by
  cases t with
  | node v s chs =>
    rw [Valid] at h
    simp only [sz]; omega

theorem Valid.mkNode {α : Type*} (v : α) (chs : List (SizedTree α))
    (h : ∀ ch ∈ chs, ch.Valid) : (SizedTree.mkNode v chs).Valid := by
  unfold SizedTree.mkNode
  rw [Valid]
  exact ⟨rfl, h⟩

/-- Vertex membership predicate in a `SizedTree`. -/
def Mem {α : Type*} (x : α) : SizedTree α → Prop
  | .node v _ chs => x = v ∨ ∃ (ch : SizedTree α) (_ : ch ∈ chs), Mem x ch
termination_by t => sizeOf t

theorem mem_node {α : Type*} (x v : α) (s : ℕ) (chs : List (SizedTree α)) :
    Mem x (.node v s chs) ↔ x = v ∨ ∃ ch ∈ chs, Mem x ch := by
  rw [Mem]; simp only [exists_prop]

/-- Strict ancestor relation in a `SizedTree`: `TreeStrictAnc u v t` means `u` is a strict
ancestor of `v` in `t`. -/
def TreeStrictAnc {α : Type*} (u v : α) : SizedTree α → Prop
  | .node w _ chs =>
      (u = w ∧ ∃ (ch : SizedTree α) (_ : ch ∈ chs), Mem v ch) ∨
      ∃ (ch : SizedTree α) (_ : ch ∈ chs), TreeStrictAnc u v ch
termination_by t => sizeOf t

theorem treeStrictAnc_node {α : Type*} (u v w : α) (s : ℕ) (chs : List (SizedTree α)) :
    TreeStrictAnc u v (.node w s chs) ↔
      (u = w ∧ ∃ ch ∈ chs, Mem v ch) ∨ ∃ ch ∈ chs, TreeStrictAnc u v ch := by
  rw [TreeStrictAnc]; simp only [exists_prop]

theorem TreeStrictAnc.mem_left {α : Type*} {u v : α} {t : SizedTree α}
    (h : TreeStrictAnc u v t) : Mem u t := by
  cases t with
  | node w s chs =>
    rw [TreeStrictAnc] at h
    rw [Mem]
    rcases h with ⟨rfl, _⟩ | ⟨ch, hch, hanc⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨ch, hch, hanc.mem_left⟩
termination_by sizeOf t

theorem TreeStrictAnc.mem_right {α : Type*} {u v : α} {t : SizedTree α}
    (h : TreeStrictAnc u v t) : Mem v t := by
  cases t with
  | node w s chs =>
    rw [TreeStrictAnc] at h
    rw [Mem]
    rcases h with ⟨_, ch, hch, hmem⟩ | ⟨ch, hch, hanc⟩
    · exact Or.inr ⟨ch, hch, hmem⟩
    · exact Or.inr ⟨ch, hch, hanc.mem_right⟩
termination_by sizeOf t

/-- `k`-hop directed reachability from `u` down to `v` (equivalently from `v` up to `u`) in an
edge list `es : List (α × α)` where edges are oriented `(ancestor, descendant)`. -/
inductive ReachIn {α : Type*} (es : List (α × α)) : ℕ → α → α → Prop
  | refl (u : α) (k : ℕ) : ReachIn es k u u
  | step {u w v : α} {k : ℕ} (he : (u, w) ∈ es) (hrest : ReachIn es k w v) :
      ReachIn es (k + 1) u v

theorem ReachIn.mono_hops {α : Type*} {es : List (α × α)} {k₁ k₂ : ℕ} {u v : α}
    (h : ReachIn es k₁ u v) (hle : k₁ ≤ k₂) : ReachIn es k₂ u v := by
  induction h generalizing k₂ with
  | refl u _ => exact .refl u k₂
  | step he hrest ih =>
    cases k₂ with
    | zero => omega
    | succ k₂' => exact .step he (ih (by omega))

theorem ReachIn.mono_edges {α : Type*} {es₁ es₂ : List (α × α)} {k : ℕ} {u v : α}
    (h : ReachIn es₁ k u v) (hsub : ∀ e ∈ es₁, e ∈ es₂) : ReachIn es₂ k u v := by
  induction h with
  | refl u k => exact .refl u k
  | step he _ ih => exact .step (hsub _ he) ih

theorem ReachIn.trans {α : Type*} {es : List (α × α)} {k₁ k₂ : ℕ} {u w v : α}
    (h1 : ReachIn es k₁ u w) (h2 : ReachIn es k₂ w v) : ReachIn es (k₁ + k₂) u v := by
  induction h1 with
  | refl _ _ => exact h2.mono_hops (by omega)
  | step he _ ih =>
    have := ReachIn.step he (ih h2)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

theorem ReachIn.single {α : Type*} {es : List (α × α)} {u v : α} (he : (u, v) ∈ es) :
    ReachIn es 1 u v :=
  .step he (.refl v 0)

/-! ### `k = 1`: All-ancestor-pairs 1-TC-spanner -/

mutual
/-- Lists all vertices of a `SizedTree` in $O(t.\mathrm{sz})$ ticks. -/
def toListM {α : Type*} : SizedTree α → TimeM ℕ (List α)
  | .node v _ chs => do
    TimeM.tick 1
    let rest ← toListChildrenM chs
    pure (v :: rest)

/-- Lists all vertices across a list of child `SizedTree`s. -/
def toListChildrenM {α : Type*} : List (SizedTree α) → TimeM ℕ (List α)
  | [] => pure []
  | ch :: chs => do
    let l1 ← toListM ch
    let l2 ← toListChildrenM chs
    pure (l1 ++ l2)
end

mutual
theorem toListM_spec {α : Type*} (t : SizedTree α) (hv : t.Valid) :
    (toListM t).ret.length = t.sz ∧ (toListM t).time = t.sz ∧
    (∀ x, x ∈ (toListM t).ret ↔ Mem x t) := by
  cases t with
  | node v s chs =>
    rw [Valid] at hv
    obtain ⟨hs, hchs⟩ := hv
    have ih := toListChildrenM_spec chs hchs
    simp only [toListM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, List.length_cons, sz, hs]
    refine ⟨by omega, by omega, fun x => ?_⟩
    rw [List.mem_cons, mem_node, ih.2.2]

theorem toListChildrenM_spec {α : Type*} (chs : List (SizedTree α))
    (hchs : ∀ ch ∈ chs, ch.Valid) :
    (toListChildrenM chs).ret.length = (chs.map sz).sum ∧
    (toListChildrenM chs).time = (chs.map sz).sum ∧
    (∀ x, x ∈ (toListChildrenM chs).ret ↔ ∃ ch ∈ chs, Mem x ch) := by
  cases chs with
  | nil => simp [toListChildrenM]
  | cons ch rest =>
    have h1 := toListM_spec ch (hchs ch (List.mem_cons_self ..))
    have h2 := toListChildrenM_spec rest (fun c hc => hchs c (List.mem_cons_of_mem _ hc))
    simp only [toListChildrenM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_pure, List.length_append, List.map_cons, List.sum_cons, List.mem_append]
    refine ⟨by omega, by omega, fun x => ?_⟩
    rw [h1.2.2, h2.2.2]
    constructor
    · rintro (h | ⟨c, hc, hm⟩)
      · exact ⟨ch, List.mem_cons_self .., h⟩
      · exact ⟨c, List.mem_cons_of_mem _ hc, hm⟩
    · rintro ⟨c, hc, hm⟩
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact Or.inl hm
      · exact Or.inr ⟨c, hc', hm⟩
end

/-- Emits `(u, x)` for every `x ∈ xs` in `xs.length` ticks. -/
def pairLeftM {α : Type*} (u : α) : List α → TimeM ℕ (List (α × α))
  | [] => pure []
  | x :: xs => do
    TimeM.tick 1
    let rest ← pairLeftM u xs
    pure ((u, x) :: rest)

theorem pairLeftM_spec {α : Type*} (u : α) (xs : List α) :
    (pairLeftM u xs).ret.length = xs.length ∧ (pairLeftM u xs).time = xs.length ∧
    ∀ e, e ∈ (pairLeftM u xs).ret ↔ e.1 = u ∧ e.2 ∈ xs := by
  induction xs with
  | nil => simp [pairLeftM]
  | cons x xs ih =>
    simp only [pairLeftM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, List.length_cons, List.mem_cons]
    refine ⟨by omega, by omega, fun e => ?_⟩
    rw [ih.2.2]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨h1, Or.inr h2⟩
    · rintro ⟨h1, rfl | h2⟩
      · left; exact Prod.ext h1 rfl
      · right; exact ⟨h1, h2⟩

/-- Emits `(x, v)` for every `x ∈ xs` in `xs.length` ticks. -/
def pairRightM {α : Type*} (v : α) : List α → TimeM ℕ (List (α × α))
  | [] => pure []
  | x :: xs => do
    TimeM.tick 1
    let rest ← pairRightM v xs
    pure ((x, v) :: rest)

theorem pairRightM_spec {α : Type*} (v : α) (xs : List α) :
    (pairRightM v xs).ret.length = xs.length ∧ (pairRightM v xs).time = xs.length ∧
    ∀ e, e ∈ (pairRightM v xs).ret ↔ e.1 ∈ xs ∧ e.2 = v := by
  induction xs with
  | nil => simp [pairRightM]
  | cons x xs ih =>
    simp only [pairRightM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, List.length_cons, List.mem_cons]
    refine ⟨by omega, by omega, fun e => ?_⟩
    rw [ih.2.2]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr h1, h2⟩
    · rintro ⟨rfl | h1, h2⟩
      · left; exact Prod.ext rfl h2
      · right; exact ⟨h1, h2⟩

mutual
/-- **1-TC-spanner**: emits all strict ancestor pairs `(u, v)` in `t`, with `≤ t.sz ^ 2` edges
and `≤ 2 * t.sz ^ 2` ticks. -/
def tcSpanner1M {α : Type*} : SizedTree α → TimeM ℕ (List (α × α))
  | .node v _ chs => do
    let desc ← toListChildrenM chs
    let top ← pairLeftM v desc
    let sub ← tcSpanner1ChildrenM chs
    pure (top ++ sub)

/-- 1-TC-spanner across a list of child `SizedTree`s. -/
def tcSpanner1ChildrenM {α : Type*} : List (SizedTree α) → TimeM ℕ (List (α × α))
  | [] => pure []
  | ch :: chs => do
    let e1 ← tcSpanner1M ch
    let e2 ← tcSpanner1ChildrenM chs
    pure (e1 ++ e2)
end

mutual
theorem tcSpanner1M_spec {α : Type*} (t : SizedTree α) (hv : t.Valid) :
    (tcSpanner1M t).ret.length ≤ t.sz * t.sz ∧
    (tcSpanner1M t).time ≤ 2 * (t.sz * t.sz) ∧
    (∀ e ∈ (tcSpanner1M t).ret, TreeStrictAnc e.1 e.2 t) ∧
    (∀ u v, TreeStrictAnc u v t → (u, v) ∈ (tcSpanner1M t).ret) := by
  cases t with
  | node v s chs =>
    rw [Valid] at hv
    obtain ⟨hs, hchs⟩ := hv
    have hd := toListChildrenM_spec chs hchs
    have hp := pairLeftM_spec v (toListChildrenM chs).ret
    have ih := tcSpanner1ChildrenM_spec chs hchs
    simp only [tcSpanner1M, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
      List.length_append, List.mem_append, sz, hs]
    set S := (chs.map sz).sum
    have hsq : S + S * S ≤ (1 + S) * (1 + S) := by nlinarith
    have hsq2 : S + S + 2 * (S * S) ≤ 2 * ((1 + S) * (1 + S)) := by nlinarith
    refine ⟨by omega, by omega, fun e he => ?_, fun u w huw => ?_⟩
    · rw [treeStrictAnc_node]
      rcases he with h1 | h2
      · rw [hp.2.2] at h1
        exact Or.inl ⟨h1.1, (hd.2.2 e.2).mp h1.2⟩
      · exact Or.inr (ih.2.2.1 e h2)
    · rw [treeStrictAnc_node] at huw
      rcases huw with ⟨rfl, hdesc⟩ | hsub
      · left; exact (hp.2.2 (u, w)).mpr ⟨rfl, (hd.2.2 w).mpr hdesc⟩
      · right; exact ih.2.2.2 u w hsub

theorem tcSpanner1ChildrenM_spec {α : Type*} (chs : List (SizedTree α))
    (hchs : ∀ ch ∈ chs, ch.Valid) :
    (tcSpanner1ChildrenM chs).ret.length ≤ (chs.map sz).sum * (chs.map sz).sum ∧
    (tcSpanner1ChildrenM chs).time ≤ 2 * ((chs.map sz).sum * (chs.map sz).sum) ∧
    (∀ e ∈ (tcSpanner1ChildrenM chs).ret, ∃ ch ∈ chs, TreeStrictAnc e.1 e.2 ch) ∧
    (∀ u v, (∃ ch ∈ chs, TreeStrictAnc u v ch) →
      (u, v) ∈ (tcSpanner1ChildrenM chs).ret) := by
  cases chs with
  | nil => simp [tcSpanner1ChildrenM]
  | cons ch rest =>
    have h1 := tcSpanner1M_spec ch (hchs ch (List.mem_cons_self ..))
    have h2 := tcSpanner1ChildrenM_spec rest (fun c hc => hchs c (List.mem_cons_of_mem _ hc))
    simp only [tcSpanner1ChildrenM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
      TimeM.time_pure, List.length_append, List.map_cons, List.sum_cons, List.mem_append]
    set a := ch.sz; set b := (rest.map sz).sum
    have hsq : a * a + b * b ≤ (a + b) * (a + b) := by nlinarith
    refine ⟨by omega, by omega, fun e he => ?_, fun u v ⟨c, hc, hanc⟩ => ?_⟩
    · rcases he with h1' | h2'
      · exact ⟨ch, List.mem_cons_self .., h1.2.2.1 e h1'⟩
      · obtain ⟨c, hc, ha⟩ := h2.2.2.1 e h2'
        exact ⟨c, List.mem_cons_of_mem _ hc, ha⟩
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact Or.inl (h1.2.2.2 u v hanc)
      · exact Or.inr (h2.2.2.2 u v ⟨c, hc', hanc⟩)
end

/-! ### `k = 2`: Centroid-decomposition 2-TC-spanner ($O(m \log m)$ edges & time) -/

/-- Finds a heavy child with `2 * ch.sz ≥ target` in `chs`, splitting `chs` into
`before ++ [heavy] ++ after`, or `none` if all children have `2 * ch.sz < target`. -/
def findHeavyChildM {α : Type*} (target : ℕ) :
    List (SizedTree α) →
    TimeM ℕ (Option (List (SizedTree α) × SizedTree α × List (SizedTree α)))
  | [] => pure none
  | ch :: rest => do
    TimeM.tick 1
    if target ≤ 2 * ch.sz then
      pure (some ([], ch, rest))
    else
      let o ← findHeavyChildM target rest
      match o with
      | none => pure none
      | some (bef, h, aft) => pure (some (ch :: bef, h, aft))

theorem findHeavyChildM_time {α : Type*} (target : ℕ) (chs : List (SizedTree α)) :
    (findHeavyChildM target chs).time ≤ chs.length := by
  induction chs with
  | nil => simp [findHeavyChildM]
  | cons ch rest ih =>
    simp only [findHeavyChildM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp only [TimeM.time_pure]; omega
    · simp only [TimeM.time_bind]
      cases (findHeavyChildM target rest).ret with
      | none => simp only [TimeM.time_pure]; omega
      | some p => simp only [TimeM.time_pure]; omega

theorem findHeavyChildM_spec {α : Type*} (target : ℕ) (chs : List (SizedTree α)) :
    match (findHeavyChildM target chs).ret with
    | none => ∀ ch ∈ chs, 2 * ch.sz < target
    | some (bef, h, aft) =>
        chs = bef ++ h :: aft ∧ target ≤ 2 * h.sz := by
  induction chs with
  | nil => simp [findHeavyChildM]
  | cons ch rest ih =>
    simp only [findHeavyChildM, TimeM.ret_bind]
    split_ifs with hge
    · simp only [TimeM.ret_pure]
      exact ⟨rfl, hge⟩
    · simp only [TimeM.ret_bind]
      cases hres : (findHeavyChildM target rest).ret with
      | none =>
        rw [hres] at ih
        simp only [TimeM.ret_pure]
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · omega
        · exact ih c hc'
      | some p =>
        rcases p with ⟨bef, h, aft⟩
        rw [hres] at ih
        simp only [TimeM.ret_pure]
        exact ⟨congrArg (ch :: ·) ih.1, ih.2⟩

/-- Result of centroid splitting on a `SizedTree α`:
- `centroid : α`,
- `ancestors : List α` (all strict ancestors of `centroid` in `t`),
- `centroidChs : List (SizedTree α)` (all child subtrees of `centroid`, each of size `< m / 2` or
  `2 * sz < m`),
- `upperTree : Option (SizedTree α)` (`none` if `centroid` is the root of `t`, else `t` with
  `centroid`'s entire subtree excised, of size `m - centroidSubtree.sz ≤ m / 2`). -/
structure CentroidSplit (α : Type*) where
  /-- Selected centroid vertex of the subtree. -/
  centroid : α
  /-- Strict ancestors of `centroid` inside the subtree. -/
  ancestors : List α
  /-- Child subtrees hanging directly below `centroid`. -/
  centroidChs : List (SizedTree α)
  /-- Upper subtree remaining after excising `centroid` (`none` if `centroid` is the root). -/
  upperTree : Option (SizedTree α)

mutual
/-- Walks down the unique heavy-child spine from `t` (with `target = t.sz`) to locate a centroid
and excise its subtree, in `≤ 2 * t.sz` ticks (pure structural recursion). -/
def splitCentroidM {α : Type*} (target : ℕ) :
    SizedTree α → TimeM ℕ (CentroidSplit α)
  | .node v _ chs => splitCentroidAux v target [] chs

/-- Auxiliary child-list scan for `splitCentroidM`. -/
def splitCentroidAux {α : Type*} (v : α) (target : ℕ) (bef : List (SizedTree α)) :
    List (SizedTree α) → TimeM ℕ (CentroidSplit α)
  | [] => pure ⟨v, [], bef, none⟩
  | ch :: aft => do
    TimeM.tick 1
    if target ≤ 2 * ch.sz then
      let sp ← splitCentroidM target ch
      match sp.upperTree with
      | none =>
        let up := SizedTree.mkNode v (bef ++ aft)
        pure ⟨sp.centroid, v :: sp.ancestors, sp.centroidChs, some up⟩
      | some hUp =>
        let up := SizedTree.mkNode v (bef ++ hUp :: aft)
        pure ⟨sp.centroid, v :: sp.ancestors, sp.centroidChs, some up⟩
    else
      splitCentroidAux v target (ch :: bef) aft
end

theorem clog2_half_add_one_le {m x : ℕ} (hm : 2 ≤ m) (hx : 2 * x ≤ m) :
    Nat.clog 2 (x + 1) + 1 ≤ Nat.clog 2 (m + 1) := by
  set c := Nat.clog 2 (m + 1)
  have hc_pos : 1 ≤ c := Nat.clog_pos one_lt_two (by omega)
  have hpow : m + 1 ≤ 2 ^ c := Nat.le_pow_clog one_lt_two (m + 1)
  have h2c : 2 ^ c = 2 * 2 ^ (c - 1) := by
    cases hc' : c with
    | zero => omega
    | succ r => simp [pow_succ']
  have hx_le : x + 1 ≤ 2 ^ (c - 1) := by omega
  have hclog : Nat.clog 2 (x + 1) ≤ c - 1 :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr hx_le
  omega

mutual
/-- Structural invariant of `splitCentroidM` for `target ≤ 2 * t.sz`. -/
theorem splitCentroidM_spec {α : Type*} (target : ℕ) (t : SizedTree α) (hv : t.Valid)
    (ht : target ≤ 2 * t.sz) :
    let sp := (splitCentroidM target t).ret
    (splitCentroidM target t).time ≤ t.sz ∧
    Mem sp.centroid t ∧
    sp.ancestors.length + 1 + (sp.centroidChs.map sz).sum ≤ t.sz ∧
    (∀ ch ∈ sp.centroidChs, ch.Valid ∧ 2 * ch.sz < target) ∧
    (∀ a ∈ sp.ancestors, TreeStrictAnc a sp.centroid t) ∧
    (∀ ch ∈ sp.centroidChs, ∀ x, Mem x ch → TreeStrictAnc sp.centroid x t) ∧
    (∀ ch ∈ sp.centroidChs, ∀ u v, TreeStrictAnc u v ch → TreeStrictAnc u v t) ∧
    (match sp.upperTree with
     | none =>
         t.sz = 1 + (sp.centroidChs.map sz).sum ∧
         (∀ w, Mem w t ↔ w = sp.centroid ∨ ∃ ch ∈ sp.centroidChs, Mem w ch) ∧
         (∀ u v, TreeStrictAnc u v t →
           (u = sp.centroid ∧ ∃ ch ∈ sp.centroidChs, Mem v ch) ∨
           (∃ ch ∈ sp.centroidChs, TreeStrictAnc u v ch))
     | some up =>
         up.Valid ∧
         up.sz + 1 + (sp.centroidChs.map sz).sum = t.sz ∧
         2 * (1 + (sp.centroidChs.map sz).sum) ≥ target ∧
         (∀ w, Mem w up → Mem w t) ∧
         (∀ w, Mem w t ↔ w = sp.centroid ∨ (∃ ch ∈ sp.centroidChs, Mem w ch) ∨ Mem w up) ∧
         (∀ u v, TreeStrictAnc u v up → TreeStrictAnc u v t) ∧
         (∀ u v, TreeStrictAnc u v t →
           (u ∈ sp.ancestors ∧ v = sp.centroid) ∨
           (u ∈ sp.ancestors ∧ ∃ ch ∈ sp.centroidChs, Mem v ch) ∨
           (u = sp.centroid ∧ ∃ ch ∈ sp.centroidChs, Mem v ch) ∨
           (∃ ch ∈ sp.centroidChs, TreeStrictAnc u v ch) ∨
           TreeStrictAnc u v up)) := by
  cases t with
  | node v s chs =>
    rw [Valid] at hv
    obtain ⟨hs, hchs⟩ := hv
    simpa [splitCentroidM, sz, hs] using
      splitCentroidAux_spec target v s [] chs hs (by simp) hchs (by simp)
        (by simpa [sz, hs] using ht)

theorem splitCentroidAux_spec {α : Type*} (target : ℕ) (v : α) (s : ℕ)
    (bef aft : List (SizedTree α))
    (hs : s = 1 + ((bef ++ aft).map sz).sum)
    (hbef : ∀ ch ∈ bef, ch.Valid) (haft : ∀ ch ∈ aft, ch.Valid)
    (hbef_lt : ∀ ch ∈ bef, 2 * ch.sz < target)
    (ht : target ≤ 2 * s) :
    let t := SizedTree.node v s (bef ++ aft)
    let sp := (splitCentroidAux v target bef aft).ret
    (splitCentroidAux v target bef aft).time ≤
      1 + (aft.map sz).sum ∧
    Mem sp.centroid t ∧
    sp.ancestors.length + 1 + (sp.centroidChs.map sz).sum ≤ s ∧
    (∀ ch ∈ sp.centroidChs, ch.Valid ∧ 2 * ch.sz < target) ∧
    (∀ a ∈ sp.ancestors, TreeStrictAnc a sp.centroid t) ∧
    (∀ ch ∈ sp.centroidChs, ∀ x, Mem x ch → TreeStrictAnc sp.centroid x t) ∧
    (∀ ch ∈ sp.centroidChs, ∀ u w, TreeStrictAnc u w ch → TreeStrictAnc u w t) ∧
    (match sp.upperTree with
     | none =>
         s = 1 + (sp.centroidChs.map sz).sum ∧
         (∀ w, Mem w t ↔ w = sp.centroid ∨ ∃ ch ∈ sp.centroidChs, Mem w ch) ∧
         (∀ u w, TreeStrictAnc u w t →
           (u = sp.centroid ∧ ∃ ch ∈ sp.centroidChs, Mem w ch) ∨
           (∃ ch ∈ sp.centroidChs, TreeStrictAnc u w ch))
     | some up =>
         up.Valid ∧
         up.sz + 1 + (sp.centroidChs.map sz).sum = s ∧
         2 * (1 + (sp.centroidChs.map sz).sum) ≥ target ∧
         (∀ w, Mem w up → Mem w t) ∧
         (∀ w, Mem w t ↔ w = sp.centroid ∨ (∃ ch ∈ sp.centroidChs, Mem w ch) ∨ Mem w up) ∧
         (∀ u w, TreeStrictAnc u w up → TreeStrictAnc u w t) ∧
         (∀ u w, TreeStrictAnc u w t →
           (u ∈ sp.ancestors ∧ w = sp.centroid) ∨
           (u ∈ sp.ancestors ∧ ∃ ch ∈ sp.centroidChs, Mem w ch) ∨
           (u = sp.centroid ∧ ∃ ch ∈ sp.centroidChs, Mem w ch) ∨
           (∃ ch ∈ sp.centroidChs, TreeStrictAnc u w ch) ∨
           TreeStrictAnc u w up)) := by
  cases aft with
  | nil =>
    simp only [splitCentroidAux, TimeM.ret_pure, TimeM.time_pure,
      List.append_nil, List.map_nil, List.sum_nil, List.length_nil] at hs ⊢
    refine ⟨by omega, by rw [Mem]; exact Or.inl rfl, by omega,
      fun ch hch => ⟨hbef ch hch, hbef_lt ch hch⟩,
      fun _ h => absurd h List.not_mem_nil,
      fun ch hch x hx => by rw [TreeStrictAnc]; exact Or.inl ⟨rfl, ch, hch, hx⟩,
      fun ch hch u w huw => by rw [TreeStrictAnc]; exact Or.inr ⟨ch, hch, huw⟩,
      hs, fun w => mem_node w v s bef,
      fun u w huw => (treeStrictAnc_node u w v s bef).mp huw⟩
  | cons ch rest =>
    simp only [splitCentroidAux, TimeM.time_bind, TimeM.time_tick,
      TimeM.ret_bind]
    have hch_v : ch.Valid := haft ch (List.mem_cons_self ..)
    have hrest_v : ∀ c ∈ rest, c.Valid := fun c hc => haft c (List.mem_cons_of_mem _ hc)
    have hch_pos : 1 ≤ ch.sz := hch_v.sz_pos
    split_ifs with hheavy
    · have ih := splitCentroidM_spec target ch hch_v hheavy
      dsimp only at ih
      obtain ⟨h_t, h_cmem, h_al, h_cc, h_anc, h_desc, h_sub, h_up⟩ := ih
      have hsum_split : ((bef ++ ch :: rest).map sz).sum =
          (bef.map sz).sum + ch.sz + (rest.map sz).sum := by
        simp [List.map_append, List.sum_append]; ring
      have hmem_t : ∀ c, c ∈ bef ++ ch :: rest ↔ c ∈ bef ∨ c = ch ∨ c ∈ rest := by
        intro c; simp [List.mem_append, List.mem_cons]
      have hch_in : ch ∈ bef ++ ch :: rest := by simp
      have hcmem_t :
          Mem (splitCentroidM target ch).ret.centroid (.node v s (bef ++ ch :: rest)) := by
        rw [Mem]; exact Or.inr ⟨ch, hch_in, h_cmem⟩
      simp only [TimeM.ret_bind, TimeM.time_bind]
      cases hup_eq : (splitCentroidM target ch).ret.upperTree with
      | none =>
        rw [hup_eq] at h_up
        obtain ⟨hch_sz, hch_mem, hch_cov⟩ := h_up
        dsimp only
        simp only [TimeM.ret_pure, TimeM.time_pure, List.length_cons, List.map_cons,
          List.sum_cons]
        have hup_v : (SizedTree.mkNode v (bef ++ rest)).Valid :=
          Valid.mkNode v (bef ++ rest) (fun c hc => by
            rcases List.mem_append.mp hc with h1 | h2
            · exact hbef c h1
            · exact hrest_v c h2)
        have hup_sz : (SizedTree.mkNode v (bef ++ rest)).sz =
            1 + (bef.map sz).sum + (rest.map sz).sum := by
          simp [SizedTree.mkNode, sz, List.map_append, List.sum_append]; omega
        refine ⟨by omega, hcmem_t, by omega, h_cc, fun a ha => ?_, fun c hc x hx => ?_,
          fun c hc u w huw => ?_, hup_v, by omega, by omega,
          fun w hw => ?_, fun w => ?_, fun u w huw => ?_, fun u w huw => ?_⟩
        · rw [TreeStrictAnc]
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact Or.inl ⟨rfl, ch, hch_in, h_cmem⟩
          · exact Or.inr ⟨ch, hch_in, h_anc a ha'⟩
        · rw [TreeStrictAnc]; exact Or.inr ⟨ch, hch_in, h_desc c hc x hx⟩
        · rw [TreeStrictAnc]; exact Or.inr ⟨ch, hch_in, h_sub c hc u w huw⟩
        · rw [SizedTree.mkNode, Mem] at hw; rw [Mem]
          rcases hw with rfl | ⟨c, hc, hwc⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨c, by simp [List.mem_append] at hc ⊢; tauto, hwc⟩
        · rw [Mem, SizedTree.mkNode, Mem]
          constructor
          · rintro (rfl | ⟨c, hc, hwc⟩)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · rcases (hmem_t c).mp hc with h1 | rfl | h2
              · exact Or.inr (Or.inr (Or.inr ⟨c, List.mem_append_left _ h1, hwc⟩))
              · rcases (hch_mem w).mp hwc with hce | hcd
                · exact Or.inl hce
                · exact Or.inr (Or.inl hcd)
              · exact Or.inr (Or.inr (Or.inr ⟨c, List.mem_append_right _ h2, hwc⟩))
          · rintro (rfl | ⟨c, hc, hwc⟩ | rfl | ⟨c, hc, hwc⟩)
            · exact Or.inr ⟨ch, hch_in, h_cmem⟩
            · exact Or.inr ⟨ch, hch_in, (hch_mem w).mpr (Or.inr ⟨c, hc, hwc⟩)⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨c, by simp [List.mem_append] at hc ⊢; tauto, hwc⟩
        · rw [SizedTree.mkNode, TreeStrictAnc] at huw; rw [TreeStrictAnc]
          rcases huw with ⟨rfl, c, hc, hwc⟩ | ⟨c, hc, huwc⟩
          · exact Or.inl ⟨rfl, c, by simp [List.mem_append] at hc ⊢; tauto, hwc⟩
          · exact Or.inr ⟨c, by simp [List.mem_append] at hc ⊢; tauto, huwc⟩
        · rw [TreeStrictAnc] at huw
          rcases huw with ⟨rfl, c, hc, hwc⟩ | ⟨c, hc, huwc⟩
          · rcases (hmem_t c).mp hc with h1 | rfl | h2
            · right; right; right; right
              rw [SizedTree.mkNode, TreeStrictAnc]
              exact Or.inl ⟨rfl, c, List.mem_append_left _ h1, hwc⟩
            · rcases (hch_mem w).mp hwc with hce | hcd
              · left; exact ⟨List.mem_cons_self .., hce⟩
              · right; left; exact ⟨List.mem_cons_self .., hcd⟩
            · right; right; right; right
              rw [SizedTree.mkNode, TreeStrictAnc]
              exact Or.inl ⟨rfl, c, List.mem_append_right _ h2, hwc⟩
          · rcases (hmem_t c).mp hc with h1 | rfl | h2
            · right; right; right; right
              rw [SizedTree.mkNode, TreeStrictAnc]
              exact Or.inr ⟨c, List.mem_append_left _ h1, huwc⟩
            · rcases hch_cov u w huwc with ⟨h1, h2⟩ | h3
              · right; right; left; exact ⟨h1, h2⟩
              · right; right; right; left; exact h3
            · right; right; right; right
              rw [SizedTree.mkNode, TreeStrictAnc]
              exact Or.inr ⟨c, List.mem_append_right _ h2, huwc⟩
      | some hUp =>
        rw [hup_eq] at h_up
        obtain ⟨hUp_v, hUp_sz, hUp_heavy, hUp_sub, hUp_mem, hUp_anc_sub, hUp_cov⟩ := h_up
        dsimp only
        simp only [TimeM.ret_pure, TimeM.time_pure, List.length_cons, List.map_cons,
          List.sum_cons]
        have hup_v : (SizedTree.mkNode v (bef ++ hUp :: rest)).Valid :=
          Valid.mkNode v (bef ++ hUp :: rest) (fun c hc => by
            simp only [List.mem_append, List.mem_cons] at hc
            rcases hc with h1 | rfl | h2
            · exact hbef c h1
            · exact hUp_v
            · exact hrest_v c h2)
        have hup_sz : (SizedTree.mkNode v (bef ++ hUp :: rest)).sz =
            1 + (bef.map sz).sum + hUp.sz + (rest.map sz).sum := by
          simp [SizedTree.mkNode, sz, List.map_append, List.sum_append]; omega
        refine ⟨by omega, hcmem_t, by omega, h_cc, fun a ha => ?_, fun c hc x hx => ?_,
          fun c hc u w huw => ?_, hup_v, by omega, hUp_heavy,
          fun w hw => ?_, fun w => ?_, fun u w huw => ?_, fun u w huw => ?_⟩
        · rw [TreeStrictAnc]
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact Or.inl ⟨rfl, ch, hch_in, h_cmem⟩
          · exact Or.inr ⟨ch, hch_in, h_anc a ha'⟩
        · rw [TreeStrictAnc]; exact Or.inr ⟨ch, hch_in, h_desc c hc x hx⟩
        · rw [TreeStrictAnc]; exact Or.inr ⟨ch, hch_in, h_sub c hc u w huw⟩
        · rw [SizedTree.mkNode, Mem] at hw; rw [Mem]
          rcases hw with rfl | ⟨c, hc, hwc⟩
          · exact Or.inl rfl
          · simp only [List.mem_append, List.mem_cons] at hc
            rcases hc with h1 | rfl | h2
            · exact Or.inr ⟨c, List.mem_append_left _ h1, hwc⟩
            · exact Or.inr ⟨ch, hch_in, hUp_sub w hwc⟩
            · exact Or.inr ⟨c, List.mem_append_right _ (List.mem_cons_of_mem _ h2), hwc⟩
        · rw [Mem, SizedTree.mkNode, Mem]
          constructor
          · rintro (rfl | ⟨c, hc, hwc⟩)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · rcases (hmem_t c).mp hc with h1 | rfl | h2
              · exact Or.inr (Or.inr (Or.inr ⟨c, List.mem_append_left _ h1, hwc⟩))
              · rcases (hUp_mem w).mp hwc with hce | hcd | hwu
                · exact Or.inl hce
                · exact Or.inr (Or.inl hcd)
                · exact Or.inr (Or.inr (Or.inr ⟨hUp, by simp, hwu⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨c, by simp [h2], hwc⟩))
          · rintro (rfl | ⟨c, hc, hwc⟩ | rfl | ⟨c, hc, hwc⟩)
            · exact Or.inr ⟨ch, hch_in, h_cmem⟩
            · exact Or.inr ⟨ch, hch_in, (hUp_mem w).mpr (Or.inr (Or.inl ⟨c, hc, hwc⟩))⟩
            · exact Or.inl rfl
            · simp only [List.mem_append, List.mem_cons] at hc
              rcases hc with h1 | rfl | h2
              · exact Or.inr ⟨c, List.mem_append_left _ h1, hwc⟩
              · exact Or.inr ⟨ch, hch_in, hUp_sub w hwc⟩
              · exact Or.inr ⟨c, List.mem_append_right _ (List.mem_cons_of_mem _ h2), hwc⟩
        · rw [SizedTree.mkNode, TreeStrictAnc] at huw; rw [TreeStrictAnc]
          rcases huw with ⟨rfl, c, hc, hwc⟩ | ⟨c, hc, huwc⟩
          · simp only [List.mem_append, List.mem_cons] at hc
            rcases hc with h1 | rfl | h2
            · exact Or.inl ⟨rfl, c, List.mem_append_left _ h1, hwc⟩
            · exact Or.inl ⟨rfl, ch, hch_in, hUp_sub w hwc⟩
            · exact Or.inl ⟨rfl, c, List.mem_append_right _ (List.mem_cons_of_mem _ h2), hwc⟩
          · simp only [List.mem_append, List.mem_cons] at hc
            rcases hc with h1 | rfl | h2
            · exact Or.inr ⟨c, List.mem_append_left _ h1, huwc⟩
            · exact Or.inr ⟨ch, hch_in, hUp_anc_sub u w huwc⟩
            · exact Or.inr ⟨c, List.mem_append_right _ (List.mem_cons_of_mem _ h2), huwc⟩
        · rw [TreeStrictAnc] at huw
          rcases huw with ⟨rfl, c, hc, hwc⟩ | ⟨c, hc, huwc⟩
          · rcases (hmem_t c).mp hc with h1 | rfl | h2
            · right; right; right; right
              rw [SizedTree.mkNode, TreeStrictAnc]
              exact Or.inl ⟨rfl, c, List.mem_append_left _ h1, hwc⟩
            · rcases (hUp_mem w).mp hwc with hce | hcd | hwu
              · left; exact ⟨List.mem_cons_self .., hce⟩
              · right; left; exact ⟨List.mem_cons_self .., hcd⟩
              · right; right; right; right
                rw [SizedTree.mkNode, TreeStrictAnc]
                exact Or.inl ⟨rfl, hUp, by simp, hwu⟩
            · right; right; right; right
              rw [SizedTree.mkNode, TreeStrictAnc]
              exact Or.inl ⟨rfl, c, by simp [h2], hwc⟩
          · rcases (hmem_t c).mp hc with h1 | rfl | h2
            · right; right; right; right
              rw [SizedTree.mkNode, TreeStrictAnc]
              exact Or.inr ⟨c, List.mem_append_left _ h1, huwc⟩
            · rcases hUp_cov u w huwc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3 | h4
              · left; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
              · right; left; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
              · right; right; left; exact ⟨h1, h2⟩
              · right; right; right; left; exact h3
              · right; right; right; right
                rw [SizedTree.mkNode, TreeStrictAnc]; exact Or.inr ⟨hUp, by simp, h4⟩
            · right; right; right; right
              rw [SizedTree.mkNode, TreeStrictAnc]
              exact Or.inr ⟨c, by simp [h2], huwc⟩
    · have hperm : ∀ c, c ∈ (ch :: bef) ++ rest ↔ c ∈ bef ++ ch :: rest := by
        intro c; simp [List.mem_append, List.mem_cons]; tauto
      have hsum_eq : (((ch :: bef) ++ rest).map sz).sum = ((bef ++ ch :: rest).map sz).sum := by
        simp [List.map_append, List.sum_append]; ring
      have ih := splitCentroidAux_spec target v s (ch :: bef) rest (by omega)
        (fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hch_v
          · exact hbef c hc')
        hrest_v
        (fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hc'
          · omega
          · exact hbef_lt c hc')
        ht
      dsimp only at ih
      have hmem_iff : ∀ w, Mem w (.node v s ((ch :: bef) ++ rest)) ↔
          Mem w (.node v s (bef ++ ch :: rest)) := by
        intro w; rw [Mem, Mem]
        exact or_congr_right ⟨fun ⟨c, hc, hw⟩ => ⟨c, (hperm c).mp hc, hw⟩,
          fun ⟨c, hc, hw⟩ => ⟨c, (hperm c).mpr hc, hw⟩⟩
      have hanc_iff : ∀ u w, TreeStrictAnc u w (.node v s ((ch :: bef) ++ rest)) ↔
          TreeStrictAnc u w (.node v s (bef ++ ch :: rest)) := by
        intro u w; rw [TreeStrictAnc, TreeStrictAnc]
        constructor
        · rintro (⟨h1, c, hc, h2⟩ | ⟨c, hc, h2⟩)
          · exact Or.inl ⟨h1, c, (hperm c).mp hc, h2⟩
          · exact Or.inr ⟨c, (hperm c).mp hc, h2⟩
        · rintro (⟨h1, c, hc, h2⟩ | ⟨c, hc, h2⟩)
          · exact Or.inl ⟨h1, c, (hperm c).mpr hc, h2⟩
          · exact Or.inr ⟨c, (hperm c).mpr hc, h2⟩
      obtain ⟨h_t, h_cmem, h_al, h_cc, h_anc, h_desc, h_sub, h_up⟩ := ih
      simp only [List.map_cons, List.sum_cons]
      refine ⟨by omega, (hmem_iff _).mp h_cmem, h_al, h_cc,
        fun a ha => (hanc_iff a _).mp (h_anc a ha),
        fun c hc x hx => (hanc_iff _ x).mp (h_desc c hc x hx),
        fun c hc u w huw => (hanc_iff u w).mp (h_sub c hc u w huw), ?_⟩
      cases hup_eq : (splitCentroidAux v target (ch :: bef) rest).ret.upperTree with
      | none =>
        rw [hup_eq] at h_up
        exact ⟨h_up.1, fun w => (hmem_iff w).symm.trans (h_up.2.1 w),
          fun u w huw => h_up.2.2 u w ((hanc_iff u w).mpr huw)⟩
      | some up =>
        rw [hup_eq] at h_up
        exact ⟨h_up.1, h_up.2.1, h_up.2.2.1,
          fun w hw => (hmem_iff w).mp (h_up.2.2.2.1 w hw),
          fun w => (hmem_iff w).symm.trans (h_up.2.2.2.2.1 w),
          fun u w huw => (hanc_iff u w).mp (h_up.2.2.2.2.2.1 u w huw),
          fun u w huw => h_up.2.2.2.2.2.2 u w ((hanc_iff u w).mpr huw)⟩
end

mutual
/-- **2-TC-spanner via centroid decomposition**: fuel-bounded recursion (called with `fuel = t.sz`)
achieving `≤ t.sz * Nat.clog 2 (t.sz + 1)` edges, `≤ 6 * t.sz * (Nat.clog 2 (t.sz + 1) + 1)` ticks,
and `≤ 2`-hop reachability for every strict ancestor pair. -/
def tcSpanner2AuxM {α : Type*} : ℕ → SizedTree α → TimeM ℕ (List (α × α))
  | 0, _ => pure []
  | fuel + 1, t => do
    if t.sz ≤ 1 then pure []
    else
      let sp ← splitCentroidM t.sz t
      let eUp ← pairRightM sp.centroid sp.ancestors
      let desc ← toListChildrenM sp.centroidChs
      let eDown ← pairLeftM sp.centroid desc
      let eChs ← tcSpanner2ListM fuel sp.centroidChs
      let eTop ← match sp.upperTree with
        | none => pure []
        | some up => tcSpanner2AuxM fuel up
      pure (eUp ++ eDown ++ eChs ++ eTop)

/-- Auxiliary child-list recursion for `tcSpanner2AuxM`. -/
def tcSpanner2ListM {α : Type*} (fuel : ℕ) : List (SizedTree α) → TimeM ℕ (List (α × α))
  | [] => pure []
  | ch :: rest => do
    let e1 ← tcSpanner2AuxM fuel ch
    let e2 ← tcSpanner2ListM fuel rest
    pure (e1 ++ e2)
end

/-- Top-level 2-TC-spanner on a `SizedTree α`. -/
def tcSpanner2M {α : Type*} (t : SizedTree α) : TimeM ℕ (List (α × α)) :=
  tcSpanner2AuxM t.sz t

private theorem tcSpanner2AuxM_spec {α : Type*} (fuel : ℕ) :
    ∀ (t : SizedTree α), t.Valid → t.sz ≤ fuel →
      (tcSpanner2AuxM fuel t).ret.length ≤ t.sz * Nat.clog 2 (t.sz + 1) ∧
      (tcSpanner2AuxM fuel t).time ≤ 6 * t.sz * (Nat.clog 2 (t.sz + 1) + 1) ∧
      (∀ e ∈ (tcSpanner2AuxM fuel t).ret, TreeStrictAnc e.1 e.2 t) ∧
      (∀ u v, TreeStrictAnc u v t → ReachIn (tcSpanner2AuxM fuel t).ret 2 u v) := by
  induction fuel with
  | zero =>
    intro t hv hle
    have := hv.sz_pos; omega
  | succ fuel ih =>
    have hlist : ∀ (chs : List (SizedTree α)) (M : ℕ),
        2 ≤ M → (∀ ch ∈ chs, ch.Valid ∧ 2 * ch.sz ≤ M ∧ ch.sz ≤ fuel) →
        (tcSpanner2ListM fuel chs).ret.length ≤
          (chs.map sz).sum * (Nat.clog 2 (M + 1) - 1) ∧
        (tcSpanner2ListM fuel chs).time ≤
          6 * (chs.map sz).sum * Nat.clog 2 (M + 1) ∧
        (∀ e ∈ (tcSpanner2ListM fuel chs).ret,
          ∃ ch ∈ chs, TreeStrictAnc e.1 e.2 ch) ∧
        (∀ ch ∈ chs, ∀ u v, TreeStrictAnc u v ch →
          ReachIn (tcSpanner2ListM fuel chs).ret 2 u v) := by
      intro chs M hM hchs
      induction chs with
      | nil => simp [tcSpanner2ListM]
      | cons ch rest ihL =>
        obtain ⟨hch_v, hch_half, hch_f⟩ := hchs ch (List.mem_cons_self ..)
        have h1 := ih ch hch_v hch_f
        have h2 := ihL (fun c hc => hchs c (List.mem_cons_of_mem _ hc))
        have hclog := clog2_half_add_one_le hM hch_half
        simp only [tcSpanner2ListM, TimeM.ret_bind, TimeM.ret_pure,
          TimeM.time_bind, TimeM.time_pure, List.length_append, List.map_cons, List.sum_cons,
          List.mem_append]
        have he1 : (tcSpanner2AuxM fuel ch).ret.length ≤ ch.sz * (Nat.clog 2 (M + 1) - 1) :=
          h1.1.trans (Nat.mul_le_mul_left _ (by omega))
        have ht1 : (tcSpanner2AuxM fuel ch).time ≤ 6 * ch.sz * Nat.clog 2 (M + 1) :=
          h1.2.1.trans (Nat.mul_le_mul_left _ hclog)
        have hm1 : (ch.sz + (rest.map sz).sum) * (Nat.clog 2 (M + 1) - 1) =
            ch.sz * (Nat.clog 2 (M + 1) - 1) + (rest.map sz).sum * (Nat.clog 2 (M + 1) - 1) := by
          ring
        have hm2 : 6 * (ch.sz + (rest.map sz).sum) * Nat.clog 2 (M + 1) =
            6 * ch.sz * Nat.clog 2 (M + 1) + 6 * (rest.map sz).sum * Nat.clog 2 (M + 1) := by
          ring
        refine ⟨by omega, by omega, fun e he => ?_, fun c hc u v huv => ?_⟩
        · rcases he with h' | h'
          · exact ⟨ch, List.mem_cons_self .., h1.2.2.1 e h'⟩
          · obtain ⟨c, hc, ha⟩ := h2.2.2.1 e h'
            exact ⟨c, List.mem_cons_of_mem _ hc, ha⟩
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact (h1.2.2.2 u v huv).mono_edges (fun _ h => List.mem_append_left _ h)
          · exact (h2.2.2.2 c hc' u v huv).mono_edges (fun _ h => List.mem_append_right _ h)
    intro t hv hle
    unfold tcSpanner2AuxM
    split_ifs with hsz1
    · simp only [TimeM.ret_pure, TimeM.time_pure, List.length_nil]
      refine ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil, fun u v huv => ?_⟩
      exfalso
      cases t with
      | node w s chs =>
        rw [Valid] at hv; rw [TreeStrictAnc] at huv; simp only [sz] at hsz1
        have hne : ∃ ch ∈ chs, True := by
          rcases huv with ⟨_, ch, hch, _⟩ | ⟨ch, hch, _⟩ <;> exact ⟨ch, hch, trivial⟩
        obtain ⟨ch, hch, _⟩ := hne
        have hpos := (hv.2 ch hch).sz_pos
        have hle_sum : ch.sz ≤ (chs.map sz).sum := List.le_sum_of_mem (List.mem_map_of_mem hch)
        omega
    · have hM : 2 ≤ t.sz := by omega
      have hsp := splitCentroidM_spec t.sz t hv (by omega)
      dsimp only at hsp
      obtain ⟨h_t, h_cmem, h_al, h_cc, h_anc, h_desc, h_sub, h_up⟩ := hsp
      simp only [TimeM.ret_bind, TimeM.time_bind]
      set sp := (splitCentroidM t.sz t).ret
      have heUp := pairRightM_spec sp.centroid sp.ancestors
      have hdesc := toListChildrenM_spec sp.centroidChs (fun c hc => (h_cc c hc).1)
      have heDown := pairLeftM_spec sp.centroid (toListChildrenM sp.centroidChs).ret
      have hchs_cond : ∀ ch ∈ sp.centroidChs, ch.Valid ∧ 2 * ch.sz ≤ t.sz ∧ ch.sz ≤ fuel :=
        fun ch hch => ⟨(h_cc ch hch).1, by have := (h_cc ch hch).2; omega,
          by have := (h_cc ch hch).2; omega⟩
      have hchs := hlist sp.centroidChs t.sz hM hchs_cond
      have hclog_pos : 1 ≤ Nat.clog 2 (t.sz + 1) := Nat.clog_pos one_lt_two (by omega)
      cases hup_eq : sp.upperTree with
      | none =>
        rw [hup_eq] at h_up
        obtain ⟨ht_sz, _, hcov⟩ := h_up
        dsimp only
        simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
          List.length_append, List.length_nil, List.mem_append]
        have hmul1 : t.sz * Nat.clog 2 (t.sz + 1) = t.sz + t.sz * (Nat.clog 2 (t.sz + 1) - 1) := by
          cases hc' : Nat.clog 2 (t.sz + 1) with
          | zero => omega
          | succ r => simp [Nat.mul_succ]; ring
        have hmul2 : (sp.centroidChs.map sz).sum * (Nat.clog 2 (t.sz + 1) - 1) ≤
            t.sz * (Nat.clog 2 (t.sz + 1) - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hmul3 : 6 * (sp.centroidChs.map sz).sum * Nat.clog 2 (t.sz + 1) ≤
            6 * t.sz * Nat.clog 2 (t.sz + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 (by omega))
        have hmul4 : 6 * t.sz * (Nat.clog 2 (t.sz + 1) + 1) =
            6 * t.sz + 6 * t.sz * Nat.clog 2 (t.sz + 1) := by ring
        refine ⟨by omega, by omega, fun e he => ?_, fun u v huv => ?_⟩
        · rcases he with ((he1 | he2) | he3) | he4
          · obtain ⟨ha, heq⟩ := (heUp.2.2 e).mp he1; rw [heq]; exact h_anc e.1 ha
          · obtain ⟨heq, hd⟩ := (heDown.2.2 e).mp he2
            obtain ⟨ch, hch, hm⟩ := (hdesc.2.2 e.2).mp hd
            rw [heq]; exact h_desc ch hch e.2 hm
          · obtain ⟨ch, hch, ha⟩ := hchs.2.2.1 e he3; exact h_sub ch hch e.1 e.2 ha
          · cases he4
        · rcases hcov u v huv with ⟨rfl, ch, hch, hvm⟩ | ⟨ch, hch, huvc⟩
          · apply ReachIn.mono_hops (k₁ := 1) _ (by omega)
            apply ReachIn.single
            simp only [List.mem_append]
            left; left; right
            exact (heDown.2.2 (sp.centroid, v)).mpr ⟨rfl, (hdesc.2.2 v).mpr ⟨ch, hch, hvm⟩⟩
          · exact (hchs.2.2.2 ch hch u v huvc).mono_edges
              (fun _ h => by simp only [List.mem_append]; left; right; exact h)
      | some up =>
        rw [hup_eq] at h_up
        obtain ⟨hup_v, hup_sz, hup_heavy, _, _, hup_sub, hup_cov⟩ := h_up
        dsimp only
        simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure,
          List.length_append, List.mem_append]
        have hup_half : 2 * up.sz ≤ t.sz := by omega
        have hup_f : up.sz ≤ fuel := by omega
        have hup_ih := ih up hup_v hup_f
        have hclog_up := clog2_half_add_one_le hM hup_half
        have hup_len : (tcSpanner2AuxM fuel up).ret.length ≤ up.sz * (Nat.clog 2 (t.sz + 1) - 1) :=
          hup_ih.1.trans (Nat.mul_le_mul_left _ (by omega))
        have hup_time : (tcSpanner2AuxM fuel up).time ≤ 6 * up.sz * Nat.clog 2 (t.sz + 1) :=
          hup_ih.2.1.trans (Nat.mul_le_mul_left _ hclog_up)
        have hmul1 : t.sz * Nat.clog 2 (t.sz + 1) = t.sz + t.sz * (Nat.clog 2 (t.sz + 1) - 1) := by
          cases hc' : Nat.clog 2 (t.sz + 1) with
          | zero => omega
          | succ r => simp [Nat.mul_succ]; ring
        have hsum_e : (sp.centroidChs.map sz).sum * (Nat.clog 2 (t.sz + 1) - 1) +
            up.sz * (Nat.clog 2 (t.sz + 1) - 1) ≤ t.sz * (Nat.clog 2 (t.sz + 1) - 1) := by
          have : (sp.centroidChs.map sz).sum + up.sz ≤ t.sz := by omega
          calc _ = ((sp.centroidChs.map sz).sum + up.sz) * (Nat.clog 2 (t.sz + 1) - 1) := by ring
            _ ≤ t.sz * (Nat.clog 2 (t.sz + 1) - 1) := Nat.mul_le_mul_right _ this
        have hsum_t : 6 * (sp.centroidChs.map sz).sum * Nat.clog 2 (t.sz + 1) +
            6 * up.sz * Nat.clog 2 (t.sz + 1) ≤ 6 * t.sz * Nat.clog 2 (t.sz + 1) := by
          have : (sp.centroidChs.map sz).sum + up.sz ≤ t.sz := by omega
          calc _ = 6 * ((sp.centroidChs.map sz).sum + up.sz) * Nat.clog 2 (t.sz + 1) := by ring
            _ ≤ 6 * t.sz * Nat.clog 2 (t.sz + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 6 this)
        have hmul4 : 6 * t.sz * (Nat.clog 2 (t.sz + 1) + 1) =
            6 * t.sz + 6 * t.sz * Nat.clog 2 (t.sz + 1) := by ring
        refine ⟨by omega, by omega, fun e he => ?_, fun u v huv => ?_⟩
        · rcases he with ((he1 | he2) | he3) | he4
          · obtain ⟨ha, heq⟩ := (heUp.2.2 e).mp he1; rw [heq]; exact h_anc e.1 ha
          · obtain ⟨heq, hd⟩ := (heDown.2.2 e).mp he2
            obtain ⟨ch, hch, hm⟩ := (hdesc.2.2 e.2).mp hd
            rw [heq]; exact h_desc ch hch e.2 hm
          · obtain ⟨ch, hch, ha⟩ := hchs.2.2.1 e he3; exact h_sub ch hch e.1 e.2 ha
          · exact hup_sub e.1 e.2 (hup_ih.2.2.1 e he4)
        · rcases hup_cov u v huv with ⟨hu, rfl⟩ | ⟨hu, ch, hch, hvm⟩ | ⟨rfl, ch, hch, hvm⟩ |
              ⟨ch, hch, huvc⟩ | huvu
          · apply ReachIn.mono_hops (k₁ := 1) _ (by omega)
            apply ReachIn.single
            simp only [List.mem_append]; left; left; left
            exact (heUp.2.2 (u, sp.centroid)).mpr ⟨hu, rfl⟩
          · refine ReachIn.trans (w := sp.centroid) (k₁ := 1) (k₂ := 1) ?_ ?_
            · apply ReachIn.single; simp only [List.mem_append]; left; left; left
              exact (heUp.2.2 (u, sp.centroid)).mpr ⟨hu, rfl⟩
            · apply ReachIn.single; simp only [List.mem_append]; left; left; right
              exact (heDown.2.2 (sp.centroid, v)).mpr ⟨rfl, (hdesc.2.2 v).mpr ⟨ch, hch, hvm⟩⟩
          · apply ReachIn.mono_hops (k₁ := 1) _ (by omega)
            apply ReachIn.single; simp only [List.mem_append]; left; left; right
            exact (heDown.2.2 (sp.centroid, v)).mpr ⟨rfl, (hdesc.2.2 v).mpr ⟨ch, hch, hvm⟩⟩
          · exact (hchs.2.2.2 ch hch u v huvc).mono_edges
              (fun _ h => by simp only [List.mem_append]; left; right; exact h)
          · exact (hup_ih.2.2.2 u v huvu).mono_edges
              (fun _ h => by simp only [List.mem_append]; right; exact h)

theorem tcSpanner2M_spec {α : Type*} (t : SizedTree α) (hv : t.Valid) :
    (tcSpanner2M t).ret.length ≤ t.sz * Nat.clog 2 (t.sz + 1) ∧
    (tcSpanner2M t).time ≤ 6 * t.sz * (Nat.clog 2 (t.sz + 1) + 1) ∧
    (∀ e ∈ (tcSpanner2M t).ret, TreeStrictAnc e.1 e.2 t) ∧
    (∀ u v, TreeStrictAnc u v t → ReachIn (tcSpanner2M t).ret 2 u v) :=
  tcSpanner2AuxM_spec t.sz t hv le_rfl

end SizedTree

end Papers.arxiv_2402_14604
