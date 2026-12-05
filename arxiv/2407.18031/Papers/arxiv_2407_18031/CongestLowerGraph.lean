module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyla Biabani, Ami Paz, "$k$-Center
   Clustering in Distributed Models", arXiv:2407.18031v1, https://arxiv.org/abs/2407.18031v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Functions
public import Papers.arxiv_2407_18031.Defs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 (Graph Gadgets): `G_{x,y}` and `G^k_{x,y}`, Claim 1, Lemma 3, and Claim 2

Formalization of the Abboud–Censor-Hillel–Khoury–Paz graph family `G_{x,y}` (`abboudGraph`), its
`k`-copy extension `G^k_{x,y}` (`gkxyGraph`, optionally padded with `r` pendant leaves attached to
`w^0_0` to realize arbitrary vertex counts `n`), and the metric claims of Section 5 (`sec:cgst lb`)
of Leyla Biabani and Ami Paz, *"$k$-Center Clustering in Distributed Models"* (`arXiv:2407.18031`):

* **Claim 1 (`claim:Gxy`, `main.tex:544–555`)**:
  1. For every `u ∉ A`, `eccentricity (abboudGraph x y) u ≥ 4`.
  2. For every `i : Fin ℓ` and `u ∉ {b^i, c_B}`, `dist (a^i) u ≤ 3`.
* **Lemma 3 (`lem:disjoint:4:3`, `main.tex:561–578`)**:
  `optRadius (abboudGraph x y).dist 1 = 4` if `disjointness x y = true`, and `= 3` otherwise.
* **Claim 2 (`cliam:lb:1in:each:copy`, `main.tex:634–644`)**:
  In any `α`-approximate `k`-center solution `S` of `G^k_{x,y}` with `α < 3 / 2`, `sharedW2 ∉ S`
  and every copy `j : Fin k` contains at least one center (hence exactly one center in each copy,
  counting any padding leaves at `w^0_0` inside copy `0`).

## Main definitions

* `Papers.«arxiv-2407.18031».GxyVert`, `Papers.«arxiv-2407.18031».abboudGraph`: vertex type and
  graph `G_{x,y}` for `x y : BitString ℓ`.
* `Papers.«arxiv-2407.18031».GxyCopyVert`, `Papers.«arxiv-2407.18031».GkxyVert`,
  `Papers.«arxiv-2407.18031».gkxyGraph`: vertex type and `k`-copy graph `G^k_{x,y}` (with `r`
  optional padding leaves on `w^0_0`; `r = 0` is exact `G^k_{x,y}`).

## Main results

* `Papers.«arxiv-2407.18031».claim_Gxy`: Claim 1 (`claim:Gxy`).
* `Papers.«arxiv-2407.18031».lemma_disjoint_four_three`: Lemma 3 (`lem:disjoint:4:3`).
* `Papers.«arxiv-2407.18031».claim_lb_one_in_each_copy`: Claim 2 (`cliam:lb:1in:each:copy`).
* `Papers.«arxiv-2407.18031».gkxy_disjoint_of_no_common_a`: soundness of the post-simulation
  decision step for Theorems 3 and 4.

## References

* A. Abboud, K. Censor-Hillel, S. Khoury, and A. Paz, *Smaller cuts, higher lower bounds*, ACM
  Transactions on Algorithms 17(4) (2021), 1–40.
* L. Biabani and A. Paz, *$k$-Center Clustering in Distributed Models*, `arXiv:2407.18031`, 2024.
-/

public section

namespace Papers.arxiv_2407_18031

open Cslib Cslib.Algorithms.Lean.KCenter Cslib.Communication

/-! ### Helper: 1-Lipschitz potential lower bounds on graph distance -/

section LipschitzDist

/-- A `1`-Lipschitz potential `φ : V → ℕ` on `G` lower-bounds shortest-path distances:
`φ v - φ u ≤ G.dist u v` (and `φ u - φ v ≤ G.dist u v`) whenever `G.Connected`. -/
theorem dist_ge_of_lipschitz {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (φ : V → ℕ) (hlip : ∀ x y, G.Adj x y → φ x ≤ φ y + 1 ∧ φ y ≤ φ x + 1) (u v : V) :
    φ v - φ u ≤ G.dist u v ∧ φ u - φ v ≤ G.dist u v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  rw [← hp]
  suffices h : ∀ {a b : V} (q : G.Walk a b), φ b - φ a ≤ q.length ∧ φ a - φ b ≤ q.length from h p
  intro a b q
  induction q with
  | nil => simp
  | @cons x y z hxy q ih =>
    have h1 := hlip x y hxy
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Any two distinct indices `i ≠ j` in `Fin ℓ` differ at some bit position
`h : Fin (Nat.clog 2 ℓ)`. -/
theorem exists_testBit_ne {ℓ : ℕ} {i j : Fin ℓ} (hij : i ≠ j) :
    ∃ h : Fin (Nat.clog 2 ℓ), i.val.testBit h.val ≠ j.val.testBit h.val := by
  by_contra hall
  push Not at hall
  apply hij
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < Nat.clog 2 ℓ
  · exact hall ⟨k, hk⟩
  · have hpow : ℓ ≤ 2 ^ Nat.clog 2 ℓ := Nat.le_pow_clog (by omega) ℓ
    have hpowk : 2 ^ Nat.clog 2 ℓ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hi : i.val < 2 ^ k := lt_of_lt_of_le i.isLt (hpow.trans hpowk)
    have hj : j.val < 2 ^ k := lt_of_lt_of_le j.isLt (hpow.trans hpowk)
    rw [Nat.testBit_lt_two_pow hi, Nat.testBit_lt_two_pow hj]

end LipschitzDist

/-! ### Part 1: The graph `G_{x,y}` (`main.tex:508–538`), Claim 1, and Lemma 3 -/

section AbboudGraph

/-- Vertices of the graph `G_{x,y}` (`main.tex:509–527`) for input length `ℓ` and bit width
`b = Nat.clog 2 ℓ`. -/
inductive GxyVert (ℓ : ℕ) where
  | a (i : Fin ℓ)
  | b (i : Fin ℓ)
  | fA (h : Fin (Nat.clog 2 ℓ))
  | tA (h : Fin (Nat.clog 2 ℓ))
  | fB (h : Fin (Nat.clog 2 ℓ))
  | tB (h : Fin (Nat.clog 2 ℓ))
  | cA
  | cAbar
  | cB
  | cBbar
  | w0
  | w1
  | w2
  deriving DecidableEq

/-- Explicit equivalence witnessing `Fintype (GxyVert ℓ)` and exact vertex count
`2 * ℓ + 4 * Nat.clog 2 ℓ + 7`. -/
def gxyVertEquiv (ℓ : ℕ) :
    GxyVert ℓ ≃
      (Fin ℓ ⊕ Fin ℓ) ⊕
      ((Fin (Nat.clog 2 ℓ) ⊕ Fin (Nat.clog 2 ℓ)) ⊕ (Fin (Nat.clog 2 ℓ) ⊕ Fin (Nat.clog 2 ℓ))) ⊕
      Fin 7 where
  toFun
    | .a i => Sum.inl (Sum.inl i)
    | .b i => Sum.inl (Sum.inr i)
    | .fA h => Sum.inr (Sum.inl (Sum.inl (Sum.inl h)))
    | .tA h => Sum.inr (Sum.inl (Sum.inl (Sum.inr h)))
    | .fB h => Sum.inr (Sum.inl (Sum.inr (Sum.inl h)))
    | .tB h => Sum.inr (Sum.inl (Sum.inr (Sum.inr h)))
    | .cA => Sum.inr (Sum.inr ⟨0, by omega⟩)
    | .cAbar => Sum.inr (Sum.inr ⟨1, by omega⟩)
    | .cB => Sum.inr (Sum.inr ⟨2, by omega⟩)
    | .cBbar => Sum.inr (Sum.inr ⟨3, by omega⟩)
    | .w0 => Sum.inr (Sum.inr ⟨4, by omega⟩)
    | .w1 => Sum.inr (Sum.inr ⟨5, by omega⟩)
    | .w2 => Sum.inr (Sum.inr ⟨6, by omega⟩)
  invFun
    | Sum.inl (Sum.inl i) => .a i
    | Sum.inl (Sum.inr i) => .b i
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl h))) => .fA h
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr h))) => .tA h
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl h))) => .fB h
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr h))) => .tB h
    | Sum.inr (Sum.inr ⟨0, _⟩) => .cA
    | Sum.inr (Sum.inr ⟨1, _⟩) => .cAbar
    | Sum.inr (Sum.inr ⟨2, _⟩) => .cB
    | Sum.inr (Sum.inr ⟨3, _⟩) => .cBbar
    | Sum.inr (Sum.inr ⟨4, _⟩) => .w0
    | Sum.inr (Sum.inr ⟨5, _⟩) => .w1
    | Sum.inr (Sum.inr ⟨6, _⟩) => .w2
  left_inv v := by cases v <;> rfl
  right_inv s := by
    rcases s with (i | i) | (((h | h) | (h | h)) | k) <;> first | rfl | fin_cases k <;> rfl

instance instFintypeGxyVert (ℓ : ℕ) : Fintype (GxyVert ℓ) :=
  Fintype.ofEquiv _ (gxyVertEquiv ℓ).symm

instance instNonemptyGxyVert (ℓ : ℕ) : Nonempty (GxyVert ℓ) :=
  ⟨.w2⟩

theorem card_gxyVert (ℓ : ℕ) : Fintype.card (GxyVert ℓ) = 2 * ℓ + 4 * Nat.clog 2 ℓ + 7 := by
  rw [Fintype.card_congr (gxyVertEquiv ℓ)]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- Directed edge relation for `G_{x,y}` (`main.tex:515–527`, including the 4-node path
`c_A - \bar{c}_A - \bar{c}_B - c_B` from `main.tex:502, 577, 610`). -/
@[expose] def gxyDirAdj {ℓ : ℕ} (x y : BitString ℓ) : GxyVert ℓ → GxyVert ℓ → Bool
  | .a i, .fA h => !(i.val.testBit h.val)
  | .a i, .tA h => i.val.testBit h.val
  | .b i, .fB h => !(i.val.testBit h.val)
  | .b i, .tB h => i.val.testBit h.val
  | .a i, .cAbar => x i
  | .b i, .cBbar => y i
  | .cA, .a _ => true
  | .cB, .b _ => true
  | .cAbar, .fA _ => true
  | .cAbar, .tA _ => true
  | .cBbar, .fB _ => true
  | .cBbar, .tB _ => true
  | .cA, .cAbar => true
  | .cAbar, .cBbar => true
  | .cBbar, .cB => true
  | .fA h₁, .tA h₂ => decide (h₁ = h₂)
  | .fA h₁, .tB h₂ => decide (h₁ = h₂)
  | .tA h₁, .fB h₂ => decide (h₁ = h₂)
  | .w0, .a _ => true
  | .w0, .w1 => true
  | .w1, .w2 => true
  | _, _ => false

/-- The undirected graph `G_{x,y}` (`main.tex:508–538`). -/
@[expose] def abboudGraph {ℓ : ℕ} (x y : BitString ℓ) : SimpleGraph (GxyVert ℓ) where
  Adj u v := (gxyDirAdj x y u v || gxyDirAdj x y v u) = true
  symm := ⟨fun _ _ h => by simpa [Bool.or_comm] using h⟩
  loopless := ⟨fun u h => by cases u <;> simp [gxyDirAdj] at h⟩

instance instDecidableRelAbboudGraph {ℓ : ℕ} (x y : BitString ℓ) :
    DecidableRel (abboudGraph x y).Adj :=
  fun u v => inferInstanceAs (Decidable ((gxyDirAdj x y u v || gxyDirAdj x y v u) = true))

/-- Helper: build a 2-step or 3-step distance upper bound from explicit edges. -/
private theorem dist_le_one_of_adj {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.dist u v ≤ 1 := by
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr h]

private theorem dist_le_two_of_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u w v : V} (h1 : G.Adj u w) (h2 : G.Adj w v) : G.dist u v ≤ 2 := by
  have d1 := SimpleGraph.dist_eq_one_iff_adj.mpr h1
  have d2 := SimpleGraph.dist_eq_one_iff_adj.mpr h2
  have htri := hconn.dist_triangle (u := u) (v := w) (w := v)
  omega

private theorem dist_le_three_of_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u w₁ w₂ v : V} (h1 : G.Adj u w₁) (h2 : G.Adj w₁ w₂) (h3 : G.Adj w₂ v) : G.dist u v ≤ 3 := by
  have d1 := dist_le_two_of_adj hconn h1 h2
  have d2 := SimpleGraph.dist_eq_one_iff_adj.mpr h3
  have htri := hconn.dist_triangle (u := u) (v := w₂) (w := v)
  omega

private theorem dist_le_four_of_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u w₁ w₂ w₃ v : V} (h1 : G.Adj u w₁) (h2 : G.Adj w₁ w₂) (h3 : G.Adj w₂ w₃)
    (h4 : G.Adj w₃ v) : G.dist u v ≤ 4 := by
  have d1 := dist_le_three_of_adj hconn h1 h2 h3
  have d2 := SimpleGraph.dist_eq_one_iff_adj.mpr h4
  have htri := hconn.dist_triangle (u := u) (v := w₃) (w := v)
  omega

/-- `abboudGraph x y` is connected for all `ℓ ≥ 2`. -/
theorem abboudGraph_connected {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x y : BitString ℓ) :
    (abboudGraph x y).Connected := by
  let G := abboudGraph x y
  have h0 : 0 < ℓ := by omega
  let a0 : GxyVert ℓ := .a ⟨0, h0⟩
  have hreach : ∀ u : GxyVert ℓ, G.Reachable .cA u := by
    intro u
    have hcA_cAbar : G.Adj .cA .cAbar := by simp [G, abboudGraph, gxyDirAdj]
    have hcAbar_cBbar : G.Adj .cAbar .cBbar := by simp [G, abboudGraph, gxyDirAdj]
    have hcBbar_cB : G.Adj .cBbar .cB := by simp [G, abboudGraph, gxyDirAdj]
    cases u with
    | a i => exact SimpleGraph.Adj.reachable (by simp [G, abboudGraph, gxyDirAdj])
    | b i =>
      exact hcA_cAbar.reachable.trans (hcAbar_cBbar.reachable.trans
        (hcBbar_cB.reachable.trans (SimpleGraph.Adj.reachable
          (by simp [G, abboudGraph, gxyDirAdj]))))
    | fA h =>
      exact hcA_cAbar.reachable.trans (SimpleGraph.Adj.reachable
        (by simp [G, abboudGraph, gxyDirAdj]))
    | tA h =>
      exact hcA_cAbar.reachable.trans (SimpleGraph.Adj.reachable
        (by simp [G, abboudGraph, gxyDirAdj]))
    | fB h =>
      exact hcA_cAbar.reachable.trans (hcAbar_cBbar.reachable.trans
        (SimpleGraph.Adj.reachable (by simp [G, abboudGraph, gxyDirAdj])))
    | tB h =>
      exact hcA_cAbar.reachable.trans (hcAbar_cBbar.reachable.trans
        (SimpleGraph.Adj.reachable (by simp [G, abboudGraph, gxyDirAdj])))
    | cA => exact SimpleGraph.Reachable.refl _
    | cAbar => exact hcA_cAbar.reachable
    | cBbar => exact hcA_cAbar.reachable.trans hcAbar_cBbar.reachable
    | cB => exact hcA_cAbar.reachable.trans (hcAbar_cBbar.reachable.trans hcBbar_cB.reachable)
    | w0 =>
      have h1 : G.Adj .cA a0 := by simp [G, abboudGraph, gxyDirAdj, a0]
      have h2 : G.Adj a0 .w0 := by simp [G, abboudGraph, gxyDirAdj, a0]
      exact h1.reachable.trans h2.reachable
    | w1 =>
      have h1 : G.Adj .cA a0 := by simp [G, abboudGraph, gxyDirAdj, a0]
      have h2 : G.Adj a0 .w0 := by simp [G, abboudGraph, gxyDirAdj, a0]
      have h3 : G.Adj .w0 .w1 := by simp [G, abboudGraph, gxyDirAdj]
      exact h1.reachable.trans (h2.reachable.trans h3.reachable)
    | w2 =>
      have h1 : G.Adj .cA a0 := by simp [G, abboudGraph, gxyDirAdj, a0]
      have h2 : G.Adj a0 .w0 := by simp [G, abboudGraph, gxyDirAdj, a0]
      have h3 : G.Adj .w0 .w1 := by simp [G, abboudGraph, gxyDirAdj]
      have h4 : G.Adj .w1 .w2 := by simp [G, abboudGraph, gxyDirAdj]
      exact h1.reachable.trans (h2.reachable.trans (h3.reachable.trans h4.reachable))
  exact SimpleGraph.Connected.mk fun u v => (hreach u).symm.trans (hreach v)

/-- Reduce any symmetric 1-Lipschitz bound on `abboudGraph x y` to the 21 directed edges of
`gxyDirAdj x y`. -/
private theorem lipschitz_of_gxyDirAdj {ℓ : ℕ} {x y : BitString ℓ} (φ : GxyVert ℓ → ℕ)
    (hdir : ∀ u v, gxyDirAdj x y u v = true → φ u ≤ φ v + 1 ∧ φ v ≤ φ u + 1) :
    ∀ u v, (abboudGraph x y).Adj u v → φ u ≤ φ v + 1 ∧ φ v ≤ φ u + 1 := by
  intro u v h
  rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
  · exact hdir u v h1
  · exact (hdir v u h2).symm

/-- 1-Lipschitz potential from `w2` on `G_{x,y}`. -/
private def phiW2 {ℓ : ℕ} : GxyVert ℓ → ℕ
  | .w2 => 0
  | .w1 => 1
  | .w0 => 2
  | .a _ => 3
  | _ => 4

private theorem phiW2_lip {ℓ : ℕ} (x y : BitString ℓ) (u v : GxyVert ℓ)
    (h : (abboudGraph x y).Adj u v) : phiW2 u ≤ phiW2 v + 1 ∧ phiW2 v ≤ phiW2 u + 1 :=
  lipschitz_of_gxyDirAdj phiW2 (fun u v h => by
    unfold gxyDirAdj at h; split at h <;> simp_all [phiW2]) u v h

/-- 1-Lipschitz potential from `cB` on `G_{x,y}`. -/
private def phiCB {ℓ : ℕ} : GxyVert ℓ → ℕ
  | .cB => 0
  | .b _ => 1
  | .cBbar => 1
  | .fB _ => 2
  | .tB _ => 2
  | .cAbar => 2
  | .fA _ => 3
  | .tA _ => 3
  | .cA => 3
  | .a _ => 3
  | .w0 => 4
  | .w1 => 5
  | .w2 => 6

private theorem phiCB_lip {ℓ : ℕ} (x y : BitString ℓ) (u v : GxyVert ℓ)
    (h : (abboudGraph x y).Adj u v) : phiCB u ≤ phiCB v + 1 ∧ phiCB v ≤ phiCB u + 1 :=
  lipschitz_of_gxyDirAdj phiCB (fun u v h => by
    unfold gxyDirAdj at h; split at h <;> simp_all [phiCB]) u v h

/-- **Claim 1 (`claim:Gxy`, `main.tex:544–555`, `[AbboudCKP21, Claim 4]`)**:
1. Every vertex `u ∉ A` has eccentricity at least `4` in `G_{x,y}`.
2. For every `i : Fin ℓ` and every vertex `u ∉ {b^i, c_B}`, `dist(a^i, u) ≤ 3`. -/
theorem claim_Gxy {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x y : BitString ℓ) :
    (∀ u : GxyVert ℓ, (∀ i : Fin ℓ, u ≠ .a i) → 4 ≤ eccentricity (abboudGraph x y) u) ∧
    (∀ (i : Fin ℓ) (u : GxyVert ℓ), u ≠ .b i → u ≠ .cB →
      (abboudGraph x y).dist (.a i) u ≤ 3) := by
  have hconn := abboudGraph_connected hℓ x y
  let G := abboudGraph x y
  constructor
  · intro u hu
    have hphi4 : ∀ v : GxyVert ℓ, phiW2 v = 4 → 4 ≤ eccentricity G v := fun v hv => by
      have hge := (dist_ge_of_lipschitz hconn phiW2 (phiW2_lip x y) .w2 v).1
      rw [SimpleGraph.dist_comm, hv] at hge
      exact (show 4 ≤ G.dist v .w2 by simpa [phiW2] using hge).trans
        (dist_le_eccentricity G hconn v .w2)
    cases u with
    | a i => exact absurd rfl (hu i)
    | w0 =>
      have hge := (dist_ge_of_lipschitz hconn phiCB (phiCB_lip x y) .cB .w0).1
      rw [SimpleGraph.dist_comm] at hge
      exact (show 4 ≤ G.dist .w0 .cB by simpa [phiCB] using hge).trans
        (dist_le_eccentricity G hconn .w0 .cB)
    | w1 =>
      have hge := (dist_ge_of_lipschitz hconn phiCB (phiCB_lip x y) .cB .w1).1
      rw [SimpleGraph.dist_comm] at hge
      exact (show 4 ≤ G.dist .w1 .cB by
        have : 5 ≤ G.dist .w1 .cB := by simpa [phiCB] using hge
        omega).trans (dist_le_eccentricity G hconn .w1 .cB)
    | w2 =>
      have hge := (dist_ge_of_lipschitz hconn phiCB (phiCB_lip x y) .cB .w2).1
      rw [SimpleGraph.dist_comm] at hge
      exact (show 4 ≤ G.dist .w2 .cB by
        have : 6 ≤ G.dist .w2 .cB := by simpa [phiCB] using hge
        omega).trans (dist_le_eccentricity G hconn .w2 .cB)
    | b _ | fA _ | tA _ | fB _ | tB _ | cA | cAbar | cB | cBbar =>
      exact hphi4 _ rfl
  · intro i u hub hucB
    cases u with
    | a j =>
      exact (dist_le_two_of_adj hconn (w := .cA)
        (by simp [abboudGraph, gxyDirAdj]) (by simp [abboudGraph, gxyDirAdj])).trans (by omega)
    | cA =>
      exact (dist_le_one_of_adj (by simp [abboudGraph, gxyDirAdj])).trans (by omega)
    | cAbar =>
      exact (dist_le_two_of_adj hconn (w := .cA)
        (by simp [abboudGraph, gxyDirAdj]) (by simp [abboudGraph, gxyDirAdj])).trans (by omega)
    | cBbar =>
      exact dist_le_three_of_adj hconn (w₁ := .cA) (w₂ := .cAbar)
        (by simp [abboudGraph, gxyDirAdj]) (by simp [abboudGraph, gxyDirAdj])
        (by simp [abboudGraph, gxyDirAdj])
    | cB => exact absurd rfl hucB
    | w0 =>
      exact (dist_le_one_of_adj (by simp [abboudGraph, gxyDirAdj])).trans (by omega)
    | w1 =>
      exact (dist_le_two_of_adj hconn (w := .w0)
        (by simp [abboudGraph, gxyDirAdj]) (by simp [abboudGraph, gxyDirAdj])).trans (by omega)
    | w2 =>
      exact dist_le_three_of_adj hconn (w₁ := .w0) (w₂ := .w1)
        (by simp [abboudGraph, gxyDirAdj]) (by simp [abboudGraph, gxyDirAdj])
        (by simp [abboudGraph, gxyDirAdj])
    | fA h =>
      exact dist_le_three_of_adj hconn (w₁ := .cA) (w₂ := .cAbar)
        (by simp [abboudGraph, gxyDirAdj]) (by simp [abboudGraph, gxyDirAdj])
        (by simp [abboudGraph, gxyDirAdj])
    | tA h =>
      exact dist_le_three_of_adj hconn (w₁ := .cA) (w₂ := .cAbar)
        (by simp [abboudGraph, gxyDirAdj]) (by simp [abboudGraph, gxyDirAdj])
        (by simp [abboudGraph, gxyDirAdj])
    | fB h =>
      by_cases hb : i.val.testBit h.val
      · exact (dist_le_two_of_adj hconn (w := .tA h)
          (by simp [abboudGraph, gxyDirAdj, hb])
          (by simp [abboudGraph, gxyDirAdj])).trans (by omega)
      · exact dist_le_three_of_adj hconn (w₁ := .fA h) (w₂ := .tA h)
          (by simp [abboudGraph, gxyDirAdj, hb]) (by simp [abboudGraph, gxyDirAdj])
          (by simp [abboudGraph, gxyDirAdj])
    | tB h =>
      by_cases hb : i.val.testBit h.val
      · exact dist_le_three_of_adj hconn (w₁ := .tA h) (w₂ := .fA h)
          (by simp [abboudGraph, gxyDirAdj, hb]) (by simp [abboudGraph, gxyDirAdj])
          (by simp [abboudGraph, gxyDirAdj])
      · exact (dist_le_two_of_adj hconn (w := .fA h)
          (by simp [abboudGraph, gxyDirAdj, hb])
          (by simp [abboudGraph, gxyDirAdj])).trans (by omega)
    | b j =>
      have hij : i ≠ j := fun heq => hub (heq ▸ rfl)
      obtain ⟨h, hh⟩ := exists_testBit_ne hij
      cases hbi : i.val.testBit h.val with
      | false =>
        have hbj : j.val.testBit h.val = true := by
          cases hbj' : j.val.testBit h.val <;> simp_all
        exact dist_le_three_of_adj hconn (w₁ := .fA h) (w₂ := .tB h)
          (by simp [abboudGraph, gxyDirAdj, hbi]) (by simp [abboudGraph, gxyDirAdj])
          (by simp [abboudGraph, gxyDirAdj, hbj])
      | true =>
        have hbj : j.val.testBit h.val = false := by
          cases hbj' : j.val.testBit h.val <;> simp_all
        exact dist_le_three_of_adj hconn (w₁ := .tA h) (w₂ := .fB h)
          (by simp [abboudGraph, gxyDirAdj, hbi]) (by simp [abboudGraph, gxyDirAdj])
          (by simp [abboudGraph, gxyDirAdj, hbj])

/-- Potential lower-bounding `dist (a i) (b i) ≥ 4` when `x i = false`. -/
private def phiBiOfXFalse {ℓ : ℕ} (i : Fin ℓ) : GxyVert ℓ → ℕ
  | .a j => if j = i then 0 else 2
  | .w0 => 1
  | .cA => 1
  | .fA h => if i.val.testBit h.val then 2 else 1
  | .tA h => if i.val.testBit h.val then 1 else 2
  | .w1 => 2
  | .cAbar => 2
  | .tB h => if i.val.testBit h.val then 3 else 2
  | .fB h => if i.val.testBit h.val then 2 else 3
  | .w2 => 3
  | .cBbar => 3
  | .b j => if j = i then 4 else 3
  | .cB => 4

private theorem phiBiOfXFalse_lip {ℓ : ℕ} {x y : BitString ℓ} {i : Fin ℓ} (hx : x i = false)
    (u v : GxyVert ℓ) (h : (abboudGraph x y).Adj u v) :
    phiBiOfXFalse i u ≤ phiBiOfXFalse i v + 1 ∧ phiBiOfXFalse i v ≤ phiBiOfXFalse i u + 1 :=
  lipschitz_of_gxyDirAdj (phiBiOfXFalse i) (fun u v h => by
    unfold gxyDirAdj at h
    split at h <;> simp only [phiBiOfXFalse] <;> try (split_ifs <;> simp_all)
    all_goals simp_all) u v h

/-- Potential lower-bounding `dist (b i) (a i) ≥ 4` when `y i = false`. -/
private def phiBiOfYFalse {ℓ : ℕ} (i : Fin ℓ) : GxyVert ℓ → ℕ
  | .b j => if j = i then 0 else 2
  | .cB => 1
  | .fB h => if i.val.testBit h.val then 3 else 1
  | .tB h => if i.val.testBit h.val then 1 else 3
  | .cBbar => 2
  | .tA h => if i.val.testBit h.val then 3 else 2
  | .fA h => if i.val.testBit h.val then 2 else 3
  | .cAbar => 3
  | .cA => 3
  | .a j => if j = i then 4 else 3
  | .w0 => 3
  | .w1 => 3
  | .w2 => 3

private theorem phiBiOfYFalse_lip {ℓ : ℕ} {x y : BitString ℓ} {i : Fin ℓ} (hy : y i = false)
    (u v : GxyVert ℓ) (h : (abboudGraph x y).Adj u v) :
    phiBiOfYFalse i u ≤ phiBiOfYFalse i v + 1 ∧ phiBiOfYFalse i v ≤ phiBiOfYFalse i u + 1 :=
  lipschitz_of_gxyDirAdj (phiBiOfYFalse i) (fun u v h => by
    unfold gxyDirAdj at h
    split at h <;> simp only [phiBiOfYFalse] <;> try (split_ifs <;> simp_all)
    all_goals simp_all) u v h

/-- If `x i = false ∨ y i = false`, then `dist (a i) (b i) ≥ 4` in `G_{x,y}`. -/
theorem abboudGraph_dist_ai_bi_ge_four {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {x y : BitString ℓ} {i : Fin ℓ}
    (hnot : ¬(x i = true ∧ y i = true)) : 4 ≤ (abboudGraph x y).dist (.a i) (.b i) := by
  have hconn := abboudGraph_connected hℓ x y
  cases hx : x i with
  | false =>
    have hge := (dist_ge_of_lipschitz hconn (phiBiOfXFalse i) (phiBiOfXFalse_lip hx)
      (.a i) (.b i)).1
    simpa [phiBiOfXFalse] using hge
  | true =>
    have hy : y i = false := by
      cases hy' : y i
      · rfl
      · exact absurd ⟨hx, hy'⟩ hnot
    have hge := (dist_ge_of_lipschitz hconn (phiBiOfYFalse i) (phiBiOfYFalse_lip hy)
      (.b i) (.a i)).1
    rw [SimpleGraph.dist_comm] at hge
    simpa [phiBiOfYFalse] using hge

/-- Every vertex `a i` always has eccentricity at most `4` in `G_{x,y}` (for `ℓ ≥ 2`). -/
theorem abboudGraph_ecc_ai_le_four {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x y : BitString ℓ) (i : Fin ℓ) :
    eccentricity (abboudGraph x y) (.a i) ≤ 4 := by
  have hconn := abboudGraph_connected hℓ x y
  let G := abboudGraph x y
  rw [eccentricity_le_iff G hconn]
  intro u
  by_cases hub : u = .b i
  · subst hub
    have hbp : 0 < Nat.clog 2 ℓ := Nat.clog_pos (by omega) (by omega)
    let h0 : Fin (Nat.clog 2 ℓ) := ⟨0, hbp⟩
    cases hbi : i.val.testBit 0 with
    | false =>
      exact dist_le_four_of_adj hconn (w₁ := .fA h0) (w₂ := .tA h0) (w₃ := .fB h0)
        (by simp [abboudGraph, gxyDirAdj, h0, hbi]) (by simp [abboudGraph, gxyDirAdj])
        (by simp [abboudGraph, gxyDirAdj]) (by simp [abboudGraph, gxyDirAdj, h0, hbi])
    | true =>
      exact dist_le_four_of_adj hconn (w₁ := .tA h0) (w₂ := .fA h0) (w₃ := .tB h0)
        (by simp [abboudGraph, gxyDirAdj, h0, hbi]) (by simp [abboudGraph, gxyDirAdj])
        (by simp [abboudGraph, gxyDirAdj]) (by simp [abboudGraph, gxyDirAdj, h0, hbi])
  · by_cases hucB : u = .cB
    · subst hucB
      exact dist_le_four_of_adj hconn (w₁ := .cA) (w₂ := .cAbar) (w₃ := .cBbar)
        (by simp [abboudGraph, gxyDirAdj]) (by simp [abboudGraph, gxyDirAdj])
        (by simp [abboudGraph, gxyDirAdj]) (by simp [abboudGraph, gxyDirAdj])
    · exact ((claim_Gxy hℓ x y).2 i u hub hucB).trans (by omega)

/-- If `x i = true` and `y i = true`, then `eccentricity (abboudGraph x y) (a i) = 3`. -/
theorem abboudGraph_ecc_ai_le_three_of_both {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {x y : BitString ℓ} {i : Fin ℓ}
    (hx : x i = true) (hy : y i = true) : eccentricity (abboudGraph x y) (.a i) ≤ 3 := by
  have hconn := abboudGraph_connected hℓ x y
  let G := abboudGraph x y
  rw [eccentricity_le_iff G hconn]
  intro u
  by_cases hub : u = .b i
  · subst hub
    exact dist_le_three_of_adj hconn (w₁ := .cAbar) (w₂ := .cBbar)
      (by simp [abboudGraph, gxyDirAdj, hx]) (by simp [abboudGraph, gxyDirAdj])
      (by simp [abboudGraph, gxyDirAdj, hy])
  · by_cases hucB : u = .cB
    · subst hucB
      exact dist_le_three_of_adj hconn (w₁ := .cAbar) (w₂ := .cBbar)
        (by simp [abboudGraph, gxyDirAdj, hx]) (by simp [abboudGraph, gxyDirAdj])
        (by simp [abboudGraph, gxyDirAdj])
    · exact (claim_Gxy hℓ x y).2 i u hub hucB

/-- **Lemma 3 (`lem:disjoint:4:3`, `main.tex:561–578`)**:
For all `ℓ ≥ 2` and `x y : BitString ℓ`:
* If `disjointness x y = true`, then `optRadius (abboudGraph x y).dist 1 = 4`.
* If `disjointness x y = false`, then `optRadius (abboudGraph x y).dist 1 = 3`. -/
theorem lemma_disjoint_four_three {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x y : BitString ℓ) :
    optRadius (abboudGraph x y).dist 1 =
      if disjointness x y then (4 : WithTop ℕ) else (3 : WithTop ℕ) := by
  have hconn := abboudGraph_connected hℓ x y
  let G := abboudGraph x y
  have h0 : 0 < ℓ := by omega
  -- Helper: any single center `c` has `eccentricity G c ≥ 3` (since `dist a^i w2 = 3`, or `u ∉ A`
  -- has `ecc ≥ 4`).
  have hecc_ge_three : ∀ c : GxyVert ℓ, 3 ≤ eccentricity G c := by
    intro c
    cases c with
    | a i =>
      have hge := (dist_ge_of_lipschitz hconn phiW2 (phiW2_lip x y) .w2 (.a i)).1
      rw [SimpleGraph.dist_comm] at hge
      exact (show 3 ≤ G.dist (.a i) .w2 by simpa [phiW2] using hge).trans
        (dist_le_eccentricity G hconn (.a i) .w2)
    | _ =>
      exact (show 3 ≤ 4 by omega).trans ((claim_Gxy hℓ x y).1 _ (by intro i h; cases h))
  -- Also `radius G.dist {c} = (eccentricity G c : WithTop ℕ)`.
  have hrad_singleton : ∀ c : GxyVert ℓ,
      radius G.dist {c} = (eccentricity G c : WithTop ℕ) := by
    intro c
    apply le_antisymm
    · refine radius_le_iff.mpr fun v => ?_
      exact centerDist_le_coe_iff.mpr ⟨c, Finset.mem_singleton_self c,
        by rw [SimpleGraph.dist_comm]; exact dist_le_eccentricity G hconn c v⟩
    · obtain ⟨v, hv⟩ := exists_dist_eq_eccentricity G hconn c
      have hle := centerDist_le_radius (d := G.dist) (S := {c}) v
      have hcd : centerDist G.dist {c} v = (eccentricity G c : WithTop ℕ) := by
        simp [centerDist, SimpleGraph.dist_comm, hv]
      exact hcd ▸ hle
  by_cases hdisj : disjointness x y = true
  · simp only [hdisj, ↓reduceIte]
    apply le_antisymm
    · refine (optRadius_le_radius (S := {.a ⟨0, h0⟩}) (by simp)).trans ?_
      rw [hrad_singleton]
      exact_mod_cast abboudGraph_ecc_ai_le_four hℓ x y ⟨0, h0⟩
    · obtain ⟨S, hScard, hSrad⟩ := exists_radius_eq_optRadius G.dist 1
      rw [← hSrad]
      have hSne : S.Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty.mp he, radius_empty] at hSrad
        have hlt := optRadius_lt_top (d := G.dist) (k := 1) Nat.zero_lt_one
        rw [← hSrad] at hlt
        exact lt_irrefl ⊤ hlt
      obtain ⟨c, hc⟩ := hSne
      have hSeq : S = {c} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hc, fun z hz => by
          by_contra hne
          have h2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨z, hz, c, hc, hne⟩
          omega⟩
      rw [hSeq, hrad_singleton]
      exact_mod_cast (show 4 ≤ eccentricity G c by
        cases c with
        | a i =>
          have hnot : ¬(x i = true ∧ y i = true) := by
            simp only [disjointness, decide_eq_true_eq] at hdisj
            rintro ⟨hx, hy⟩
            have := hdisj i
            simp [hx, hy] at this
          exact (abboudGraph_dist_ai_bi_ge_four hℓ hnot).trans
            (dist_le_eccentricity G hconn (.a i) (.b i))
        | _ => exact (claim_Gxy hℓ x y).1 _ (by intro i h; cases h))
  · have hdisjf : disjointness x y = false := Bool.eq_false_iff.mpr hdisj
    simp only [hdisjf, Bool.false_eq_true, ↓reduceIte]
    have hex : ∃ i : Fin ℓ, x i = true ∧ y i = true := by
      simp only [disjointness, decide_eq_true_eq, not_forall] at hdisj
      rcases hdisj with ⟨i, hi⟩
      cases hx : x i <;> cases hy : y i
      · simp_all
      · simp_all
      · simp_all
      · exact ⟨i, hx, hy⟩
    obtain ⟨i₀, hx₀, hy₀⟩ := hex
    apply le_antisymm
    · refine (optRadius_le_radius (S := {.a i₀}) (by simp)).trans ?_
      rw [hrad_singleton]
      exact_mod_cast abboudGraph_ecc_ai_le_three_of_both hℓ hx₀ hy₀
    · obtain ⟨S, hScard, hSrad⟩ := exists_radius_eq_optRadius G.dist 1
      rw [← hSrad]
      have hSne : S.Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty.mp he, radius_empty] at hSrad
        have hlt := optRadius_lt_top (d := G.dist) (k := 1) Nat.zero_lt_one
        rw [← hSrad] at hlt
        exact lt_irrefl ⊤ hlt
      obtain ⟨c, hc⟩ := hSne
      have hSeq : S = {c} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hc, fun z hz => by
          by_contra hne
          have h2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨z, hz, c, hc, hne⟩
          omega⟩
      rw [hSeq, hrad_singleton]
      exact_mod_cast hecc_ge_three c

end AbboudGraph

/-! ### Part 2: The `k`-copy graph `G^k_{x,y}` (`main.tex:628–688`) and Claim 2 -/

section GkxyGraph

/-- Vertices belonging to a single copy of `G_{x,y} \ {w^2}` inside `G^k_{x,y}`. -/
inductive GxyCopyVert (ℓ : ℕ) where
  | a (i : Fin ℓ)
  | b (i : Fin ℓ)
  | fA (h : Fin (Nat.clog 2 ℓ))
  | tA (h : Fin (Nat.clog 2 ℓ))
  | fB (h : Fin (Nat.clog 2 ℓ))
  | tB (h : Fin (Nat.clog 2 ℓ))
  | cA
  | cAbar
  | cB
  | cBbar
  | w0
  | w1
  deriving DecidableEq

/-- Embed a single-copy vertex into `GxyVert ℓ`. -/
@[expose] def GxyCopyVert.toGxy {ℓ : ℕ} : GxyCopyVert ℓ → GxyVert ℓ
  | .a i => .a i
  | .b i => .b i
  | .fA h => .fA h
  | .tA h => .tA h
  | .fB h => .fB h
  | .tB h => .tB h
  | .cA => .cA
  | .cAbar => .cAbar
  | .cB => .cB
  | .cBbar => .cBbar
  | .w0 => .w0
  | .w1 => .w1

/-- Explicit equivalence decomposing `GxyCopyVert ℓ` into finite sums for cardinality counting. -/
def gxyCopyVertEquiv (ℓ : ℕ) :
    GxyCopyVert ℓ ≃
      (Fin ℓ ⊕ Fin ℓ) ⊕
      ((Fin (Nat.clog 2 ℓ) ⊕ Fin (Nat.clog 2 ℓ)) ⊕ (Fin (Nat.clog 2 ℓ) ⊕ Fin (Nat.clog 2 ℓ))) ⊕
      Fin 6 where
  toFun
    | .a i => Sum.inl (Sum.inl i)
    | .b i => Sum.inl (Sum.inr i)
    | .fA h => Sum.inr (Sum.inl (Sum.inl (Sum.inl h)))
    | .tA h => Sum.inr (Sum.inl (Sum.inl (Sum.inr h)))
    | .fB h => Sum.inr (Sum.inl (Sum.inr (Sum.inl h)))
    | .tB h => Sum.inr (Sum.inl (Sum.inr (Sum.inr h)))
    | .cA => Sum.inr (Sum.inr ⟨0, by omega⟩)
    | .cAbar => Sum.inr (Sum.inr ⟨1, by omega⟩)
    | .cB => Sum.inr (Sum.inr ⟨2, by omega⟩)
    | .cBbar => Sum.inr (Sum.inr ⟨3, by omega⟩)
    | .w0 => Sum.inr (Sum.inr ⟨4, by omega⟩)
    | .w1 => Sum.inr (Sum.inr ⟨5, by omega⟩)
  invFun
    | Sum.inl (Sum.inl i) => .a i
    | Sum.inl (Sum.inr i) => .b i
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl h))) => .fA h
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr h))) => .tA h
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl h))) => .fB h
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr h))) => .tB h
    | Sum.inr (Sum.inr ⟨0, _⟩) => .cA
    | Sum.inr (Sum.inr ⟨1, _⟩) => .cAbar
    | Sum.inr (Sum.inr ⟨2, _⟩) => .cB
    | Sum.inr (Sum.inr ⟨3, _⟩) => .cBbar
    | Sum.inr (Sum.inr ⟨4, _⟩) => .w0
    | Sum.inr (Sum.inr ⟨5, _⟩) => .w1
  left_inv v := by cases v <;> rfl
  right_inv s := by
    rcases s with (i | i) | (((h | h) | (h | h)) | k) <;> first | rfl | fin_cases k <;> rfl

instance instFintypeGxyCopyVert (ℓ : ℕ) : Fintype (GxyCopyVert ℓ) :=
  Fintype.ofEquiv _ (gxyCopyVertEquiv ℓ).symm

/-- Vertices of `G^k_{x,y}` (`main.tex:631–632`), with `r` optional pendant padding leaves
attached to `copy ⟨0, hk⟩ .w0` (set `r = 0` for the exact `G^k_{x,y}` graph). -/
inductive GkxyVert (k r ℓ : ℕ) where
  | sharedW2
  | copy (j : Fin k) (v : GxyCopyVert ℓ)
  | pad (p : Fin r)
  deriving DecidableEq

/-- Explicit equivalence decomposing `GkxyVert k r ℓ` into `sharedW2`, `k` copies, and `r` pads. -/
def gkxyVertEquiv (k r ℓ : ℕ) :
    GkxyVert k r ℓ ≃ Unit ⊕ (Fin k × GxyCopyVert ℓ) ⊕ Fin r where
  toFun
    | .sharedW2 => Sum.inl ()
    | .copy j v => Sum.inr (Sum.inl (j, v))
    | .pad p => Sum.inr (Sum.inr p)
  invFun
    | Sum.inl () => .sharedW2
    | Sum.inr (Sum.inl (j, v)) => .copy j v
    | Sum.inr (Sum.inr p) => .pad p
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨⟩ | (⟨j, v⟩ | p) <;> rfl

instance instFintypeGkxyVert (k r ℓ : ℕ) : Fintype (GkxyVert k r ℓ) :=
  Fintype.ofEquiv _ (gkxyVertEquiv k r ℓ).symm

instance instNonemptyGkxyVert (k r ℓ : ℕ) : Nonempty (GkxyVert k r ℓ) :=
  ⟨.sharedW2⟩

theorem card_gkxyVert (k r ℓ : ℕ) :
    Fintype.card (GkxyVert k r ℓ) = 1 + k * (2 * ℓ + 4 * Nat.clog 2 ℓ + 6) + r := by
  rw [Fintype.card_congr (gkxyVertEquiv k r ℓ)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
  have hc : Fintype.card (GxyCopyVert ℓ) = 2 * ℓ + 4 * Nat.clog 2 ℓ + 6 := by
    rw [Fintype.card_congr (gxyCopyVertEquiv ℓ)]
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  rw [hc]
  omega

/-- Alice/Bob bipartition of `GkxyVert k r ℓ`: Alice holds all `V_A` nodes across all `k` copies,
`sharedW2`, and all padding leaves; Bob holds all `V_B` nodes (`b, fB, tB, cB, cBbar`) across all
`k` copies. -/
@[expose] def gkxyIsAlice {k r ℓ : ℕ} : GkxyVert k r ℓ → Bool
  | .sharedW2 => true
  | .pad _ => true
  | .copy _ (.b _) => false
  | .copy _ (.fB _) => false
  | .copy _ (.tB _) => false
  | .copy _ .cB => false
  | .copy _ .cBbar => false
  | .copy _ _ => true

/-- Directed adjacency helper for `G^k_{x,y}` (with `r` padding leaves attached to copy `0`'s `w0`
when `k ≥ 1`). -/
@[expose] def gkxyDirAdj {k r ℓ : ℕ} (x y : BitString ℓ) : GkxyVert k r ℓ → GkxyVert k r ℓ → Bool
  | .copy j₁ v₁, .copy j₂ v₂ =>
      if j₁ = j₂ then gxyDirAdj x y v₁.toGxy v₂.toGxy else false
  | .copy _ .w1, .sharedW2 => true
  | .pad _, .copy j .w0 => decide (j.val = 0)
  | _, _ => false

/-- The `k`-copy graph `G^k_{x,y}` (with `r` optional padding leaves at `w^0_0`). -/
@[expose] def gkxyGraph {k r ℓ : ℕ} (x y : BitString ℓ) : SimpleGraph (GkxyVert k r ℓ) where
  Adj u v := (gkxyDirAdj x y u v || gkxyDirAdj x y v u) = true
  symm := ⟨fun _ _ h => by simpa [Bool.or_comm] using h⟩
  loopless := ⟨fun u h => by
    cases u with
    | sharedW2 => simp [gkxyDirAdj] at h
    | pad p => simp [gkxyDirAdj] at h
    | copy j v => cases v <;> simp [gkxyDirAdj, GxyCopyVert.toGxy, gxyDirAdj] at h⟩

instance instDecidableRelGkxyGraph {k r ℓ : ℕ} (x y : BitString ℓ) :
    DecidableRel (gkxyGraph (k := k) (r := r) x y).Adj :=
  fun u v => inferInstanceAs (Decidable ((gkxyDirAdj x y u v || gkxyDirAdj x y v u) = true))

/-- Embedding of copy `j` (plus `sharedW2`) from `abboudGraph x y` into `gkxyGraph x y`. -/
@[expose] def embedCopy {k r ℓ : ℕ} (j : Fin k) : GxyVert ℓ → GkxyVert k r ℓ
  | .a i => .copy j (.a i)
  | .b i => .copy j (.b i)
  | .fA h => .copy j (.fA h)
  | .tA h => .copy j (.tA h)
  | .fB h => .copy j (.fB h)
  | .tB h => .copy j (.tB h)
  | .cA => .copy j .cA
  | .cAbar => .copy j .cAbar
  | .cB => .copy j .cB
  | .cBbar => .copy j .cBbar
  | .w0 => .copy j .w0
  | .w1 => .copy j .w1
  | .w2 => .sharedW2

private theorem embedCopy_dirAdj {k r ℓ : ℕ} (j : Fin k) (x y : BitString ℓ) (u v : GxyVert ℓ)
    (h : gxyDirAdj x y u v = true) :
    (gkxyGraph (k := k) (r := r) x y).Adj (embedCopy j u) (embedCopy j v) := by
  unfold gxyDirAdj at h
  split at h <;> simp_all [gkxyGraph, gkxyDirAdj, embedCopy, GxyCopyVert.toGxy, gxyDirAdj]

private theorem embedCopy_adj {k r ℓ : ℕ} (j : Fin k) (x y : BitString ℓ) (u v : GxyVert ℓ)
    (h : (abboudGraph x y).Adj u v) :
    (gkxyGraph (k := k) (r := r) x y).Adj (embedCopy j u) (embedCopy j v) := by
  rcases Bool.or_eq_true _ _ |>.mp h with h1 | h2
  · exact embedCopy_dirAdj j x y u v h1
  · exact (embedCopy_dirAdj j x y v u h2).symm

private theorem dist_embedCopy_le {k r ℓ : ℕ} (hℓ : 2 ≤ ℓ) (j : Fin k) (x y : BitString ℓ)
    (u v : GxyVert ℓ) :
    (gkxyGraph (k := k) (r := r) x y).dist (embedCopy j u) (embedCopy j v) ≤
      (abboudGraph x y).dist u v := by
  obtain ⟨p, hp⟩ := (abboudGraph_connected hℓ x y).exists_walk_length_eq_dist u v
  rw [← hp]
  let f : abboudGraph x y →g gkxyGraph (k := k) (r := r) x y :=
    ⟨embedCopy j, fun h => embedCopy_adj j x y _ _ h⟩
  have hle := (gkxyGraph (k := k) (r := r) x y).dist_le (p.map f)
  simpa [f] using hle

/-- `gkxyGraph x y` is connected and has constant diameter `≤ 14` whenever `1 ≤ k` and `2 ≤ ℓ`. -/
theorem gkxyGraph_connected_and_diam {k r ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ) (x y : BitString ℓ) :
    (gkxyGraph (k := k) (r := r) x y).Connected ∧
      (gkxyGraph (k := k) (r := r) x y).diam ≤ 14 := by
  let G := gkxyGraph (k := k) (r := r) x y
  let G1 := abboudGraph x y
  have hconn1 := abboudGraph_connected hℓ x y
  have h0 : 0 < ℓ := by omega
  -- Every vertex in `G1` has distance `≤ 7` to `.w2`.
  have hd1 : ∀ u : GxyVert ℓ, G1.dist u .w2 ≤ 7 := by
    intro u
    have ha_w2 : ∀ i : Fin ℓ, (abboudGraph x y).dist (.a i) .w2 ≤ 3 := fun i =>
      (claim_Gxy hℓ x y).2 i .w2 (by intro h; cases h) (by intro h; cases h)
    have hle_a0 := abboudGraph_ecc_ai_le_four hℓ x y ⟨0, h0⟩
    have hu_a0 : (abboudGraph x y).dist u (.a ⟨0, h0⟩) ≤ 4 := by
      rw [SimpleGraph.dist_comm]
      exact (dist_le_eccentricity (abboudGraph x y) hconn1 (.a ⟨0, h0⟩) u).trans hle_a0
    have htri := hconn1.dist_triangle (u := u) (v := .a ⟨0, h0⟩) (w := .w2)
    have := ha_w2 ⟨0, h0⟩
    dsimp only [G1]
    omega
  have hreach_w2 : ∀ u : GkxyVert k r ℓ, G.Reachable u .sharedW2 := by
    intro u
    cases u with
    | sharedW2 => exact SimpleGraph.Reachable.refl _
    | copy j v =>
      let f : G1 →g G := ⟨embedCopy j, fun h => embedCopy_adj j x y _ _ h⟩
      have hcopy : embedCopy (r := r) j v.toGxy = .copy j v := by cases v <;> rfl
      rw [← hcopy]
      exact (hconn1 v.toGxy .w2).map f
    | pad p =>
      have hp0 : G.Adj (.pad p) (.copy ⟨0, hk⟩ .w0) := by simp [G, gkxyGraph, gkxyDirAdj]
      have hw01 : G.Adj (.copy ⟨0, hk⟩ .w0) (.copy ⟨0, hk⟩ .w1) := by
        simp [G, gkxyGraph, gkxyDirAdj, GxyCopyVert.toGxy, gxyDirAdj]
      have hw12 : G.Adj (.copy ⟨0, hk⟩ .w1) .sharedW2 := by
        simp [G, gkxyGraph, gkxyDirAdj]
      exact hp0.reachable.trans (hw01.reachable.trans hw12.reachable)
  have hconn : G.Connected :=
    SimpleGraph.Connected.mk fun u v => (hreach_w2 u).trans (hreach_w2 v).symm
  have hd_w2 : ∀ u : GkxyVert k r ℓ, G.dist u .sharedW2 ≤ 7 := by
    intro u
    cases u with
    | sharedW2 => simp
    | copy j v =>
      have hcopy : embedCopy (r := r) j v.toGxy = .copy j v := by cases v <;> rfl
      rw [← hcopy]
      exact (dist_embedCopy_le hℓ j x y v.toGxy .w2).trans (hd1 v.toGxy)
    | pad p =>
      have hp0 : G.Adj (.pad p) (.copy ⟨0, hk⟩ .w0) := by simp [G, gkxyGraph, gkxyDirAdj]
      have hw01 : G.Adj (.copy ⟨0, hk⟩ .w0) (.copy ⟨0, hk⟩ .w1) := by
        simp [G, gkxyGraph, gkxyDirAdj, GxyCopyVert.toGxy, gxyDirAdj]
      have hw12 : G.Adj (.copy ⟨0, hk⟩ .w1) .sharedW2 := by
        simp [G, gkxyGraph, gkxyDirAdj]
      exact (dist_le_three_of_adj hconn hp0 hw01 hw12).trans (by omega)
  refine ⟨hconn, ?_⟩
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  rw [← huv]
  have htri := hconn.dist_triangle (u := u) (v := .sharedW2) (w := v)
  have h1 := hd_w2 u
  have h2 := hd_w2 v
  rw [SimpleGraph.dist_comm] at h2
  omega

/-- Potential proving `dist (copy j (b 0)) v ≥ 6` for every `v` outside copy `j` (including
`sharedW2`, all other copies `j' ≠ j`, and all `pad p`!). -/
private def phiOutsideCopy {k r ℓ : ℕ} (j : Fin k) : GkxyVert k r ℓ → ℕ
  | .copy j' v =>
      if j' = j then
        match v with
        | .b _ => 6
        | .cB => 6
        | .cBbar => 5
        | .fB _ => 5
        | .tB _ => 5
        | .cAbar => 4
        | .fA _ => 4
        | .tA _ => 4
        | .cA => 4
        | .a _ => 3
        | .w0 => 2
        | .w1 => 1
      else 0
  | .sharedW2 => 0
  | .pad _ => if j.val = 0 then 3 else 0

private def phiOutsideGxy {ℓ : ℕ} : GxyVert ℓ → ℕ
  | .b _ | .cB => 6
  | .cBbar | .fB _ | .tB _ => 5
  | .cAbar | .fA _ | .tA _ | .cA => 4
  | .a _ => 3
  | .w0 => 2
  | .w1 => 1
  | .w2 => 0

private theorem phiOutsideGxy_lip {ℓ : ℕ} (x y : BitString ℓ) (u v : GxyVert ℓ)
    (h : (abboudGraph x y).Adj u v) :
    phiOutsideGxy u ≤ phiOutsideGxy v + 1 ∧ phiOutsideGxy v ≤ phiOutsideGxy u + 1 :=
  lipschitz_of_gxyDirAdj phiOutsideGxy (fun u v h => by
    unfold gxyDirAdj at h; split at h <;> simp_all [phiOutsideGxy]) u v h

private theorem lipschitz_of_gkxyDirAdj {k r ℓ : ℕ} {x y : BitString ℓ}
    (φ : GkxyVert k r ℓ → ℕ)
    (hcopy : ∀ (j : Fin k) (v₁ v₂ : GxyCopyVert ℓ), (abboudGraph x y).Adj v₁.toGxy v₂.toGxy →
      φ (.copy j v₁) ≤ φ (.copy j v₂) + 1 ∧ φ (.copy j v₂) ≤ φ (.copy j v₁) + 1)
    (hw1 : ∀ j : Fin k, φ (.copy j .w1) ≤ φ .sharedW2 + 1 ∧ φ .sharedW2 ≤ φ (.copy j .w1) + 1)
    (hpad : ∀ (p : Fin r) (j : Fin k), j.val = 0 →
      φ (.pad p) ≤ φ (.copy j .w0) + 1 ∧ φ (.copy j .w0) ≤ φ (.pad p) + 1)
    (u v : GkxyVert k r ℓ) (h : (gkxyGraph (k := k) (r := r) x y).Adj u v) :
    φ u ≤ φ v + 1 ∧ φ v ≤ φ u + 1 := by
  have hdir : ∀ a b : GkxyVert k r ℓ, gkxyDirAdj x y a b = true →
      φ a ≤ φ b + 1 ∧ φ b ≤ φ a + 1 := by
    intro a b hab
    cases a with
    | sharedW2 => simp [gkxyDirAdj] at hab
    | pad p =>
      cases b with
      | sharedW2 | pad _ => simp [gkxyDirAdj] at hab
      | copy j v =>
        cases v <;> simp only [gkxyDirAdj, Bool.false_eq_true, decide_eq_true_eq] at hab
        exact hpad p j hab
    | copy j₁ v₁ =>
      cases b with
      | sharedW2 => cases v₁ <;> simp [gkxyDirAdj] at hab; exact hw1 j₁
      | pad _ => cases v₁ <;> simp [gkxyDirAdj] at hab
      | copy j₂ v₂ =>
        simp only [gkxyDirAdj] at hab
        split_ifs at hab with hj
        subst hj; exact hcopy j₁ v₁ v₂ (by simp [abboudGraph, hab])
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · exact hdir u v h1
  · exact (hdir v u h2).symm

private theorem phiOutsideCopy_lip {k r ℓ : ℕ} (j : Fin k) (x y : BitString ℓ)
    (u v : GkxyVert k r ℓ) (h : (gkxyGraph (k := k) (r := r) x y).Adj u v) :
    phiOutsideCopy j u ≤ phiOutsideCopy j v + 1 ∧
      phiOutsideCopy j v ≤ phiOutsideCopy j u + 1 :=
  lipschitz_of_gkxyDirAdj (phiOutsideCopy j)
    (fun j₁ v₁ v₂ hadj => by
      have h1 : ∀ w : GxyCopyVert ℓ,
          phiOutsideCopy (r := r) j (.copy j₁ w) = if j₁ = j then phiOutsideGxy w.toGxy else 0 :=
        fun w => by cases w <;> rfl
      rw [h1 v₁, h1 v₂]
      split_ifs
      · exact phiOutsideGxy_lip x y v₁.toGxy v₂.toGxy hadj
      · omega)
    (fun j₁ => by simp only [phiOutsideCopy]; split_ifs <;> omega)
    (fun p j₁ hj₁ => by
      simp only [phiOutsideCopy]
      split_ifs with h1 h2 h3
      · omega
      · exact absurd (Fin.ext (by omega)) h2
      · subst h3; omega
      · omega) u v h

/-- Potential from `sharedW2` on `GkxyVert k r ℓ` (`0` at `sharedW2`, `1` at `w1`, `2` at `w0`,
`3` at `a` and `pad`, `4` at everything else). -/
private def phiGkxyW2 {k r ℓ : ℕ} : GkxyVert k r ℓ → ℕ
  | .sharedW2 => 0
  | .copy _ .w1 => 1
  | .copy _ .w0 => 2
  | .copy _ (.a _) => 3
  | .pad _ => 3
  | .copy _ _ => 4

private theorem phiGkxyW2_lip {k r ℓ : ℕ} (x y : BitString ℓ)
    (u v : GkxyVert k r ℓ) (h : (gkxyGraph (k := k) (r := r) x y).Adj u v) :
    phiGkxyW2 u ≤ phiGkxyW2 v + 1 ∧ phiGkxyW2 v ≤ phiGkxyW2 u + 1 :=
  lipschitz_of_gkxyDirAdj phiGkxyW2
    (fun j₁ v₁ v₂ hadj => by
      have h1 : ∀ w : GxyCopyVert ℓ, phiGkxyW2 (r := r) (.copy j₁ w) = phiW2 w.toGxy :=
        fun w => by cases w <;> rfl
      rw [h1 v₁, h1 v₂]
      exact phiW2_lip x y v₁.toGxy v₂.toGxy hadj)
    (fun _ => by simp [phiGkxyW2])
    (fun _ _ _ => by simp [phiGkxyW2]) u v h

/-- Potential on `GkxyVert k r ℓ` proving `dist (copy j (b i)) v ≥ 4` for ALL `v` whenever
`v` is NOT inside copy `j`, OR `v = copy j (a i)` with `¬(x i = true ∧ y i = true)`! -/
private def phiGkxyBiX {k r ℓ : ℕ} (j : Fin k) (i : Fin ℓ) : GkxyVert k r ℓ → ℕ
  | .copy j' v => if j' = j then phiBiOfXFalse i v.toGxy else 3
  | .sharedW2 => 3
  | .pad _ => if j.val = 0 then 2 else 3

private theorem phiGkxyBiX_lip {k r ℓ : ℕ} (j : Fin k) {x y : BitString ℓ} {i : Fin ℓ}
    (hx : x i = false) (u v : GkxyVert k r ℓ) (h : (gkxyGraph (k := k) (r := r) x y).Adj u v) :
    phiGkxyBiX j i u ≤ phiGkxyBiX j i v + 1 ∧ phiGkxyBiX j i v ≤ phiGkxyBiX j i u + 1 :=
  lipschitz_of_gkxyDirAdj (phiGkxyBiX j i)
    (fun j₁ v₁ v₂ hadj => by
      simp only [phiGkxyBiX]
      split_ifs
      · exact phiBiOfXFalse_lip hx v₁.toGxy v₂.toGxy hadj
      · omega)
    (fun _ => by simp only [phiGkxyBiX, GxyCopyVert.toGxy, phiBiOfXFalse]; split_ifs <;> omega)
    (fun _ j₁ hj₁ => by
      simp only [phiGkxyBiX, GxyCopyVert.toGxy, phiBiOfXFalse]
      split_ifs with h1 h2 h3
      · omega
      · exact absurd (Fin.ext (by omega)) h2
      · subst h3; omega
      · omega) u v h

private def phiGkxyBiY {k r ℓ : ℕ} (j : Fin k) (i : Fin ℓ) : GkxyVert k r ℓ → ℕ
  | .copy j' v => if j' = j then phiBiOfYFalse i v.toGxy else 3
  | .sharedW2 => 3
  | .pad _ => 3

private theorem phiGkxyBiY_lip {k r ℓ : ℕ} (j : Fin k) {x y : BitString ℓ} {i : Fin ℓ}
    (hy : y i = false) (u v : GkxyVert k r ℓ) (h : (gkxyGraph (k := k) (r := r) x y).Adj u v) :
    phiGkxyBiY j i u ≤ phiGkxyBiY j i v + 1 ∧ phiGkxyBiY j i v ≤ phiGkxyBiY j i u + 1 :=
  lipschitz_of_gkxyDirAdj (phiGkxyBiY j i)
    (fun j₁ v₁ v₂ hadj => by
      simp only [phiGkxyBiY]
      split_ifs
      · exact phiBiOfYFalse_lip hy v₁.toGxy v₂.toGxy hadj
      · omega)
    (fun _ => by simp only [phiGkxyBiY, GxyCopyVert.toGxy, phiBiOfYFalse]; split_ifs <;> omega)
    (fun _ _ _ => by simp only [phiGkxyBiY, GxyCopyVert.toGxy, phiBiOfYFalse]; split_ifs <;> omega)
    u v h

/-- Upper bound on `optRadius (gkxyGraph x y).dist k`: at most `4` always, and at most `3`
whenever `disjointness x y = false`. -/
theorem optRadius_gkxy_le {k r ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ) (x y : BitString ℓ) :
    optRadius (gkxyGraph (k := k) (r := r) x y).dist k ≤ (4 : WithTop ℕ) ∧
    (disjointness x y = false →
      optRadius (gkxyGraph (k := k) (r := r) x y).dist k ≤ (3 : WithTop ℕ)) := by
  let G := gkxyGraph (k := k) (r := r) x y
  have hconn := (gkxyGraph_connected_and_diam (r := r) hk hℓ x y).1
  have hcov : ∀ i : Fin ℓ, ∀ R : ℕ,
      eccentricity (abboudGraph x y) (.a i) ≤ R → 2 ≤ R →
      optRadius G.dist k ≤ (R : WithTop ℕ) := by
    intro i R hR hR2
    let S : Finset (GkxyVert k r ℓ) := Finset.univ.image fun j : Fin k => .copy j (.a i)
    have hScard : S.card ≤ k := Finset.card_image_le.trans (by simp)
    refine optRadius_le_iff.mpr ⟨S, hScard, radius_le_coe_iff.mpr fun u => ?_⟩
    cases u with
    | sharedW2 =>
      refine ⟨.copy ⟨0, hk⟩ (.a i), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      have h1 := dist_embedCopy_le (r := r) hℓ ⟨0, hk⟩ x y .w2 (.a i)
      have h2 : (abboudGraph x y).dist .w2 (.a i) ≤ R := by
        rw [SimpleGraph.dist_comm]
        exact (dist_le_eccentricity (abboudGraph x y) (abboudGraph_connected hℓ x y)
          (.a i) .w2).trans hR
      exact h1.trans h2
    | copy j v =>
      refine ⟨.copy j (.a i), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      have hcopy : embedCopy (r := r) j v.toGxy = .copy j v := by cases v <;> rfl
      have h1 := dist_embedCopy_le (r := r) hℓ j x y v.toGxy (.a i)
      rw [hcopy] at h1
      have h2 : (abboudGraph x y).dist v.toGxy (.a i) ≤ R := by
        rw [SimpleGraph.dist_comm]
        exact (dist_le_eccentricity (abboudGraph x y) (abboudGraph_connected hℓ x y)
          (.a i) v.toGxy).trans hR
      exact h1.trans h2
    | pad p =>
      refine ⟨.copy ⟨0, hk⟩ (.a i), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
      have hp0 : G.Adj (.pad p) (.copy ⟨0, hk⟩ .w0) := by simp [G, gkxyGraph, gkxyDirAdj]
      have hw0a : G.Adj (.copy ⟨0, hk⟩ .w0) (.copy ⟨0, hk⟩ (.a i)) := by
        simp [G, gkxyGraph, gkxyDirAdj, GxyCopyVert.toGxy, gxyDirAdj]
      exact (dist_le_two_of_adj hconn hp0 hw0a).trans hR2
  constructor
  · exact hcov ⟨0, by omega⟩ 4 (abboudGraph_ecc_ai_le_four hℓ x y ⟨0, by omega⟩) (by omega)
  · intro hnd
    simp only [disjointness, decide_eq_false_iff_not, not_forall] at hnd
    rcases hnd with ⟨i₀, hi₀⟩
    have hx₀ : x i₀ = true := by cases hx : x i₀ <;> simp_all
    have hy₀ : y i₀ = true := by cases hy : y i₀ <;> simp_all
    exact hcov i₀ 3 (abboudGraph_ecc_ai_le_three_of_both hℓ hx₀ hy₀) (by omega)

/-- Copy membership predicate on `GkxyVert k r ℓ` (with `pad` leaves grouped with copy `0` and
`sharedW2` belonging to no copy, matching `main.tex:640`). -/
@[expose] def inCopy {k r ℓ : ℕ} (j : Fin k) : GkxyVert k r ℓ → Prop
  | .copy j' _ => j' = j
  | .pad _ => j.val = 0
  | .sharedW2 => False

/-- **Claim 2 (`cliam:lb:1in:each:copy`, `main.tex:634–644`)**:
In any `α`-approximate `k`-center solution `S` of `G^k_{x,y}` with `α < 3 / 2`, `sharedW2 ∉ S` and
every copy `j : Fin k` contains exactly one center from `S`. (For `r = 0`, `inCopy j` is literally
the set of vertices `{copy j v | v : GxyCopyVert ℓ}`.) -/
theorem claim_lb_one_in_each_copy {k r ℓ : ℕ} {α : ℝ} (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ)
    (hα : α < 3 / 2) (x y : BitString ℓ) {S : Finset (GkxyVert k r ℓ)}
    (hsol : IsKCenterSolution (graphDistReal (gkxyGraph (k := k) (r := r) x y)) k 1 α S) :
    .sharedW2 ∉ S ∧ ∀ j : Fin k, ∃! c ∈ S, inCopy j c := by
  classical
  let G := gkxyGraph (k := k) (r := r) x y
  have hconn := (gkxyGraph_connected_and_diam (r := r) hk hℓ x y).1
  have hScard : S.card ≤ k := by
    have h1 : (S.card : ℝ) ≤ 1 * (k : ℝ) := hsol.card_le
    rw [one_mul] at h1
    exact_mod_cast h1
  rcases hsol.exists_radius with ⟨rad, hrad_eq, hrad_bd⟩
  have hopt_lt : optRadius G.dist k < ⊤ := optRadius_lt_top (by omega)
  let rOptNat := (optRadius G.dist k).untop hopt_lt.ne
  have hrOpt_eq : optRadius (graphDistReal G) k = ((rOptNat : ℝ) : WithTop ℝ) := by
    rw [optRadius_graphDistReal, ← WithTop.coe_untop _ hopt_lt.ne]; rfl
  have hrad_le_alpha : rad ≤ α * (rOptNat : ℝ) := hrad_bd (rOptNat : ℝ) hrOpt_eq
  have hrOpt_le4 : rOptNat ≤ 4 := by
    have hle := (optRadius_gkxy_le (r := r) hk hℓ x y).1
    rw [← WithTop.coe_untop _ hopt_lt.ne] at hle
    exact WithTop.coe_le_coe.mp hle
  have hrad_lt6 : rad < 6 := by
    have h4 : (rOptNat : ℝ) ≤ 4 := by exact_mod_cast hrOpt_le4
    by_cases hr0 : rOptNat = 0
    · rw [hr0, Nat.cast_zero, mul_zero] at hrad_le_alpha; linarith
    · have hrpos : (0 : ℝ) < rOptNat := by exact_mod_cast Nat.pos_of_ne_zero hr0
      have : α * (rOptNat : ℝ) < (3 / 2) * (rOptNat : ℝ) := mul_lt_mul_of_pos_right hα hrpos
      linarith
  -- Step 1: Every copy `j` contains AT LEAST ONE center in `S` (not `pad` and not `sharedW2`!
  -- Wait: for `pad`, `phiOutsideCopy ⟨0, hk⟩ (pad p) = 3`, so `dist (b 0) (pad p) ≥ 3`! Wait: for
  -- `r > 0` and `j = 0`, `inCopy 0 (pad p)` is `True`! For `j ≠ 0`, `phiOutsideCopy j (pad p) = 0`,
  -- so `dist (copy j (b 0)) (pad p) ≥ 6`! And for `u ∉ inCopy j` (including `sharedW2`, other
  -- copies `j' ≠ j`, and `pad p` when `j ≠ 0`), `phiOutsideCopy j u = 0`, so
  -- `dist (copy j (b 0)) u ≥ 6`!).
  have hex_in_copy : ∀ j : Fin k, ∃ c ∈ S, inCopy j c := by
    intro j
    have hle := centerDist_le_radius (d := graphDistReal G) (S := S) (.copy j (.b ⟨0, by omega⟩))
    rw [hrad_eq] at hle
    obtain ⟨c, hcS, hcd⟩ := centerDist_le_coe_iff.mp hle
    refine ⟨c, hcS, ?_⟩
    by_contra hnot
    have hphi0 : phiOutsideCopy j c = 0 := by
      cases c with
      | sharedW2 => rfl
      | copy j' v' =>
        simp only [inCopy] at hnot
        simp [phiOutsideCopy, hnot]
      | pad p =>
        simp only [inCopy] at hnot
        simp [phiOutsideCopy, hnot]
    have hge6 : 6 ≤ G.dist (.copy j (.b ⟨0, by omega⟩)) c := by
      have hlip := (dist_ge_of_lipschitz hconn (phiOutsideCopy j) (phiOutsideCopy_lip j x y)
        c (.copy j (.b ⟨0, by omega⟩))).1
      rw [hphi0, SimpleGraph.dist_comm] at hlip
      simpa [phiOutsideCopy] using hlip
    have hge6r : (6 : ℝ) ≤ graphDistReal G (.copy j (.b ⟨0, by omega⟩)) c := by
      rw [graphDistReal_eq_cast]; exact_mod_cast hge6
    linarith
  -- Step 2: The sets `S_j = S.filter (inCopy j)` are pairwise disjoint and nonempty, with `k` of
  -- them inside `S` of cardinality `≤ k`, so EVERY `S_j` has cardinality `1` and their union is
  -- all of `S` (hence `sharedW2 ∉ S`)!
  let Sj : Fin k → Finset (GkxyVert k r ℓ) := fun j => S.filter fun c => inCopy j c
  have hSj_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) Sj := by
    intro j₁ _ j₂ _ hne
    change Disjoint (Sj j₁) (Sj j₂)
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    have h1 := (Finset.mem_filter.mp hc1).2
    have h2 := (Finset.mem_filter.mp hc2).2
    cases c with
    | sharedW2 => exact h1
    | copy j' _ => exact hne (h1.symm.trans h2)
    | pad _ => exact hne (Fin.ext (h1.trans h2.symm))
  have hSj_ge1 : ∀ j : Fin k, 1 ≤ (Sj j).card := fun j =>
    Finset.card_pos.mpr (by
      obtain ⟨c, hcS, hcj⟩ := hex_in_copy j
      exact ⟨c, Finset.mem_filter.mpr ⟨hcS, hcj⟩⟩)
  have hsum_le : ∑ j : Fin k, (Sj j).card ≤ S.card := by
    rw [← Finset.card_biUnion hSj_disj]
    refine Finset.card_le_card fun c hc => ?_
    rcases Finset.mem_biUnion.mp hc with ⟨j, _, hcj⟩
    exact (Finset.mem_filter.mp hcj).1
  have hsum_ge : k ≤ ∑ j : Fin k, (Sj j).card := by
    calc k = ∑ _j : Fin k, 1 := by simp
      _ ≤ ∑ j : Fin k, (Sj j).card := Finset.sum_le_sum fun j _ => hSj_ge1 j
  have hSj_eq1 : ∀ j : Fin k, (Sj j).card = 1 := by
    intro j
    by_contra hne1
    have hge2 : 2 ≤ (Sj j).card := by have := hSj_ge1 j; omega
    have hsum_gt : k < ∑ j' : Fin k, (Sj j').card := by
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin k)) (fun j' => (Sj j').card)
        (Finset.mem_univ j)
      have herase : k - 1 ≤ ∑ j' ∈ Finset.univ.erase j, (Sj j').card := by
        calc k - 1 = ∑ _j' ∈ Finset.univ.erase j, 1 := by simp
          _ ≤ ∑ j' ∈ Finset.univ.erase j, (Sj j').card :=
              Finset.sum_le_sum fun j' _ => hSj_ge1 j'
      omega
    omega
  have hunion_eq : (Finset.univ.biUnion Sj) = S := by
    refine Finset.eq_of_subset_of_card_le (fun c hc => ?_) ?_
    · rcases Finset.mem_biUnion.mp hc with ⟨j, _, hcj⟩
      exact (Finset.mem_filter.mp hcj).1
    · rw [Finset.card_biUnion hSj_disj]
      omega
  refine ⟨?_, fun j => ?_⟩
  · intro hw2
    rw [← hunion_eq] at hw2
    rcases Finset.mem_biUnion.mp hw2 with ⟨j, _, hcj⟩
    exact (Finset.mem_filter.mp hcj).2
  · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hSj_eq1 j)
    refine ⟨c, ?_, fun c' hc' => ?_⟩
    · have hmem : c ∈ Sj j := hc ▸ Finset.mem_singleton_self c
      exact Finset.mem_filter.mp hmem
    · have hmem : c' ∈ Sj j := Finset.mem_filter.mpr hc'
      rw [hc, Finset.mem_singleton] at hmem
      exact hmem

/-- **Post-simulation correctness lemma for Theorems 3 and 4 (`main.tex:601–613, 661–667`)**:
If `S` is an `α`-approximate `k`-center solution of `G^k_{x,y}` with `α < 4 / 3`, and NO vertex
`.copy j (.a i) ∈ S` satisfies `x i = true ∧ y i = true`, then `disjointness x y = true`. -/
theorem gkxy_disjoint_of_no_common_a {k r ℓ : ℕ} {α : ℝ} (hk : 1 ≤ k) (hℓ : 2 ≤ ℓ)
    (hα : α < 4 / 3) (x y : BitString ℓ) {S : Finset (GkxyVert k r ℓ)}
    (hsol : IsKCenterSolution (graphDistReal (gkxyGraph (k := k) (r := r) x y)) k 1 α S)
    (hno : ∀ (j : Fin k) (i : Fin ℓ), .copy j (.a i) ∈ S → ¬(x i = true ∧ y i = true)) :
    disjointness x y = true := by
  classical
  let G := gkxyGraph (k := k) (r := r) x y
  have hconn := (gkxyGraph_connected_and_diam (r := r) hk hℓ x y).1
  obtain ⟨hw2_not, hone⟩ := claim_lb_one_in_each_copy hk hℓ (by linarith) x y hsol
  -- Show `radius G.dist S ≥ 4` by exhibiting a vertex `u` with `∀ c ∈ S, 4 ≤ G.dist u c`!
  have hrad_ge4 : ∃ u : GkxyVert k r ℓ, ∀ c ∈ S, 4 ≤ G.dist u c := by
    by_cases hA : ∃ (j : Fin k) (i : Fin ℓ), .copy j (.a i) ∈ S
    · -- Case 1: some copy `j` has center `a i` (with `¬(x i ∧ y i)`), so `b i` in copy `j` has
      -- distance `≥ 4` to EVERY center in `S`!
      obtain ⟨j, i, hmem⟩ := hA
      have hnot := hno j i hmem
      refine ⟨.copy j (.b i), fun c hcS => ?_⟩
      by_cases hinc : inCopy j c
      · have hceq : c = .copy j (.a i) :=
          (hone j).unique ⟨hcS, hinc⟩ ⟨hmem, rfl⟩
        subst hceq
        cases hx : x i with
        | false =>
          have hge := (dist_ge_of_lipschitz hconn (phiGkxyBiX j i) (phiGkxyBiX_lip j hx)
            (.copy j (.a i)) (.copy j (.b i))).1
          rw [SimpleGraph.dist_comm] at hge
          simpa [phiGkxyBiX, GxyCopyVert.toGxy, phiBiOfXFalse] using hge
        | true =>
          have hy : y i = false := by
            cases hy' : y i
            · rfl
            · exact absurd ⟨hx, hy'⟩ hnot
          have hge := (dist_ge_of_lipschitz hconn (phiGkxyBiY j i) (phiGkxyBiY_lip j hy)
            (.copy j (.b i)) (.copy j (.a i))).1
          simpa [phiGkxyBiY, GxyCopyVert.toGxy, phiBiOfYFalse] using hge
      · have hphi0 : phiOutsideCopy j c = 0 := by
          cases c with
          | sharedW2 => rfl
          | copy j' _ => simp only [inCopy] at hinc; simp [phiOutsideCopy, hinc]
          | pad _ => simp only [inCopy] at hinc; simp [phiOutsideCopy, hinc]
        have hge6 := (dist_ge_of_lipschitz hconn (phiOutsideCopy j) (phiOutsideCopy_lip j x y)
          c (.copy j (.b i))).1
        rw [hphi0, SimpleGraph.dist_comm] at hge6
        have : 6 ≤ G.dist (.copy j (.b i)) c := by simpa [phiOutsideCopy] using hge6
        omega
    · by_cases hW : ∃ j : Fin k, .copy j .w0 ∈ S ∨ .copy j .w1 ∈ S ∨
          (j.val = 0 ∧ ∃ p : Fin r, .pad p ∈ S)
      · -- Case 2: some copy `j` has center in `{w0, w1} ∪ pad`, so `cB` in copy `j` has distance
        -- `≥ 4` to EVERY center in `S` via `phiCBj` (`cB ↦ 0, b/cBbar ↦ 1, fB/tB/cAbar ↦ 2,
        -- fA/tA/cA/a ↦ 3, w0 ↦ 4, pad/w1 ↦ 5, w2/other copies ↦ 6`).
        obtain ⟨j, hj⟩ := hW
        let phiCBj : GkxyVert k r ℓ → ℕ := fun u =>
          match u with
          | .copy j' v => if j' = j then phiCB v.toGxy else 6
          | .sharedW2 => 6
          | .pad _ => if j.val = 0 then 5 else 6
        have hphiCBj_lip : ∀ u v, G.Adj u v →
            phiCBj u ≤ phiCBj v + 1 ∧ phiCBj v ≤ phiCBj u + 1 := by
          intro u v huv
          cases u with
          | sharedW2 =>
            cases v with
            | sharedW2 | pad _ => simp [G, gkxyGraph, gkxyDirAdj] at huv
            | copy _ v₂ =>
              cases v₂ <;> simp [G, gkxyGraph, gkxyDirAdj] at huv
              simp only [phiCBj, GxyCopyVert.toGxy, phiCB]; split_ifs <;> omega
          | pad _ =>
            cases v with
            | sharedW2 | pad _ => simp [G, gkxyGraph, gkxyDirAdj] at huv
            | copy j₂ v₂ =>
              cases v₂ <;> simp [G, gkxyGraph, gkxyDirAdj] at huv
              simp only [phiCBj, GxyCopyVert.toGxy, phiCB]
              split_ifs with h1 h2 h3
              · omega
              · exact absurd (Fin.ext (by omega)) h2
              · subst h3; omega
              · omega
          | copy j₁ v₁ =>
            cases v with
            | sharedW2 =>
              cases v₁ <;> simp [G, gkxyGraph, gkxyDirAdj] at huv
              simp only [phiCBj, GxyCopyVert.toGxy, phiCB]; split_ifs <;> omega
            | pad _ =>
              cases v₁ <;> simp [G, gkxyGraph, gkxyDirAdj] at huv
              simp only [phiCBj, GxyCopyVert.toGxy, phiCB]
              split_ifs with h1 h2 h3
              · omega
              · subst h1; omega
              · exact absurd (Fin.ext (by omega)) h1
              · omega
            | copy j₂ v₂ =>
              simp only [G, gkxyGraph, gkxyDirAdj] at huv
              by_cases hjeq : j₁ = j₂
              · subst hjeq
                simp only [↓reduceIte] at huv
                simp only [phiCBj]
                split_ifs
                · exact phiCB_lip x y v₁.toGxy v₂.toGxy huv
                · omega
              · simp [hjeq, Ne.symm hjeq] at huv
        refine ⟨.copy j .cB, fun c hcS => ?_⟩
        have hge := (dist_ge_of_lipschitz hconn phiCBj hphiCBj_lip (.copy j .cB) c).1
        have hcb0 : phiCBj (.copy j .cB) = 0 := by simp [phiCBj, GxyCopyVert.toGxy, phiCB]
        rw [hcb0, Nat.sub_zero] at hge
        have hphi_ge4 : 4 ≤ phiCBj c := by
          by_cases hinc : inCopy j c
          · rcases hj with hw0 | hw1 | ⟨hj0, p, hp⟩
            · have hceq : c = .copy j .w0 := (hone j).unique ⟨hcS, hinc⟩ ⟨hw0, rfl⟩
              subst hceq; simp [phiCBj, GxyCopyVert.toGxy, phiCB]
            · have hceq : c = .copy j .w1 := (hone j).unique ⟨hcS, hinc⟩ ⟨hw1, rfl⟩
              subst hceq; simp [phiCBj, GxyCopyVert.toGxy, phiCB]
            · have hceq : c = .pad p := (hone j).unique ⟨hcS, hinc⟩ ⟨hp, hj0⟩
              subst hceq; simp [phiCBj, hj0]
          · cases c with
            | sharedW2 => simp [phiCBj]
            | copy j' _ => simp only [inCopy] at hinc; simp [phiCBj, hinc]
            | pad _ => simp only [inCopy] at hinc; simp [phiCBj, hinc]
        exact hphi_ge4.trans hge
      · -- Case 3: NO center in `S` lies in `A ∪ {w0, w1, w2} ∪ pad`, so `sharedW2` has distance
        -- `≥ 4` to EVERY center in `S` via `phiGkxyW2`!
        refine ⟨.sharedW2, fun c hcS => ?_⟩
        have hge := (dist_ge_of_lipschitz hconn phiGkxyW2 (phiGkxyW2_lip x y) .sharedW2 c).1
        have hphi4 : phiGkxyW2 c = 4 := by
          cases c with
          | sharedW2 => exact absurd hcS hw2_not
          | pad p => exact absurd ⟨⟨0, hk⟩, Or.inr (Or.inr ⟨rfl, p, hcS⟩)⟩ hW
          | copy j v =>
            cases v with
            | a i => exact absurd ⟨j, i, hcS⟩ hA
            | w0 => exact absurd ⟨j, Or.inl hcS⟩ hW
            | w1 => exact absurd ⟨j, Or.inr (Or.inl hcS)⟩ hW
            | _ => rfl
        rw [hphi4] at hge
        simpa [phiGkxyW2] using hge
  -- Now contradict `disjointness x y = false` using `optRadius G.dist k ≤ 3` and `α < 4 / 3`!
  by_contra hnd
  have hfalse : disjointness x y = false := Bool.eq_false_iff.mpr hnd
  obtain ⟨u, hu⟩ := hrad_ge4
  rcases hsol.exists_radius with ⟨rad, hrad_eq, hrad_bd⟩
  have hopt_lt : optRadius G.dist k < ⊤ := optRadius_lt_top (by omega)
  let rOptNat := (optRadius G.dist k).untop hopt_lt.ne
  have hrOpt_eq : optRadius (graphDistReal G) k = ((rOptNat : ℝ) : WithTop ℝ) := by
    rw [optRadius_graphDistReal, ← WithTop.coe_untop _ hopt_lt.ne]; rfl
  have hrOpt_le3 : rOptNat ≤ 3 := by
    have hle := (optRadius_gkxy_le (r := r) hk hℓ x y).2 hfalse
    rw [← WithTop.coe_untop _ hopt_lt.ne] at hle
    exact WithTop.coe_le_coe.mp hle
  have hle_rad := centerDist_le_radius (d := graphDistReal G) (S := S) u
  rw [hrad_eq] at hle_rad
  obtain ⟨c, hcS, huc⟩ := centerDist_le_coe_iff.mp hle_rad
  have h4le : (4 : ℝ) ≤ graphDistReal G u c := by
    rw [graphDistReal_eq_cast]; exact_mod_cast hu c hcS
  have hrad_le : rad ≤ α * (rOptNat : ℝ) := hrad_bd (rOptNat : ℝ) hrOpt_eq
  have h3 : (rOptNat : ℝ) ≤ 3 := by exact_mod_cast hrOpt_le3
  by_cases hr0 : rOptNat = 0
  · rw [hr0, Nat.cast_zero, mul_zero] at hrad_le; linarith
  · have hrpos : (0 : ℝ) < rOptNat := by exact_mod_cast Nat.pos_of_ne_zero hr0
    have : α * (rOptNat : ℝ) < (4 / 3) * (rOptNat : ℝ) := mul_lt_mul_of_pos_right hα hrpos
    linarith

private theorem gkxyDirAdj_eq_of_alice_ep {k r ℓ : ℕ} (x y₁ y₂ : BitString ℓ)
    (u v : GkxyVert k r ℓ) (hA : gkxyIsAlice u = true ∨ gkxyIsAlice v = true) :
    gkxyDirAdj x y₁ u v = gkxyDirAdj x y₂ u v := by
  cases u with
  | sharedW2 => cases v <;> rfl
  | pad _ => cases v with | sharedW2 | pad _ => rfl | copy _ v₂ => cases v₂ <;> rfl
  | copy j₁ v₁ =>
    cases v with
    | sharedW2 | pad _ => cases v₁ <;> rfl
    | copy j₂ v₂ =>
      simp only [gkxyDirAdj]; split_ifs
      · cases v₁ <;> cases v₂ <;> simp_all [gkxyIsAlice, GxyCopyVert.toGxy, gxyDirAdj]
      · rfl

private theorem gkxyDirAdj_eq_of_bob_ep {k r ℓ : ℕ} (x₁ x₂ y : BitString ℓ)
    (u v : GkxyVert k r ℓ) (hB : gkxyIsAlice u = false ∨ gkxyIsAlice v = false) :
    gkxyDirAdj x₁ y u v = gkxyDirAdj x₂ y u v := by
  cases u with
  | sharedW2 => cases v <;> rfl
  | pad _ => cases v with | sharedW2 | pad _ => rfl | copy _ v₂ => cases v₂ <;> rfl
  | copy j₁ v₁ =>
    cases v with
    | sharedW2 | pad _ => cases v₁ <;> rfl
    | copy j₂ v₂ =>
      simp only [gkxyDirAdj]; split_ifs
      · cases v₁ <;> cases v₂ <;> simp_all [gkxyIsAlice, GxyCopyVert.toGxy, gxyDirAdj]
      · rfl

/-- Adjacency of any vertex in Alice's set `V_A` depends only on Alice's input `x`. -/
theorem gkxyGraph_adj_eq_of_isAlice {k r ℓ : ℕ} (x y₁ y₂ : BitString ℓ)
    {u : GkxyVert k r ℓ} (hu : gkxyIsAlice u = true) (v : GkxyVert k r ℓ) :
    (gkxyGraph (k := k) (r := r) x y₁).Adj u v ↔
      (gkxyGraph (k := k) (r := r) x y₂).Adj u v := by
  simp only [gkxyGraph, gkxyDirAdj_eq_of_alice_ep x y₁ y₂ u v (Or.inl hu),
    gkxyDirAdj_eq_of_alice_ep x y₁ y₂ v u (Or.inr hu)]

/-- Adjacency of any vertex in Bob's set `V_B` depends only on Bob's input `y`. -/
theorem gkxyGraph_adj_eq_of_isBob {k r ℓ : ℕ} (x₁ x₂ y : BitString ℓ)
    {u : GkxyVert k r ℓ} (hu : gkxyIsAlice u = false) (v : GkxyVert k r ℓ) :
    (gkxyGraph (k := k) (r := r) x₁ y).Adj u v ↔
      (gkxyGraph (k := k) (r := r) x₂ y).Adj u v := by
  simp only [gkxyGraph, gkxyDirAdj_eq_of_bob_ep x₁ x₂ y u v (Or.inl hu),
    gkxyDirAdj_eq_of_bob_ep x₁ x₂ y v u (Or.inr hu)]

/-- Exact characterization of the cut edges between `V_A` and `V_B` in `G^k_{x,y}`. -/
theorem gkxyGraph_adj_cut_iff {k r ℓ : ℕ} (x y : BitString ℓ) {u v : GkxyVert k r ℓ}
    (hu : gkxyIsAlice u = true) (hv : gkxyIsAlice v = false) :
    (gkxyGraph (k := k) (r := r) x y).Adj u v ↔
      ∃ j : Fin k, (u = .copy j .cAbar ∧ v = .copy j .cBbar) ∨
        ∃ h : Fin (Nat.clog 2 ℓ),
          (u = .copy j (.fA h) ∧ v = .copy j (.tB h)) ∨
          (u = .copy j (.tA h) ∧ v = .copy j (.fB h)) := by
  constructor
  · intro hadj
    cases u with
    | sharedW2 =>
      cases v with
      | sharedW2 | pad _ => simp [gkxyIsAlice] at hv
      | copy j₂ v₂ => cases v₂ <;> simp [gkxyGraph, gkxyDirAdj] at hadj; simp [gkxyIsAlice] at hv
    | pad _ =>
      cases v with
      | sharedW2 | pad _ => simp [gkxyIsAlice] at hv
      | copy j₂ v₂ => cases v₂ <;> simp [gkxyGraph, gkxyDirAdj] at hadj; simp [gkxyIsAlice] at hv
    | copy j₁ v₁ =>
      cases v with
      | sharedW2 | pad _ => simp [gkxyIsAlice] at hv
      | copy j₂ v₂ =>
        simp only [gkxyGraph, gkxyDirAdj] at hadj
        by_cases hj : j₁ = j₂
        · subst hj; simp only [↓reduceIte] at hadj
          cases v₁ <;> simp only [gkxyIsAlice, Bool.false_eq_true] at hu <;>
            cases v₂ <;> simp only [gkxyIsAlice, Bool.true_eq_false] at hv <;>
            simp only [GxyCopyVert.toGxy, gxyDirAdj, Bool.or_false,
              Bool.false_eq_true, decide_eq_true_eq] at hadj
          · subst hadj; exact ⟨j₁, Or.inr ⟨_, Or.inl ⟨rfl, rfl⟩⟩⟩
          · subst hadj; exact ⟨j₁, Or.inr ⟨_, Or.inr ⟨rfl, rfl⟩⟩⟩
          · exact ⟨j₁, Or.inl ⟨rfl, rfl⟩⟩
        · simp [hj, Ne.symm hj] at hadj
  · rintro ⟨j, ⟨rfl, rfl⟩ | ⟨h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩⟩ <;>
      simp [gkxyGraph, gkxyDirAdj, GxyCopyVert.toGxy, gxyDirAdj]

end GkxyGraph

end Papers.arxiv_2407_18031
