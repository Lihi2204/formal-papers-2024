module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Reiher, Vojtěch Rödl, Mathias
   Schacht, "Ramsey-type problems for generalised Sidon sets", arXiv:2409.04809,
   https://arxiv.org/abs/2409.04809, DOI: https://doi.org/10.1090/proc/17675. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

/-!
# Ordered Generalized Theta Graphs $\Theta_{k,\ell}$

Formalization of the ordered generalized theta graph $\Theta_{k,\ell}$ and its structural
properties used in Section 2 of Reiher–Rödl–Schacht (`arXiv:2409.04809`):

1. **Vertex type, linear order, and `Fin` model**: `ThetaVert`, `ThetaVert.rank`,
   `thetaVertEquivFin`, `card_thetaVert`, and the ascending branch parametrization
   `thetaPathVertex`.
2. **Graph definition and edge count**: `thetaGraph`, `thetaPathEdge`, `thetaPathEdges`,
   `thetaGraphFin`, `thetaGraphIsoFin`, and `card_edgeFinset_thetaGraph`.
3. **Complete cycle classification**: every cycle passes through `start` and `finish`, has
   length `2 * k`, is chordless, and equals the union of two distinct branches; conversely,
   any two distinct branches form such a cycle.
4. **Connectivity and chord short cycles**: deleting any vertex or any two adjacent vertices
   leaves a connected graph, and any chord of a copy of $\Theta_{k,\ell}$ closes a cycle of
   length at most `k + 1`.

## Main declarations

* `ThetaVert`, `ThetaVert.rank`, `thetaVertEquivFin`, `card_thetaVert`, `thetaPathVertex`,
  `strictMono_thetaPathVertex`, `thetaGraph`, `thetaPathEdge`, `thetaPathEdges`,
  `thetaGraphFin`, `thetaGraphIsoFin`, `card_edgeFinset_thetaGraph`.
* `thetaGraph_cycle_mem_start_finish`, `thetaGraph_cycle_length`, `thetaGraph_cycle_paths`,
  `thetaGraph_cycle_isChordless`, `thetaGraph_exists_cycle_of_ne`.
* `connected_induce_compl_singleton_thetaGraph`, `connected_induce_compl_pair_of_adj_thetaGraph`,
  `exists_path_length_le_of_not_adj_thetaGraph`,
  `exists_cycle_length_le_add_one_of_chord_thetaGraph`.

## Source correspondence

Source preprint: `arXiv:2409.04809` (`main.tex`).
* Section 2 (Local Ramsey theory, `\label{fig:theta}` and proof of `\label{prop:21}`):
  all declarations in this module.
-/

public section

namespace Papers.arxiv_2409_04809

open Finset SimpleGraph

/-- Vertex type of the ordered generalized theta graph $\Theta_{k,\ell}$ consisting of
endpoints `start`, `finish`, and `l` internal branches of `k - 1` vertices each. -/
inductive ThetaVert (k l : ℕ) where
  /-- Initial (minimum) endpoint $a_0$. -/
  | start
  /-- The `i`-th internal vertex on the `j`-th ascending path ($a_{i+1}^{(j)}$). -/
  | mid (j : Fin l) (i : Fin (k - 1))
  /-- Terminal (maximum) endpoint $a_k$. -/
  | finish
  deriving DecidableEq

/-- Canonical linear-order rank of a vertex of $\Theta_{k,\ell}$ in `{0, ..., (k - 1) * l + 1}`. -/
@[expose] def ThetaVert.rank (k l : ℕ) : ThetaVert k l → ℕ
  | .start => 0
  | .mid j i => 1 + j.val * (k - 1) + i.val
  | .finish => 1 + (k - 1) * l

@[simp] theorem ThetaVert.rank_start (k l : ℕ) :
    (ThetaVert.start : ThetaVert k l).rank k l = 0 := rfl

@[simp] theorem ThetaVert.rank_mid (k l : ℕ) (j : Fin l) (i : Fin (k - 1)) :
    (ThetaVert.mid j i : ThetaVert k l).rank k l = 1 + j.val * (k - 1) + i.val := rfl

@[simp] theorem ThetaVert.rank_finish (k l : ℕ) :
    (ThetaVert.finish : ThetaVert k l).rank k l = 1 + (k - 1) * l := rfl

private lemma mid_rank_lt_finish {k l : ℕ} (j : Fin l) (i : Fin (k - 1)) :
    j.val * (k - 1) + i.val < (k - 1) * l := by
  have h1 : j.val * (k - 1) + i.val < (j.val + 1) * (k - 1) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (j.val + 1) * (k - 1) ≤ l * (k - 1) := Nat.mul_le_mul_right _ j.isLt
  rw [Nat.mul_comm l (k - 1)] at h2; omega

/-- Every vertex of $\Theta_{k,\ell}$ has rank strictly less than `(k - 1) * l + 2`. -/
theorem ThetaVert.rank_lt (k l : ℕ) (v : ThetaVert k l) :
    v.rank k l < (k - 1) * l + 2 := by
  cases v with
  | start => simp [ThetaVert.rank]
  | mid j i => have := mid_rank_lt_finish j i; simp only [ThetaVert.rank]; omega
  | finish => simp only [ThetaVert.rank]; omega

/-- `ThetaVert.rank k l` is injective on `ThetaVert k l`. -/
theorem ThetaVert.rank_injective (k l : ℕ) : Function.Injective (ThetaVert.rank k l) := by
  intro u v huv
  cases u with
  | start =>
    cases v with
    | start => rfl
    | mid j i => simp only [ThetaVert.rank] at huv; omega
    | finish => simp only [ThetaVert.rank] at huv; omega
  | finish =>
    cases v with
    | start => simp only [ThetaVert.rank] at huv; omega
    | finish => rfl
    | mid j i => have := mid_rank_lt_finish j i; simp only [ThetaVert.rank] at huv; omega
  | mid j₁ i₁ =>
    cases v with
    | start => simp only [ThetaVert.rank] at huv; omega
    | finish => have := mid_rank_lt_finish j₁ i₁; simp only [ThetaVert.rank] at huv; omega
    | mid j₂ i₂ =>
      simp only [ThetaVert.rank] at huv
      have hj : j₁.val = j₂.val := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : (j₁.val + 1) * (k - 1) ≤ j₂.val * (k - 1) := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        · have h1 : (j₂.val + 1) * (k - 1) ≤ j₁.val * (k - 1) := Nat.mul_le_mul_right _ hgt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hi : i₁.val = i₂.val := by rw [hj] at huv; omega
      rw [Fin.ext hj, Fin.ext hi]

/-- Linear order on `ThetaVert k l` lifted from `ThetaVert.rank k l`. -/
scoped instance instLinearOrderThetaVert (k l : ℕ) : LinearOrder (ThetaVert k l) :=
  { LinearOrder.lift' (ThetaVert.rank k l) (ThetaVert.rank_injective k l) with
    toDecidableEq := inferInstance
    compare_eq_compareOfLessAndEq := fun a b ↦ by
      have h := (LinearOrder.lift' (ThetaVert.rank k l)
        (ThetaVert.rank_injective k l)).compare_eq_compareOfLessAndEq a b
      convert h }

/-- Ordering on `ThetaVert k l` agrees with `ThetaVert.rank k l`. -/
theorem ThetaVert.le_iff_rank {k l : ℕ} {u v : ThetaVert k l} :
    u ≤ v ↔ u.rank k l ≤ v.rank k l := Iff.rfl

/-- Strict ordering on `ThetaVert k l` agrees with `ThetaVert.rank k l`. -/
theorem ThetaVert.lt_iff_rank {k l : ℕ} {u v : ThetaVert k l} :
    u < v ↔ u.rank k l < v.rank k l := Iff.rfl

/-- Order isomorphism identifying `ThetaVert k l` with `Fin ((k - 1) * l + 2)`. -/
@[expose] def thetaVertEquivFin (k l : ℕ) : ThetaVert k l ≃o Fin ((k - 1) * l + 2) where
  toFun v := ⟨v.rank k l, v.rank_lt k l⟩
  invFun n :=
    if h0 : n.val = 0 then .start
    else if hf : n.val = 1 + (k - 1) * l then .finish
    else
      have hlt : n.val - 1 < (k - 1) * l := by omega
      have hkpos : 0 < k - 1 := by
        by_contra h
        have hk0 : k - 1 = 0 := by omega
        have hmul0 : (k - 1) * l = 0 := by simp [hk0]
        omega
      .mid ⟨(n.val - 1) / (k - 1), Nat.div_lt_of_lt_mul hlt⟩
        ⟨(n.val - 1) % (k - 1), Nat.mod_lt _ hkpos⟩
  left_inv v := by
    cases v with
    | start => simp [ThetaVert.rank]
    | finish =>
      dsimp only [ThetaVert.rank]
      split_ifs with h1 h2
      · omega
      · rfl
      · exact (h2 rfl).elim
    | mid j i =>
      have hpos : 0 < k - 1 := by have := i.isLt; omega
      have hlt := mid_rank_lt_finish j i
      dsimp only [ThetaVert.rank]
      split_ifs with h1 h2
      · omega
      · omega
      · have hsub : 1 + j.val * (k - 1) + i.val - 1 = i.val + (k - 1) * j.val := by
          rw [Nat.mul_comm]; omega
        congr 1
        · apply Fin.ext; dsimp only
          rw [hsub, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
        · apply Fin.ext; dsimp only
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  right_inv n := by
    apply Fin.ext; dsimp only
    split_ifs with h0 hf
    · simp [ThetaVert.rank, h0]
    · simp [ThetaVert.rank, hf]
    · simp only [ThetaVert.rank]
      have hdm := Nat.div_add_mod (n.val - 1) (k - 1); rw [Nat.mul_comm] at hdm; omega
  map_rel_iff' := Iff.rfl

/-- `Fintype` instance on `ThetaVert k l` transferred from `Fin ((k - 1) * l + 2)`. -/
scoped instance instFintypeThetaVert (k l : ℕ) : Fintype (ThetaVert k l) :=
  Fintype.ofEquiv (Fin ((k - 1) * l + 2)) (thetaVertEquivFin k l).symm.toEquiv

/-- The number of vertices of $\Theta_{k,\ell}$ is `(k - 1) * l + 2`. -/
theorem card_thetaVert (k l : ℕ) : Fintype.card (ThetaVert k l) = (k - 1) * l + 2 := by
  simpa using Fintype.card_congr (thetaVertEquivFin k l).toEquiv

/-- The `i`-th vertex along the `j`-th ascending path of length `k` in $\Theta_{k,\ell}$. -/
@[expose] def thetaPathVertex (k l : ℕ) (hk : 2 ≤ k) (j : Fin l) (i : Fin (k + 1)) :
    ThetaVert k l :=
  if h0 : i.val = 0 then .start
  else if hk' : i.val = k then .finish
  else .mid j ⟨i.val - 1, by omega⟩

@[simp]
theorem thetaPathVertex_zero {k l : ℕ} (hk : 2 ≤ k) (j : Fin l) :
    thetaPathVertex k l hk j 0 = .start := by simp [thetaPathVertex]

theorem thetaPathVertex_mk_zero {k l : ℕ} (hk : 2 ≤ k) (j : Fin l) (h : 0 < k + 1) :
    thetaPathVertex k l hk j ⟨0, h⟩ = .start := by simp [thetaPathVertex]

@[simp]
theorem thetaPathVertex_last {k l : ℕ} (hk : 2 ≤ k) (j : Fin l) :
    thetaPathVertex k l hk j (Fin.last k) = .finish := by
  have hk0 : k ≠ 0 := by omega
  simp [thetaPathVertex, hk0]

@[simp]
theorem thetaPathVertex_mk_last {k l : ℕ} (hk : 2 ≤ k) (j : Fin l) (h : k < k + 1) :
    thetaPathVertex k l hk j ⟨k, h⟩ = .finish := by
  have hk0 : k ≠ 0 := by omega
  simp [thetaPathVertex, hk0]

theorem thetaPathVertex_mid {k l : ℕ} (hk : 2 ≤ k) (j : Fin l) {i : Fin (k + 1)}
    (h0 : 0 < i.val) (h1 : i.val < k) :
    thetaPathVertex k l hk j i = .mid j ⟨i.val - 1, by omega⟩ := by
  have h0' : i.val ≠ 0 := by omega
  have h1' : i.val ≠ k := by omega
  simp [thetaPathVertex, h0', h1']

theorem thetaPathVertex_succ_mid {k l : ℕ} (hk : 2 ≤ k) (j : Fin l) (i : Fin (k - 1)) :
    thetaPathVertex k l hk j ⟨i.val + 1, by omega⟩ = .mid j i := by
  rw [thetaPathVertex_mid hk j (by simp) (by simp; omega)]
  rfl

/-- Every branch `thetaPathVertex k l hk j` is strictly monotone in the path index. -/
theorem strictMono_thetaPathVertex (k l : ℕ) (hk : 2 ≤ k) (j : Fin l) :
    StrictMono (thetaPathVertex k l hk j) := by
  intro a b hab
  have ha := a.isLt; have hb := b.isLt; have hab' : a.val < b.val := hab
  rw [ThetaVert.lt_iff_rank]; unfold thetaPathVertex
  split_ifs with ha0 hb0 hbk hbk' hak hak'
  all_goals simp only [ThetaVert.rank]
  all_goals try omega
  · have hlt := mid_rank_lt_finish j (⟨a.val - 1, by omega⟩ : Fin (k - 1))
    dsimp only at hlt; omega

/-- Every branch `thetaPathVertex k l hk j` is injective. -/
theorem thetaPathVertex_injective (k l : ℕ) (hk : 2 ≤ k) (j : Fin l) :
    Function.Injective (thetaPathVertex k l hk j) :=
  (strictMono_thetaPathVertex k l hk j).injective

/-- The ordered generalized theta graph $\Theta_{k,\ell}$ on `ThetaVert k l`, consisting of
`l` internally vertex-disjoint ascending paths of length `k` between `start` and `finish`. -/
@[expose] def thetaGraph (k l : ℕ) : SimpleGraph (ThetaVert k l) where
  Adj
    | .start, .mid _ i => i.val = 0
    | .mid _ i, .start => i.val = 0
    | .mid j₁ i₁, .mid j₂ i₂ => j₁ = j₂ ∧ (i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val)
    | .mid _ i, .finish => i.val + 1 = k - 1
    | .finish, .mid _ i => i.val + 1 = k - 1
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> dsimp only at h ⊢ <;> first | exact h | exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by cases u <;> dsimp only at h; omega⟩

/-- Decidable adjacency instance for `thetaGraph k l`. -/
scoped instance instDecidableRelThetaGraphAdj (k l : ℕ) :
    DecidableRel (thetaGraph k l).Adj :=
  fun u v ↦ by cases u <;> cases v <;> dsimp only [thetaGraph] <;> infer_instance

@[simp] theorem thetaGraph_adj_start_mid {k l : ℕ} {j : Fin l} {i : Fin (k - 1)} :
    (thetaGraph k l).Adj .start (.mid j i) ↔ i.val = 0 := Iff.rfl

@[simp] theorem thetaGraph_adj_mid_start {k l : ℕ} {j : Fin l} {i : Fin (k - 1)} :
    (thetaGraph k l).Adj (.mid j i) .start ↔ i.val = 0 := Iff.rfl

@[simp] theorem thetaGraph_adj_mid_finish {k l : ℕ} {j : Fin l} {i : Fin (k - 1)} :
    (thetaGraph k l).Adj (.mid j i) .finish ↔ i.val + 1 = k - 1 := Iff.rfl

@[simp] theorem thetaGraph_adj_finish_mid {k l : ℕ} {j : Fin l} {i : Fin (k - 1)} :
    (thetaGraph k l).Adj .finish (.mid j i) ↔ i.val + 1 = k - 1 := Iff.rfl

@[simp] theorem thetaGraph_adj_mid_mid {k l : ℕ} {j₁ j₂ : Fin l} {i₁ i₂ : Fin (k - 1)} :
    (thetaGraph k l).Adj (.mid j₁ i₁) (.mid j₂ i₂) ↔
      j₁ = j₂ ∧ (i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val) := Iff.rfl

@[simp] theorem not_thetaGraph_adj_start_finish {k l : ℕ} :
    ¬ (thetaGraph k l).Adj .start .finish := id

@[simp] theorem not_thetaGraph_adj_finish_start {k l : ℕ} :
    ¬ (thetaGraph k l).Adj .finish .start := id

/-- Consecutive vertices along the `j`-th path of $\Theta_{k,\ell}$ are adjacent. -/
theorem thetaGraph_adj_thetaPathVertex_succ {k l : ℕ} (hk : 2 ≤ k) (j : Fin l) (i : Fin k) :
    (thetaGraph k l).Adj (thetaPathVertex k l hk j i.castSucc)
      (thetaPathVertex k l hk j i.succ) := by
  by_cases h0 : i.val = 0
  · have h1 : i.castSucc = 0 := Fin.ext h0
    rw [h1, thetaPathVertex_zero, thetaPathVertex_mid hk j (by simp) (by simp [h0]; omega),
      thetaGraph_adj_start_mid]
    simp [h0]
  · by_cases hlast : i.val + 1 = k
    · have h3 : i.succ = Fin.last k := Fin.ext (by simp [hlast])
      rw [thetaPathVertex_mid hk j (by simp; omega) (by dsimp; omega), h3, thetaPathVertex_last,
        thetaGraph_adj_mid_finish]
      simp; omega
    · rw [thetaPathVertex_mid hk j (by simp; omega) (by dsimp; omega),
        thetaPathVertex_mid hk j (by simp) (by dsimp; omega), thetaGraph_adj_mid_mid]
      exact ⟨rfl, Or.inl (by simp; omega)⟩

/-- The `i`-th edge along the `j`-th ascending path of $\Theta_{k,\ell}$. -/
@[expose] def thetaPathEdge (k l : ℕ) (hk : 2 ≤ k) (j : Fin l) (i : Fin k) :
    Sym2 (ThetaVert k l) :=
  s(thetaPathVertex k l hk j i.castSucc, thetaPathVertex k l hk j i.succ)

/-- The finset of edges of the `j`-th ascending path of $\Theta_{k,\ell}$. -/
@[expose] def thetaPathEdges (k l : ℕ) (hk : 2 ≤ k) (j : Fin l) :
    Finset (Sym2 (ThetaVert k l)) :=
  Finset.univ.image (thetaPathEdge k l hk j)

/-- The generalized theta graph $\Theta_{k,\ell}$ transported to `Fin ((k - 1) * l + 2)`. -/
@[expose] def thetaGraphFin (k l : ℕ) : SimpleGraph (Fin ((k - 1) * l + 2)) :=
  (thetaGraph k l).map (thetaVertEquivFin k l).toEquiv

/-- Canonical graph isomorphism between `thetaGraph k l` and `thetaGraphFin k l`. -/
@[expose] def thetaGraphIsoFin (k l : ℕ) : thetaGraph k l ≃g thetaGraphFin k l :=
  Iso.map (thetaVertEquivFin k l).toEquiv (thetaGraph k l)

/-- Every edge of `thetaGraph k l` (`2 ≤ k`) is `thetaPathEdge k l hk j i` for some `j, i`. -/
theorem thetaGraph_adj_iff_exists_thetaPathEdge {k l : ℕ} (hk : 2 ≤ k) {u v : ThetaVert k l} :
    (thetaGraph k l).Adj u v ↔
      ∃ (j : Fin l) (i : Fin k), s(u, v) = thetaPathEdge k l hk j i := by
  have hlt_case : ∀ {a b : ThetaVert k l}, (thetaGraph k l).Adj a b → a < b →
      ∃ (j : Fin l) (i : Fin k), s(a, b) = thetaPathEdge k l hk j i := by
    intro a b hab hlt
    cases a with
    | start =>
      cases b with
      | start => exact (lt_irrefl _ hlt).elim
      | finish => exact (not_thetaGraph_adj_start_finish hab).elim
      | mid j i =>
        have hi0 : i.val = 0 := thetaGraph_adj_start_mid.mp hab
        refine ⟨j, ⟨0, by omega⟩, ?_⟩
        unfold thetaPathEdge
        have h1 : (⟨0, by omega⟩ : Fin k).castSucc = 0 := rfl
        have h2 : (⟨0, by omega⟩ : Fin k).succ = ⟨i.val + 1, by omega⟩ := Fin.ext (by simp [hi0])
        rw [h1, thetaPathVertex_zero, h2, thetaPathVertex_succ_mid]
    | finish =>
      cases b with
      | start => exact (not_thetaGraph_adj_finish_start hab).elim
      | finish => exact (lt_irrefl _ hlt).elim
      | mid j i =>
        rw [ThetaVert.lt_iff_rank] at hlt; have := mid_rank_lt_finish j i
        simp only [ThetaVert.rank] at hlt; omega
    | mid j₁ i₁ =>
      cases b with
      | start => rw [ThetaVert.lt_iff_rank] at hlt; simp only [ThetaVert.rank] at hlt; omega
      | finish =>
        have hi1 : i₁.val + 1 = k - 1 := thetaGraph_adj_mid_finish.mp hab
        refine ⟨j₁, ⟨k - 1, by omega⟩, ?_⟩
        unfold thetaPathEdge
        have h1 : (⟨k - 1, by omega⟩ : Fin k).castSucc = ⟨i₁.val + 1, by omega⟩ :=
          Fin.ext (by simp [hi1])
        have h2 : (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k := Fin.ext (by simp; omega)
        rw [h1, thetaPathVertex_succ_mid, h2, thetaPathVertex_last]
      | mid j₂ i₂ =>
        rcases thetaGraph_adj_mid_mid.mp hab with ⟨rfl, hstep | hstep⟩
        · refine ⟨j₁, ⟨i₂.val, by omega⟩, ?_⟩
          unfold thetaPathEdge
          have h1 : (⟨i₂.val, by omega⟩ : Fin k).castSucc = ⟨i₁.val + 1, by omega⟩ :=
            Fin.ext (by simp [← hstep])
          have h2 : (⟨i₂.val, by omega⟩ : Fin k).succ = ⟨i₂.val + 1, by omega⟩ := rfl
          rw [h1, h2, thetaPathVertex_succ_mid, thetaPathVertex_succ_mid]
        · rw [ThetaVert.lt_iff_rank] at hlt; simp only [ThetaVert.rank] at hlt; omega
  constructor
  · intro huv
    rcases lt_or_gt_of_ne huv.ne with hlt | hgt
    · exact hlt_case huv hlt
    · obtain ⟨j, i, he⟩ := hlt_case huv.symm hgt
      exact ⟨j, i, Sym2.eq_swap.trans he⟩
  · rintro ⟨j, i, he⟩
    unfold thetaPathEdge at he
    have hadj := thetaGraph_adj_thetaPathVertex_succ hk j i
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact hadj.symm

private lemma thetaPathEdge_injective {k l : ℕ} (hk : 2 ≤ k) :
    Function.Injective (fun p : Fin l × Fin k ↦ thetaPathEdge k l hk p.1 p.2) := by
  rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ he
  unfold thetaPathEdge at he
  have hlt₁ := strictMono_thetaPathVertex k l hk j₁ i₁.castSucc_lt_succ
  have hlt₂ := strictMono_thetaPathVertex k l hk j₂ i₂.castSucc_lt_succ
  rcases Sym2.eq_iff.mp he with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · have hj : j₁ = j₂ := by
      by_cases h0 : i₁.val = 0
      · rw [thetaPathVertex_mid hk j₁ (by simp) (by simp [h0]; omega)] at hB
        unfold thetaPathVertex at hB; split_ifs at hB
        exact (ThetaVert.mid.inj hB).1
      · rw [thetaPathVertex_mid hk j₁ (by simp; omega) (by dsimp; omega)] at hA
        unfold thetaPathVertex at hA; split_ifs at hA
        exact (ThetaVert.mid.inj hA).1
    subst hj
    exact Prod.ext rfl (Fin.castSucc_inj.mp (thetaPathVertex_injective k l hk j₁ hA))
  · exfalso; rw [hA, hB] at hlt₁; exact lt_asymm hlt₁ hlt₂

/-- For `2 ≤ k`, the generalized theta graph $\Theta_{k,\ell}$ has exactly `k * l` edges. -/
theorem card_edgeFinset_thetaGraph {k l : ℕ} (hk : 2 ≤ k) :
    #(thetaGraph k l).edgeFinset = k * l := by
  have himg : (thetaGraph k l).edgeFinset =
      Finset.univ.image (fun p : Fin l × Fin k ↦ thetaPathEdge k l hk p.1 p.2) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_image, Finset.mem_univ, true_and,
        Prod.exists, thetaGraph_adj_iff_exists_thetaPathEdge hk, eq_comm]
  rw [himg, Finset.card_image_of_injective _ (thetaPathEdge_injective hk), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]

/-! ### Path walks and cycle classification in $\Theta_{k,\ell}$ -/

private def thetaPathWalk (k l : ℕ) (hk : 2 ≤ k) (j : Fin l) :
    ∀ (a d : ℕ) (_ : a + d ≤ k),
      (thetaGraph k l).Walk (thetaPathVertex k l hk j ⟨a, by omega⟩)
        (thetaPathVertex k l hk j ⟨a + d, by omega⟩)
  | a, 0, _ => .nil
  | a, d + 1, had =>
    let step : (thetaGraph k l).Adj
        (thetaPathVertex k l hk j ⟨a, by omega⟩)
        (thetaPathVertex k l hk j ⟨a + 1, by omega⟩) :=
      thetaGraph_adj_thetaPathVertex_succ hk j ⟨a, by omega⟩
    let rest := thetaPathWalk k l hk j (a + 1) d (by omega)
    .cons step (rest.copy rfl (by congr 1; apply Fin.ext; dsimp; omega))

private lemma length_thetaPathWalk {k l : ℕ} (hk : 2 ≤ k) (j : Fin l) (a d : ℕ) (had : a + d ≤ k) :
    (thetaPathWalk k l hk j a d had).length = d := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih => simp [thetaPathWalk, ih (a + 1) (by omega)]

private lemma mem_support_thetaPathWalk {k l : ℕ} (hk : 2 ≤ k) (j : Fin l) (a d : ℕ)
    (had : a + d ≤ k) {x : ThetaVert k l} :
    x ∈ (thetaPathWalk k l hk j a d had).support ↔
      ∃ (t : ℕ) (_ : t ≤ d), x = thetaPathVertex k l hk j ⟨a + t, by omega⟩ := by
  induction d generalizing a with
  | zero => simp [thetaPathWalk]
  | succ d ih =>
    simp only [thetaPathWalk, Walk.support_cons, Walk.support_copy, List.mem_cons,
      ih (a + 1) (by omega)]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · exact ⟨t + 1, by omega, by congr 1; apply Fin.ext; dsimp; omega⟩
    · rintro ⟨t, ht, rfl⟩
      cases t with
      | zero => exact Or.inl rfl
      | succ t => exact Or.inr ⟨t, by omega, by congr 1; apply Fin.ext; dsimp; omega⟩

private lemma isPath_thetaPathWalk {k l : ℕ} (hk : 2 ≤ k) (j : Fin l) (a d : ℕ) (had : a + d ≤ k) :
    (thetaPathWalk k l hk j a d had).IsPath := by
  induction d generalizing a with
  | zero => simp [thetaPathWalk]
  | succ d ih =>
    simp only [thetaPathWalk]
    refine Walk.IsPath.cons ((Walk.isPath_copy _ _ _).mpr (ih (a + 1) (by omega))) ?_
    rw [Walk.support_copy, mem_support_thetaPathWalk]
    rintro ⟨t, _, heq⟩
    have hval := congrArg Fin.val (thetaPathVertex_injective k l hk j heq)
    dsimp at hval; omega

private lemma mem_edges_thetaPathWalk {k l : ℕ} (hk : 2 ≤ k) (j : Fin l) (a d : ℕ)
    (had : a + d ≤ k) {e : Sym2 (ThetaVert k l)} :
    e ∈ (thetaPathWalk k l hk j a d had).edges ↔
      ∃ (t : ℕ) (_ : t < d), e = thetaPathEdge k l hk j ⟨a + t, by omega⟩ := by
  induction d generalizing a with
  | zero => simp [thetaPathWalk]
  | succ d ih =>
    simp only [thetaPathWalk, Walk.edges_cons, Walk.edges_copy, List.mem_cons,
      ih (a + 1) (by omega)]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨t + 1, by omega, by
          unfold thetaPathEdge; congr 2 <;> apply Fin.ext <;> dsimp <;> omega⟩
    · rintro ⟨t, ht, rfl⟩
      cases t with
      | zero => exact Or.inl rfl
      | succ t =>
        exact Or.inr ⟨t, by omega, by
          unfold thetaPathEdge; congr 2 <;> apply Fin.ext <;> dsimp <;> omega⟩

private def thetaPath (k l : ℕ) (hk : 2 ≤ k) (j : Fin l) :
    (thetaGraph k l).Walk .start .finish :=
  (thetaPathWalk k l hk j 0 k (by omega)).copy (by simp) (by simp)

private lemma ne_start_of_mem_support_tail {V : Type*} {G : SimpleGraph V} {u v x : V}
    {p : G.Walk u v} (hp : p.IsPath) (hx : x ∈ p.support.tail) : x ≠ u := by
  intro hxu
  have hnd := hp.support_nodup
  rw [← List.cons_head_tail p.support_ne_nil, p.head_support, List.nodup_cons] at hnd
  exact hnd.1 (hxu ▸ hx)

private lemma thetaGraph_adj_thetaPathVertex_mid_iff {k l : ℕ} (hk : 2 ≤ k) (j : Fin l)
    {r : ℕ} (hr0 : 0 < r) (hrk : r < k) {x : ThetaVert k l} :
    (thetaGraph k l).Adj (thetaPathVertex k l hk j ⟨r, by omega⟩) x ↔
      x = thetaPathVertex k l hk j ⟨r - 1, by omega⟩ ∨
        x = thetaPathVertex k l hk j ⟨r + 1, by omega⟩ := by
  rw [thetaPathVertex_mid hk j hr0 hrk]
  constructor
  · intro hadj
    cases x with
    | start =>
      have hr1 : r = 1 := by simp only [thetaGraph_adj_mid_start] at hadj; omega
      left; simp [hr1]
    | finish =>
      have hrk1 : r + 1 = k := by simp only [thetaGraph_adj_mid_finish] at hadj; omega
      right; simp [hrk1]
    | mid j' i' =>
      rcases thetaGraph_adj_mid_mid.mp hadj with ⟨rfl, h1 | h2⟩
      · right; rw [← thetaPathVertex_succ_mid hk j i']; congr 1; apply Fin.ext; dsimp at h1 ⊢; omega
      · left; rw [← thetaPathVertex_succ_mid hk j i']; congr 1; apply Fin.ext; dsimp at h2 ⊢; omega
  · rintro (rfl | rfl)
    · rw [← thetaPathVertex_mid hk j hr0 hrk]
      have h := (thetaGraph_adj_thetaPathVertex_succ hk j ⟨r - 1, by omega⟩).symm
      have he1 : (⟨r - 1, by omega⟩ : Fin k).succ = ⟨r, by omega⟩ := Fin.ext (by simp; omega)
      have he2 : (⟨r - 1, by omega⟩ : Fin k).castSucc = ⟨r - 1, by omega⟩ := rfl
      rwa [he1, he2] at h
    · rw [← thetaPathVertex_mid hk j hr0 hrk]
      exact thetaGraph_adj_thetaPathVertex_succ hk j ⟨r, by omega⟩

private lemma thetaGraph_cycle_getVert_add {k l : ℕ} (hk : 2 ≤ k) (j : Fin l) {r : ℕ}
    (hr : r < k) {c : (thetaGraph k l).Walk (thetaPathVertex k l hk j ⟨r, by omega⟩)
      (thetaPathVertex k l hk j ⟨r, by omega⟩)} (hc : c.IsCycle)
    (h1 : c.getVert 1 = thetaPathVertex k l hk j ⟨r + 1, by omega⟩) :
    ∀ (d : ℕ) (_ : r + d ≤ k),
      d ≤ c.length ∧ c.getVert d = thetaPathVertex k l hk j ⟨r + d, by omega⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hdr
    match d with
    | 0 => exact ⟨Nat.zero_le _, by simp⟩
    | 1 => exact ⟨by have := hc.three_le_length; omega, h1⟩
    | d + 2 =>
      have hprev := ih (d + 1) (by omega) (by omega)
      have hprev2 := ih d (by omega) (by omega)
      have hlt : d + 1 < c.length := lt_of_le_of_ne hprev.1 fun heq ↦ by
        have hend : c.getVert (d + 1) = thetaPathVertex k l hk j ⟨r, by omega⟩ := by
          rw [heq, Walk.getVert_length]
        rw [hprev.2] at hend
        have := congrArg Fin.val (thetaPathVertex_injective k l hk j hend); dsimp at this; omega
      have hadj := c.adj_getVert_succ hlt; rw [hprev.2] at hadj
      have hne : c.getVert d ≠ c.getVert (d + 2) := by
        simpa using hc.getVert_sub_one_ne_getVert_add_one (i := d + 1) (by omega)
      rw [hprev2.2] at hne
      rcases (thetaGraph_adj_thetaPathVertex_mid_iff hk j (r := r + (d + 1))
          (by omega) (by omega)).mp hadj with hback | hfwd
      · exfalso; apply hne; rw [hback]; congr 1
      · refine ⟨by omega, ?_⟩; rw [hfwd]; congr 1

private lemma thetaGraph_cycle_getVert_sub {k l : ℕ} (hk : 2 ≤ k) (j : Fin l) {r : ℕ}
    (hr1 : 1 ≤ r) (hrk : r ≤ k) {c : (thetaGraph k l).Walk (thetaPathVertex k l hk j ⟨r, by omega⟩)
      (thetaPathVertex k l hk j ⟨r, by omega⟩)} (hc : c.IsCycle)
    (h1 : c.getVert 1 = thetaPathVertex k l hk j ⟨r - 1, by omega⟩) :
    ∀ (d : ℕ) (_ : d ≤ r),
      d ≤ c.length ∧ c.getVert d = thetaPathVertex k l hk j ⟨r - d, by omega⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hdr
    match d with
    | 0 => exact ⟨Nat.zero_le _, by simp⟩
    | 1 => exact ⟨by have := hc.three_le_length; omega, h1⟩
    | d + 2 =>
      have hprev := ih (d + 1) (by omega) (by omega)
      have hprev2 := ih d (by omega) (by omega)
      have hlt : d + 1 < c.length := lt_of_le_of_ne hprev.1 fun heq ↦ by
        have hend : c.getVert (d + 1) = thetaPathVertex k l hk j ⟨r, by omega⟩ := by
          rw [heq, Walk.getVert_length]
        rw [hprev.2] at hend
        have := congrArg Fin.val (thetaPathVertex_injective k l hk j hend); dsimp at this; omega
      have hadj := c.adj_getVert_succ hlt; rw [hprev.2] at hadj
      have hne : c.getVert d ≠ c.getVert (d + 2) := by
        simpa using hc.getVert_sub_one_ne_getVert_add_one (i := d + 1) (by omega)
      rw [hprev2.2] at hne
      rcases (thetaGraph_adj_thetaPathVertex_mid_iff hk j (r := r - (d + 1))
          (by omega) (by omega)).mp hadj with hback | hfwd
      · refine ⟨by omega, ?_⟩; rw [hback]; congr 1
      · exfalso; apply hne; rw [hfwd]; congr 1; exact Fin.ext (by dsimp; omega)

private lemma thetaGraph_cycle_mem_start {k l : ℕ} (hk : 2 ≤ k) {v : ThetaVert k l}
    {w : (thetaGraph k l).Walk v v} (hw : w.IsCycle) : .start ∈ w.support := by
  have hadj01 := w.adj_getVert_succ (i := 0) (by have := hw.three_le_length; omega)
  have hex : ∃ (j : Fin l) (i : Fin (k - 1)), ThetaVert.mid j i ∈ w.support := by
    cases h0 : w.getVert 0 with
    | mid j i => exact ⟨j, i, h0 ▸ Walk.getVert_mem_support w 0⟩
    | start =>
      cases h1 : w.getVert 1 with
      | mid j i => exact ⟨j, i, h1 ▸ Walk.getVert_mem_support w 1⟩
      | start => rw [h0, h1] at hadj01; exact (hadj01.ne rfl).elim
      | finish => rw [h0, h1] at hadj01; exact (not_thetaGraph_adj_start_finish hadj01).elim
    | finish =>
      cases h1 : w.getVert 1 with
      | mid j i => exact ⟨j, i, h1 ▸ Walk.getVert_mem_support w 1⟩
      | start => rw [h0, h1] at hadj01; exact (not_thetaGraph_adj_finish_start hadj01).elim
      | finish => rw [h0, h1] at hadj01; exact (hadj01.ne rfl).elim
  obtain ⟨j, i, hmid⟩ := hex
  let c := w.rotate (.mid j i) hmid
  have hc : c.IsCycle := hw.rotate hmid
  have hcmid : .mid j i = thetaPathVertex k l hk j ⟨i.val + 1, by omega⟩ :=
    (thetaPathVertex_succ_mid hk j i).symm
  let c' := c.copy hcmid hcmid
  have hc' : c'.IsCycle := (Walk.isCycle_copy c hcmid).mpr hc
  have hadj_snd : (thetaGraph k l).Adj (thetaPathVertex k l hk j ⟨i.val + 1, by omega⟩)
      (c'.getVert 1) := by
    simpa using c'.adj_getVert_succ (i := 0) (by have := hc'.three_le_length; omega)
  have hadj_pen : (thetaGraph k l).Adj (thetaPathVertex k l hk j ⟨i.val + 1, by omega⟩)
      (c'.reverse.getVert 1) := by
    simpa using c'.reverse.adj_getVert_succ (i := 0) (by have := hc'.reverse.three_le_length; omega)
  have hrev1 : c'.reverse.getVert 1 = c'.penultimate := by simp [Walk.penultimate]
  rcases (thetaGraph_adj_thetaPathVertex_mid_iff hk j (r := i.val + 1)
      (by omega) (by omega)).mp hadj_snd with hdown | hup
  · have hgo := thetaGraph_cycle_getVert_sub hk j (r := i.val + 1) (by omega) (by omega)
      hc' hdown (i.val + 1) le_rfl
    have hm := Walk.getVert_mem_support c' (i.val + 1)
    have h0 : thetaPathVertex k l hk j ⟨i.val + 1 - (i.val + 1), by omega⟩ = .start := by
      simp [thetaPathVertex]
    rw [hgo.2, h0, Walk.support_copy] at hm
    exact (w.mem_support_rotate_iff _ hmid).mp hm
  · rcases (thetaGraph_adj_thetaPathVertex_mid_iff hk j (r := i.val + 1)
        (by omega) (by omega)).mp hadj_pen with hdown' | hup'
    · have hgo := thetaGraph_cycle_getVert_sub hk j (r := i.val + 1) (by omega) (by omega)
        hc'.reverse hdown' (i.val + 1) le_rfl
      have hm := Walk.getVert_mem_support c'.reverse (i.val + 1)
      have h0 : thetaPathVertex k l hk j ⟨i.val + 1 - (i.val + 1), by omega⟩ = .start := by
        simp [thetaPathVertex]
      rw [hgo.2, h0, Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hm
      exact (w.mem_support_rotate_iff _ hmid).mp hm
    · exact (hc'.snd_ne_penultimate (by change c'.getVert 1 = _; rw [← hrev1, hup, hup'])).elim

private lemma thetaGraph_cycle_structure {k l : ℕ} (hk : 2 ≤ k) {v : ThetaVert k l}
    {w : (thetaGraph k l).Walk v v} (hw : w.IsCycle) :
    .start ∈ w.support ∧ .finish ∈ w.support ∧ w.length = 2 * k ∧
      ∃ j₁ j₂ : Fin l, j₁ ≠ j₂ ∧
        (∀ x, x ∈ w.support ↔
          x = .start ∨ x = .finish ∨ (∃ i, x = .mid j₁ i) ∨ (∃ i, x = .mid j₂ i)) ∧
        w.edges.toFinset = thetaPathEdges k l hk j₁ ∪ thetaPathEdges k l hk j₂ := by
  have hstart := thetaGraph_cycle_mem_start hk hw
  let c := w.rotate .start hstart
  have hc : c.IsCycle := hw.rotate hstart
  have hstart_nb : ∀ {x}, (thetaGraph k l).Adj .start x →
      ∃ j : Fin l, x = thetaPathVertex k l hk j ⟨1, by omega⟩ := by
    intro x hx
    cases x with
    | start => exact (hx.ne rfl).elim
    | finish => exact (not_thetaGraph_adj_start_finish hx).elim
    | mid j i =>
      refine ⟨j, ?_⟩
      rw [thetaPathVertex_mid hk j (by simp) (by simp; omega)]
      congr 1; apply Fin.ext; simpa using hx
  have hadj_c1 : (thetaGraph k l).Adj .start (c.getVert 1) := by
    simpa using c.adj_getVert_succ (i := 0) (by have := hc.three_le_length; omega)
  have hadj_cr1 : (thetaGraph k l).Adj .start (c.reverse.getVert 1) := by
    simpa using c.reverse.adj_getVert_succ (i := 0) (by have := hc.reverse.three_le_length; omega)
  obtain ⟨j₁, hj₁⟩ := hstart_nb hadj_c1
  obtain ⟨j₂, hj₂⟩ := hstart_nb hadj_cr1
  have hrev1 : c.reverse.getVert 1 = c.penultimate := by simp [Walk.penultimate]
  have hjne : j₁ ≠ j₂ := by
    rintro rfl; exact hc.snd_ne_penultimate (by change c.getVert 1 = _; rw [← hrev1, hj₁, hj₂])
  have hst1 : .start = thetaPathVertex k l hk j₁ ⟨0, by omega⟩ :=
    (thetaPathVertex_mk_zero hk j₁ _).symm
  have hst2 : .start = thetaPathVertex k l hk j₂ ⟨0, by omega⟩ :=
    (thetaPathVertex_mk_zero hk j₂ _).symm
  have hfwd1 := thetaGraph_cycle_getVert_add hk j₁ (r := 0) (by omega)
    ((Walk.isCycle_copy c hst1).mpr hc) (by rw [Walk.getVert_copy]; exact hj₁)
  have hfwd2 := thetaGraph_cycle_getVert_add hk j₂ (r := 0) (by omega)
    ((Walk.isCycle_copy c.reverse hst2).mpr hc.reverse) (by rw [Walk.getVert_copy]; exact hj₂)
  have hk_le : k ≤ c.length := by
    have h := (hfwd1 k (by omega)).1; rwa [Walk.length_copy] at h
  have hget1 : ∀ (t : ℕ) (_ : t ≤ k), c.getVert t = thetaPathVertex k l hk j₁ ⟨t, by omega⟩ := by
    intro t ht; have h := (hfwd1 t (by omega)).2; rw [Walk.getVert_copy] at h; simpa using h
  have hget2_rev : ∀ (t : ℕ) (_ : t ≤ k),
      c.reverse.getVert t = thetaPathVertex k l hk j₂ ⟨t, by omega⟩ := by
    intro t ht; have h := (hfwd2 t (by omega)).2; rw [Walk.getVert_copy] at h; simpa using h
  have hck : c.getVert k = .finish := by rw [hget1 k le_rfl, thetaPathVertex_mk_last]
  have hck_rev : c.getVert (c.length - k) = .finish := by
    rw [← Walk.getVert_reverse, hget2_rev k le_rfl, thetaPathVertex_mk_last]
  have hfin_w : .finish ∈ w.support :=
    (w.mem_support_rotate_iff .start hstart).mp (hck ▸ Walk.getVert_mem_support c k)
  have hk_lt : k < c.length := lt_of_le_of_ne hk_le fun heq ↦ by
    have h1 : c.getVert c.length = .start := Walk.getVert_length c
    rw [← heq, hck] at h1; cases h1
  have hlen_eq : c.length = 2 * k := by
    have heq := hc.getVert_injOn' (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) (hck.trans hck_rev.symm)
    omega
  have hget2 : ∀ (t : ℕ) (_ : t ≤ k),
      c.getVert (2 * k - t) = thetaPathVertex k l hk j₂ ⟨t, by omega⟩ := fun t ht ↦ by
    rw [← hlen_eq, ← Walk.getVert_reverse]; exact hget2_rev t ht
  refine ⟨hstart, hfin_w, (w.length_rotate .start hstart).symm.trans hlen_eq, j₁, j₂, hjne, ?_, ?_⟩
  · intro x
    rw [← w.mem_support_rotate_iff .start hstart, Walk.mem_support_iff_exists_getVert]
    change (∃ t, c.getVert t = x ∧ t ≤ c.length) ↔ _
    rw [hlen_eq]
    constructor
    · rintro ⟨t, rfl, ht⟩
      by_cases htk : t ≤ k
      · rw [hget1 t htk]
        by_cases ht0 : t = 0
        · left; simp [thetaPathVertex, ht0]
        · by_cases htk' : t = k
          · right; left; simp [thetaPathVertex, htk', show k ≠ 0 by omega]
          · right; right; left
            rw [thetaPathVertex_mid hk j₁ (i := ⟨t, by omega⟩) (by dsimp; omega) (by dsimp; omega)]
            exact ⟨_, rfl⟩
      · have h2t : 2 * k - (2 * k - t) = t := by omega
        rw [← h2t, hget2 (2 * k - t) (by omega)]
        by_cases ht0 : 2 * k - t = 0
        · left; simp [thetaPathVertex, ht0]
        · by_cases htk' : 2 * k - t = k
          · right; left; simp [thetaPathVertex, htk', show k ≠ 0 by omega]
          · right; right; right
            rw [thetaPathVertex_mid hk j₂ (i := ⟨2 * k - t, by omega⟩)
              (by dsimp; omega) (by dsimp; omega)]
            exact ⟨_, rfl⟩
    · rintro (rfl | rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨0, by simp, by omega⟩
      · exact ⟨k, hck, by omega⟩
      · exact ⟨i.val + 1, by rw [hget1 (i.val + 1) (by omega), thetaPathVertex_succ_mid], by omega⟩
      · exact ⟨2 * k - (i.val + 1), by
          rw [hget2 (i.val + 1) (by omega), thetaPathVertex_succ_mid], by omega⟩
  · ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [List.mem_toFinset, Finset.mem_union, thetaPathEdges, Finset.mem_image,
        Finset.mem_univ, true_and]
      rw [← (w.rotate_edges .start hstart).mem_iff]
      change s(u, v) ∈ c.edges ↔ _
      rw [Walk.mk_mem_edges_iff_exists, hlen_eq]
      constructor
      · rintro ⟨t, ht, he⟩
        by_cases htk : t < k
        · left; refine ⟨⟨t, htk⟩, ?_⟩
          rw [← he, hget1 t (by omega), hget1 (t + 1) (by omega)]; rfl
        · right; refine ⟨⟨2 * k - 1 - t, by omega⟩, ?_⟩
          have h1 : c.getVert t = thetaPathVertex k l hk j₂ ⟨2 * k - t, by omega⟩ := by
            have h := hget2 (2 * k - t) (by omega)
            rwa [show 2 * k - (2 * k - t) = t by omega] at h
          have h2 : c.getVert (t + 1) = thetaPathVertex k l hk j₂ ⟨2 * k - 1 - t, by omega⟩ := by
            have h := hget2 (2 * k - 1 - t) (by omega)
            rwa [show 2 * k - (2 * k - 1 - t) = t + 1 by omega] at h
          rw [← he, h1, h2, Sym2.eq_swap]; unfold thetaPathEdge
          congr 2; apply Fin.ext; dsimp; omega
      · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · exact ⟨i.val, by omega,
            by rw [hget1 i.val (by omega), hget1 (i.val + 1) (by omega)]; exact hi⟩
        · refine ⟨2 * k - 1 - i.val, by omega, ?_⟩
          have h1 : c.getVert (2 * k - 1 - i.val) =
              thetaPathVertex k l hk j₂ ⟨i.val + 1, by omega⟩ := by
            have h := hget2 (i.val + 1) (by omega)
            rwa [show 2 * k - (i.val + 1) = 2 * k - 1 - i.val by omega] at h
          have h2 : c.getVert (2 * k - 1 - i.val + 1) =
              thetaPathVertex k l hk j₂ ⟨i.val, by omega⟩ := by
            have h := hget2 i.val (by omega)
            rwa [show 2 * k - i.val = 2 * k - 1 - i.val + 1 by omega] at h
          rw [h1, h2, Sym2.eq_swap]; exact hi

/-- Every cycle in `thetaGraph k l` (`2 ≤ k`) passes through both `start` and `finish`. -/
theorem thetaGraph_cycle_mem_start_finish {k l : ℕ} (hk : 2 ≤ k) {v : ThetaVert k l}
    {w : (thetaGraph k l).Walk v v} (hw : w.IsCycle) :
    .start ∈ w.support ∧ .finish ∈ w.support :=
  let ⟨h1, h2, _⟩ := thetaGraph_cycle_structure hk hw; ⟨h1, h2⟩

/-- Every cycle in `thetaGraph k l` (`2 ≤ k`) has length `2 * k`. -/
theorem thetaGraph_cycle_length {k l : ℕ} (hk : 2 ≤ k) {v : ThetaVert k l}
    {w : (thetaGraph k l).Walk v v} (hw : w.IsCycle) : w.length = 2 * k :=
  (thetaGraph_cycle_structure hk hw).2.2.1

/-- Every cycle in `thetaGraph k l` (`2 ≤ k`) has edge set equal to the union of two
distinct ascending paths. -/
theorem thetaGraph_cycle_paths {k l : ℕ} (hk : 2 ≤ k) {v : ThetaVert k l}
    {w : (thetaGraph k l).Walk v v} (hw : w.IsCycle) :
    ∃ j₁ j₂ : Fin l, j₁ ≠ j₂ ∧
      w.edges.toFinset = thetaPathEdges k l hk j₁ ∪ thetaPathEdges k l hk j₂ :=
  let ⟨_, _, _, j₁, j₂, hjne, _, hedges⟩ := thetaGraph_cycle_structure hk hw
  ⟨j₁, j₂, hjne, hedges⟩

/-- Every cycle in `thetaGraph k l` (`2 ≤ k`) is chordless (induced on its support). -/
theorem thetaGraph_cycle_isChordless {k l : ℕ} (hk : 2 ≤ k) {v : ThetaVert k l}
    {w : (thetaGraph k l).Walk v v} (hw : w.IsCycle) : w.IsChordless := by
  obtain ⟨_, _, _, j₁, j₂, _, hsup, hedges⟩ := thetaGraph_cycle_structure hk hw
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro u' v' hu' hv' hadj
  rw [← List.mem_toFinset, hedges, Finset.mem_union]
  obtain ⟨j, i, he⟩ := (thetaGraph_adj_iff_exists_thetaPathEdge hk).mp hadj
  have hmid_of_edge : (∃ i', u' = .mid j i') ∨ (∃ i', v' = .mid j i') := by
    unfold thetaPathEdge at he
    by_cases h0 : i.val = 0
    · have hsucc := thetaPathVertex_mid hk j (i := i.succ) (by simp) (by simp [h0]; omega)
      rw [hsucc] at he
      rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
    · have hcs := thetaPathVertex_mid hk j (i := i.castSucc) (by simp; omega) (by dsimp; omega)
      rw [hcs] at he
      rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
  have hbranch : ∀ {x}, x ∈ w.support → (∃ i', x = .mid j i') → j = j₁ ∨ j = j₂ := by
    rintro x hx ⟨i', rfl⟩
    rcases (hsup _).mp hx with h | h | ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · cases h
    · exact Or.inl (ThetaVert.mid.inj h).1
    · exact Or.inr (ThetaVert.mid.inj h).1
  have hj_mem : j = j₁ ∨ j = j₂ := hmid_of_edge.elim (hbranch hu') (hbranch hv')
  rw [he]
  rcases hj_mem with rfl | rfl
  · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- Any two distinct branches `j₁ ≠ j₂` of `thetaGraph k l` (`2 ≤ k`) form a chordless
cycle of length `2 * k` based at `start` whose edges are precisely the union of the two paths. -/
theorem thetaGraph_exists_cycle_of_ne {k l : ℕ} (hk : 2 ≤ k) {j₁ j₂ : Fin l} (h : j₁ ≠ j₂) :
    ∃ w : (thetaGraph k l).Walk .start .start,
      w.IsCycle ∧ w.IsChordless ∧ w.length = 2 * k ∧
        w.edges.toFinset = thetaPathEdges k l hk j₁ ∪ thetaPathEdges k l hk j₂ := by
  let p₁ := thetaPath k l hk j₁
  let p₂ := (thetaPath k l hk j₂).reverse
  have hp₁ : p₁.IsPath := (Walk.isPath_copy _ _ _).mpr (isPath_thetaPathWalk hk j₁ 0 k (by omega))
  have hp₂ : p₂.IsPath :=
    ((Walk.isPath_copy _ _ _).mpr (isPath_thetaPathWalk hk j₂ 0 k (by omega))).reverse
  have hdisj : p₁.support.tail.Disjoint p₂.support.tail := by
    intro x hx₁ hx₂
    have hns := ne_start_of_mem_support_tail hp₁ hx₁
    have hnf := ne_start_of_mem_support_tail hp₂ hx₂
    have hm₁ := List.mem_of_mem_tail hx₁
    have hm₂ := List.mem_of_mem_tail hx₂
    simp only [p₁, thetaPath, Walk.support_copy, mem_support_thetaPathWalk, Nat.zero_add] at hm₁
    simp only [p₂, thetaPath, Walk.support_reverse, List.mem_reverse, Walk.support_copy,
      mem_support_thetaPathWalk, Nat.zero_add] at hm₂
    obtain ⟨t₁, ht₁, rfl⟩ := hm₁
    obtain ⟨t₂, ht₂, heq⟩ := hm₂
    have ht₁0 : 0 < t₁ := Nat.pos_of_ne_zero fun h0 ↦ hns (by simp [thetaPathVertex, h0])
    have ht₁k : t₁ < k := lt_of_le_of_ne ht₁ fun h1 ↦
      hnf (by simp [thetaPathVertex, h1, show k ≠ 0 by omega])
    have ht₂0 : 0 < t₂ := Nat.pos_of_ne_zero fun h0 ↦ hns (by rw [heq]; simp [thetaPathVertex, h0])
    have ht₂k : t₂ < k := lt_of_le_of_ne ht₂ fun h1 ↦
      hnf (by rw [heq]; simp [thetaPathVertex, h1, show k ≠ 0 by omega])
    rw [thetaPathVertex_mid hk j₁ ht₁0 ht₁k, thetaPathVertex_mid hk j₂ ht₂0 ht₂k] at heq
    exact h (ThetaVert.mid.inj heq).1
  have hp₁_len : p₁.length = k := by
    dsimp only [p₁, thetaPath]; rw [Walk.length_copy, length_thetaPathWalk]
  have hp₂_len : p₂.length = k := by
    dsimp only [p₂, thetaPath]; rw [Walk.length_reverse, Walk.length_copy, length_thetaPathWalk]
  have hcyc : (p₁.append p₂).IsCycle := hp₁.isCycle_append hp₂ hdisj (Or.inl (by omega))
  refine ⟨p₁.append p₂, hcyc, thetaGraph_cycle_isChordless hk hcyc, ?_, ?_⟩
  · rw [Walk.length_append, hp₁_len, hp₂_len]; omega
  · ext e
    simp only [List.mem_toFinset, Walk.edges_append, List.mem_append, p₁, p₂, thetaPath,
      Walk.edges_reverse, List.mem_reverse, Walk.edges_copy, mem_edges_thetaPathWalk, Nat.zero_add,
      Finset.mem_union, thetaPathEdges, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact Or.inl ⟨⟨t, ht⟩, rfl⟩
      · exact Or.inr ⟨⟨t, ht⟩, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Or.inl ⟨i.val, i.isLt, rfl⟩
      · exact Or.inr ⟨i.val, i.isLt, rfl⟩

/-! ### Connectivity under 1-vertex and 2-adjacent-vertex deletion -/

private lemma thetaGraph_induce_reachable_down {k l : ℕ} (hk : 2 ≤ k) {S : Set (ThetaVert k l)}
    (j : Fin l) (r : ℕ) (hr : r ≤ k)
    (hS : ∀ (t : ℕ) (_ : t ≤ r), thetaPathVertex k l hk j ⟨t, by omega⟩ ∈ S) :
    ((thetaGraph k l).induce S).Reachable
      ⟨thetaPathVertex k l hk j ⟨r, by omega⟩, hS r le_rfl⟩
      ⟨.start, by simpa using hS 0 (Nat.zero_le r)⟩ := by
  have hr0 : thetaPathVertex k l hk j ⟨0 + r, by omega⟩ =
      thetaPathVertex k l hk j ⟨r, by omega⟩ := by simp
  let w := (thetaPathWalk k l hk j 0 r (by omega)).reverse.copy hr0 (thetaPathVertex_mk_zero hk j _)
  have hwS : ∀ z ∈ w.support, z ∈ S := fun z hz ↦ by
    simp only [w, Walk.support_copy, Walk.support_reverse, List.mem_reverse,
      mem_support_thetaPathWalk, Nat.zero_add] at hz
    obtain ⟨t, ht, rfl⟩ := hz; exact hS t ht
  exact ⟨w.induce S hwS⟩

private lemma thetaGraph_induce_reachable_up {k l : ℕ} (hk : 2 ≤ k) {S : Set (ThetaVert k l)}
    (j : Fin l) (r : ℕ) (hr : r ≤ k)
    (hS : ∀ (t : ℕ) (_ : r ≤ t) (_ : t ≤ k), thetaPathVertex k l hk j ⟨t, by omega⟩ ∈ S) :
    ((thetaGraph k l).induce S).Reachable
      ⟨thetaPathVertex k l hk j ⟨r, by omega⟩, hS r le_rfl hr⟩
      ⟨.finish, by simpa using hS k hr le_rfl⟩ := by
  let w := (thetaPathWalk k l hk j r (k - r) (by omega)).copy rfl
    (by have : (⟨r + (k - r), by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := Fin.ext (by simp; omega)
        rw [this, thetaPathVertex_mk_last])
  have hwS : ∀ z ∈ w.support, z ∈ S := fun z hz ↦ by
    simp only [w, Walk.support_copy, mem_support_thetaPathWalk] at hz
    obtain ⟨t, ht, rfl⟩ := hz; exact hS (r + t) (by omega) (by omega)
  exact ⟨w.induce S hwS⟩

private lemma connected_induce_compl_thetaGraph_of_single_branch {k l : ℕ} (hk : 2 ≤ k)
    (hl : 2 ≤ l) (D : Set (ThetaVert k l)) (j₀ : Fin l)
    (hbranch : ∀ j i, ThetaVert.mid j i ∈ D → j = j₀)
    (hcases :
      (.finish ∉ D ∧ ∀ i, ThetaVert.mid j₀ i ∈ D → i.val = 0) ∨
      (.start ∉ D ∧ ∀ i, ThetaVert.mid j₀ i ∈ D → i.val + 1 = k - 1) ∨
      (.start ∉ D ∧ .finish ∉ D ∧ ∀ i : Fin (k - 1), ThetaVert.mid j₀ i ∉ D →
        (∀ i' : Fin (k - 1), i'.val ≤ i.val → ThetaVert.mid j₀ i' ∉ D) ∨
        (∀ i' : Fin (k - 1), i.val ≤ i'.val → ThetaVert.mid j₀ i' ∉ D))) :
    ((thetaGraph k l).induce Dᶜ).Connected := by
  have reach_all : ∀ hub : {v : ThetaVert k l // v ∈ Dᶜ},
      (∀ w, ((thetaGraph k l).induce Dᶜ).Reachable w hub) →
        ((thetaGraph k l).induce Dᶜ).Connected :=
    fun hub hhub ↦ @Connected.mk _ _ (fun u v ↦ (hhub u).trans (hhub v).symm) ⟨hub⟩
  have hex_ne : ∃ j₁ : Fin l, j₁ ≠ j₀ := by
    by_cases h0 : j₀.val = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
  have hmid_reach_up : ∀ (j : Fin l) (i : Fin (k - 1)) (hfin : .finish ∉ D),
      (∀ i' : Fin (k - 1), i.val ≤ i'.val → ThetaVert.mid j i' ∉ D) →
      (hi : ThetaVert.mid j i ∈ Dᶜ) →
      ((thetaGraph k l).induce Dᶜ).Reachable ⟨.mid j i, hi⟩ ⟨.finish, hfin⟩ := by
    intro j i hfin hall hi
    have h := thetaGraph_induce_reachable_up (S := Dᶜ) hk j (i.val + 1) (by omega)
      fun t ht1 ht2 ↦ by
        by_cases htk : t = k
        · simp [thetaPathVertex, htk, show k ≠ 0 by omega, hfin]
        · rw [thetaPathVertex_mid hk j (i := ⟨t, by omega⟩) (by dsimp; omega) (by dsimp; omega)]
          exact hall _ (by dsimp; omega)
    simpa [thetaPathVertex_succ_mid] using h
  have hmid_reach_down : ∀ (j : Fin l) (i : Fin (k - 1)) (hst : .start ∉ D),
      (∀ i' : Fin (k - 1), i'.val ≤ i.val → ThetaVert.mid j i' ∉ D) →
      (hi : ThetaVert.mid j i ∈ Dᶜ) →
      ((thetaGraph k l).induce Dᶜ).Reachable ⟨.mid j i, hi⟩ ⟨.start, hst⟩ := by
    intro j i hst hall hi
    have h := thetaGraph_induce_reachable_down (S := Dᶜ) hk j (i.val + 1) (by omega)
      fun t ht ↦ by
        by_cases ht0 : t = 0
        · simp [thetaPathVertex, ht0, hst]
        · rw [thetaPathVertex_mid hk j (i := ⟨t, by omega⟩) (by dsimp; omega) (by dsimp; omega)]
          exact hall _ (by dsimp; omega)
    simpa [thetaPathVertex_succ_mid] using h
  rcases hcases with ⟨hfin, hzero⟩ | ⟨hst, hlast⟩ | ⟨hst, hfin, hsplit⟩
  · refine reach_all ⟨.finish, hfin⟩ fun ⟨w, hw⟩ ↦ ?_
    cases w with
    | finish => exact Reachable.refl _
    | start =>
      obtain ⟨j₁, hj₁⟩ := hex_ne
      have h := thetaGraph_induce_reachable_up (S := Dᶜ) hk j₁ 0 (by omega) fun t _ ht2 ↦ by
        by_cases ht0 : t = 0
        · simpa [thetaPathVertex, ht0] using hw
        · by_cases htk : t = k
          · simp [thetaPathVertex, htk, show k ≠ 0 by omega, hfin]
          · rw [thetaPathVertex_mid hk j₁ (i := ⟨t, by omega⟩) (by dsimp; omega) (by dsimp; omega)]
            exact fun hmem ↦ hj₁ (hbranch _ _ hmem)
      simpa using h
    | mid j i =>
      refine hmid_reach_up j i hfin (fun i' hi' hmem ↦ ?_) hw
      have hjj : j = j₀ := hbranch _ _ hmem; subst hjj
      have hi'0 := hzero i' hmem
      exact hw ((Fin.ext (by omega) : i = i') ▸ hmem)
  · refine reach_all ⟨.start, hst⟩ fun ⟨w, hw⟩ ↦ ?_
    cases w with
    | start => exact Reachable.refl _
    | finish =>
      obtain ⟨j₁, hj₁⟩ := hex_ne
      have h := thetaGraph_induce_reachable_down (S := Dᶜ) hk j₁ k le_rfl fun t ht ↦ by
        by_cases ht0 : t = 0
        · simp [thetaPathVertex, ht0, hst]
        · by_cases htk : t = k
          · simpa [thetaPathVertex, htk, show k ≠ 0 by omega] using hw
          · rw [thetaPathVertex_mid hk j₁ (i := ⟨t, by omega⟩) (by dsimp; omega) (by dsimp; omega)]
            exact fun hmem ↦ hj₁ (hbranch _ _ hmem)
      simpa using h
    | mid j i =>
      refine hmid_reach_down j i hst (fun i' hi' hmem ↦ ?_) hw
      have hjj : j = j₀ := hbranch _ _ hmem; subst hjj
      have hi'k := hlast i' hmem
      exact hw ((Fin.ext (by omega) : i = i') ▸ hmem)
  · obtain ⟨j₁, hj₁⟩ := hex_ne
    have hfin_reach : ((thetaGraph k l).induce Dᶜ).Reachable ⟨.finish, hfin⟩ ⟨.start, hst⟩ := by
      have h := thetaGraph_induce_reachable_down (S := Dᶜ) hk j₁ k le_rfl fun t ht ↦ by
        by_cases ht0 : t = 0
        · simp [thetaPathVertex, ht0, hst]
        · by_cases htk : t = k
          · simp [thetaPathVertex, htk, show k ≠ 0 by omega, hfin]
          · rw [thetaPathVertex_mid hk j₁ (i := ⟨t, by omega⟩) (by dsimp; omega) (by dsimp; omega)]
            exact fun hmem ↦ hj₁ (hbranch _ _ hmem)
      simpa using h
    refine reach_all ⟨.start, hst⟩ fun ⟨w, hw⟩ ↦ ?_
    cases w with
    | start => exact Reachable.refl _
    | finish => exact hfin_reach
    | mid j i =>
      by_cases hjj : j = j₀
      · subst hjj
        rcases hsplit i hw with hdown | hup
        · exact hmid_reach_down j i hst hdown hw
        · exact (hmid_reach_up j i hfin hup hw).trans hfin_reach
      · exact hmid_reach_down j i hst (fun i' _ hmem ↦ hjj (hbranch _ _ hmem)) hw

/-- Deleting any single vertex from $\Theta_{k,\ell}$ (`2 ≤ k`, `2 ≤ l`) leaves a connected
graph. -/
theorem connected_induce_compl_singleton_thetaGraph {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    (x : ThetaVert k l) : ((thetaGraph k l).induce {x}ᶜ).Connected := by
  let j₀ : Fin l := ⟨0, by omega⟩
  cases x with
  | start =>
    refine connected_induce_compl_thetaGraph_of_single_branch hk hl {ThetaVert.start} j₀
      (fun _ _ h ↦ by cases h) (Or.inl ⟨by simp, fun _ h ↦ by cases h⟩)
  | finish =>
    refine connected_induce_compl_thetaGraph_of_single_branch hk hl {ThetaVert.finish} j₀
      (fun _ _ h ↦ by cases h) (Or.inr (Or.inl ⟨by simp, fun _ h ↦ by cases h⟩))
  | mid j i₀ =>
    refine connected_induce_compl_thetaGraph_of_single_branch hk hl {ThetaVert.mid j i₀} j
      (fun _ _ h ↦ (ThetaVert.mid.inj h).1) (Or.inr (Or.inr ⟨by simp, by simp, fun i hi ↦ ?_⟩))
    have hne : i.val ≠ i₀.val := fun heq ↦ hi (by simp [Fin.ext heq])
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl fun i' hi' hmem ↦ by
        have := congrArg Fin.val (ThetaVert.mid.inj (Set.mem_singleton_iff.mp hmem)).2; omega
    · exact Or.inr fun i' hi' hmem ↦ by
        have := congrArg Fin.val (ThetaVert.mid.inj (Set.mem_singleton_iff.mp hmem)).2; omega

/-- Deleting any two adjacent vertices from $\Theta_{k,\ell}$ (`2 ≤ k`, `2 ≤ l`) leaves a
connected graph. -/
theorem connected_induce_compl_pair_of_adj_thetaGraph {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {u v : ThetaVert k l} (huv : (thetaGraph k l).Adj u v) :
    ((thetaGraph k l).induce ({u, v}ᶜ : Set (ThetaVert k l))).Connected := by
  have hpair : ∀ {a b : ThetaVert k l}, (thetaGraph k l).Adj a b → a < b →
      ((thetaGraph k l).induce ({a, b}ᶜ : Set (ThetaVert k l))).Connected := by
    intro a b hab hlt
    cases a with
    | start =>
      cases b with
      | start => exact (lt_irrefl _ hlt).elim
      | finish => exact (not_thetaGraph_adj_start_finish hab).elim
      | mid j₀ i₀ =>
        refine connected_induce_compl_thetaGraph_of_single_branch hk hl
          {ThetaVert.start, .mid j₀ i₀} j₀
          (fun j i h ↦ by
            rcases h with h | h; · cases h
            · exact (ThetaVert.mid.inj (Set.mem_singleton_iff.mp h)).1)
          (Or.inl ⟨by simp, fun i h ↦ by
            rcases h with h | h; · cases h
            · rw [(ThetaVert.mid.inj (Set.mem_singleton_iff.mp h)).2]
              exact thetaGraph_adj_start_mid.mp hab⟩)
    | finish =>
      cases b with
      | start => exact (not_thetaGraph_adj_finish_start hab).elim
      | finish => exact (lt_irrefl _ hlt).elim
      | mid j i =>
        rw [ThetaVert.lt_iff_rank] at hlt; have := mid_rank_lt_finish j i
        simp only [ThetaVert.rank] at hlt; omega
    | mid j₀ i₁ =>
      cases b with
      | start => rw [ThetaVert.lt_iff_rank] at hlt; simp only [ThetaVert.rank] at hlt; omega
      | finish =>
        refine connected_induce_compl_thetaGraph_of_single_branch hk hl
          {ThetaVert.mid j₀ i₁, .finish} j₀
          (fun j i h ↦ by
            rcases h with h | h
            · exact (ThetaVert.mid.inj h).1
            · exact absurd (Set.mem_singleton_iff.mp h) (by simp))
          (Or.inr (Or.inl ⟨by simp, fun i h ↦ by
            rcases h with h | h
            · rw [(ThetaVert.mid.inj h).2]; exact thetaGraph_adj_mid_finish.mp hab
            · exact absurd (Set.mem_singleton_iff.mp h) (by simp)⟩))
      | mid j₂ i₂ =>
        rcases thetaGraph_adj_mid_mid.mp hab with ⟨rfl, hstep | hstep⟩
        · refine connected_induce_compl_thetaGraph_of_single_branch hk hl
            {ThetaVert.mid j₀ i₁, .mid j₀ i₂} j₀
            (fun j i h ↦ by
              rcases h with h | h
              · exact (ThetaVert.mid.inj h).1
              · exact (ThetaVert.mid.inj (Set.mem_singleton_iff.mp h)).1)
            (Or.inr (Or.inr ⟨by simp, by simp, fun i hi ↦ ?_⟩))
          have hne1 : i.val ≠ i₁.val := fun heq ↦ hi (Or.inl (by simp [Fin.ext heq]))
          have hne2 : i.val ≠ i₂.val := fun heq ↦ hi (Or.inr (by simp [Fin.ext heq]))
          by_cases hlt' : i.val < i₁.val
          · exact Or.inl fun i' hi' hmem ↦ by
              rcases hmem with h | h
              · have := congrArg Fin.val (ThetaVert.mid.inj h).2; omega
              · have := congrArg Fin.val (ThetaVert.mid.inj (Set.mem_singleton_iff.mp h)).2; omega
          · exact Or.inr fun i' hi' hmem ↦ by
              rcases hmem with h | h
              · have := congrArg Fin.val (ThetaVert.mid.inj h).2; omega
              · have := congrArg Fin.val (ThetaVert.mid.inj (Set.mem_singleton_iff.mp h)).2; omega
        · rw [ThetaVert.lt_iff_rank] at hlt; simp only [ThetaVert.rank] at hlt; omega
  rcases lt_or_gt_of_ne huv.ne with hlt | hgt
  · exact hpair huv hlt
  · rw [Set.pair_comm]; exact hpair huv.symm hgt

/-! ### Short-cycle chord theorem for copies of $\Theta_{k,\ell}$ -/

/-- Any two distinct non-adjacent vertices of $\Theta_{k,\ell}$ (`2 ≤ k`, `1 ≤ l`) are joined
by a path of length between `2` and `k`. -/
theorem exists_path_length_le_of_not_adj_thetaGraph {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l)
    {u v : ThetaVert k l} (hne : u ≠ v) (hnadj : ¬ (thetaGraph k l).Adj u v) :
    ∃ p : (thetaGraph k l).Walk u v, p.IsPath ∧ 2 ≤ p.length ∧ p.length ≤ k := by
  have hseg : ∀ (j : Fin l) (a b : ℕ) (ha : a ≤ b) (hb : b ≤ k),
      ∃ p : (thetaGraph k l).Walk (thetaPathVertex k l hk j ⟨a, by omega⟩)
        (thetaPathVertex k l hk j ⟨b, by omega⟩), p.IsPath ∧ p.length = b - a := by
    intro j a b ha hb
    refine ⟨(thetaPathWalk k l hk j a (b - a) (by omega)).copy rfl
      (by congr 1; apply Fin.ext; dsimp; omega),
      (Walk.isPath_copy _ _ _).mpr (isPath_thetaPathWalk hk j a (b - a) (by omega)),
      by rw [Walk.length_copy, length_thetaPathWalk]⟩
  have hlt_case : ∀ {a b : ThetaVert k l}, a < b → ¬ (thetaGraph k l).Adj a b →
      ∃ p : (thetaGraph k l).Walk a b, p.IsPath ∧ 2 ≤ p.length ∧ p.length ≤ k := by
    intro a b hlt hna
    cases a with
    | start =>
      cases b with
      | start => exact (lt_irrefl _ hlt).elim
      | finish =>
        let j₀ : Fin l := ⟨0, hl⟩
        have hplen : (thetaPath k l hk j₀).length = k := by
          dsimp only [thetaPath]; rw [Walk.length_copy, length_thetaPathWalk]
        exact ⟨thetaPath k l hk j₀,
          (Walk.isPath_copy _ _ _).mpr (isPath_thetaPathWalk hk j₀ 0 k (by omega)),
          by omega, by omega⟩
      | mid j i =>
        have hi : i.val ≠ 0 := fun h ↦ hna (thetaGraph_adj_start_mid.mpr h)
        obtain ⟨p, hp, hlen⟩ := hseg j 0 (i.val + 1) (by omega) (by omega)
        exact ⟨p.copy (thetaPathVertex_mk_zero hk j _) (thetaPathVertex_succ_mid hk j i),
          (Walk.isPath_copy _ _ _).mpr hp,
          by rw [Walk.length_copy, hlen]; omega, by rw [Walk.length_copy, hlen]; omega⟩
    | finish =>
      cases b with
      | start => rw [ThetaVert.lt_iff_rank] at hlt; simp only [ThetaVert.rank] at hlt; omega
      | finish => exact (lt_irrefl _ hlt).elim
      | mid j i =>
        rw [ThetaVert.lt_iff_rank] at hlt; have := mid_rank_lt_finish j i
        simp only [ThetaVert.rank] at hlt; omega
    | mid j₁ i₁ =>
      cases b with
      | start => rw [ThetaVert.lt_iff_rank] at hlt; simp only [ThetaVert.rank] at hlt; omega
      | finish =>
        have hi : i₁.val + 1 ≠ k - 1 := fun h ↦ hna (thetaGraph_adj_mid_finish.mpr h)
        obtain ⟨p, hp, hlen⟩ := hseg j₁ (i₁.val + 1) k (by omega) le_rfl
        exact ⟨p.copy (thetaPathVertex_succ_mid hk j₁ i₁) (thetaPathVertex_mk_last hk j₁ _),
          (Walk.isPath_copy _ _ _).mpr hp,
          by rw [Walk.length_copy, hlen]; omega, by rw [Walk.length_copy, hlen]; omega⟩
      | mid j₂ i₂ =>
        by_cases hjj : j₁ = j₂
        · subst hjj
          rw [ThetaVert.lt_iff_rank] at hlt; simp only [ThetaVert.rank] at hlt
          have hstep : i₁.val + 1 ≠ i₂.val :=
            fun h ↦ hna (thetaGraph_adj_mid_mid.mpr ⟨rfl, Or.inl h⟩)
          obtain ⟨p, hp, hlen⟩ := hseg j₁ (i₁.val + 1) (i₂.val + 1) (by omega) (by omega)
          exact ⟨p.copy (thetaPathVertex_succ_mid hk j₁ i₁) (thetaPathVertex_succ_mid hk j₁ i₂),
            (Walk.isPath_copy _ _ _).mpr hp,
            by rw [Walk.length_copy, hlen]; omega, by rw [Walk.length_copy, hlen]; omega⟩
        · by_cases hsum : i₁.val + i₂.val + 2 ≤ k
          · have hmid1' : thetaPathVertex k l hk j₁ ⟨0 + (i₁.val + 1), by omega⟩ = .mid j₁ i₁ := by
              simpa [Nat.zero_add] using thetaPathVertex_succ_mid hk j₁ i₁
            have hmid2' : thetaPathVertex k l hk j₂ ⟨0 + (i₂.val + 1), by omega⟩ = .mid j₂ i₂ := by
              simpa [Nat.zero_add] using thetaPathVertex_succ_mid hk j₂ i₂
            let p₁ := (thetaPathWalk k l hk j₁ 0 (i₁.val + 1) (by omega)).reverse.copy
              hmid1' (thetaPathVertex_mk_zero hk j₁ _)
            let p₂ := (thetaPathWalk k l hk j₂ 0 (i₂.val + 1) (by omega)).copy
              (thetaPathVertex_mk_zero hk j₂ _) hmid2'
            have hp₁ : p₁.IsPath := (Walk.isPath_copy _ _ _).mpr
              (isPath_thetaPathWalk hk j₁ 0 (i₁.val + 1) (by omega)).reverse
            have hp₂ : p₂.IsPath :=
              (Walk.isPath_copy _ _ _).mpr (isPath_thetaPathWalk hk j₂ 0 (i₂.val + 1) (by omega))
            have hp : (p₁.append p₂).IsPath := by
              rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
              refine ⟨hp₁.support_nodup, hp₂.support_nodup.tail, fun x hx₁ y hy₂ hxy ↦ ?_⟩
              subst hxy
              have hns := ne_start_of_mem_support_tail hp₂ hy₂
              have hx₂' := List.mem_of_mem_tail hy₂
              simp only [p₁, Walk.support_copy, Walk.support_reverse, List.mem_reverse,
                mem_support_thetaPathWalk, Nat.zero_add] at hx₁
              simp only [p₂, Walk.support_copy, mem_support_thetaPathWalk, Nat.zero_add] at hx₂'
              obtain ⟨t₁, ht₁, rfl⟩ := hx₁; obtain ⟨t₂, ht₂, hEq⟩ := hx₂'
              have ht₁0 : 0 < t₁ := Nat.pos_of_ne_zero fun h0 ↦ hns (by simp [thetaPathVertex, h0])
              have ht₂0 : 0 < t₂ := Nat.pos_of_ne_zero fun h0 ↦
                hns (by rw [hEq]; simp [thetaPathVertex, h0])
              have hm1 := thetaPathVertex_mid hk j₁ (i := ⟨t₁, by omega⟩)
                (by dsimp; omega) (by dsimp; omega)
              have hm2 := thetaPathVertex_mid hk j₂ (i := ⟨t₂, by omega⟩)
                (by dsimp; omega) (by dsimp; omega)
              rw [hm1, hm2] at hEq
              exact hjj (ThetaVert.mid.inj hEq).1
            have hp_len : (p₁.append p₂).length = (i₁.val + 1) + (i₂.val + 1) := by
              rw [Walk.length_append]; dsimp only [p₁, p₂]
              rw [Walk.length_copy, Walk.length_reverse, Walk.length_copy,
                length_thetaPathWalk, length_thetaPathWalk]
            exact ⟨p₁.append p₂, hp, by omega, by omega⟩
          · have hfin1 : thetaPathVertex k l hk j₁ ⟨i₁.val + 1 + (k - (i₁.val + 1)), by omega⟩ =
                .finish := by
              have : (⟨i₁.val + 1 + (k - (i₁.val + 1)), by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [this, thetaPathVertex_mk_last]
            have hfin2 : thetaPathVertex k l hk j₂ ⟨i₂.val + 1 + (k - (i₂.val + 1)), by omega⟩ =
                .finish := by
              have : (⟨i₂.val + 1 + (k - (i₂.val + 1)), by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ :=
                Fin.ext (by simp; omega)
              rw [this, thetaPathVertex_mk_last]
            let q₁ := (thetaPathWalk k l hk j₁ (i₁.val + 1) (k - (i₁.val + 1)) (by omega)).copy
              (thetaPathVertex_succ_mid hk j₁ i₁) hfin1
            let q₂ := (thetaPathWalk k l hk j₂ (i₂.val + 1)
              (k - (i₂.val + 1)) (by omega)).reverse.copy hfin2 (thetaPathVertex_succ_mid hk j₂ i₂)
            have hq₁ : q₁.IsPath := (Walk.isPath_copy _ _ _).mpr
              (isPath_thetaPathWalk hk j₁ (i₁.val + 1) (k - (i₁.val + 1)) (by omega))
            have hq₂ : q₂.IsPath := (Walk.isPath_copy _ _ _).mpr
              (isPath_thetaPathWalk hk j₂ (i₂.val + 1) (k - (i₂.val + 1)) (by omega)).reverse
            have hq : (q₁.append q₂).IsPath := by
              rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
              refine ⟨hq₁.support_nodup, hq₂.support_nodup.tail, fun x hx₁ y hy₂ hxy ↦ ?_⟩
              subst hxy
              have hnf := ne_start_of_mem_support_tail hq₂ hy₂
              have hx₂' := List.mem_of_mem_tail hy₂
              simp only [q₁, Walk.support_copy, mem_support_thetaPathWalk] at hx₁
              simp only [q₂, Walk.support_copy, Walk.support_reverse, List.mem_reverse,
                mem_support_thetaPathWalk] at hx₂'
              obtain ⟨t₁, ht₁, rfl⟩ := hx₁; obtain ⟨t₂, ht₂, hEq⟩ := hx₂'
              have ht₁k : i₁.val + 1 + t₁ < k := lt_of_le_of_ne (by omega) fun hk' ↦
                hnf (by simp [thetaPathVertex, hk', show k ≠ 0 by omega])
              have ht₂k : i₂.val + 1 + t₂ < k := lt_of_le_of_ne (by omega) fun hk' ↦
                hnf (by rw [hEq]; simp [thetaPathVertex, hk', show k ≠ 0 by omega])
              rw [thetaPathVertex_mid hk j₁ (by dsimp; omega) ht₁k,
                thetaPathVertex_mid hk j₂ (by dsimp; omega) ht₂k] at hEq
              exact hjj (ThetaVert.mid.inj hEq).1
            have hq_len : (q₁.append q₂).length = (k - (i₁.val + 1)) + (k - (i₂.val + 1)) := by
              rw [Walk.length_append]; dsimp only [q₁, q₂]
              rw [Walk.length_copy, Walk.length_copy, Walk.length_reverse,
                length_thetaPathWalk, length_thetaPathWalk]
            exact ⟨q₁.append q₂, hq, by omega, by omega⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_case hlt hnadj
  · obtain ⟨p, hp, h2, hk'⟩ := hlt_case hgt fun h ↦ hnadj h.symm
    exact ⟨p.reverse, hp.reverse, by simpa using h2, by simpa using hk'⟩

/-- Short-cycle chord theorem: any chord of a copy of $\Theta_{k,\ell}$ (`2 ≤ k`, `2 ≤ l`)
in a simple graph `G` closes a cycle in `G` of length at most `k + 1`. -/
theorem exists_cycle_length_le_add_one_of_chord_thetaGraph {V : Type*} {G : SimpleGraph V}
    {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (f : (thetaGraph k l).Copy G)
    {u v : ThetaVert k l} (hne : u ≠ v) (hnadj : ¬ (thetaGraph k l).Adj u v)
    (hchord : G.Adj (f u) (f v)) :
    ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ w.length ≤ k + 1 := by
  obtain ⟨p, hp, hlen2, hlenk⟩ :=
    exists_path_length_le_of_not_adj_thetaGraph hk (by omega : 1 ≤ l) hne hnadj
  let q : G.Walk (f u) (f v) := p.map f.toHom
  have hq : q.IsPath := hp.map f.injective
  have hqlen : q.length = p.length := p.length_map f.toHom
  let w : G.Walk (f v) (f v) := Walk.cons hchord.symm q
  have hw : w.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    exact ⟨by simpa [w] using hq, by simp only [w, Walk.length_cons, hqlen]; omega⟩
  exact ⟨f v, w, hw, by simp only [w, Walk.length_cons, hqlen]; omega⟩

end Papers.arxiv_2409_04809
