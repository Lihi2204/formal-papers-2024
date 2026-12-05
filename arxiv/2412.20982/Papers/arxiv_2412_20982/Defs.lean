module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengxing Zhu, "Bootstrap percolation on a
   generalized Hamming cube", arXiv:2412.20982v4, https://arxiv.org/abs/2412.20982v4. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CubicalComplex.Subcube.Dimension
public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.Defs
public import PaperLib.Combinatorics.SimpleGraph.DistancePower
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Probability.Percolation.BernoulliProduct

import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.BinaryCube
import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Percolation.CorrelationInequality

/-!
# Generalized Hamming Cube Bootstrap Percolation: Core Definitions and Symmetries

This module defines the $k$-th distance power $Q_{n,k}$ of the binary hypercube $Q_n$, sets up
deterministic and random $r$-neighbor bootstrap percolation on $Q_{n,k}$ together with the critical
probability $p_c(Q_{n,k}, r)$, proves monotonicity of percolation probability in $p$, establishes
upper and lower bounds for $p_c$, proves the subcube-containment percolation criterion, and
constructs bit-flip and coordinate-permutation automorphisms of $Q_{n,k}$ as well as
complement-obstruction criteria against percolation.

## Main declarations

* `Papers.arxiv_2412_20982.qnkGraph`: the generalized Hamming cube $Q_{n,k}$, defined as
  `(SimpleGraph.hypercubeGraph n).graphPower k`.
* `Papers.arxiv_2412_20982.infectedSet`, `Papers.arxiv_2412_20982.percolationEvent`,
  `Papers.arxiv_2412_20982.percolationProb`, `Papers.arxiv_2412_20982.critProb`: random
  initially infected set under $\mathbb{P}_p$, percolation event, percolation probability, and
  critical probability $p_c(Q_{n,k}, r)$.
* `Papers.arxiv_2412_20982.subsetInfectedEvent`: event that a given finite vertex set $B$ is
  initially infected, with exact probability $p^{|B|}$.
* `Papers.arxiv_2412_20982.hypercubeShiftIso`, `Papers.arxiv_2412_20982.hypercubePermIso`:
  bit-flip and coordinate-permutation graph automorphisms of $Q_{n,k}$.
* `Papers.arxiv_2412_20982.not_isNeighborPercolating_of_closed_compl`: non-percolation
  criterion via a nonempty healthy barrier set $B$ with fewer than $r$ neighbors outside $B$.
* `Papers.arxiv_2412_20982.percolate_of_subcube`: subcube percolation lemma.

## Source correspondence

Corresponds to Section 1 (Introduction, `main.tex`, L152–200) and
`\label{lemma:subcube}` (Section 2, L301–314) of `arXiv:2412.20982v4` ("Bootstrap percolation on a
generalized Hamming cube", Fengxing Zhu).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2412_20982

open Finset MeasureTheory ProbabilityTheory SimpleGraph unitInterval

/-! ### The generalized Hamming cube `Q_{n,k}` and bootstrap dynamics -/

/-- The generalized Hamming cube $Q_{n,k}$ on $\{0, 1\}^n$, formed by joining distinct binary
vectors at Hamming distance at most $k$. -/
def qnkGraph (n k : ℕ) : SimpleGraph (Fin n → Bool) :=
  (SimpleGraph.hypercubeGraph n).graphPower k

/-- Definitional expansion of `qnkGraph`. -/
theorem qnkGraph_def (n k : ℕ) :
    qnkGraph n k = (SimpleGraph.hypercubeGraph n).graphPower k := by
  unfold qnkGraph
  rfl

/-- Two vertices are adjacent in $Q_{n,k}$ if and only if they are distinct and have Hamming
distance at most $k$. -/
@[simp, grind =]
theorem qnkGraph_adj {n k : ℕ} {u v : Fin n → Bool} :
    (qnkGraph n k).Adj u v ↔ u ≠ v ∧ hammingDist u v ≤ k := by
  rw [qnkGraph_def, SimpleGraph.graphPower_adj, SimpleGraph.edist_hypercubeGraph]
  exact and_congr_right fun _ ↦ Nat.cast_le

/-- Membership characterization for one step of $r$-neighbor bootstrap percolation on $Q_{n,k}$. -/
theorem mem_neighborBootstrapStep_qnk {n k r : ℕ} {S : Finset (Fin n → Bool)}
    {v : Fin n → Bool} :
    v ∈ (qnkGraph n k).neighborBootstrapStep r S ↔
      v ∈ S ∨ r ≤ #{w ∈ S | w ≠ v ∧ hammingDist w v ≤ k} := by
  classical
  rw [SimpleGraph.mem_neighborBootstrapStep]
  refine or_congr_right ?_
  have hfilt : (S.filter fun w ↦ (qnkGraph n k).Adj v w) =
      S.filter fun w ↦ w ≠ v ∧ hammingDist w v ≤ k := by
    ext w
    simp only [mem_filter, qnkGraph_adj, ne_eq, hammingDist_comm v w]
    exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ ne_comm
  rw [hfilt]

/-- Helper for activating a vertex at time `t + 1` from `r` infected neighbors at time `t`. -/
theorem mem_neighborBootstrapSet_succ_of_le {n k r t : ℕ} {S : Finset (Fin n → Bool)}
    {v : Fin n → Bool}
    (hv : r ≤ #{w ∈ (qnkGraph n k).neighborBootstrapSet r S t | w ≠ v ∧ hammingDist w v ≤ k}) :
    v ∈ (qnkGraph n k).neighborBootstrapSet r S (t + 1) := by
  rw [SimpleGraph.neighborBootstrapSet_succ, mem_neighborBootstrapStep_qnk]
  exact Or.inr hv

/-- Adding times in `neighborBootstrapSet` composes the bootstrap closures. -/
theorem neighborBootstrapSet_add {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    (r : ℕ) (S : Finset V) (t s : ℕ) :
    G.neighborBootstrapSet r S (t + s) =
      G.neighborBootstrapSet r (G.neighborBootstrapSet r S t) s := by
  induction s with
  | zero => simp
  | succ s ih => rw [← Nat.add_assoc, SimpleGraph.neighborBootstrapSet_succ, ih,
      SimpleGraph.neighborBootstrapSet_succ]

/-- If `S` infects a subset `B` in `t` steps and `B` is `r`-percolating, then `S` is
`r`-percolating. -/
theorem isNeighborPercolating_of_subset_neighborBootstrapSet {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] {r t : ℕ} {S B : Finset V}
    (hB : B ⊆ G.neighborBootstrapSet r S t) (hperc : G.IsNeighborPercolating r B) :
    G.IsNeighborPercolating r S := by
  obtain ⟨s, hs⟩ := hperc
  refine ⟨t + s, Finset.Subset.antisymm (subset_univ _) ?_⟩
  rw [neighborBootstrapSet_add, ← hs]
  exact G.neighborBootstrapSet_mono_set r hB s

/-- If a nonempty set `B` of vertices has fewer than `r` neighbors outside `B` from every vertex
in `B`, then any initial set disjoint from `B` fails to `r`-percolate. -/
theorem not_isNeighborPercolating_of_closed_compl {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {r : ℕ} {S B : Finset V}
    (hB : B.Nonempty) (hdisj : Disjoint S B)
    (hlt : ∀ v ∈ B, #{w ∈ Finset.univ \ B | G.Adj v w} < r) :
    ¬ G.IsNeighborPercolating r S := by
  have hstep : ∀ t : ℕ, Disjoint (G.neighborBootstrapSet r S t) B := by
    intro t
    induction t with
    | zero => exact hdisj
    | succ t ih =>
      refine Finset.disjoint_left.mpr fun v hv₁ hvB ↦ ?_
      rw [SimpleGraph.neighborBootstrapSet_succ, SimpleGraph.mem_neighborBootstrapStep] at hv₁
      rcases hv₁ with hvt | hcard
      · exact Finset.disjoint_left.mp ih hvt hvB
      · have hsub : (G.neighborBootstrapSet r S t).filter (fun w ↦ G.Adj v w) ⊆
            (Finset.univ \ B).filter (fun w ↦ G.Adj v w) := by
          intro w hw
          rw [mem_filter] at hw ⊢
          exact ⟨mem_sdiff.mpr ⟨mem_univ w, fun hwB ↦ Finset.disjoint_left.mp ih hw.1 hwB⟩, hw.2⟩
        have hle := (hcard.trans (Finset.card_le_card hsub)).trans_lt (hlt v hvB)
        exact Nat.lt_irrefl _ hle
  rintro ⟨t, ht⟩
  obtain ⟨v, hvB⟩ := hB
  have hvU : v ∈ G.neighborBootstrapSet r S t := ht ▸ mem_univ v
  exact Finset.disjoint_left.mp (hstep t) hvU hvB

/-- Generalized Hamming cube version of `not_isNeighborPercolating_of_closed_compl` without
requiring a `DecidableRel` instance on `qnkGraph`. -/
theorem not_isNeighborPercolating_qnk_of_closed_compl {n k r : ℕ}
    {S B : Finset (Fin n → Bool)} (hB : B.Nonempty) (hdisj : Disjoint S B)
    (hlt : ∀ v ∈ B, #{w ∈ Finset.univ \ B | w ≠ v ∧ hammingDist w v ≤ k} < r) :
    ¬ (qnkGraph n k).IsNeighborPercolating r S := by
  classical
  refine not_isNeighborPercolating_of_closed_compl hB hdisj fun v hv ↦ ?_
  have heq : ((Finset.univ \ B).filter fun w ↦ (qnkGraph n k).Adj v w) =
      (Finset.univ \ B).filter fun w ↦ w ≠ v ∧ hammingDist w v ≤ k := by
    ext w
    simp only [mem_filter, qnkGraph_adj, ne_eq, hammingDist_comm v w]
    exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ ne_comm
  rw [heq]
  exact hlt v hv

/-- If `S.card < r` and `S ≠ Finset.univ` (in particular when `S.card < 2 ^ n`), then `S` is not
`r`-percolating on $Q_{n,k}$. -/
theorem not_isNeighborPercolating_of_card_lt {V : Type*} {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] {r : ℕ} {S : Finset V}
    (hcard : S.card < r) (hne : S ≠ Finset.univ) :
    ¬ G.IsNeighborPercolating r S := by
  classical
  have hB : (Finset.univ \ S).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
    exact hne (Finset.Subset.antisymm (subset_univ _) h)
  refine not_isNeighborPercolating_of_closed_compl hB disjoint_sdiff_self_right fun v _ ↦ ?_
  have hsub : ((Finset.univ \ (Finset.univ \ S)).filter fun w ↦ G.Adj v w) ⊆ S := by
    intro w hw
    rw [mem_filter, mem_sdiff] at hw
    by_contra hwS
    exact hw.1.2 (mem_sdiff.mpr ⟨mem_univ w, hwS⟩)
  exact (Finset.card_le_card hsub).trans_lt hcard

/-- Minimum $r$-neighbor percolating set size on $Q_{n,k}$ is at least `r` whenever `r ≤ 2 ^ n`. -/
theorem le_neighborPercolationNum_qnk {n k r : ℕ} (hr : r ≤ 2 ^ n) :
    r ≤ (qnkGraph n k).neighborPercolationNum r := by
  classical
  obtain ⟨S, hcard, hperc⟩ := SimpleGraph.exists_eq_neighborPercolationNum (G := qnkGraph n k) r
  by_contra hlt
  push Not at hlt
  have hScard : S.card < r := by omega
  have hltPow : S.card < Fintype.card (Fin n → Bool) := by
    simpa [Fintype.card_pi] using hScard.trans_le hr
  have hne : S ≠ Finset.univ := fun h ↦ by subst h; simp at hltPow
  exact not_isNeighborPercolating_of_card_lt hScard hne hperc

/-- Minimum $r$-neighbor percolating set size on $Q_{n,k}$ is at most `2 ^ n`. -/
theorem neighborPercolationNum_qnk_le_two_pow (n k r : ℕ) :
    (qnkGraph n k).neighborPercolationNum r ≤ 2 ^ n := by
  simpa [Fintype.card_pi] using
    SimpleGraph.neighborPercolationNum_le_card (G := qnkGraph n k) r

/-! ### Bitstring patterns and automorphisms of `Q_{n,k}` -/

/-- Bitstring of length `n` with `true` on coordinates `[l, u)` and `false` elsewhere. -/
def intervalVec (n l u : ℕ) : Fin n → Bool :=
  fun i ↦ decide (l ≤ i.1 ∧ i.1 < u)

/-- Definitional expansion of `intervalVec`. -/
theorem intervalVec_def (n l u : ℕ) :
    intervalVec n l u = fun i : Fin n ↦ decide (l ≤ i.1 ∧ i.1 < u) := by
  unfold intervalVec
  rfl

/-- Coordinate evaluation of `intervalVec`. -/
@[simp, grind =]
theorem intervalVec_apply (n l u : ℕ) (i : Fin n) :
    intervalVec n l u i = decide (l ≤ i.1 ∧ i.1 < u) := by
  rw [intervalVec_def]

/-- The all-zero bitstring `0^n`. -/
def zeroVec (n : ℕ) : Fin n → Bool := fun _ ↦ false

/-- Definitional expansion of `zeroVec`. -/
theorem zeroVec_def (n : ℕ) : zeroVec n = fun _ ↦ false := by
  unfold zeroVec
  rfl

/-- Coordinate evaluation of `zeroVec`. -/
@[simp, grind =]
theorem zeroVec_apply (n : ℕ) (i : Fin n) : zeroVec n i = false := by
  rw [zeroVec_def]

/-- Hamming weight (number of `true` coordinates) of a binary vector `x : Fin n → Bool`. -/
def boolWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  #{i : Fin n | x i = true}

/-- Definitional expansion of `boolWeight`. -/
theorem boolWeight_def {n : ℕ} (x : Fin n → Bool) :
    boolWeight x = #{i : Fin n | x i = true} := by
  unfold boolWeight
  rfl

/-- Hamming distance from `zeroVec n` equals `boolWeight x`. -/
@[simp]
theorem hammingDist_zeroVec {n : ℕ} (x : Fin n → Bool) :
    hammingDist (zeroVec n) x = boolWeight x := by
  rw [hammingDist, boolWeight_def]
  refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  simp [zeroVec_apply]

/-- Hamming distance to `zeroVec n` equals `boolWeight x`. -/
@[simp]
theorem hammingDist_right_zeroVec {n : ℕ} (x : Fin n → Bool) :
    hammingDist x (zeroVec n) = boolWeight x := by
  rw [hammingDist_comm, hammingDist_zeroVec]

/-- Hamming weight of `intervalVec n l u` when `u ≤ n`. -/
theorem boolWeight_intervalVec {n l u : ℕ} (hun : u ≤ n) :
    boolWeight (intervalVec n l u) = u - l := by
  rw [boolWeight_def]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ intervalVec n l u i = true) =
      (Finset.Ico l u).attachFin (fun m hm ↦ (Finset.mem_Ico.mp hm).2.trans_le hun) := by
    ext ⟨i, hi⟩
    simp [Finset.mem_Ico]
  rw [hfilt, Finset.card_attachFin, Nat.card_Ico]

/-- Equivalence `Fin n → Bool` given by XOR-shifting with `a : Fin n → Bool`. -/
def hypercubeShiftEquiv {n : ℕ} (a : Fin n → Bool) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun x i := xor (x i) (a i)
  invFun x i := xor (x i) (a i)
  left_inv x := by
    ext i
    dsimp only
    cases x i <;> cases a i <;> rfl
  right_inv x := by
    ext i
    dsimp only
    cases x i <;> cases a i <;> rfl

/-- Evaluation of `hypercubeShiftEquiv`. -/
@[simp, grind =]
theorem hypercubeShiftEquiv_apply {n : ℕ} (a x : Fin n → Bool) (i : Fin n) :
    hypercubeShiftEquiv a x i = xor (x i) (a i) := by
  unfold hypercubeShiftEquiv
  rfl

/-- `hypercubeShiftEquiv` is its own inverse. -/
@[simp]
theorem hypercubeShiftEquiv_symm {n : ℕ} (a : Fin n → Bool) :
    (hypercubeShiftEquiv a).symm = hypercubeShiftEquiv a := by
  unfold hypercubeShiftEquiv
  rfl

/-- XOR-shifting maps `a` to `zeroVec n`. -/
@[simp]
theorem hypercubeShiftEquiv_self {n : ℕ} (a : Fin n → Bool) :
    hypercubeShiftEquiv a a = zeroVec n := by
  ext i
  rw [hypercubeShiftEquiv_apply, zeroVec_apply]
  cases a i <;> rfl

/-- XOR-shifting preserves Hamming distance. -/
@[simp]
theorem hammingDist_hypercubeShiftEquiv {n : ℕ} (a x y : Fin n → Bool) :
    hammingDist (hypercubeShiftEquiv a x) (hypercubeShiftEquiv a y) = hammingDist x y := by
  refine congrArg Finset.card (Finset.ext fun i ↦ ?_)
  simp only [mem_filter, mem_univ, true_and, ne_eq, hypercubeShiftEquiv_apply]
  cases x i <;> cases y i <;> cases a i <;> decide

/-- Bit-flip shift graph automorphism of `qnkGraph n k`. -/
def hypercubeShiftIso {n k : ℕ} (a : Fin n → Bool) : qnkGraph n k ≃g qnkGraph n k where
  toEquiv := hypercubeShiftEquiv a
  map_rel_iff' := by
    intro x y
    simp [qnkGraph_adj]

/-- Evaluation of `hypercubeShiftIso`. -/
@[simp, grind =]
theorem hypercubeShiftIso_apply {n k : ℕ} (a x : Fin n → Bool) :
    hypercubeShiftIso (k := k) a x = hypercubeShiftEquiv a x := by
  unfold hypercubeShiftIso
  rfl

/-- `hypercubeShiftIso` maps `a` to `zeroVec n`. -/
theorem hypercubeShiftIso_self {n k : ℕ} (a : Fin n → Bool) :
    hypercubeShiftIso (k := k) a a = zeroVec n := by
  rw [hypercubeShiftIso_apply, hypercubeShiftEquiv_self]

/-- Coordinate permutation graph automorphism of `qnkGraph n k`. -/
def hypercubePermIso {n k : ℕ} (π : Equiv.Perm (Fin n)) : qnkGraph n k ≃g qnkGraph n k :=
  SimpleGraph.Iso.graphPower
    (SimpleGraph.hammingGraphCongr π (Equiv.refl Bool)) k

/-- Evaluation of `hypercubePermIso`. -/
@[simp, grind =]
theorem hypercubePermIso_apply {n k : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool)
    (i : Fin n) :
    hypercubePermIso (k := k) π x i = x (π.symm i) := by
  unfold hypercubePermIso
  rfl

/-- Inverse evaluation of `hypercubePermIso`. -/
@[simp, grind =]
theorem hypercubePermIso_symm_apply {n k : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → Bool)
    (i : Fin n) :
    (hypercubePermIso (k := k) π).symm x i = x (π i) := by
  unfold hypercubePermIso
  rfl

/-- `hypercubePermIso` fixes `zeroVec n`. -/
@[simp]
theorem hypercubePermIso_zeroVec {n k : ℕ} (π : Equiv.Perm (Fin n)) :
    hypercubePermIso (k := k) π (zeroVec n) = zeroVec n := by
  ext i
  rw [hypercubePermIso_apply, zeroVec_apply, zeroVec_apply]

/-- Any bitstring `x : Fin n → Bool` can be mapped by a coordinate permutation `π` to
`intervalVec n 0 (boolWeight x)`. -/
theorem exists_perm_eq_intervalVec {n : ℕ} (x : Fin n → Bool) :
    ∃ π : Equiv.Perm (Fin n), (fun i ↦ x (π.symm i)) = intervalVec n 0 (boolWeight x) := by
  classical
  let T : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = true
  have hT : T.card = boolWeight x := by rw [boolWeight_def]
  let m := boolWeight x
  have hm : m ≤ n := by
    change boolWeight x ≤ n
    rw [← hT]
    exact (Finset.card_le_univ T).trans_eq (Fintype.card_fin n)
  let J : Finset (Fin n) :=
    (Finset.range m).attachFin (fun j hj ↦ (Finset.mem_range.mp hj).trans_le hm)
  have hJ : J.card = m := by simp [J]
  have hTJ : T.card = J.card := hT.trans hJ.symm
  let eT : T ≃ J := Fintype.equivOfCardEq (by simp [hTJ])
  let eC : (Tᶜ : Finset (Fin n)) ≃ (Jᶜ : Finset (Fin n)) :=
    Fintype.equivOfCardEq (by simp [hTJ])
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ if hi : i ∈ T then (eT ⟨i, hi⟩).1 else (eC ⟨i, by simp [hi]⟩).1
      invFun := fun j ↦
        if hj : j ∈ J then (eT.symm ⟨j, hj⟩).1 else (eC.symm ⟨j, by simp [hj]⟩).1
      left_inv := fun i ↦ by
        by_cases hi : i ∈ T
        · have h1 : (eT ⟨i, hi⟩).1 ∈ J := (eT ⟨i, hi⟩).2
          simp [hi, h1]
        · have h1 : (eC ⟨i, by simp [hi]⟩).1 ∉ J :=
            Finset.mem_compl.mp (eC ⟨i, by simp [hi]⟩).2
          simp [hi, h1]
      right_inv := fun j ↦ by
        by_cases hj : j ∈ J
        · have h1 : (eT.symm ⟨j, hj⟩).1 ∈ T := (eT.symm ⟨j, hj⟩).2
          simp [hj, h1]
        · have h1 : (eC.symm ⟨j, by simp [hj]⟩).1 ∉ T :=
            Finset.mem_compl.mp (eC.symm ⟨j, by simp [hj]⟩).2
          simp [hj, h1] }
  refine ⟨π, funext fun j ↦ ?_⟩
  by_cases hj : j ∈ J
  · have hj' : j.1 < m := by simpa [J, Finset.mem_range] using hj
    have hmem : π.symm j ∈ T := by
      change (if hj : j ∈ J then (eT.symm ⟨j, hj⟩).1 else (eC.symm ⟨j, by simp [hj]⟩).1) ∈ T
      simp [hj]
    have hxtrue : x (π.symm j) = true := (Finset.mem_filter.mp hmem).2
    simp [hxtrue, hj', m]
  · have hj' : ¬ (j.1 < m) := by simpa [J, Finset.mem_range] using hj
    have hnmem : π.symm j ∉ T := by
      change (if hj : j ∈ J then (eT.symm ⟨j, hj⟩).1 else (eC.symm ⟨j, by simp [hj]⟩).1) ∉ T
      split_ifs
      exact Finset.mem_compl.mp (eC.symm ⟨j, by simp [hj]⟩).2
    have hxfalse : x (π.symm j) = false := by
      have := (Finset.mem_filter.not.mp hnmem)
      cases hx : x (π.symm j) with
      | false => rfl
      | true => exact False.elim (this ⟨Finset.mem_univ _, hx⟩)
    simp [hxfalse, hj', m]

/-! ### Random `r`-neighbor bootstrap percolation and critical probability -/

/-- The initially infected finset determined by a Boolean site configuration
`ω : (Fin n → Bool) → Bool`. -/
noncomputable def infectedSet {n : ℕ} (ω : (Fin n → Bool) → Bool) :
    Finset (Fin n → Bool) := by
  classical exact Finset.univ.filter fun v ↦ ω v = true

/-- Definitional expansion of `infectedSet`. -/
theorem infectedSet_def {n : ℕ} (ω : (Fin n → Bool) → Bool) :
    infectedSet ω = Finset.univ.filter fun v ↦ ω v = true := by
  classical rfl

/-- Membership criterion for `infectedSet`. -/
@[simp, grind =]
theorem mem_infectedSet {n : ℕ} {ω : (Fin n → Bool) → Bool} {v : Fin n → Bool} :
    v ∈ infectedSet ω ↔ ω v = true := by
  classical simp [infectedSet_def]

/-- `infectedSet` is monotone in `ω`. -/
theorem infectedSet_mono {n : ℕ} {ω₁ ω₂ : (Fin n → Bool) → Bool} (h : ω₁ ≤ ω₂) :
    infectedSet ω₁ ⊆ infectedSet ω₂ := by
  intro v hv
  rw [mem_infectedSet] at hv ⊢
  exact Bool.le_iff_imp.mp (h v) hv

/-- The event that a finite set `B` of vertices is contained in `infectedSet ω`. -/
def subsetInfectedEvent {n : ℕ} (B : Finset (Fin n → Bool)) :
    Set ((Fin n → Bool) → Bool) :=
  {ω | B ⊆ infectedSet ω}

/-- Definitional expansion of `subsetInfectedEvent`. -/
theorem subsetInfectedEvent_def {n : ℕ} (B : Finset (Fin n → Bool)) :
    subsetInfectedEvent B = {ω | B ⊆ infectedSet ω} := by
  unfold subsetInfectedEvent
  rfl

/-- Membership criterion for `subsetInfectedEvent`. -/
@[simp, grind =]
theorem mem_subsetInfectedEvent {n : ℕ} {B : Finset (Fin n → Bool)}
    {ω : (Fin n → Bool) → Bool} :
    ω ∈ subsetInfectedEvent B ↔ ∀ v ∈ B, ω v = true := by
  simp [subsetInfectedEvent_def, Finset.subset_iff]

/-- Intersection of two `subsetInfectedEvent`s is the `subsetInfectedEvent` of the union. -/
theorem subsetInfectedEvent_inter {n : ℕ} (B₁ B₂ : Finset (Fin n → Bool)) :
    subsetInfectedEvent B₁ ∩ subsetInfectedEvent B₂ = subsetInfectedEvent (B₁ ∪ B₂) := by
  ext ω
  simp [or_imp, forall_and]

/-- Every set of configurations on `Fin n → Bool` is measurable under the product
`σ`-algebra. -/
theorem measurableSet_configEvent {n : ℕ} (E : Set ((Fin n → Bool) → Bool)) :
    MeasurableSet E := by
  rw [ProbabilityTheory.measurableSpace_pi_bool_eq_top]
  trivial

/-- Exact real probability of `subsetInfectedEvent B` under `bernoulliHomMeasure`. -/
theorem bernoulliHomMeasure_real_subsetInfectedEvent {n : ℕ} (p : unitInterval)
    (B : Finset (Fin n → Bool)) :
    (bernoulliHomMeasure (Fin n → Bool) p).real (subsetInfectedEvent B) =
      (p : ℝ) ^ B.card := by
  let f : ((Fin n → Bool) → Bool) → Set (Fin n → Bool) := fun ω ↦ {v | ω v = true}
  have hf : (bernoulliHomMeasure (Fin n → Bool) p).map f = setBer(Set.univ, p) :=
    ProbabilityTheory.map_trueSet_bernoulliHomMeasure_eq_setBernoulli (Fin n → Bool) p
  have hpre : subsetInfectedEvent B = f ⁻¹' {S : Set (Fin n → Bool) | (B : Set _) ⊆ S} := by
    ext ω
    simp [f, Set.subset_def]
  have hm_ev : MeasurableSet {S : Set (Fin n → Bool) | (B : Set _) ⊆ S} :=
    ProbabilityTheory.measurableSet_subset_finset B
  have hm_f : Measurable f :=
    (ProbabilityTheory.trueSetMeasurableEquiv (Fin n → Bool)).measurable
  rw [hpre, MeasureTheory.measureReal_def, ← Measure.map_apply hm_f hm_ev, hf,
    ← MeasureTheory.measureReal_def,
    ProbabilityTheory.setBernoulli_real_subset_finset p (Set.subset_univ _)]

/-- Event that the initially infected set `infectedSet ω` $r$-percolates on $Q_{n,k}$. -/
def percolationEvent (n k r : ℕ) : Set ((Fin n → Bool) → Bool) :=
  {ω | (qnkGraph n k).IsNeighborPercolating r (infectedSet ω)}

/-- Definitional expansion of `percolationEvent`. -/
theorem percolationEvent_def (n k r : ℕ) :
    percolationEvent n k r =
      {ω | (qnkGraph n k).IsNeighborPercolating r (infectedSet ω)} := by
  unfold percolationEvent
  rfl

/-- Membership criterion for `percolationEvent`. -/
@[simp, grind =]
theorem mem_percolationEvent {n k r : ℕ} {ω : (Fin n → Bool) → Bool} :
    ω ∈ percolationEvent n k r ↔ (qnkGraph n k).IsNeighborPercolating r (infectedSet ω) := by
  rw [percolationEvent_def]
  rfl

/-- `percolationEvent` is measurable. -/
theorem measurableSet_percolationEvent (n k r : ℕ) :
    MeasurableSet (percolationEvent n k r) :=
  measurableSet_configEvent _

/-- `percolationEvent` is an upper set with respect to the pointwise configuration order. -/
theorem isUpperSet_percolationEvent (n k r : ℕ) :
    IsUpperSet (percolationEvent n k r) := by
  intro _ _ hle hω
  rw [mem_percolationEvent] at hω ⊢
  exact SimpleGraph.IsNeighborPercolating.mono hω (infectedSet_mono hle)

/-- Probability $\mathbb{P}_p(\mathcal{A}_0 \text{ percolates on } Q_{n,k})$ that the
$r$-neighbor bootstrap process percolates when each vertex is initially infected independently
with probability `p : unitInterval`. -/
noncomputable def percolationProb (n k r : ℕ) (p : unitInterval) : ℝ :=
  (bernoulliHomMeasure (Fin n → Bool) p).real (percolationEvent n k r)

/-- Definitional expansion of `percolationProb`. -/
theorem percolationProb_def (n k r : ℕ) (p : unitInterval) :
    percolationProb n k r p =
      (bernoulliHomMeasure (Fin n → Bool) p).real (percolationEvent n k r) := by
  unfold percolationProb
  rfl

/-- `percolationProb` takes values in `[0, 1]`. -/
theorem percolationProb_nonneg (n k r : ℕ) (p : unitInterval) :
    0 ≤ percolationProb n k r p := by
  rw [percolationProb_def]
  exact MeasureTheory.measureReal_nonneg

/-- `percolationProb` is at most `1`. -/
theorem percolationProb_le_one (n k r : ℕ) (p : unitInterval) :
    percolationProb n k r p ≤ 1 := by
  rw [percolationProb_def]
  exact MeasureTheory.measureReal_le_one

/-- `percolationProb` is monotone nondecreasing in the infection probability `p`. -/
theorem percolationProb_mono (n k r : ℕ) {p q : unitInterval} (hpq : p ≤ q) :
    percolationProb n k r p ≤ percolationProb n k r q := by
  rw [percolationProb_def, percolationProb_def]
  exact ProbabilityTheory.bernoulliHomMeasure_real_mono_of_isUpperSet hpq
    (isUpperSet_percolationEvent n k r) (measurableSet_percolationEvent n k r)

/-- Upper bound on `percolationProb` by `2 ^ n * p` whenever `1 ≤ r`. -/
theorem percolationProb_le_two_pow_mul {n k r : ℕ} (hr : 1 ≤ r) (p : unitInterval) :
    percolationProb n k r p ≤ (2 ^ n : ℝ) * (p : ℝ) := by
  classical
  rw [percolationProb_def]
  have hsub : percolationEvent n k r ⊆
      ⋃ v : Fin n → Bool, subsetInfectedEvent {v} := by
    intro ω hω
    rw [mem_percolationEvent] at hω
    by_cases hempty : (infectedSet ω).Nonempty
    · obtain ⟨v, hv⟩ := hempty
      exact Set.mem_iUnion.mpr ⟨v, by simpa using hv⟩
    · exfalso
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hcard : (infectedSet ω).card < r := by rw [hempty, Finset.card_empty]; omega
      have hne : infectedSet ω ≠ Finset.univ := by
        rw [hempty]
        exact (Finset.univ_nonempty (α := Fin n → Bool)).ne_empty.symm
      exact not_isNeighborPercolating_of_card_lt hcard hne hω
  have hmono : (bernoulliHomMeasure (Fin n → Bool) p).real (percolationEvent n k r) ≤
      (bernoulliHomMeasure (Fin n → Bool) p).real
        (⋃ v : Fin n → Bool, subsetInfectedEvent {v}) :=
    MeasureTheory.measureReal_mono hsub
  have hunion : (bernoulliHomMeasure (Fin n → Bool) p).real
      (⋃ v : Fin n → Bool, subsetInfectedEvent {v}) ≤
      ∑ v : Fin n → Bool,
        (bernoulliHomMeasure (Fin n → Bool) p).real (subsetInfectedEvent {v}) :=
    MeasureTheory.measureReal_iUnion_fintype_le _
  have hsum : (∑ v : Fin n → Bool,
      (bernoulliHomMeasure (Fin n → Bool) p).real (subsetInfectedEvent {v})) =
      (2 ^ n : ℝ) * (p : ℝ) := by
    simp [bernoulliHomMeasure_real_subsetInfectedEvent, Fintype.card_pi]
  exact hmono.trans (hunion.trans_eq hsum)

/-- Critical probability $p_c(Q_{n,k}, r)$: supremum of $p \in (0, 1)$ for which the
$r$-neighbor bootstrap percolation probability on $Q_{n,k}$ is at most $1/2$. -/
noncomputable def critProb (n k r : ℕ) : ℝ :=
  sSup {p : ℝ | 0 < p ∧ p < 1 ∧ ∃ hp : p ∈ Set.Icc (0 : ℝ) 1,
    percolationProb n k r ⟨p, hp⟩ ≤ 1 / 2}

/-- Definitional expansion of `critProb`. -/
theorem critProb_def (n k r : ℕ) :
    critProb n k r = sSup {p : ℝ | 0 < p ∧ p < 1 ∧ ∃ hp : p ∈ Set.Icc (0 : ℝ) 1,
      percolationProb n k r ⟨p, hp⟩ ≤ 1 / 2} := by
  unfold critProb
  rfl

/-- The critical probability lies in `[0, 1]`: lower bound `0 ≤ critProb`. -/
theorem critProb_nonneg (n k r : ℕ) : 0 ≤ critProb n k r := by
  rw [critProb_def]
  exact Real.sSup_nonneg fun p ⟨hp0, _⟩ ↦ hp0.le

/-- The critical probability lies in `[0, 1]`: upper bound `critProb ≤ 1`. -/
theorem critProb_le_one (n k r : ℕ) : critProb n k r ≤ 1 := by
  rw [critProb_def]
  exact Real.sSup_le (fun p ⟨_, hp1, _⟩ ↦ hp1.le) zero_le_one

/-- Lower bound criterion for `critProb`: if `0 < p < 1` has `percolationProb ≤ 1 / 2`, then
`p ≤ critProb`. -/
theorem le_critProb_of_percolationProb_le {n k r : ℕ} {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hprob : percolationProb n k r p ≤ 1 / 2) :
    (p : ℝ) ≤ critProb n k r := by
  rw [critProb_def]
  refine le_csSup ⟨1, fun q ⟨_, hq1, _⟩ ↦ hq1.le⟩ ?_
  exact ⟨hp0, hp1, p.2, hprob⟩

/-- Upper bound criterion for `critProb`: if `1 ≤ r` and `p : unitInterval` has
`1 / 2 < percolationProb n k r p`, then `critProb n k r ≤ p`. -/
theorem critProb_le_of_lt_percolationProb {n k r : ℕ} (hr : 1 ≤ r) {p : unitInterval}
    (hprob : 1 / 2 < percolationProb n k r p) :
    critProb n k r ≤ (p : ℝ) := by
  rw [critProb_def]
  let ε : ℝ := 1 / (2 ^ (n + 2) : ℝ)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    have h4 : (4 : ℝ) ≤ (2 ^ (n + 2) : ℝ) := by
      exact_mod_cast le_trans (by norm_num : (4 : ℕ) ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    dsimp [ε]
    rw [one_div, inv_lt_one_iff₀]
    right
    linarith
  have hε_mem : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε0.le, hε1.le⟩
  have hε_prob : percolationProb n k r ⟨ε, hε_mem⟩ ≤ 1 / 2 := by
    have hle := percolationProb_le_two_pow_mul (n := n) (k := k) hr ⟨ε, hε_mem⟩
    have hcalc : (2 ^ n : ℝ) * ε = 1 / 4 := by
      dsimp [ε]
      rw [pow_add, pow_two]
      field_simp
      norm_num
    linarith
  have hne : {q : ℝ | 0 < q ∧ q < 1 ∧ ∃ hq : q ∈ Set.Icc (0 : ℝ) 1,
      percolationProb n k r ⟨q, hq⟩ ≤ 1 / 2}.Nonempty :=
    ⟨ε, hε0, hε1, hε_mem, hε_prob⟩
  refine csSup_le hne ?_
  rintro q ⟨_, _, hq, hq_prob⟩
  by_contra hgt
  push Not at hgt
  have hpq : p ≤ ⟨q, hq⟩ := hgt.le
  have hmono := percolationProb_mono n k r hpq
  linarith

/-! ### Subcube containment percolation -/

private lemma percolate_of_subcube_aux (n k r : ℕ) (hr : 2 ≤ r) (hk : 2 ≤ k) :
    ∀ (m : ℕ) (c : Subcube (Fin n)) (A₀ : Finset (Fin n → Bool)),
      n - c.dim = m → r - 1 ≤ c.dim → (∀ v, v ∈ c.verts → v ∈ A₀) →
      (qnkGraph n k).IsNeighborPercolating r A₀ := by
  intro m
  induction m with
  | zero =>
    intro c A₀ hm _ hsub
    have hle_n : c.dim ≤ n := by
      have hc_fin : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
      rw [← hc_fin.card_freeFinset]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hdim_n : c.dim = n := by omega
    have htop : c = ⊤ :=
      PaperLib.Subcube.dim_eq_card_iff_eq_top.mp (hdim_n.trans (Fintype.card_fin n).symm)
    refine ⟨0, Finset.Subset.antisymm (Finset.subset_univ _) fun v _ ↦ ?_⟩
    exact hsub v (by simp [htop])
  | succ m ih =>
    intro c A₀ hm hdim hsub
    have hc_fin : c.IsFiniteDim := Subcube.isFiniteDim_of_finite c
    have hlt_n : c.dim < n := by omega
    have hcard_lt : hc_fin.freeFinset.card < (Finset.univ : Finset (Fin n)).card := by
      rw [hc_fin.card_freeFinset, Finset.card_univ, Fintype.card_fin]
      exact hlt_n
    have hne_univ : hc_fin.freeFinset ≠ Finset.univ := fun h ↦ by
      rw [h] at hcard_lt
      exact Nat.lt_irrefl _ hcard_lt
    have hex_not : ∃ j : Fin n, j ∉ hc_fin.freeFinset := by
      by_contra hall
      push Not at hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨j, hj_not⟩ := hex_not
    have hj_free : j ∉ c.freeSet := by simpa [Subcube.coe_freeFinset hc_fin] using hj_not
    have hj_some : ∃ b₀ : Bool, c j = some b₀ := by
      cases hcj : c j with
      | none => exact False.elim (hj_free (Subcube.mem_freeSet_iff.mpr hcj))
      | some b₀ => exact ⟨b₀, rfl⟩
    obtain ⟨b₀, hcj⟩ := hj_some
    let c' : Subcube (Fin n) := ⟨fun i ↦ if i = j then none else c i⟩
    have hfree_c' : c'.freeSet = insert j c.freeSet := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [Subcube.mem_freeSet_iff, c']
      · simp [Subcube.mem_freeSet_iff, c', hij]
    have hdim_c' : c'.dim = c.dim + 1 := by
      rw [Subcube.dim_def, hfree_c', Set.ncard_insert_of_notMem hj_free hc_fin, Subcube.dim_def]
    have hm' : n - c'.dim = m := by omega
    have hdim' : r - 1 ≤ c'.dim := by omega
    let A₁ : Finset (Fin n → Bool) := (qnkGraph n k).neighborBootstrapStep r A₀
    have hsub₁ : ∀ v, v ∈ c'.verts → v ∈ A₁ := by
      intro v hv
      by_cases hvj : v j = b₀
      · have hvc : v ∈ c.verts := by
          intro i b hci
          by_cases hij : i = j
          · subst hij
            have hb : b₀ = b := Option.some.inj (hcj.symm.trans hci)
            exact hb ▸ hvj
          · exact hv i b (by simp [c', hij, hci])
        exact SimpleGraph.subset_neighborBootstrapStep r A₀ (hsub v hvc)
      · let w₀ : Fin n → Bool := Function.update v j b₀
        have hw₀_c : w₀ ∈ c.verts := by
          intro i b hci
          by_cases hij : i = j
          · subst hij
            have hb : b₀ = b := Option.some.inj (hcj.symm.trans hci)
            simp [w₀, hb]
          · have hvi : v i = b := hv i b (by simp [c', hij, hci])
            simpa [w₀, hij] using hvi
        have hdist_w₀ : hammingDist w₀ v = 1 := by
          have hfilt : (Finset.univ.filter fun i : Fin n ↦ w₀ i ≠ v i) = {j} := by
            ext i
            by_cases hij : i = j
            · subst hij; simp [w₀, Ne.symm hvj]
            · simp [w₀, hij]
          rw [hammingDist, hfilt, Finset.card_singleton]
        have hw₀_ne : w₀ ≠ v := fun h ↦ hvj (by simpa [w₀] using (congrFun h j).symm)
        let f : Fin n → (Fin n → Bool) := fun i ↦ Function.update w₀ i (!w₀ i)
        have hf_inj : Function.Injective f := by
          intro i₁ i₂ heq
          by_contra hne
          have hval := congrFun heq i₁
          simp only [f, Function.update_self, Function.update_of_ne hne] at hval
          exact Bool.not_ne_self _ hval
        let N : Finset (Fin n → Bool) := insert w₀ (hc_fin.freeFinset.image f)
        have hw₀_not : w₀ ∉ hc_fin.freeFinset.image f := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro i _ hfi
          have hval := congrFun hfi i
          simp only [f, Function.update_self] at hval
          exact Bool.not_ne_self _ hval
        have hN_card : N.card = c.dim + 1 := by
          rw [Finset.card_insert_of_notMem hw₀_not, Finset.card_image_of_injective _ hf_inj,
            hc_fin.card_freeFinset, Nat.add_comm]
        have hN_sub : N ⊆ A₀.filter fun w ↦ w ≠ v ∧ hammingDist w v ≤ k := by
          intro w hw
          simp only [N, Finset.mem_insert, Finset.mem_image] at hw
          rcases hw with rfl | ⟨i, hi_free, rfl⟩
          · exact Finset.mem_filter.mpr ⟨hsub w₀ hw₀_c, hw₀_ne, by omega⟩
          · have hi_none : c i = none := (Subcube.mem_freeFinset_iff hc_fin).mp hi_free
            have hij : i ≠ j := fun h ↦ hj_not (h ▸ hi_free)
            have hwi_c : f i ∈ c.verts := by
              intro m b hcm
              by_cases hmi : m = i
              · subst hmi; simp [hi_none] at hcm
              · simp [f, hmi, hw₀_c m b hcm]
            have hwi_ne : f i ≠ v := fun h ↦ by
              have hval := congrFun h j
              simp [f, hij.symm, w₀] at hval
              exact hvj hval.symm
            have hdist_wi : hammingDist (f i) v ≤ 2 := by
              have hsub_f : (Finset.univ.filter fun m : Fin n ↦ f i m ≠ v m) ⊆ {i, j} := by
                intro m hm
                rw [Finset.mem_filter] at hm
                by_cases hmi : m = i
                · subst hmi; simp
                · by_cases hmj : m = j
                  · subst hmj; simp
                  · exfalso
                    exact hm.2 (by simp [f, hmi, w₀, hmj])
              exact (Finset.card_le_card hsub_f).trans (Finset.card_le_two)
            exact Finset.mem_filter.mpr ⟨hsub (f i) hwi_c, hwi_ne, by omega⟩
        have hr_le : r ≤ #{w ∈ A₀ | w ≠ v ∧ hammingDist w v ≤ k} := by
          have : r ≤ N.card := by rw [hN_card]; omega
          exact this.trans (Finset.card_le_card hN_sub)
        exact mem_neighborBootstrapStep_qnk.mpr (Or.inr hr_le)
    have hA₁_perc : (qnkGraph n k).IsNeighborPercolating r A₁ := ih c' A₁ hm' hdim' hsub₁
    exact isNeighborPercolating_of_subset_neighborBootstrapSet (t := 1)
      (Finset.Subset.refl _) (by simpa [A₁] using hA₁_perc)

/-- If `r, k ≥ 2` and the initially infected set contains all vertices of an `(r - 1)`-dimensional
subcube of $Q_{n,k}$, then $r$-neighbor bootstrap percolation infects the entire graph $Q_{n,k}$. -/
theorem percolate_of_subcube {n k r : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k)
    (c : Subcube (Fin n)) (hdim : r - 1 ≤ c.dim) {A₀ : Finset (Fin n → Bool)}
    (hsub : ∀ v, v ∈ c.verts → v ∈ A₀) :
    (qnkGraph n k).IsNeighborPercolating r A₀ :=
  percolate_of_subcube_aux n k r hr hk (n - c.dim) c A₀ rfl hdim hsub

/-- Standard prefix `(m)`-dimensional subcube `Subcube.ofVertexFinset (zeroVec n) {i | i < m}`. -/
noncomputable def prefixSubcube (n m : ℕ) : Subcube (Fin n) := by
  classical exact Subcube.ofVertexFinset (zeroVec n) (Finset.univ.filter fun i : Fin n ↦ i.1 < m)

/-- Definitional expansion of `prefixSubcube`. -/
theorem prefixSubcube_def (n m : ℕ) :
    prefixSubcube n m =
      Subcube.ofVertexFinset (zeroVec n) (Finset.univ.filter fun i : Fin n ↦ i.1 < m) := by
  classical
  unfold prefixSubcube
  rfl

/-- Membership characterization for `(prefixSubcube n m).verts`. -/
theorem mem_verts_prefixSubcube {n m : ℕ} {v : Fin n → Bool} :
    v ∈ (prefixSubcube n m).verts ↔ ∀ i : Fin n, m ≤ i.1 → v i = false := by
  classical
  rw [prefixSubcube_def, Subcube.mem_verts_ofVertexFinset_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hni : i ∉ Finset.univ.filter (fun j : Fin n ↦ j.1 < m) := by simp; omega
    simpa [zeroVec_apply] using h i hni
  · have hle : m ≤ i.1 := by simp at hi; omega
    simpa [zeroVec_apply] using h i hle

/-- Dimension of `prefixSubcube n m` when `m ≤ n`. -/
theorem dim_prefixSubcube {n m : ℕ} (hm : m ≤ n) : (prefixSubcube n m).dim = m := by
  classical
  rw [prefixSubcube_def, Subcube.dim_ofVertexFinset]
  have heq : (Finset.univ.filter fun i : Fin n ↦ i.1 < m) =
      (Finset.range m).attachFin (fun j hj ↦ (Finset.mem_range.mp hj).trans_le hm) := by
    ext ⟨i, hi⟩
    simp
  rw [heq, Finset.card_attachFin, Finset.card_range]

/-- Percolation from containing the standard `(r - 1)`-dimensional prefix subcube
`*^{r-1}0^{n-r+1}`. -/
theorem percolate_of_prefix_subcube {n k r : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (hn : r - 1 ≤ n)
    {A₀ : Finset (Fin n → Bool)}
    (hsub : ∀ v : Fin n → Bool, (∀ i : Fin n, r - 1 ≤ i.1 → v i = false) → v ∈ A₀) :
    (qnkGraph n k).IsNeighborPercolating r A₀ := by
  refine percolate_of_subcube hr hk (prefixSubcube n (r - 1)) ?_ fun v hv ↦ ?_
  · rw [dim_prefixSubcube hn]
  · exact hsub v (mem_verts_prefixSubcube.mp hv)

end Papers.arxiv_2412_20982
