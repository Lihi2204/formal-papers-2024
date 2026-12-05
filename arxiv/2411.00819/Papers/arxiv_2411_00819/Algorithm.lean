module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Arnau, J. M. Calabuig, L. M. García
   Raffi, E. A. Sánchez Pérez, S. Sanjuan, "A Bellman-Ford algorithm for the
   path-length-weighted distance in graphs", arXiv:2411.00819, https://arxiv.org/abs/2411.00819,
   DOI: https://doi.org/10.3390/math12162590. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2411_00819.Pareto
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Path-Length-Weighted Bellman–Ford Algorithm and Correctness Proof

Formalizes Section 4 of R. Arnau, J. M. Calabuig, L. M. García Raffi, E. A. Sánchez Pérez, and
S. Sanjuan, *"A Bellman-Ford algorithm for the path-length-weighted distance in graphs"*
(`arXiv:2411.00819`, `main.tex`).

## Main definitions

* `Papers.arxiv_2411_00819.oplus`: the tuple extension operation `φ(v_j, v_i) ⊕ (s_i, l_i)`
  (`eq:adding_nodes`, `main.tex:332`).
* `Papers.arxiv_2411_00819.initState`, `Papers.arxiv_2411_00819.relaxWithQueue`,
  `Papers.arxiv_2411_00819.relaxStep`, `Papers.arxiv_2411_00819.iterState`,
  `Papers.arxiv_2411_00819.evalTuple`, `Papers.arxiv_2411_00819.extractDist`, and
  `Papers.arxiv_2411_00819.bellmanFordPLW`: the Bellman–Ford-type algorithm with Pareto filtering
  from Section 4 Steps (1)–(5) (`main.tex:342-429`).
* `Papers.arxiv_2411_00819.alg1LiteralStep` and `Papers.arxiv_2411_00819.alg1Literal`:
  the literal pseudocode of Algorithm 1 (`alg:path_length_weight`, `main.tex:433-469`) including
  the `Q ← {v_i ∈ V \ Q : (∞, 0) ∉ D[v_i]}` update on line 458.

## Main results

* `Papers.arxiv_2411_00819.iterState_sound`, `Papers.arxiv_2411_00819.iterState_complete`, and
  `Papers.arxiv_2411_00819.top_zero_mem_iterState_iff`: exact soundness, Pareto completeness,
  and sentinel elimination invariants after `k` rounds.
* `Papers.arxiv_2411_00819.bellmanFordPLW_eq_plwDist`: full correctness on every finite acyclic
  digraph for any proximity function `φ` and non-increasing weight sequence `W`.
* `Papers.arxiv_2411_00819.bellmanFordPLW_eq_top_of_isEmpty`: disconnected-graph behavior
  without decomposing into connected components (`main.tex:536`).
* `Papers.arxiv_2411_00819.alg1Literal_ne_plwDist_counterexample`: concrete 5-vertex acyclic
  digraph showing that the `V \ Q` queue update in Algorithm 1 line 458 misses the optimal path.
-/

public section

namespace Papers.arxiv_2411_00819

open scoped NNReal ENNReal

section Oplus

/-- The formal tuple-extension operation `φ(v_j, v_i) ⊕ (s_i, l_i) = (s_i + φ(v_j, v_i), l_i + 1)`
(`eq:adding_nodes`, `main.tex:332`). -/
def oplus (w : ℝ≥0) (t : ℝ≥0∞ × ℕ) : ℝ≥0∞ × ℕ :=
  (t.1 + (w : ℝ≥0∞), t.2 + 1)

/-- Formula for `oplus`. -/
theorem oplus_eq (w : ℝ≥0) (t : ℝ≥0∞ × ℕ) : oplus w t = (t.1 + (w : ℝ≥0∞), t.2 + 1) := by
  rfl

/-- Applying `oplus (φ u v)` to `(s(p), l(p))` yields `(s(cons h p), l(cons h p))`. -/
theorem oplus_eq_cons {V : Type*} {G : Digraph V} {φ : V → V → ℝ≥0} {u v w : V}
    (h : G.Adj u v) (p : Walk G v w) :
    oplus (φ u v) ((p.weightSum φ : ℝ≥0∞), p.length) =
      (((Walk.cons h p).weightSum φ : ℝ≥0∞), (Walk.cons h p).length) := by
  rw [oplus_eq]
  simp only [Walk.weightSum_cons, Walk.length_cons, ENNReal.coe_add, add_comm]

/-- `oplus w` is monotone with respect to `tupleLe`. -/
theorem oplus_mono (w : ℝ≥0) {x y : ℝ≥0∞ × ℕ} (h : tupleLe x y) :
    tupleLe (oplus w x) (oplus w y) := by
  rw [tupleLe_iff, oplus_eq, oplus_eq]
  exact ⟨add_le_add_left (tupleLe_fst_le h) _, Nat.add_le_add_right (tupleLe_snd_le h) 1⟩

/-- If `t.1 ≠ ⊤`, then `(oplus w t).1 ≠ ⊤`. -/
theorem oplus_fst_ne_top (w : ℝ≥0) {t : ℝ≥0∞ × ℕ} (ht : t.1 ≠ ⊤) : (oplus w t).1 ≠ ⊤ := by
  rw [oplus_eq]
  exact ENNReal.add_ne_top.mpr ⟨ht, ENNReal.coe_ne_top⟩

end Oplus

section AlgorithmDefs

variable {V : Type*}

/-- Step (1) initialization (`main.tex:344`): `D[v₀] = {(0, 0)}` and `D[v] = {(∞, 0)}` for
`v ≠ v₀`. -/
noncomputable def initState (v₀ : V) : V → Finset (ℝ≥0∞ × ℕ) := by
  classical
  exact fun v ↦ if v = v₀ then {(0, 0)} else {(⊤, 0)}

/-- One Bellman–Ford relaxation + Pareto filtering round expanding from active vertices `Q`
(`main.tex:350-388`, `main.tex:446-457`). -/
noncomputable def relaxWithQueue (G : Digraph V) (φ : V → V → ℝ≥0)
    (Q : Finset V) (D : V → Finset (ℝ≥0∞ × ℕ)) (v : V) : Finset (ℝ≥0∞ × ℕ) := by
  classical
  let incoming : Finset (ℝ≥0∞ × ℕ) :=
    (Q.filter fun u ↦ G.Adj v u ∧ ((⊤ : ℝ≥0∞), 0) ∉ D u).biUnion fun u ↦
      ((D u).filter fun t ↦ t.1 ≠ ⊤).image (oplus (φ v u))
  exact paretoFilter (D v ∪ incoming)

/-- One full relaxation + Pareto filtering round over all reached vertices (`main.tex:350-388`). -/
noncomputable def relaxStep [Fintype V] (G : Digraph V) (φ : V → V → ℝ≥0)
    (D : V → Finset (ℝ≥0∞ × ℕ)) : V → Finset (ℝ≥0∞ × ℕ) :=
  relaxWithQueue G φ Finset.univ D

/-- State of the sets `D[v]` after `k` relaxation + Pareto filtering rounds. -/
noncomputable def iterState [Fintype V] (G : Digraph V) (φ : V → V → ℝ≥0) (v₀ : V) (k : ℕ) :
    V → Finset (ℝ≥0∞ × ℕ) :=
  (relaxStep G φ)^[k] (initState v₀)

/-- Evaluates a `(sum, length)` tuple `(s, l)` to `W_l · s` (or `∞` if `s = ∞`)
(`main.tex:425, 465`). -/
noncomputable def evalTuple (W : ℕ → ℝ≥0) (t : ℝ≥0∞ × ℕ) : ℝ≥0∞ :=
  if t.1 = ⊤ then ⊤ else (W t.2 : ℝ≥0∞) * t.1

/-- Step (5) distance extraction (`main.tex:425, 465`): `d[v] = min_{(s, l) ∈ D[v]} W_l · s`. -/
noncomputable def extractDist (W : ℕ → ℝ≥0) (D : V → Finset (ℝ≥0∞ × ℕ)) (v : V) : ℝ≥0∞ :=
  (D v).inf (evalTuple W)

/-- The path-length-weighted Bellman–Ford algorithm (Section 4 Steps (1)–(5), `main.tex:342-429`):
runs `|V| - 1` relaxation + Pareto filtering rounds from `v₀` and extracts the minimum distance
for each vertex `v`. -/
noncomputable def bellmanFordPLW [Fintype V] (G : Digraph V) (W : ℕ → ℝ≥0)
    (φ : V → V → ℝ≥0) (v₀ : V) : V → ℝ≥0∞ :=
  extractDist W (iterState G φ v₀ (Fintype.card V - 1))

@[simp] theorem initState_self (v₀ : V) : initState v₀ v₀ = {(0, 0)} := by
  classical
  simp [initState]

/-- Initialization at any vertex distinct from `v₀`. -/
theorem initState_of_ne {v₀ v : V} (hv : v ≠ v₀) : initState v₀ v = {(⊤, 0)} := by
  classical
  simp [initState, hv]

@[simp] theorem iterState_zero [Fintype V] (G : Digraph V) (φ : V → V → ℝ≥0) (v₀ : V) :
    iterState G φ v₀ 0 = initState v₀ := by
  rfl

/-- One-step recurrence for `iterState`. -/
theorem iterState_succ [Fintype V] (G : Digraph V) (φ : V → V → ℝ≥0) (v₀ : V) (k : ℕ) :
    iterState G φ v₀ (k + 1) = relaxStep G φ (iterState G φ v₀ k) := by
  simp [iterState, Function.iterate_succ_apply']

@[simp] theorem evalTuple_top (W : ℕ → ℝ≥0) (l : ℕ) : evalTuple W (⊤, l) = ⊤ := by
  simp [evalTuple]

@[simp] theorem evalTuple_coe (W : ℕ → ℝ≥0) (s : ℝ≥0) (l : ℕ) :
    evalTuple W ((s : ℝ≥0∞), l) = ((W l * s : ℝ≥0) : ℝ≥0∞) := by
  simp [evalTuple, ENNReal.coe_mul]

/-- Formula for `extractDist`. -/
theorem extractDist_eq (W : ℕ → ℝ≥0) (D : V → Finset (ℝ≥0∞ × ℕ)) (v : V) :
    extractDist W D v = (D v).inf (evalTuple W) := by
  rfl

/-- `evalTuple W` is monotone with respect to `tupleLe` when `W` is non-increasing on `{1, 2, ...}`
and length-`0` tuples with finite sum have sum `0`. -/
theorem evalTuple_le_of_tupleLe {W : ℕ → ℝ≥0} (hW : AntitoneOn W (Set.Ici 1))
    {x y : ℝ≥0∞ × ℕ} (hxy : tupleLe x y) (hy0 : y.2 = 0 → y.1 = 0 ∨ y.1 = ⊤) :
    evalTuple W x ≤ evalTuple W y := by
  have h1 : x.1 ≤ y.1 := tupleLe_fst_le hxy
  have h2 : y.2 ≤ x.2 := tupleLe_snd_le hxy
  by_cases hytop : y.1 = ⊤
  · simp [evalTuple, hytop]
  · have hxtop : x.1 ≠ ⊤ := ne_top_of_le_ne_top hytop h1
    simp only [evalTuple, hxtop, hytop, ↓reduceIte]
    rcases Nat.eq_zero_or_pos y.2 with hyz | hypos
    · rcases hy0 hyz with hyzero | hytop'
      · have hxzero : x.1 = 0 := le_antisymm (hyzero ▸ h1) zero_le
        simp [hxzero, hyzero]
      · exact absurd hytop' hytop
    · have hxpos : 1 ≤ x.2 := le_trans hypos h2
      have hWle : (W x.2 : ℝ≥0∞) ≤ (W y.2 : ℝ≥0∞) := by
        exact_mod_cast hW hypos hxpos h2
      exact mul_le_mul' hWle h1

end AlgorithmDefs

section CorrectnessProof

variable {V : Type*}

private theorem mem_relaxWithQueue_cases {G : Digraph V} {φ : V → V → ℝ≥0}
    {Q : Finset V} {D : V → Finset (ℝ≥0∞ × ℕ)} {v : V} {x : ℝ≥0∞ × ℕ}
    (hx : x ∈ relaxWithQueue G φ Q D v) :
    x ∈ D v ∨
      ∃ u ∈ Q, G.Adj v u ∧ ((⊤ : ℝ≥0∞), 0) ∉ D u ∧
        ∃ t ∈ D u, t.1 ≠ ⊤ ∧ oplus (φ v u) t = x := by
  classical
  have hsub : x ∈ D v ∪
      (Q.filter fun u ↦ G.Adj v u ∧ ((⊤ : ℝ≥0∞), 0) ∉ D u).biUnion fun u ↦
        ((D u).filter fun t ↦ t.1 ≠ ⊤).image (oplus (φ v u)) :=
    paretoFilter_subset _ hx
  rcases Finset.mem_union.mp hsub with hDv | hinc
  · exact Or.inl hDv
  · right
    rcases Finset.mem_biUnion.mp hinc with ⟨u, hu, hxt⟩
    rcases Finset.mem_filter.mp hu with ⟨huQ, hadj, hntop⟩
    rcases Finset.mem_image.mp hxt with ⟨t, ht, rfl⟩
    rcases Finset.mem_filter.mp ht with ⟨htD, htfin⟩
    exact ⟨u, huQ, hadj, hntop, t, htD, htfin, rfl⟩

private theorem exists_mem_relaxWithQueue_le_of_mem {G : Digraph V} {φ : V → V → ℝ≥0}
    {Q : Finset V} {D : V → Finset (ℝ≥0∞ × ℕ)} {v : V} {x : ℝ≥0∞ × ℕ} (hx : x ∈ D v) :
    ∃ y ∈ relaxWithQueue G φ Q D v, tupleLe y x := by
  classical
  exact exists_mem_paretoFilter_le _ (Finset.mem_union_left _ hx)

private theorem exists_mem_relaxWithQueue_le_of_adj {G : Digraph V} {φ : V → V → ℝ≥0}
    {Q : Finset V} {D : V → Finset (ℝ≥0∞ × ℕ)} {v u : V} (huQ : u ∈ Q)
    (hadj : G.Adj v u) (hntop : ((⊤ : ℝ≥0∞), 0) ∉ D u) {t : ℝ≥0∞ × ℕ}
    (ht : t ∈ D u) (htfin : t.1 ≠ ⊤) :
    ∃ y ∈ relaxWithQueue G φ Q D v, tupleLe y (oplus (φ v u) t) := by
  classical
  refine exists_mem_paretoFilter_le _ (Finset.mem_union_right _ ?_)
  refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨huQ, hadj, hntop⟩, ?_⟩
  exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, htfin⟩, rfl⟩

variable [Fintype V]

/-- Every set `D[v]` remains nonempty after any number of rounds. -/
theorem iterState_nonempty (G : Digraph V) (φ : V → V → ℝ≥0) (v₀ : V) (k : ℕ) (v : V) :
    (iterState G φ v₀ k v).Nonempty := by
  induction k generalizing v with
  | zero =>
    rw [iterState_zero]
    by_cases hv : v = v₀
    · subst hv; simp
    · rw [initState_of_ne hv]; simp
  | succ k ih =>
    rw [iterState_succ]
    obtain ⟨x, hx⟩ := ih v
    obtain ⟨y, hy, _⟩ := exists_mem_relaxWithQueue_le_of_mem hx
    exact ⟨y, hy⟩

/-- Every set `D[v]` is a Pareto front (`𝒫*(D[v]) = D[v]`) after any number of rounds. -/
theorem iterState_pareto (G : Digraph V) (φ : V → V → ℝ≥0) (v₀ : V) (k : ℕ) (v : V) :
    paretoFilter (iterState G φ v₀ k v) = iterState G φ v₀ k v := by
  cases k with
  | zero =>
    rw [iterState_zero]
    by_cases hv : v = v₀
    · subst hv; simp
    · rw [initState_of_ne hv]; simp
  | succ k =>
    rw [iterState_succ]
    exact paretoFilter_idempotent _

/-- Any infinite-sum tuple present in `iterState G φ v₀ k v` is the sentinel `(∞, 0)`. -/
theorem iterState_snd_eq_zero_of_fst_eq_top (G : Digraph V) (φ : V → V → ℝ≥0) (v₀ : V) (k : ℕ)
    {v : V} {x : ℝ≥0∞ × ℕ} (hx : x ∈ iterState G φ v₀ k v) (htop : x.1 = ⊤) : x.2 = 0 := by
  induction k generalizing v x with
  | zero =>
    rw [iterState_zero] at hx
    by_cases hv : v = v₀
    · subst hv
      rw [initState_self, Finset.mem_singleton] at hx
      subst hx
      simp at htop
    · rw [initState_of_ne hv, Finset.mem_singleton] at hx
      subst hx
      rfl
  | succ k ih =>
    rw [iterState_succ] at hx
    rcases mem_relaxWithQueue_cases hx with hDv | ⟨u, _, _, _, t, _, htfin, rfl⟩
    · exact ih hDv htop
    · exact absurd htop (oplus_fst_ne_top _ htfin)

/-- **Soundness invariant**: every finite tuple `(s, l) ∈ iterState G φ v₀ k v` is realized by an
actual directed walk `p : Walk G v v₀` with `s(p) = s` and `l(p) = l ≤ k`. -/
theorem iterState_sound (G : Digraph V) (φ : V → V → ℝ≥0) (v₀ : V) (k : ℕ)
    {v : V} {x : ℝ≥0∞ × ℕ} (hx : x ∈ iterState G φ v₀ k v) (hfin : x.1 ≠ ⊤) :
    ∃ p : Walk G v v₀, (p.weightSum φ : ℝ≥0∞) = x.1 ∧ p.length = x.2 ∧ p.length ≤ k := by
  induction k generalizing v x with
  | zero =>
    rw [iterState_zero] at hx
    by_cases hv : v = v₀
    · subst hv
      rw [initState_self, Finset.mem_singleton] at hx
      subst hx
      exact ⟨Walk.nil, by simp, by simp, by simp⟩
    · rw [initState_of_ne hv, Finset.mem_singleton] at hx
      subst hx
      exact absurd rfl hfin
  | succ k ih =>
    rw [iterState_succ] at hx
    rcases mem_relaxWithQueue_cases hx with hDv | ⟨u, _, hadj, _, t, htD, htfin, rfl⟩
    · obtain ⟨p, hsum, hlen, hle⟩ := ih hDv hfin
      exact ⟨p, hsum, hlen, Nat.le_succ_of_le hle⟩
    · obtain ⟨q, hsum, hlen, hle⟩ := ih htD htfin
      refine ⟨Walk.cons hadj q, ?_, ?_, ?_⟩
      · rw [oplus_eq]
        simp only [Walk.weightSum_cons, ENNReal.coe_add, hsum, add_comm]
      · rw [oplus_eq]
        simp only [Walk.length_cons, hlen]
      · simp only [Walk.length_cons]
        omega

/-- **Pareto completeness invariant**: for every directed walk `p : Walk G v v₀` of length at most
`k`, there exists a tuple `t ∈ iterState G φ v₀ k v` dominating `(s(p), l(p))`. -/
theorem iterState_complete (G : Digraph V) (φ : V → V → ℝ≥0) (v₀ : V) (k : ℕ)
    {v : V} (p : Walk G v v₀) (hp : p.length ≤ k) :
    ∃ t ∈ iterState G φ v₀ k v, tupleLe t ((p.weightSum φ : ℝ≥0∞), p.length) := by
  induction k generalizing v with
  | zero =>
    have hp0 : p.length = 0 := Nat.eq_zero_of_le_zero hp
    obtain ⟨rfl, rfl⟩ := Walk.eq_nil_of_length_eq_zero p hp0
    refine ⟨(0, 0), ?_, ?_⟩
    · rw [iterState_zero, initState_self]
      exact Finset.mem_singleton_self _
    · simp only [Walk.weightSum_nil, ENNReal.coe_zero, Walk.length_nil]
      exact tupleLe_refl _
  | succ k ih =>
    rw [iterState_succ]
    rcases Nat.le_or_eq_of_le_succ hp with hle | heq
    · obtain ⟨t, htD, htle⟩ := ih p hle
      obtain ⟨y, hy, hyt⟩ := exists_mem_relaxWithQueue_le_of_mem htD
      exact ⟨y, hy, tupleLe_trans hyt htle⟩
    · cases p with
      | nil => simp at heq
      | cons hadj q =>
        rename_i u
        simp only [Walk.length_cons] at heq
        have hq : q.length ≤ k := by omega
        obtain ⟨t, htD, htle⟩ := ih q hq
        have htfin : t.1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (tupleLe_fst_le htle)
        have hntop : ((⊤ : ℝ≥0∞), 0) ∉ iterState G φ v₀ k u := by
          rw [← iterState_pareto G φ v₀ k u]
          exact top_zero_not_mem_paretoFilter ⟨t, htD, htfin⟩
        obtain ⟨y, hy, hyt⟩ := exists_mem_relaxWithQueue_le_of_adj (Finset.mem_univ u) hadj
          hntop htD htfin
        have hmono : tupleLe (oplus (φ v u) t)
            (((Walk.cons hadj q).weightSum φ : ℝ≥0∞), (Walk.cons hadj q).length) := by
          rw [← oplus_eq_cons hadj q]
          exact oplus_mono _ htle
        exact ⟨y, hy, tupleLe_trans hyt hmono⟩

/-- **Sentinel invariant (`main.tex:376`)**: `(∞, 0) ∈ iterState G φ v₀ k v` iff there is no
directed walk from `v` to `v₀` of length at most `k`. -/
theorem top_zero_mem_iterState_iff (G : Digraph V) (φ : V → V → ℝ≥0) (v₀ : V) (k : ℕ) (v : V) :
    ((⊤ : ℝ≥0∞), 0) ∈ iterState G φ v₀ k v ↔ ∀ p : Walk G v v₀, k < p.length := by
  constructor
  · intro hmem p
    by_contra hle
    push Not at hle
    obtain ⟨t, ht, htle⟩ := iterState_complete G φ v₀ k p hle
    have htfin : t.1 ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (tupleLe_fst_le htle)
    rw [← iterState_pareto G φ v₀ k v] at hmem
    exact top_zero_not_mem_paretoFilter ⟨t, ht, htfin⟩ hmem
  · intro hno
    obtain ⟨x, hx⟩ := iterState_nonempty G φ v₀ k v
    by_cases hfin : x.1 = ⊤
    · have hsnd : x.2 = 0 := iterState_snd_eq_zero_of_fst_eq_top G φ v₀ k hx hfin
      have hxeq : x = (⊤, 0) := Prod.ext hfin hsnd
      exact hxeq ▸ hx
    · obtain ⟨p, _, _, hple⟩ := iterState_sound G φ v₀ k hx hfin
      exact absurd hple (not_le.mpr (hno p))

/-- **Bounded-length correctness (`main.tex:388, 425`)**: whenever every walk from `v` to `v₀` has
length at most `k`, extracting distances after `k` rounds gives `plwDist G W φ v v₀`. -/
theorem extractDist_iterState_eq_plwDist {G : Digraph V} {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0}
    (hW : AntitoneOn W (Set.Ici 1)) (v₀ v : V) (k : ℕ)
    (hlen : ∀ p : Walk G v v₀, p.length ≤ k) :
    extractDist W (iterState G φ v₀ k) v = plwDist G W φ v v₀ := by
  apply le_antisymm
  · rw [le_plwDist_iff]
    intro p
    obtain ⟨t, ht, htle⟩ := iterState_complete G φ v₀ k p (hlen p)
    have hp0 : p.length = 0 → (p.weightSum φ : ℝ≥0∞) = 0 ∨ (p.weightSum φ : ℝ≥0∞) = ⊤ := by
      intro h0
      obtain ⟨rfl, rfl⟩ := Walk.eq_nil_of_length_eq_zero p h0
      exact Or.inl (by simp)
    calc
      extractDist W (iterState G φ v₀ k) v ≤ evalTuple W t := Finset.inf_le ht
      _ ≤ evalTuple W ((p.weightSum φ : ℝ≥0∞), p.length) := evalTuple_le_of_tupleLe hW htle hp0
      _ = (p.totalDist W φ : ℝ≥0∞) := by
        rw [evalTuple_coe, Walk.totalDist_eq]
  · rw [extractDist_eq]
    refine Finset.le_inf fun t ht ↦ ?_
    by_cases htop : t.1 = ⊤
    · simp [evalTuple, htop]
    · obtain ⟨p, hsum, hlenp, _⟩ := iterState_sound G φ v₀ k ht htop
      have heval : evalTuple W t = (p.totalDist W φ : ℝ≥0∞) := by
        have hteq : t = ((p.weightSum φ : ℝ≥0∞), p.length) := Prod.ext hsum.symm hlenp.symm
        rw [hteq, evalTuple_coe, Walk.totalDist_eq]
      rw [heval]
      exact plwDist_le_totalDist p

/-- **Main Algorithm Correctness Theorem (Section 4, `main.tex:342-429`)**:
on every finite acyclic digraph `G` with proximity function `φ` and non-increasing path-length
weights `W`, `bellmanFordPLW G W φ v₀ v` computes the exact path-length-weighted distance
`plwDist G W φ v v₀` for every vertex `v ∈ V`. -/
theorem bellmanFordPLW_eq_plwDist {G : Digraph V} {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0}
    (hacyc : Relation.Acyclic G.Adj) (hW : AntitoneOn W (Set.Ici 1)) (v₀ v : V) :
    bellmanFordPLW G W φ v₀ v = plwDist G W φ v v₀ := by
  refine extractDist_iterState_eq_plwDist hW v₀ v (Fintype.card V - 1) fun p ↦ ?_
  have hlt := Walk.length_lt_card_of_acyclic hacyc p
  omega

/-- **Disconnected-graph corollary (`main.tex:536`)**: the algorithm handles unreachable vertices
without splitting `G` into connected components, returning `∞` whenever `Walk G v v₀` is empty. -/
theorem bellmanFordPLW_eq_top_of_isEmpty {G : Digraph V} {W : ℕ → ℝ≥0} {φ : V → V → ℝ≥0}
    (hacyc : Relation.Acyclic G.Adj) (hW : AntitoneOn W (Set.Ici 1)) {v₀ v : V}
    (h : IsEmpty (Walk G v v₀)) : bellmanFordPLW G W φ v₀ v = ⊤ := by
  rw [bellmanFordPLW_eq_plwDist hacyc hW v₀ v, plwDist_eq_top_of_isEmpty h]

end CorrectnessProof

section LiteralAlgorithm1Counterexample

variable {V : Type*} [Fintype V]

/-- One iteration of the literal Algorithm 1 pseudocode (`alg:path_length_weight`,
`main.tex:445-460`), including the queue update `Q ← {v_i ∈ V \ Q : (∞, 0) ∉ D[v_i]}` on line
458. -/
noncomputable def alg1LiteralStep (G : Digraph V) (φ : V → V → ℝ≥0)
    (state : (V → Finset (ℝ≥0∞ × ℕ)) × Finset V) :
    (V → Finset (ℝ≥0∞ × ℕ)) × Finset V := by
  classical
  let D := state.1
  let Q := state.2
  exact if Q = ∅ then (D, Q)
    else
      let D' := relaxWithQueue G φ Q D
      let Q' := (Finset.univ \ Q).filter fun v ↦ ((⊤ : ℝ≥0∞), 0) ∉ D' v
      (D', Q')

private theorem alg1LiteralStep_of_ne_empty (G : Digraph V) (φ : V → V → ℝ≥0)
    (D : V → Finset (ℝ≥0∞ × ℕ)) (Q : Finset V) (hQ : Q ≠ ∅) :
    alg1LiteralStep G φ (D, Q) =
      (relaxWithQueue G φ Q D,
        by
          classical
          exact (Finset.univ \ Q).filter fun v ↦
            ((⊤ : ℝ≥0∞), 0) ∉ relaxWithQueue G φ Q D v) := by
  classical
  simp [alg1LiteralStep, hQ]

/-- Output distances of the literal Algorithm 1 pseudocode (`alg:path_length_weight`,
`main.tex:433-469`) after `|V| - 1` iterations. -/
noncomputable def alg1Literal (G : Digraph V) (W : ℕ → ℝ≥0) (φ : V → V → ℝ≥0) (v₀ : V) :
    V → ℝ≥0∞ :=
  extractDist W (((alg1LiteralStep G φ)^[Fintype.card V - 1] (initState v₀, {v₀})).1)

private def alg1BugGraph : Digraph (Fin 5) :=
  Digraph.mk' fun u v ↦
    (u == 4 && v == 3) || (u == 3 && v == 2) || (u == 2 && v == 1) ||
    (u == 1 && v == 0) || (u == 2 && v == 0)

private local instance instDecidableAdjAlg1Bug : DecidableRel alg1BugGraph.Adj := by
  unfold alg1BugGraph
  infer_instance

private def alg1BugWeight (u v : Fin 5) : ℝ≥0 :=
  if u = 2 ∧ v = 0 then 100 else 1

private theorem alg1BugGraph_acyclic : Relation.Acyclic alg1BugGraph.Adj := by
  refine ⟨fun x hx ↦ ?_⟩
  have hlt : ∀ a b : Fin 5, Relation.TransGen alg1BugGraph.Adj a b → b.val < a.val := by
    intro a b hab
    induction hab with
    | single h =>
      have hstep : ∀ u v : Fin 5, alg1BugGraph.Adj u v → v.val < u.val := by decide
      exact hstep _ _ h
    | tail _ h ih =>
      have hstep : ∀ u v : Fin 5, alg1BugGraph.Adj u v → v.val < u.val := by decide
      exact lt_trans (hstep _ _ h) ih
  exact Nat.lt_irrefl x.val (hlt x x hx)

private theorem paretoFilter_pair_dom {a b : ℝ≥0∞ × ℕ} (hab : tupleLe a b) (hne : a ≠ b) :
    paretoFilter ({b, a} : Finset (ℝ≥0∞ × ℕ)) = {a} := by
  ext x
  rw [mem_paretoFilter_iff, Finset.mem_singleton]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl, hmin⟩
    · exact absurd hab (hmin a (Or.inr rfl) hne)
    · rfl
  · rintro rfl
    refine ⟨Or.inr rfl, fun y hy hyne hle ↦ ?_⟩
    rcases hy with rfl | rfl
    · exact hne (tupleLe_antisymm hab hle)
    · exact hyne rfl

omit [Fintype V] in
private theorem relaxWithQueue_eq_pareto_of_no_adj {G : Digraph V} {φ : V → V → ℝ≥0}
    {Q : Finset V} {D : V → Finset (ℝ≥0∞ × ℕ)} {v : V}
    (h : ∀ u ∈ Q, ¬ G.Adj v u) :
    relaxWithQueue G φ Q D v = paretoFilter (D v) := by
  classical
  simp only [relaxWithQueue]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
    or_iff_left_iff_imp]
  rintro ⟨u, ⟨huQ, hadj, _⟩, _⟩
  exact absurd hadj (h u huQ)

omit [Fintype V] in
private theorem relaxWithQueue_eq_pareto_single_adj {G : Digraph V} {φ : V → V → ℝ≥0}
    {Q : Finset V} {D : V → Finset (ℝ≥0∞ × ℕ)} {v u₀ : V}
    (hu₀ : u₀ ∈ Q) (hadj : G.Adj v u₀) (hntop : ((⊤ : ℝ≥0∞), 0) ∉ D u₀)
    (huniq : ∀ u ∈ Q, G.Adj v u → u = u₀)
    {t₀ : ℝ≥0∞ × ℕ} (hDu₀ : D u₀ = {t₀}) (ht₀ : t₀.1 ≠ ⊤) :
    relaxWithQueue G φ Q D v = paretoFilter (D v ∪ {oplus (φ v u₀) t₀}) := by
  classical
  simp only [relaxWithQueue]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image,
    Finset.mem_singleton]
  constructor
  · rintro (hx | ⟨u, ⟨huQ, hadju, _⟩, t, ⟨htD, _⟩, rfl⟩)
    · exact Or.inl hx
    · have rfl_u : u = u₀ := huniq u huQ hadju
      subst rfl_u
      rw [hDu₀, Finset.mem_singleton] at htD
      exact Or.inr (htD ▸ rfl)
  · rintro (hx | rfl)
    · exact Or.inl hx
    · exact Or.inr ⟨u₀, ⟨hu₀, hadj, hntop⟩, t₀, ⟨hDu₀ ▸ Finset.mem_singleton_self t₀, ht₀⟩, rfl⟩

private theorem alg1BugGraph_step_trace :
    (((alg1LiteralStep alg1BugGraph alg1BugWeight)^[4]
      (initState (0 : Fin 5), ({0} : Finset (Fin 5)))).1) 4 = {(102, 3)} := by
  let D0 : Fin 5 → Finset (ℝ≥0∞ × ℕ) := initState (0 : Fin 5)
  let D1 : Fin 5 → Finset (ℝ≥0∞ × ℕ) := fun
    | 0 => {(0, 0)} | 1 => {(1, 1)} | 2 => {(100, 1)} | 3 => {(⊤, 0)} | 4 => {(⊤, 0)}
  let D2 : Fin 5 → Finset (ℝ≥0∞ × ℕ) := fun
    | 0 => {(0, 0)} | 1 => {(1, 1)} | 2 => {(2, 2)} | 3 => {(101, 2)} | 4 => {(⊤, 0)}
  let D3 : Fin 5 → Finset (ℝ≥0∞ × ℕ) := fun
    | 0 => {(0, 0)} | 1 => {(1, 1)} | 2 => {(2, 2)} | 3 => {(101, 2)} | 4 => {(102, 3)}
  let D4 : Fin 5 → Finset (ℝ≥0∞ × ℕ) := fun
    | 0 => {(0, 0)} | 1 => {(1, 1)} | 2 => {(2, 2)} | 3 => {(3, 3)} | 4 => {(102, 3)}
  have hpareto_2_100 : paretoFilter ({(100, 1), (2, 2)} : Finset (ℝ≥0∞ × ℕ)) = {(2, 2)} :=
    paretoFilter_pair_dom (by rw [tupleLe_iff]; exact ⟨by norm_num, by omega⟩)
      (fun h ↦ by have := congrArg Prod.snd h; omega)
  have hpareto_2_100' : paretoFilter ({(2, 2), (100, 1)} : Finset (ℝ≥0∞ × ℕ)) = {(2, 2)} := by
    rw [Finset.pair_comm]
    exact hpareto_2_100
  have hpareto_3_101 : paretoFilter ({(101, 2), (3, 3)} : Finset (ℝ≥0∞ × ℕ)) = {(3, 3)} :=
    paretoFilter_pair_dom (by rw [tupleLe_iff]; exact ⟨by norm_num, by omega⟩)
      (fun h ↦ by have := congrArg Prod.snd h; omega)
  have hpareto_top (s : ℝ≥0) (l : ℕ) :
      paretoFilter ({(⊤, 0), ((s : ℝ≥0∞), l)} : Finset (ℝ≥0∞ × ℕ)) = {((s : ℝ≥0∞), l)} :=
    paretoFilter_pair_dom (by rw [tupleLe_iff]; exact ⟨le_top, Nat.zero_le l⟩)
      (fun h ↦ ENNReal.coe_ne_top (congrArg Prod.fst h))
  have hadj43 : alg1BugGraph.Adj 4 3 := by decide
  have hadj32 : alg1BugGraph.Adj 3 2 := by decide
  have hadj21 : alg1BugGraph.Adj 2 1 := by decide
  have hadj10 : alg1BugGraph.Adj 1 0 := by decide
  have hadj20 : alg1BugGraph.Adj 2 0 := by decide
  have hstep1 : alg1LiteralStep alg1BugGraph alg1BugWeight (D0, {0}) = (D1, {1, 2}) := by
    have hD1 : relaxWithQueue alg1BugGraph alg1BugWeight {0} D0 = D1 := by
      funext v
      match v with
      | 0 =>
        rw [relaxWithQueue_eq_pareto_of_no_adj (by decide)]
        simp [D0, D1]
      | 1 =>
        rw [relaxWithQueue_eq_pareto_single_adj (u₀ := 0) (by decide) hadj10
          (by simp) (by decide) (initState_self 0) (by simp)]
        rw [initState_of_ne (by decide : (1 : Fin 5) ≠ 0), oplus_eq]
        simpa [D1, alg1BugWeight] using hpareto_top 1 1
      | 2 =>
        rw [relaxWithQueue_eq_pareto_single_adj (u₀ := 0) (by decide) hadj20
          (by simp) (by decide) (initState_self 0) (by simp)]
        rw [initState_of_ne (by decide : (2 : Fin 5) ≠ 0), oplus_eq]
        simpa [D1, alg1BugWeight] using hpareto_top 100 1
      | 3 =>
        rw [relaxWithQueue_eq_pareto_of_no_adj (by decide)]
        dsimp only [D0, D1]
        rw [initState_of_ne (by decide : (3 : Fin 5) ≠ 0), paretoFilter_singleton]
      | 4 =>
        rw [relaxWithQueue_eq_pareto_of_no_adj (by decide)]
        dsimp only [D0, D1]
        rw [initState_of_ne (by decide : (4 : Fin 5) ≠ 0), paretoFilter_singleton]
    rw [alg1LiteralStep_of_ne_empty _ _ _ _ (Finset.singleton_ne_empty _), hD1]
    congr 1
    ext v
    match v with | 0 | 1 | 2 | 3 | 4 => simp [D1]
  have hstep2 : alg1LiteralStep alg1BugGraph alg1BugWeight (D1, {1, 2}) = (D2, {0, 3}) := by
    have hD2 : relaxWithQueue alg1BugGraph alg1BugWeight {1, 2} D1 = D2 := by
      funext v
      match v with
      | 0 => rw [relaxWithQueue_eq_pareto_of_no_adj (by decide)]; simp [D1, D2]
      | 1 => rw [relaxWithQueue_eq_pareto_of_no_adj (by decide)]; simp [D1, D2]
      | 2 =>
        rw [relaxWithQueue_eq_pareto_single_adj (u₀ := 1) (by decide) hadj21
          (by simp [D1]) (by decide) (rfl : D1 1 = {(1, 1)}) (by simp)]
        rw [oplus_eq]
        have heq : (D1 2 ∪ {((1 : ℝ≥0∞) + ↑(alg1BugWeight 2 1), 1 + 1)}) = {(100, 1), (2, 2)} := by
          simp only [D1, alg1BugWeight]; norm_num
        rw [heq, hpareto_2_100]
      | 3 =>
        rw [relaxWithQueue_eq_pareto_single_adj (u₀ := 2) (by decide) hadj32
          (by simp [D1]) (by decide) (rfl : D1 2 = {(100, 1)}) (by simp)]
        rw [oplus_eq]
        have heq : (D1 3 ∪ {((100 : ℝ≥0∞) + ↑(alg1BugWeight 3 2), 1 + 1)}) =
            {(⊤, 0), (((101 : ℝ≥0) : ℝ≥0∞), 2)} := by
          simp only [D1, alg1BugWeight]; norm_num
        rw [heq, hpareto_top 101 2]
        norm_num [D2]
      | 4 => rw [relaxWithQueue_eq_pareto_of_no_adj (by decide)]; simp [D1, D2]
    rw [alg1LiteralStep_of_ne_empty _ _ _ _ (by decide), hD2]
    congr 1
    ext v
    match v with | 0 | 1 | 2 | 3 | 4 => simp [D2]
  have hstep3 : alg1LiteralStep alg1BugGraph alg1BugWeight (D2, {0, 3}) = (D3, {1, 2, 4}) := by
    have hD3 : relaxWithQueue alg1BugGraph alg1BugWeight {0, 3} D2 = D3 := by
      funext v
      match v with
      | 0 => rw [relaxWithQueue_eq_pareto_of_no_adj (by decide)]; simp [D2, D3]
      | 1 =>
        rw [relaxWithQueue_eq_pareto_single_adj (u₀ := 0) (by decide) hadj10
          (by simp [D2]) (by decide) (rfl : D2 0 = {(0, 0)}) (by simp)]
        rw [oplus_eq]
        simp [D2, D3, alg1BugWeight]
      | 2 =>
        rw [relaxWithQueue_eq_pareto_single_adj (u₀ := 0) (by decide) hadj20
          (by simp [D2]) (by decide) (rfl : D2 0 = {(0, 0)}) (by simp)]
        rw [oplus_eq]
        have heq : (D2 2 ∪ {((0 : ℝ≥0∞) + ↑(alg1BugWeight 2 0), 0 + 1)}) = {(2, 2), (100, 1)} := by
          simp only [D2, alg1BugWeight]; norm_num
        rw [heq, hpareto_2_100']
      | 3 => rw [relaxWithQueue_eq_pareto_of_no_adj (by decide)]; simp [D2, D3]
      | 4 =>
        rw [relaxWithQueue_eq_pareto_single_adj (u₀ := 3) (by decide) hadj43
          (by simp [D2]) (by decide) (rfl : D2 3 = {(101, 2)}) (by simp)]
        rw [oplus_eq]
        have heq : (D2 4 ∪ {((101 : ℝ≥0∞) + ↑(alg1BugWeight 4 3), 2 + 1)}) =
            {(⊤, 0), (((102 : ℝ≥0) : ℝ≥0∞), 3)} := by
          simp only [D2, alg1BugWeight]; norm_num
        rw [heq, hpareto_top 102 3]
        norm_num [D3]
    rw [alg1LiteralStep_of_ne_empty _ _ _ _ (by decide), hD3]
    congr 1
    ext v
    match v with | 0 | 1 | 2 | 3 | 4 => simp [D3]
  have hstep4 : alg1LiteralStep alg1BugGraph alg1BugWeight (D3, {1, 2, 4}) = (D4, {0, 3}) := by
    have hD4 : relaxWithQueue alg1BugGraph alg1BugWeight {1, 2, 4} D3 = D4 := by
      funext v
      match v with
      | 0 => rw [relaxWithQueue_eq_pareto_of_no_adj (by decide)]; simp [D3, D4]
      | 1 => rw [relaxWithQueue_eq_pareto_of_no_adj (by decide)]; simp [D3, D4]
      | 2 =>
        rw [relaxWithQueue_eq_pareto_single_adj (u₀ := 1) (by decide) hadj21
          (by simp [D3]) (by decide) (rfl : D3 1 = {(1, 1)}) (by simp)]
        rw [oplus_eq]
        have heq : (D3 2 ∪ {((1 : ℝ≥0∞) + ↑(alg1BugWeight 2 1), 1 + 1)}) = {(2, 2)} := by
          simp only [D3, alg1BugWeight]; norm_num
        rw [heq, paretoFilter_singleton]
      | 3 =>
        rw [relaxWithQueue_eq_pareto_single_adj (u₀ := 2) (by decide) hadj32
          (by simp [D3]) (by decide) (rfl : D3 2 = {(2, 2)}) (by simp)]
        rw [oplus_eq]
        have heq : (D3 3 ∪ {((2 : ℝ≥0∞) + ↑(alg1BugWeight 3 2), 2 + 1)}) = {(101, 2), (3, 3)} := by
          simp only [D3, alg1BugWeight]; norm_num
        rw [heq, hpareto_3_101]
      | 4 => rw [relaxWithQueue_eq_pareto_of_no_adj (by decide)]; simp [D3, D4]
    rw [alg1LiteralStep_of_ne_empty _ _ _ _ (by decide), hD4]
    congr 1
    ext v
    match v with | 0 | 1 | 2 | 3 | 4 => simp [D4]
  change (alg1LiteralStep alg1BugGraph alg1BugWeight
    (alg1LiteralStep alg1BugGraph alg1BugWeight
      (alg1LiteralStep alg1BugGraph alg1BugWeight
        (alg1LiteralStep alg1BugGraph alg1BugWeight (D0, {0}))))).1 4 = {(102, 3)}
  rw [hstep1, hstep2, hstep3, hstep4]

/-- **Counterexample to Algorithm 1 line 458 (`alg:path_length_weight`, `main.tex:458`)**:
on a 5-vertex acyclic digraph with strictly positive edge weights and `W_t = 1 / t`, the
`Q ← {v ∈ V \ Q : (∞, 0) ∉ D[v]}` queue update drops vertex `2` from `Q` after round 2, so after
`n = 4` rounds `alg1Literal` returns `34` at vertex `4` whereas `plwDist` (and `bellmanFordPLW`)
equals `1`. -/
theorem alg1Literal_ne_plwDist_counterexample :
    ∃ (G : Digraph (Fin 5)) (φ : Fin 5 → Fin 5 → ℝ≥0),
      Relation.Acyclic G.Adj ∧ (∀ u v, G.Adj u v → 0 < φ u v) ∧
      alg1Literal G invLengthWeight φ 0 4 ≠ plwDist G invLengthWeight φ 4 0 := by
  refine ⟨alg1BugGraph, alg1BugWeight, alg1BugGraph_acyclic, ?_, ?_⟩
  · intro u v _
    unfold alg1BugWeight
    split_ifs <;> norm_num
  · have halg : alg1Literal alg1BugGraph invLengthWeight alg1BugWeight 0 4 = 34 := by
      have hcard : Fintype.card (Fin 5) - 1 = 4 := rfl
      rw [alg1Literal, hcard, extractDist_eq]
      rw [alg1BugGraph_step_trace, Finset.inf_singleton]
      have h102 : ((102 : ℝ≥0∞), 3) = (((102 : ℝ≥0) : ℝ≥0∞), 3) := by norm_num
      rw [h102, evalTuple_coe, invLengthWeight_eq]
      norm_num
    have h43 : alg1BugGraph.Adj 4 3 := by decide
    have h32 : alg1BugGraph.Adj 3 2 := by decide
    have h21 : alg1BugGraph.Adj 2 1 := by decide
    have h10 : alg1BugGraph.Adj 1 0 := by decide
    let p : Walk alg1BugGraph 4 0 := .cons h43 (.cons h32 (.cons h21 (.single h10)))
    have hdist : plwDist alg1BugGraph invLengthWeight alg1BugWeight 4 0 ≤ 1 := by
      calc
        plwDist alg1BugGraph invLengthWeight alg1BugWeight 4 0
          ≤ (p.totalDist invLengthWeight alg1BugWeight : ℝ≥0∞) := plwDist_le_totalDist p
        _ = 1 := by
          rw [Walk.totalDist_eq, invLengthWeight_eq]
          simp only [p, Walk.length_cons, Walk.length_single, Walk.weightSum_cons,
            Walk.weightSum_single, alg1BugWeight]
          norm_num
    rw [halg]
    intro heq
    rw [← heq] at hdist
    norm_num at hdist

end LiteralAlgorithm1Counterexample

end Papers.arxiv_2411_00819
