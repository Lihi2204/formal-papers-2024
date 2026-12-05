module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Musawi, S. H. Jafari, "Connectivity
   of $3$-distance graphs", arXiv:2403.06132v1, https://arxiv.org/abs/2403.06132v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2403_06132.Basic

import Mathlib.Combinatorics.SimpleGraph.Paths
import Papers.arxiv_2403_06132.Trees

/-!
# Unicyclic Graphs with Cycles of Length at Least $6$

Complete characterizations under standard Lean axioms of $3$-distance graph connectivity for
cycles $C_n$ ($n \ge 7$, $\gcd(n, 3) = 1$), unicyclic graphs whose unique cycle has length
$n \ge 7$ with $\gcd(n, 3) = 1$, and unicyclic graphs whose unique cycle has length $n \ge 6$
with $\gcd(n, 3) = 3$, following S. R. Musawi and S. H. Jafari,
*Connectivity of $3$-distance graphs* (`arXiv:2403.06132v1`).

## Main declarations

- Cycles and $\gcd(n, 3) = 1$ unicyclic graphs: `cycleGraph_dist_eq`,
  `distGraph_three_cycleGraph_connected_of_six_le`, `distGraph_three_cycleGraph_connected`,
  `distGraph_three_connected_of_isUnicyclic_of_gcd_eq_one`,
  `distGraph_three_connected_of_isUnicyclic_simpleCycle_gcd_eq_one`.
- Unicyclic graphs with $n \ge 6$ and $\gcd(n, 3) = 3$:
  `distGraph_three_connected_iff_not_dvd_of_isUnicyclic_of_gcd_eq_three`,
  `distGraph_three_connected_iff_of_isUnicyclic_of_gcd_eq_three`,
  `distGraph_three_connected_iff_of_isUnicyclic_simpleCycle_gcd_eq_three`.
- Explicit $C_6$ models and $C_9$ witness: `c6AdjLeavesGraph`, `c6DistTwoLeavesGraph`,
  `c9TwoLeavesGraph`, `not_exists_htGraph_embedding_c9TwoLeavesGraph`,
  `not_exists_hasThreeInducedCopy_htGraph_c9TwoLeavesGraph`.

## Source correspondence

Section 2 (`main.tex`, lines 194–250):
- `\label{the28}` (lines 194–200): `distGraph_three_cycleGraph_connected`,
  `distGraph_three_connected_of_isUnicyclic_of_gcd_eq_one`,
  `distGraph_three_connected_of_isUnicyclic_simpleCycle_gcd_eq_one`.
- `\label{the29}` (lines 206–249): `c6AdjLeavesGraph`, `c6DistTwoLeavesGraph`,
  `distGraph_three_connected_iff_not_dvd_of_isUnicyclic_of_gcd_eq_three`,
  `distGraph_three_connected_iff_of_isUnicyclic_of_gcd_eq_three`,
  `distGraph_three_connected_iff_of_isUnicyclic_simpleCycle_gcd_eq_three`.

## Formalization Notes

In Case 1 of `\label{the29}` (`main.tex`, line 223,
`arXiv:2403.06132v1`), the proof claims an induced $H_t$ ($\gcd(t, 3) = 1$) whenever $n > 6$;
`c9TwoLeavesGraph` ($n = 9$, $d(0, 4) = 4$) refutes that intermediate claim
(`not_exists_htGraph_embedding_c9TwoLeavesGraph`), while the theorem itself holds via coset merging
(`distGraph_three_connected_iff_of_isUnicyclic_of_gcd_eq_three`).
-/

@[expose] public section

namespace Papers.arxiv_2403_06132
open SimpleGraph

private lemma gcd_three_eq_one_of_not_dvd {t : ℕ} (h : ¬ 3 ∣ t) : Nat.gcd t 3 = 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec]
  rcases (by omega : t % 3 = 1 ∨ t % 3 = 2) with h1 | h2 <;> [rw [h1]; rw [h2]] <;> decide
private lemma not_dvd_three_iff_exists_mod {n : ℕ} :
    ¬ 3 ∣ n ↔ ∃ k : ℕ, n = 3 * k + 1 ∨ n = 3 * k + 2 :=
  ⟨fun h ↦ ⟨n / 3, by omega⟩, fun ⟨_, hk⟩ ↦ by omega⟩

/-! ### 3. Cycle Graph Metric and Unicyclic Graphs with $\gcd(n, 3) = 1$ -/
section CycleAndUnicyclicCoprime
private lemma fin_sub_val {n : ℕ} (a b : Fin n) : (b - a).val = if a.1 ≤ b.1 then b.1 - a.1 else b.1
    + n - a.1 := by
  have hn : 0 < n := a.pos; rw [Fin.sub_def]; dsimp only; split_ifs with h
  · rw [show n - a.1 + b.1 = (b.1 - a.1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show n - a.1 + b.1 = b.1 + n - a.1 by omega, Nat.mod_eq_of_lt (by omega)]
private lemma cycleGraph_walk_mod_add {n : ℕ} (hn : 3 ≤ n) (a : ℕ) :
    ∀ k : ℕ, ∃ p : (cycleGraph n).Walk ⟨a % n, Nat.mod_lt _ (by omega)⟩
      ⟨(a + k) % n, Nat.mod_lt _ (by omega)⟩, p.length = k
  | 0 => ⟨.nil, rfl⟩
  | k + 1 => by
    obtain ⟨p, hp⟩ := cycleGraph_walk_mod_add hn a k
    have hadj : (cycleGraph n).Adj ⟨(a + k) % n, Nat.mod_lt _ (by omega)⟩
        ⟨(a + (k + 1)) % n, Nat.mod_lt _ (by omega)⟩ := by
      rw [cycleGraph_adj']; right; rw [fin_sub_val]; dsimp only
      have hstep : (a + (k + 1)) % n = ((a + k) % n + 1) % n := by
        rw [← Nat.add_assoc, ← Nat.mod_add_mod]
      have := Nat.mod_lt (a + k) (by omega : 0 < n); by_cases hlt : (a + k) % n + 1 < n
      · have hm := hstep.trans (Nat.mod_eq_of_lt hlt); split_ifs <;> omega
      · have hm : (a + (k + 1)) % n = 0 := by
          rw [hstep, show (a + k) % n + 1 = n by omega, Nat.mod_self]
        split_ifs <;> omega
    exact ⟨p.concat hadj, by rw [Walk.length_concat, hp]⟩

/-- Closed-form distance formula on `cycleGraph n` for `3 ≤ n`. -/
theorem cycleGraph_dist_eq {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) : (cycleGraph n).dist i j = min (j -
    i).val (i - j).val := by
  have _ : NeZero n := ⟨by omega⟩
  have hle_dir : ∀ a b : Fin n, (cycleGraph n).dist a b ≤ (b - a).val := fun a b ↦ by
    obtain ⟨p, hp⟩ := cycleGraph_walk_mod_add hn a.1 (b - a).val
    have ha : (⟨a.1 % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = a := Fin.ext (Nat.mod_eq_of_lt a.2)
    have hb : (⟨(a.1 + (b - a).val) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = b := by
      ext; dsimp only; rw [fin_sub_val]; split_ifs with h
      · rw [show a.1 + (b.1 - a.1) = b.1 by omega, Nat.mod_eq_of_lt b.2]
      · rw [show a.1 + (b.1 + n - a.1) = b.1 + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt b.2]
    rw [← hp, ← Walk.length_copy p ha hb]; exact (cycleGraph n).dist_le (p.copy ha hb)
  refine le_antisymm (le_min (hle_dir i j) (SimpleGraph.dist_comm (u := i) (v := j) ▸ hle_dir j i))
    ?_
  have hconn : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩; exact connected_cycleGraph_add_one
  obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist i j
  have hstep : ∀ z u v : Fin n, (cycleGraph n).Adj u v →
      min (v - z).val (z - v).val ≤ min (u - z).val (z - u).val + 1 := fun z u v hadj ↦ by
    rw [cycleGraph_adj'] at hadj; simp only [fin_sub_val] at hadj ⊢; split_ifs at hadj ⊢ <;> omega
  have hwalk : ∀ {a b : Fin n} (w : (cycleGraph n).Walk a b),
      min (b - a).val (a - b).val ≤ w.length := fun w ↦ by
    induction w with
    | nil => simp
    | @cons x y z hadj _ ih =>
      have := hstep z y x hadj.symm; simp only [Walk.length_cons]
      have : min (x - z).val (z - x).val = min (z - x).val (x - z).val := min_comm _ _
      have : min (y - z).val (z - y).val = min (z - y).val (y - z).val := min_comm _ _; omega
  exact hq ▸ hwalk q
private lemma cycleGraph_dist_mod_add {n : ℕ} (hn : 6 ≤ n) (i : Fin n) {k : ℕ} (hk : k ≤ 3) :
    (cycleGraph n).dist i ⟨(i.1 + k) % n, Nat.mod_lt _ (by omega)⟩ = k := by
  rw [cycleGraph_dist_eq (by omega), fin_sub_val, fin_sub_val]; dsimp only
  by_cases hlt : i.1 + k < n
  · have hm : (i.1 + k) % n = i.1 + k := Nat.mod_eq_of_lt hlt; split_ifs <;> omega
  · have hm : (i.1 + k) % n = i.1 + k - n := by
      conv_lhs => rw [show i.1 + k = (i.1 + k - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> omega
private lemma cycleGraph_dist_mod_sub {n : ℕ} (hn : 6 ≤ n) (i : Fin n) {k : ℕ} (hk : k ≤ 3) :
    (cycleGraph n).dist i ⟨(i.1 + n - k) % n, Nat.mod_lt _ (by omega)⟩ = k := by
  rw [cycleGraph_dist_eq (by omega), fin_sub_val, fin_sub_val]; dsimp only; by_cases hk0 : k = 0
  · subst hk0; have hm : (i.1 + n - 0) % n = i.1 := by simp [Nat.mod_eq_of_lt i.2]
    split_ifs <;> omega
  · by_cases hlt : i.1 < k
    · have hm : (i.1 + n - k) % n = i.1 + n - k := Nat.mod_eq_of_lt (by omega); split_ifs <;> omega
    · have hm : (i.1 + n - k) % n = i.1 - k := by
        conv_lhs => rw [show i.1 + n - k = (i.1 - k) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      split_ifs <;> omega
private lemma cycleGraph_dvd_three_dist_iff {n : ℕ} (hn : 3 ≤ n) (hdvd : 3 ∣ n) (i j : Fin n) : 3 ∣
    (cycleGraph n).dist i j ↔ i.1 % 3 = j.1 % 3 := by
  rw [cycleGraph_dist_eq hn]; simp only [fin_sub_val]; split_ifs <;> omega

/-- For `6 ≤ n` and `Nat.gcd n 3 = 1`, the $3$-distance graph of `cycleGraph n` is connected. -/
theorem distGraph_three_cycleGraph_connected_of_six_le {n : ℕ} (hn : 6 ≤ n) (hgcd : Nat.gcd n 3 = 1)
    : ((cycleGraph n).distGraph 3).Connected := by
  have hconn : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩; exact connected_cycleGraph_add_one
  let z0 : Fin n := ⟨0, by omega⟩; let _ : Nonempty (Fin n) := ⟨z0⟩
  let stepFun : ℕ → Fin n := fun m ↦ ⟨(3 * m) % n, Nat.mod_lt _ (by omega)⟩
  have hreach_step : ∀ m : ℕ, ((cycleGraph n).distGraph 3).Reachable z0 (stepFun m) := fun m ↦ by
    induction m with
    | zero => exact Reachable.refl z0
    | succ m ih =>
      have heq : stepFun (m + 1) = ⟨((stepFun m).1 + 3) % n, Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp only [stepFun]; rw [show 3 * (m + 1) = 3 * m + 3 by omega, ← Nat.mod_add_mod]
      rw [heq]; exact ih.trans (((hconn.distGraph_adj_iff_of_pos (by omega)).mpr
        (cycleGraph_dist_mod_add hn (stepFun m) le_rfl)).reachable)
  let mulThree : Fin n → Fin n := fun a ↦ stepFun a.1
  have hinj : Function.Injective mulThree := by
    intro a b hab; have hmod : (3 * a.1) % n = (3 * b.1) % n := congrArg Fin.val hab
    have hcop : Nat.Coprime n 3 := hgcd
    wlog hle : a.1 ≤ b.1 generalizing a b
    · exact (this hab.symm hmod.symm (by omega)).symm
    have hdvd : n ∣ 3 * (b.1 - a.1) := by
      have hdiv_a := (Nat.div_add_mod (3 * a.1) n).symm
      have hdiv_b := (Nat.div_add_mod (3 * b.1) n).symm; rw [← hmod] at hdiv_b
      refine ⟨(3 * b.1) / n - (3 * a.1) / n, ?_⟩; rw [Nat.mul_sub, Nat.mul_sub]; omega
    exact Fin.ext (by
      have := Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_left hdvd) (by omega : b.1 - a.1 < n)
      omega)
  have hsurj := Finite.injective_iff_surjective.mp hinj
  refine ⟨fun u v ↦ ?_⟩; obtain ⟨au, rfl⟩ := hsurj u; obtain ⟨av, rfl⟩ := hsurj v
  exact (hreach_step au.1).symm.trans (hreach_step av.1)

/-- For `7 ≤ n` and `Nat.gcd n 3 = 1`, `D_3(cycleGraph n)` is connected. -/
theorem distGraph_three_cycleGraph_connected {n : ℕ} (hn : 7 ≤ n)
    (hgcd : Nat.gcd n 3 = 1) : ((cycleGraph n).distGraph 3).Connected :=
  distGraph_three_cycleGraph_connected_of_six_le (by omega) hgcd
private lemma cycle_vert_dist_eq {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {u : V} (c : G.Walk u u) (hc : c.IsCycle) (i j : Fin c.length) : G.dist
    (c.getVert i.1) (c.getVert j.1) = (cycleGraph c.length).dist i j := by
  let e := isoCycleGraphOfIsCycle c hc
  exact congrArg ENat.toNat ((edist_coe_toSubgraph_of_isCycle hG hc (e i) (e j)).symm.trans
    (e.edist_eq i j))

/-- If `G` is a unicyclic graph whose unique cycle `c` has length `7 ≤ c.length` and
`Nat.gcd c.length 3 = 1`, then `D_3(G)` is connected. -/
theorem distGraph_three_connected_of_isUnicyclic_of_gcd_eq_one {V : Type*} [Fintype V] {G :
    SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {u : V} {c : G.Walk u u} (hc :
    c.IsCycle) (hn : 7 ≤ c.length) (hgcd : Nat.gcd c.length 3 = 1) : (G.distGraph 3).Connected := by
  let H := c.toSubgraph; let e := isoCycleGraphOfIsCycle c hc
  refine distGraph_three_connected_of_isTInduced hG.1 H (isTInduced_toSubgraph_of_isCycle hG hc 3)
    ((e.distGraph 3).connected_iff.mp (distGraph_three_cycleGraph_connected hn hgcd)) fun x _ ↦ ?_
  let z := unicyclicProj hG x
  have hzH : z ∈ H.verts := c.mem_verts_toSubgraph.mpr
    ((mem_cycleVerts_iff_of_isCycle hG hc).mp (unicyclicProj_mem_cycleVerts hG x))
  let i : Fin c.length := e.symm ⟨z, hzH⟩
  have hzi : c.getVert i.1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzH⟩)
  let j : Fin c.length := ⟨(i.1 + 3) % c.length, Nat.mod_lt _ (by omega)⟩; let y := (e j).1
  have hyC : y ∈ cycleVerts G :=
    (mem_cycleVerts_iff_of_isCycle hG hc).mpr (c.mem_verts_toSubgraph.mp (e j).2)
  have hzy_dist : G.dist z y = 3 := by
    change G.dist z (c.getVert j.1) = 3
    rw [← hzi, cycle_vert_dist_eq hG c hc i j]; exact cycleGraph_dist_mod_add (by omega) i le_rfl
  have hproj_ne : unicyclicProj hG x ≠ unicyclicProj hG y := by
    rw [unicyclicProj_eq_self_of_mem hG hyC]
    intro heq; rw [← heq, SimpleGraph.dist_self] at hzy_dist; omega
  refine ⟨y, (e j).2, ?_⟩
  rw [unicyclic_dist_eq_of_proj_ne hG hproj_ne, unicyclicProj_eq_self_of_mem hG hyC, hzy_dist]
  omega

/-- Unoriented `SimpleCycle G` version of
`distGraph_three_connected_of_isUnicyclic_of_gcd_eq_one`. -/
theorem distGraph_three_connected_of_isUnicyclic_simpleCycle_gcd_eq_one {V : Type*} [Fintype V] {G :
    SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) (γ : SimpleCycle G) (hn : 7 ≤ γ.length)
    (hgcd : Nat.gcd γ.length 3 = 1) : (G.distGraph 3).Connected := by
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq; rw [SimpleCycle.length_ofWalk] at hn hgcd
  exact distGraph_three_connected_of_isUnicyclic_of_gcd_eq_one hG hc hn hgcd
end CycleAndUnicyclicCoprime

/-! ### 4. Unicyclic Graphs with $n \ge 6$ and $\gcd(n, 3) = 3$ -/
section UnicyclicDivisibleByThree
private lemma cycle_two_neighbors {V : Type*} {G : SimpleGraph V} {z : V} (hz : z ∈ cycleVerts G) :
    ∃ c₁ c₂ : V, c₁ ≠ c₂ ∧ c₁ ∈ cycleVerts G ∧ c₂ ∈ cycleVerts G ∧ G.Adj z c₁ ∧ G.Adj z c₂ := by
  classical
  obtain ⟨u, c, hc, hzs⟩ := hz; let cr := c.rotate z hzs; have hcr : cr.IsCycle := hc.rotate hzs
  exact ⟨cr.snd, cr.penultimate, hcr.snd_ne_penultimate,
    ⟨z, cr, hcr, cr.getVert_mem_support 1⟩, ⟨z, cr, hcr, cr.getVert_mem_support (cr.length - 1)⟩,
    cr.adj_snd hcr.not_nil, (cr.adj_penultimate hcr.not_nil).symm⟩
private lemma cycle_inner_of_adj {V : Type*} {G : SimpleGraph V} {z w : V} (hz : z ∈ cycleVerts G)
    (hw : w ∉ cycleVerts G) (hadj : G.Adj z w) : IsInnerNode G z := by
  classical
  obtain ⟨c₁, c₂, h12, hc₁, hc₂, hadj₁, hadj₂⟩ := cycle_two_neighbors hz
  obtain ⟨d₁, d₂, hd12, _, _, hd₁_adj, hd₂_adj⟩ := cycle_two_neighbors hc₁
  obtain ⟨e₁, e₂, he12, _, _, he₁_adj, he₂_adj⟩ := cycle_two_neighbors hc₂
  refine ⟨⟨c₁, c₂, w, h12, fun h ↦ hw (h ▸ hc₁), fun h ↦ hw (h ▸ hc₂), hadj₁, hadj₂, hadj⟩,
    ⟨c₁, c₂, h12, hadj₁, hadj₂,
      if h : d₁ = z then ⟨d₂, fun h' ↦ hd12 (h.trans h'.symm), hd₂_adj⟩ else ⟨d₁, h, hd₁_adj⟩,
      if h : e₁ = z then ⟨e₂, fun h' ↦ he12 (h.trans h'.symm), he₂_adj⟩ else ⟨e₁, h, he₁_adj⟩⟩⟩
private lemma proj_inner_of_ne {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG
    : G.IsUnicyclic) {v : V} (hne : v ≠ unicyclicProj hG v) : IsInnerNode G (unicyclicProj hG v) :=
    by
  obtain ⟨q, _, _⟩ := (reachable_deleteEdges_unicyclicProj hG v).symm.exists_path_of_dist
  have hadj := q.adj_snd (Walk.not_nil_of_ne hne.symm)
  have hw_proj := ((reachable_deleteEdges_cycleEdges_iff hG).mp hadj.symm.reachable).trans
    (unicyclicProj_idem hG v)
  have hw_not : q.snd ∉ cycleVerts G := fun hwC ↦
    hadj.ne ((unicyclicProj_eq_self_of_mem hG hwC).symm.trans hw_proj).symm
  exact cycle_inner_of_adj (unicyclicProj_mem_cycleVerts hG v) hw_not (deleteEdges_le _ hadj)
private lemma proj_isInnerNode {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG
    : G.IsUnicyclic) {a : V} (ha : IsInnerNode G a) : IsInnerNode G (unicyclicProj hG a) := by
  classical
  exact if heq : a = unicyclicProj hG a then heq ▸ ha else proj_inner_of_ne hG heq
private lemma exists_noncycle_adj {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {u : V} {c : G.Walk u u} (hc : c.IsCycle) {x : V} (hxC : x ∈ cycleVerts G)
    (hxI : IsInnerNode G x) : ∃ w : V, w ∉ cycleVerts G ∧ G.Adj x w := by
  by_contra hnot
  have hall : ∀ w : V, G.Adj x w → w ∈ cycleVerts G := fun w hw ↦
    Classical.not_not.mp fun hnw ↦ hnot ⟨w, hnw, hw⟩
  let e := isoCycleGraphOfIsCycle c hc
  have hxH : x ∈ c.toSubgraph.verts :=
    c.mem_verts_toSubgraph.mpr ((mem_cycleVerts_iff_of_isCycle hG hc).mp hxC)
  let ix : Fin c.length := e.symm ⟨x, hxH⟩; have hn3 := hc.three_le_length
  have hInd := isInduced_toSubgraph_of_isCycle hG hc
  have htwo : ∀ w : V, G.Adj x w →
      ∃ j : Fin c.length, (e j).1 = w ∧ ((j - ix).val = 1 ∨ (ix - j).val = 1) := fun w hadj ↦ by
    have hwH : w ∈ c.toSubgraph.verts :=
      c.mem_verts_toSubgraph.mpr ((mem_cycleVerts_iff_of_isCycle hG hc).mp (hall w hadj))
    let j := e.symm ⟨w, hwH⟩
    have hadj_coe : c.toSubgraph.coe.Adj ⟨x, hxH⟩ ⟨w, hwH⟩ := hInd hxH hwH hadj
    exact ⟨j, congrArg Subtype.val (e.apply_symm_apply ⟨w, hwH⟩),
      (cycleGraph_adj'.mp (e.symm.map_rel_iff.mpr hadj_coe)).symm⟩
  obtain ⟨⟨v₁, v₂, v₃, h12, h13, h23, ha1, ha2, ha3⟩, _⟩ := hxI
  obtain ⟨j₁, hj₁, hc1⟩ := htwo v₁ ha1; obtain ⟨j₂, hj₂, hc2⟩ := htwo v₂ ha2
  obtain ⟨j₃, hj₃, hc3⟩ := htwo v₃ ha3
  have : j₁.1 ≠ j₂.1 := fun h ↦ h12 (hj₁.symm.trans (congrArg (fun k ↦ (e k).1)
    (Fin.ext h) |>.trans hj₂))
  have : j₁.1 ≠ j₃.1 := fun h ↦ h13 (hj₁.symm.trans (congrArg (fun k ↦ (e k).1)
    (Fin.ext h) |>.trans hj₃))
  have : j₂.1 ≠ j₃.1 := fun h ↦ h23 (hj₂.symm.trans (congrArg (fun k ↦ (e k).1)
    (Fin.ext h) |>.trans hj₃))
  simp only [fin_sub_val] at hc1 hc2 hc3; split_ifs at hc1 hc2 hc3 <;> omega
private lemma unicyclic_not_conn_all_dvd {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel
    G.Adj] (hG : G.IsUnicyclic) {u : V} {c : G.Walk u u} (hc : c.IsCycle) (hn : 6 ≤ c.length) (hdvd
    : 3 ∣ c.length) (hall : ∀ a b : V, IsInnerNode G a → IsInnerNode G b → 3 ∣ G.dist a b) :
    ¬(G.distGraph 3).Connected := by
  classical
  let e := isoCycleGraphOfIsCycle c hc
  have hcyc_idx : ∀ z : V, z ∈ cycleVerts G → ∃ i : Fin c.length, c.getVert i.1 = z := fun z hz ↦ by
    have hzH := c.mem_verts_toSubgraph.mpr ((mem_cycleVerts_iff_of_isCycle hG hc).mp hz)
    exact ⟨e.symm ⟨z, hzH⟩, congrArg Subtype.val (e.apply_symm_apply ⟨z, hzH⟩)⟩
  have hcyc_dvd3_trans : ∀ z₀ z₁ z₂ : V, z₀ ∈ cycleVerts G → z₁ ∈ cycleVerts G →
      z₂ ∈ cycleVerts G → 3 ∣ G.dist z₀ z₁ → (3 ∣ G.dist z₀ z₂ ↔ 3 ∣ G.dist z₁ z₂) := by
    intro z₀ z₁ z₂ hz₀ hz₁ hz₂ hd01
    obtain ⟨i₀, rfl⟩ := hcyc_idx z₀ hz₀; obtain ⟨i₁, rfl⟩ := hcyc_idx z₁ hz₁
    obtain ⟨i₂, rfl⟩ := hcyc_idx z₂ hz₂
    rw [cycle_vert_dist_eq hG c hc, cycleGraph_dvd_three_dist_iff (by omega) hdvd] at hd01 ⊢
    rw [cycle_vert_dist_eq hG c hc, cycleGraph_dvd_three_dist_iff (by omega) hdvd]; omega
  by_cases hex : ∃ a : V, IsInnerNode G a
  · obtain ⟨a₀, ha₀⟩ := hex; let x₀ := unicyclicProj hG a₀; have hx₀_in := proj_isInnerNode hG ha₀
    have hx₀C : x₀ ∈ cycleVerts G := unicyclicProj_mem_cycleVerts hG a₀
    obtain ⟨i₀, hi₀⟩ := hcyc_idx x₀ hx₀C
    let i₁ : Fin c.length := ⟨(i₀.1 + 1) % c.length, Nat.mod_lt _ (by omega)⟩
    let x₁ := c.getVert i₁.1; have hx₁C : x₁ ∈ cycleVerts G := ⟨u, c, hc, c.getVert_mem_support _⟩
    have hx₀x₁ : G.dist x₀ x₁ = 1 := by
      rw [← hi₀, cycle_vert_dist_eq hG c hc i₀ i₁]; exact cycleGraph_dist_mod_add hn i₀ (by omega)
    let inv : V → Prop := fun v ↦
      3 ∣ G.dist x₀ (unicyclicProj hG v) ∧ 3 ∣ G.dist v (unicyclicProj hG v)
    refine not_connected_of_inv inv
      (u₀ := x₀) (v₀ := x₁) (by simp [inv, unicyclicProj_eq_self_of_mem hG hx₀C])
      (by simp only [inv, unicyclicProj_eq_self_of_mem hG hx₁C, hx₀x₁]; omega)
      fun y₁ y₂ hadj hy₁ ↦ ?_
    have hy12 : G.dist y₁ y₂ = 3 := (hG.1.distGraph_adj_iff_of_pos (by omega)).mp hadj
    let z₁ := unicyclicProj hG y₁; let z₂ := unicyclicProj hG y₂
    have hz₁C : z₁ ∈ cycleVerts G := unicyclicProj_mem_cycleVerts hG y₁
    have hz₂C : z₂ ∈ cycleVerts G := unicyclicProj_mem_cycleVerts hG y₂
    by_cases hsame : z₁ = z₂
    · refine ⟨by change 3 ∣ G.dist x₀ z₂; rw [← hsame]; exact hy₁.1, ?_⟩
      change 3 ∣ G.dist y₂ z₂; rw [← hsame]; let F := G.deleteEdges (cycleEdges G)
      have hdf_eq : ∀ y : V, unicyclicProj hG y = z₁ → F.dist z₁ y = G.dist y z₁ := fun y hy ↦ by
        rw [SimpleGraph.dist_comm (G := G) (u := y) (v := z₁),
          unicyclic_dist_eq_of_proj_eq hG ((unicyclicProj_eq_self_of_mem hG hz₁C).trans hy.symm)]
      have hry₁ : F.Reachable z₁ y₁ := (reachable_deleteEdges_unicyclicProj hG y₁).symm
      have hry₂ : F.Reachable z₁ y₂ := hsame ▸ (reachable_deleteEdges_unicyclicProj hG y₂).symm
      have hdf12 : F.dist y₁ y₂ = 3 := (by rw [← unicyclic_dist_eq_of_proj_eq hG hsame, hy12])
      obtain ⟨c₁, c₂, h12, _, _, hadj₁, hadj₂⟩ := cycle_two_neighbors hz₁C
      rcases junction_innerNode (deleteEdges_le _)
        (deleteEdges_cycleEdges_isAcyclic G) ⟨c₁, c₂, h12, hadj₁, hadj₂⟩
        hry₁ hry₂ (hdf_eq y₁ rfl ▸ hy₁.2) hdf12 with hdiv2 | ⟨p, hp_in, hrp, hzy_eq, hnot3⟩
      · exact hdf_eq y₂ hsame.symm ▸ hdiv2
      · have hp_proj : unicyclicProj hG p = z₁ :=
          ((reachable_deleteEdges_cycleEdges_iff hG).mp hrp.symm).trans
            (unicyclicProj_eq_self_of_mem hG hz₁C)
        have hx₀p := hall x₀ p hx₀_in hp_in
        have hpz₁_div : 3 ∣ G.dist p z₁ := by
          by_cases hzx₀ : z₁ = x₀
          · simpa [hzx₀, SimpleGraph.dist_comm] using hx₀p
          · have hne_xp : unicyclicProj hG x₀ ≠ unicyclicProj hG p := by
              rw [unicyclicProj_eq_self_of_mem hG hx₀C, hp_proj]; exact Ne.symm hzx₀
            have hdecomp := unicyclic_dist_eq_of_proj_ne hG hne_xp
            rw [unicyclicProj_eq_self_of_mem hG hx₀C, hp_proj, SimpleGraph.dist_self] at hdecomp
            have h1 := hy₁.1; change 3 ∣ G.dist x₀ z₁ at h1; omega
        have h1 := hy₁.2; change 3 ∣ G.dist y₁ z₁ at h1
        rw [hdf_eq p hp_proj, hdf_eq y₁ rfl] at hzy_eq; omega
    · have hdecomp := unicyclic_dist_eq_of_proj_ne hG hsame
      change G.dist y₁ y₂ = G.dist y₁ z₁ + G.dist z₁ z₂ + G.dist y₂ z₂ at hdecomp
      have hz12_pos := hG.1.pos_dist_of_ne hsame
      have hy₁_zero : G.dist y₁ z₁ = 0 := by have h1 := hy₁.2; change 3 ∣ G.dist y₁ z₁ at h1; omega
      have hy₂_zero : G.dist y₂ z₂ = 0 := by
        by_contra hne0; have hy₂_ne : y₂ ≠ z₂ := fun heq ↦ hne0 (by simp [heq])
        have := (hcyc_dvd3_trans x₀ z₁ z₂ hx₀C hz₁C hz₂C hy₁.1).mp
          (hall x₀ z₂ hx₀_in (proj_inner_of_ne hG hy₂_ne))
        omega
      have hz12_3 : G.dist z₁ z₂ = 3 := (by omega)
      exact ⟨(hcyc_dvd3_trans x₀ z₁ z₂ hx₀C hz₁C hz₂C hy₁.1).mpr (by rw [hz12_3]),
        by rw [hy₂_zero]; exact dvd_zero 3⟩
  · push Not at hex
    have hallC : ∀ v : V, v ∈ cycleVerts G := fun v ↦
      if hv : v = unicyclicProj hG v then hv ▸ unicyclicProj_mem_cycleVerts hG v
      else False.elim (hex _ (proj_inner_of_ne hG hv))
    let v0 := c.getVert 0; let v1 := c.getVert 1
    have hv01 : G.dist v0 v1 = 1 := by
      have h := cycle_vert_dist_eq hG c hc ⟨0, by omega⟩ ⟨1, by omega⟩
      have h1 := cycleGraph_dist_mod_add hn ⟨0, by omega⟩ (k := 1) (by omega)
      have heq : (⟨(0 + 1) % c.length, Nat.mod_lt _ (by omega)⟩ : Fin c.length) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
      rw [heq] at h1; exact h.trans h1
    refine not_connected_of_inv (fun v ↦ 3 ∣ G.dist v0 v)
      (u₀ := v0) (v₀ := v1) (by simp) (by rw [hv01]; omega) fun y₁ y₂ hadj hy₁ ↦ ?_
    have hy12 : G.dist y₁ y₂ = 3 := (hG.1.distGraph_adj_iff_of_pos (by omega)).mp hadj
    exact (hcyc_dvd3_trans v0 y₁ y₂ (hallC v0) (hallC y₁) (hallC y₂) hy₁).mpr (by rw [hy12])
private lemma connected_of_same_proj {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel
    G.Adj] (hG : G.IsUnicyclic) {u : V} {c : G.Walk u u} (hc : c.IsCycle) (hn : 6 ≤ c.length) {x₀ p
    q : V} (hx₀C : x₀ ∈ cycleVerts G) (hpI : IsInnerNode G p) (hqI : IsInnerNode G q) (hp_proj :
    unicyclicProj hG p = x₀) (hq_proj : unicyclicProj hG q = x₀) (hndvd : ¬ 3 ∣ G.dist p q) :
    (G.distGraph 3).Connected := by
  classical
  have hx₀_supp := (mem_cycleVerts_iff_of_isCycle hG hc).mp hx₀C
  let c₀ := c.rotate x₀ hx₀_supp; have hc₀ : c₀.IsCycle := hc.rotate hx₀_supp
  have hn6 : 6 ≤ c₀.length := (c.length_rotate x₀ hx₀_supp).symm ▸ hn
  let ec : Sym2 V := s(c₀.getVert 3, c₀.getVert 4)
  have hec_edges : ec ∈ c₀.edges := by
    rw [← Walk.adj_toSubgraph_iff_mem_edges, c₀.toSubgraph_adj_iff]; exact ⟨3, rfl, by omega⟩
  have hec_cyc : ec ∈ cycleEdges G := ⟨x₀, c₀, hc₀, hec_edges⟩; let T := G.deleteEdges {ec}
  have hT : T.IsTree := hG.deleteEdge_isTree_of_mem (γ := SimpleCycle.ofWalk c₀ hc₀) hec_edges
  have hFT : G.deleteEdges (cycleEdges G) ≤ T := fun a b h ↦ by
    rw [deleteEdges_adj] at h ⊢; exact ⟨h.1, fun hm ↦ h.2 (Set.mem_singleton_iff.mp hm ▸ hec_cyc)⟩
  let e₀ := isoCycleGraphOfIsCycle c₀ hc₀
  have hc₀_inj : ∀ i j : ℕ, i < c₀.length → j < c₀.length → c₀.getVert i = c₀.getVert j → i = j :=
    fun i j hi hj h ↦ hc₀.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) h
  let πIdx : V → Fin c₀.length := fun v ↦ e₀.symm ⟨unicyclicProj hG v, c₀.mem_verts_toSubgraph.mpr
    ((mem_cycleVerts_iff_of_isCycle hG hc₀).mp (unicyclicProj_mem_cycleVerts hG v))⟩
  have hget_πIdx : ∀ v : V, c₀.getVert (πIdx v).1 = unicyclicProj hG v := fun v ↦
    congrArg Subtype.val (e₀.apply_symm_apply _)
  have hπIdx_x0 : (πIdx x₀).1 = 0 := hc₀_inj _ _ (πIdx x₀).2 (by omega) <| by
    rw [hget_πIdx, unicyclicProj_eq_self_of_mem hG hx₀C, Walk.getVert_zero]
  let sOff : Fin c₀.length → ℤ := fun i ↦ if i.1 ≤ 2 then (i.1 : ℤ) else (i.1 : ℤ) - c₀.length
  have hsOff_x0 : sOff (πIdx x₀) = 0 := (by dsimp only [sOff]; rw [hπIdx_x0]; simp)
  have hsOff_of_proj_x0 : ∀ v : V, unicyclicProj hG v = x₀ → sOff (πIdx v) = 0 := fun v hv ↦ by
    have : πIdx v = πIdx x₀ := (by simp only [πIdx, hv, unicyclicProj_eq_self_of_mem hG hx₀C])
    rw [this, hsOff_x0]
  have hT_adj_of_le1 : ∀ u₁ u₂ : V, (sOff (πIdx u₁)).natAbs ≤ 1 → G.Adj u₁ u₂ → T.Adj u₁ u₂ := by
    intro u₁ u₂ hle1 hadj; rw [deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨hadj, fun heq_ec ↦ ?_⟩
    by_cases hsame : unicyclicProj hG u₁ = unicyclicProj hG u₂
    · have hm := (mem_cycleEdges_iff_of_isCycle hG hc₀).mp (heq_ec ▸ hec_cyc)
      have hu₁C : u₁ ∈ cycleVerts G := ⟨x₀, c₀, hc₀, c₀.fst_mem_support_of_mem_edges hm⟩
      have hu₂C : u₂ ∈ cycleVerts G := ⟨x₀, c₀, hc₀, c₀.snd_mem_support_of_mem_edges hm⟩
      rw [unicyclicProj_eq_self_of_mem hG hu₁C, unicyclicProj_eq_self_of_mem hG hu₂C] at hsame
      exact hadj.ne hsame
    · have hu₁C := (mem_cycleEdges_of_adj_of_unicyclicProj_ne hG hadj hsame).2.1
      have hu₁_get := (hget_πIdx u₁).trans (unicyclicProj_eq_self_of_mem hG hu₁C)
      have hidx_34 : (πIdx u₁).1 = 3 ∨ (πIdx u₁).1 = 4 := by
        rcases Sym2.mem_iff.mp (heq_ec ▸ Sym2.mem_mk_left u₁ u₂ : u₁ ∈ ec) with h3 | h4
        · exact Or.inl (hc₀_inj _ _ (πIdx u₁).2 (by omega) (hu₁_get.trans h3))
        · exact Or.inr (hc₀_inj _ _ (πIdx u₁).2 (by omega) (hu₁_get.trans h4))
      dsimp only [sOff] at hle1; have := (πIdx u₁).2; split_ifs at hle1 <;> omega
  have hsOff_step : ∀ u₁ u₂ : V, G.Adj u₁ u₂ → (sOff (πIdx u₁)).natAbs ≤ 1 →
      (sOff (πIdx u₂) - sOff (πIdx u₁)).natAbs ≤ 1 ∧
      (u₁ ≠ unicyclicProj hG u₁ → πIdx u₂ = πIdx u₁) := fun u₁ u₂ hadj hle1 ↦ by
    by_cases hsame : unicyclicProj hG u₁ = unicyclicProj hG u₂
    · have heq : πIdx u₂ = πIdx u₁ := (by simp only [πIdx, hsame])
      exact ⟨by rw [heq]; simp, fun _ ↦ heq⟩
    · obtain ⟨_, hu₁C, hu₂C⟩ := mem_cycleEdges_of_adj_of_unicyclicProj_ne hG hadj hsame
      refine ⟨?_, fun hne ↦ False.elim (hne (unicyclicProj_eq_self_of_mem hG hu₁C).symm)⟩
      have hd1 : (cycleGraph c₀.length).dist (πIdx u₁) (πIdx u₂) = 1 := by
        rw [← cycle_vert_dist_eq hG c₀ hc₀, hget_πIdx, hget_πIdx,
          unicyclicProj_eq_self_of_mem hG hu₁C, unicyclicProj_eq_self_of_mem hG hu₂C]
        exact dist_eq_one_iff_adj.mpr hadj
      rw [cycleGraph_dist_eq (by omega), fin_sub_val, fin_sub_val] at hd1
      dsimp only [sOff] at hle1 ⊢; have := (πIdx u₁).2; have := (πIdx u₂).2
      split_ifs at hle1 hd1 ⊢ <;> omega
  have hInnerT : ∀ w : V, unicyclicProj hG w = x₀ → IsInnerNode G w → IsInnerNode T w := by
    intro w hw ⟨⟨v₁, v₂, v₃, h12, h13, h23, ha1, ha2, ha3⟩,
      ⟨w₁, w₂, hw12, hwa1, hwa2, ⟨z₁, hz1, hza1⟩, ⟨z₂, hz2, hza2⟩⟩⟩
    have hw_zero := hsOff_of_proj_x0 w hw
    have hw0 : (sOff (πIdx w)).natAbs ≤ 1 := (by rw [hw_zero]; simp)
    have hw₁1 : (sOff (πIdx w₁)).natAbs ≤ 1 := (by have := (hsOff_step w w₁ hwa1 hw0).1; omega)
    have hw₂1 : (sOff (πIdx w₂)).natAbs ≤ 1 := (by have := (hsOff_step w w₂ hwa2 hw0).1; omega)
    exact ⟨⟨v₁, v₂, v₃, h12, h13, h23, hT_adj_of_le1 w v₁ hw0 ha1, hT_adj_of_le1 w v₂ hw0 ha2,
      hT_adj_of_le1 w v₃ hw0 ha3⟩, ⟨w₁, w₂, hw12, hT_adj_of_le1 w w₁ hw0 hwa1,
      hT_adj_of_le1 w w₂ hw0 hwa2, ⟨z₁, hz1, hT_adj_of_le1 w₁ z₁ hw₁1 hza1⟩,
      ⟨z₂, hz2, hT_adj_of_le1 w₂ z₂ hw₂1 hza2⟩⟩⟩
  obtain ⟨t, ht_eq⟩ : ∃ t : ℕ, G.dist p q = t := ⟨G.dist p q, rfl⟩
  have ht1 : 1 ≤ t := by
    by_contra ht0; exact hndvd (by rw [ht_eq, show t = 0 by omega]; exact dvd_zero 3)
  have hp_ne_q : p ≠ q := fun heq ↦ by rw [heq, SimpleGraph.dist_self] at ht_eq; omega
  have hgcd := gcd_three_eq_one_of_not_dvd (ht_eq ▸ hndvd)
  obtain ⟨γ, hγ, hγlen⟩ := ((reachable_deleteEdges_cycleEdges_iff hG).mpr
    (hp_proj.trans hq_proj.symm)).exists_path_of_dist
  have hγ_len_t : γ.length = t := by
    rw [hγlen, ← unicyclic_dist_eq_of_proj_eq hG (hp_proj.trans hq_proj.symm), ht_eq]
  let γT : T.Walk p q := γ.map (Hom.ofLE hFT); have hγT : γT.IsPath := hγ.map Function.injective_id
  obtain ⟨f, hfu0, hfut⟩ := exists_htGraph_embedding_of_isPath hT.isAcyclic
    (hInnerT p hp_proj hpI) (hInnerT q hq_proj hqI) ht1 γT hγT (by simp [γT, hγ_len_t])
  have hf_spine_proj : ∀ i : Fin (t + 1), unicyclicProj hG (f (.u i)) = x₀ := by
    have hdir : ∀ (k : ℕ) (hk : k ≤ t),
        ∃ qk : (htGraph t).Walk (.u ⟨0, by omega⟩) (.u ⟨k, by omega⟩),
          qk.IsPath ∧ (∀ z ∈ qk.support, ∃ (j : ℕ) (_ : j ≤ k), z = .u ⟨j, by omega⟩) ∧
          (∀ (m : ℕ) (_ : m ≤ k), HtVert.u ⟨m, by omega⟩ ∈ qk.support) := by
      intro k; induction k with
      | zero =>
        intro _; refine ⟨.nil, .nil, fun z hz ↦ ⟨0, le_rfl, by simpa using hz⟩, fun m hm ↦ ?_⟩
        have hm0 : m = 0 := (by omega); subst hm0; exact Walk.start_mem_support _
      | succ k ih =>
        intro hk; obtain ⟨qk, hqk, hsubk, hmemk⟩ := ih (by omega)
        have hadj : (htGraph t).Adj (.u ⟨k, by omega⟩) (.u ⟨k + 1, by omega⟩) :=
          htGraph_adj.mpr (Or.inl rfl)
        have hnot : HtVert.u ⟨k + 1, by omega⟩ ∉ qk.support := fun hm ↦ by
          obtain ⟨j, _, hjeq⟩ := hsubk _ hm; have := Fin.mk.inj (HtVert.u.inj hjeq); omega
        refine ⟨qk.concat hadj, hqk.concat hnot hadj, fun z hz ↦ ?_, fun m hm ↦ ?_⟩
        · simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
          rcases hz with hzq | rfl
          · obtain ⟨j, _, rfl⟩ := hsubk z hzq; exact ⟨j, by omega, rfl⟩
          · exact ⟨k + 1, le_rfl, rfl⟩
        · simp only [Walk.support_concat, List.mem_append, List.mem_singleton]
          exact if hmk : m ≤ k then Or.inl (hmemk m hmk)
            else Or.inr (congrArg HtVert.u (Fin.ext (by dsimp; omega)))
    obtain ⟨qt, hqt, _, hmemt⟩ := hdir t le_rfl
    let qtT : T.Walk p q := (qt.map f.toHom).copy hfu0 hfut
    have hqtT : qtT.IsPath := (Walk.isPath_copy _ _ _).mpr (hqt.map (f := f.toHom) f.injective)
    have heq_path : qtT = γT := Subtype.mk.inj
      ((hT.isAcyclic.subsingleton_path p q).elim ⟨qtT, hqtT⟩ ⟨γT, hγT⟩)
    intro i; have hi_qt : f (.u i) ∈ qtT.support := by
      rw [Walk.support_copy, Walk.support_map]; exact List.mem_map_of_mem (hmemt i.1 (by omega))
    rw [heq_path] at hi_qt; have hi_γ : f (.u i) ∈ γ.support := by simpa [γT] using hi_qt
    exact ((reachable_deleteEdges_cycleEdges_iff hG).mp
      ⟨γ.takeUntil (f (.u i)) hi_γ⟩).symm.trans hp_proj
  have hf_adj_G : ∀ {x y : HtVert t}, (htGraph t).Adj x y → G.Adj (f x) (f y) :=
    fun hxy ↦ deleteEdges_le _ (f.map_rel_iff.mpr hxy)
  have hp0 := hsOff_of_proj_x0 p hp_proj; have hq0 := hsOff_of_proj_x0 q hq_proj
  have hf_sOff_nonleaf : ∀ x : HtVert t, x ≠ .a1 → x ≠ .b1 →
      (sOff (πIdx (f x))).natAbs ≤ 1 := fun x hna1 hnb1 ↦ by
    cases x with
    | u i => rw [hsOff_of_proj_x0 _ (hf_spine_proj i)]; simp
    | a2 =>
      have := (hsOff_step p (f .a2) (hfu0 ▸ hf_adj_G (htGraph_adj.mpr (rfl : 0 = 0))) (by omega)).1
      omega
    | a3 =>
      have := (hsOff_step p (f .a3) (hfu0 ▸ hf_adj_G (htGraph_adj.mpr (rfl : 0 = 0))) (by omega)).1
      omega
    | b2 =>
      have := (hsOff_step q (f .b2) (hfut ▸ hf_adj_G (htGraph_adj.mpr (rfl : t = t))) (by omega)).1
      omega
    | b3 =>
      have := (hsOff_step q (f .b3) (hfut ▸ hf_adj_G (htGraph_adj.mpr (rfl : t = t))) (by omega)).1
      omega
    | a1 => exact False.elim (hna1 rfl)
    | b1 => exact False.elim (hnb1 rfl)
  have hf_sOff_bounds : ∀ x y : HtVert t, x ≠ y → (sOff (πIdx (f x))).natAbs ≤ 2 ∧
      (sOff (πIdx (f y))).natAbs ≤ 2 ∧
      ((sOff (πIdx (f x))).natAbs ≤ 1 ∨ (sOff (πIdx (f y))).natAbs ≤ 1) := by
    have hall2 : ∀ z : HtVert t, (sOff (πIdx (f z))).natAbs ≤ 2 := fun z ↦ by
      by_cases hza1 : z = .a1
      · subst hza1; have h2 := hf_sOff_nonleaf .a2 (by intro h; nomatch h) (by intro h; nomatch h)
        have := (hsOff_step (f .a2) (f .a1) (hf_adj_G (htGraph_adj.mpr trivial)) h2).1; omega
      · by_cases hzb1 : z = .b1
        · subst hzb1; have h2 := hf_sOff_nonleaf .b2 (by intro h; nomatch h) (by intro h; nomatch h)
          have := (hsOff_step (f .b2) (f .b1) (hf_adj_G (htGraph_adj.mpr trivial)) h2).1; omega
        · have := hf_sOff_nonleaf z hza1 hzb1; omega
    have hex_leaf1 : (sOff (πIdx (f .a1))).natAbs ≤ 1 ∨ (sOff (πIdx (f .b1))).natAbs ≤ 1 := by
      have hq_or_p : q ≠ x₀ ∨ p ≠ x₀ := by
        by_contra! hboth; exact hp_ne_q (hboth.2.trans hboth.1.symm)
      rcases hq_or_p with hq_ne | hp_ne
      · right
        have hb2 := (hsOff_step q (f .b2) (hfut ▸ hf_adj_G (htGraph_adj.mpr (rfl : t = t)))
          (by omega)).2 (hq_proj ▸ hq_ne)
        have hs := (hsOff_step (f .b2) (f .b1) (hf_adj_G (htGraph_adj.mpr trivial))
          (by rw [hb2, hq0]; simp)).1
        rw [hb2, hq0] at hs; omega
      · left
        have ha2 := (hsOff_step p (f .a2) (hfu0 ▸ hf_adj_G (htGraph_adj.mpr (rfl : 0 = 0)))
          (by omega)).2 (hp_proj ▸ hp_ne)
        have hs := (hsOff_step (f .a2) (f .a1) (hf_adj_G (htGraph_adj.mpr trivial))
          (by rw [ha2, hp0]; simp)).1
        rw [ha2, hp0] at hs; omega
    intro x y hxy; refine ⟨hall2 x, hall2 y, ?_⟩; rcases hex_leaf1 with ha1 | hb1
    · exact if hxb1 : x = .b1 then Or.inr (if hy : y = .a1 then hy ▸ ha1
        else hf_sOff_nonleaf y hy fun hyb1 ↦ hxy (hxb1.trans hyb1.symm))
      else Or.inl (if hx : x = .a1 then hx ▸ ha1 else hf_sOff_nonleaf x hx hxb1)
    · exact if hxa1 : x = .a1 then Or.inr (if hy : y = .b1 then hy ▸ hb1
        else hf_sOff_nonleaf y (fun hya1 ↦ hxy (hxa1.trans hya1.symm)) hy)
      else Or.inl (if hx : x = .b1 then hx ▸ hb1 else hf_sOff_nonleaf x hxa1 hx)
  let arcV : Fin 5 → V := fun m ↦ c₀.getVert ((m.1 + c₀.length - 2) % c₀.length)
  have harcV_adj : ∀ (k : ℕ) (hk : k + 1 < 5), T.Adj (arcV ⟨k, by omega⟩) (arcV ⟨k + 1, hk⟩) := by
    intro k hk; let ik : Fin c₀.length := ⟨(k + c₀.length - 2) % c₀.length, Nat.mod_lt _ (by omega)⟩
    let ik1 : Fin c₀.length := ⟨(k + 1 + c₀.length - 2) % c₀.length, Nat.mod_lt _ (by omega)⟩
    have hadjG : G.Adj (arcV ⟨k, by omega⟩) (arcV ⟨k + 1, hk⟩) := by
      rw [← dist_eq_one_iff_adj]; change G.dist (c₀.getVert ik.1) (c₀.getVert ik1.1) = 1
      rw [cycle_vert_dist_eq hG c₀ hc₀ ik ik1]
      have hik1 : ik1 = ⟨(ik.1 + 1) % c₀.length, Nat.mod_lt _ (by omega)⟩ := by
        ext; dsimp only [ik, ik1]
        rw [show k + 1 + c₀.length - 2 = (k + c₀.length - 2) + 1 by omega, ← Nat.mod_add_mod]
      rw [hik1]; exact cycleGraph_dist_mod_add hn6 ik (by omega)
    rw [deleteEdges_adj, Set.mem_singleton_iff]; refine ⟨hadjG, fun heq_ec ↦ ?_⟩
    have hne3 : ∀ m : Fin 5, arcV m ≠ c₀.getVert 3 := fun m hm ↦ by
      have hinj := hc₀_inj _ _ (Nat.mod_lt _ (by omega)) (by omega) hm; have := m.2
      by_cases hm2 : m.1 < 2
      · rw [Nat.mod_eq_of_lt (by omega)] at hinj; omega
      · rw [show m.1 + c₀.length - 2 = (m.1 - 2) + c₀.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hinj; omega
    have h3_in : c₀.getVert 3 ∈ s(arcV ⟨k, by omega⟩, arcV ⟨k + 1, hk⟩) :=
      heq_ec.symm ▸ Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp h3_in with h1 | h2
    · exact hne3 _ h1.symm
    · exact hne3 _ h2.symm
  have harcV_T_dist : ∀ m₁ m₂ : Fin 5,
      T.dist (arcV m₁) (arcV m₂) ≤ ((m₁.1 : ℤ) - m₂.1).natAbs := by
    have hle_case : ∀ (a b : ℕ) (ha : a < 5) (hb : b < 5), a ≤ b →
        T.dist (arcV ⟨a, ha⟩) (arcV ⟨b, hb⟩) ≤ b - a := by
      intro a b ha hb hab; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d generalizing a with
      | zero => simp
      | succ d ih =>
        have hs1 := (dist_eq_one_iff_adj.mpr (harcV_adj a (by omega))).le
        have hb' : a + 1 + d < 5 := (by omega); have hs2 := ih (a + 1) (by omega) hb' (by omega)
        rw [(Fin.ext (by dsimp; omega) : (⟨a + 1 + d, hb'⟩ : Fin 5) = ⟨a + (d + 1), hb⟩)] at hs2
        have htri := hT.connected.dist_triangle (u := arcV ⟨a, ha⟩)
          (v := arcV ⟨a + 1, by omega⟩) (w := arcV ⟨a + (d + 1), hb⟩)
        omega
    intro m₁ m₂; rcases le_total m₁.1 m₂.1 with h12 | h21
    · have h := hle_case m₁.1 m₂.1 m₁.2 m₂.2 h12; simp only [Fin.eta] at h; omega
    · rw [SimpleGraph.dist_comm (G := T)]
      have h := hle_case m₂.1 m₁.1 m₂.2 m₁.2 h21; simp only [Fin.eta] at h; omega
  have hT_le_G_cyc : ∀ i j : Fin c₀.length, (sOff i).natAbs ≤ 2 → (sOff j).natAbs ≤ 2 →
      ((sOff i).natAbs ≤ 1 ∨ (sOff j).natAbs ≤ 1) →
      T.dist (c₀.getVert i.1) (c₀.getVert j.1) ≤ G.dist (c₀.getVert i.1) (c₀.getVert j.1) := by
    intro i j hi2 hj2 hij1
    have hto_arc : ∀ k : Fin c₀.length, (sOff k).natAbs ≤ 2 →
        ∃ m : Fin 5, (m.1 : ℤ) = sOff k + 2 ∧ c₀.getVert k.1 = arcV m := fun k hk2 ↦ by
      dsimp only [sOff] at hk2 ⊢; have hlt := k.2; split_ifs at hk2 ⊢ with hk_le2
      · refine ⟨⟨k.1 + 2, by omega⟩, rfl, ?_⟩; dsimp only [arcV]
        rw [show k.1 + 2 + c₀.length - 2 = k.1 + c₀.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hlt]
      · refine ⟨⟨k.1 + 2 - c₀.length, by omega⟩, by dsimp; omega, ?_⟩; dsimp only [arcV]
        rw [show (k.1 + 2 - c₀.length) + c₀.length - 2 = k.1 by omega, Nat.mod_eq_of_lt hlt]
    obtain ⟨mi, hmi_val, hmi_eq⟩ := hto_arc i hi2; obtain ⟨mj, hmj_val, hmj_eq⟩ := hto_arc j hj2
    have hG_eq : G.dist (c₀.getVert i.1) (c₀.getVert j.1) = (sOff i - sOff j).natAbs := by
      rw [cycle_vert_dist_eq hG c₀ hc₀ i j, cycleGraph_dist_eq (by omega), fin_sub_val, fin_sub_val]
      dsimp only [sOff] at hi2 hj2 hij1 ⊢; have := i.2; have := j.2
      split_ifs at hi2 hj2 hij1 ⊢ <;> omega
    rw [hG_eq, hmi_eq, hmj_eq]; exact (harcV_T_dist mi mj).trans_eq (by omega)
  have hT_dist_le_F : ∀ a b : V, unicyclicProj hG a = unicyclicProj hG b →
      T.dist a b ≤ G.dist a b := fun a b hsame ↦ by
    obtain ⟨w, hw⟩ :=
      ((reachable_deleteEdges_cycleEdges_iff hG).mpr hsame).exists_walk_length_eq_dist
    rw [unicyclic_dist_eq_of_proj_eq hG hsame, ← hw]; simpa using T.dist_le (w.map (Hom.ofLE hFT))
  have hf_isom : ∀ x y : HtVert t, T.dist (f x) (f y) = G.dist (f x) (f y) := fun x y ↦ by
    refine le_antisymm ?_ ?_
    · by_cases hxy : x = y
      · subst hxy; simp
      · by_cases hsame : unicyclicProj hG (f x) = unicyclicProj hG (f y)
        · exact hT_dist_le_F (f x) (f y) hsame
        · obtain ⟨hx2, hy2, hxy1⟩ := hf_sOff_bounds x y hxy
          have hc_le := hT_le_G_cyc (πIdx (f x)) (πIdx (f y)) hx2 hy2 hxy1
          rw [hget_πIdx, hget_πIdx] at hc_le
          have hdx := hT_dist_le_F (f x) (unicyclicProj hG (f x)) (unicyclicProj_idem hG (f x)).symm
          have hdy : T.dist (unicyclicProj hG (f y)) (f y) ≤
              G.dist (f y) (unicyclicProj hG (f y)) := by
            rw [SimpleGraph.dist_comm (G := T)]
            exact hT_dist_le_F (f y) (unicyclicProj hG (f y)) (unicyclicProj_idem hG (f y)).symm
          have htri1 := hT.connected.dist_triangle (u := f x) (v := unicyclicProj hG (f x))
            (w := f y)
          have htri2 := hT.connected.dist_triangle (u := unicyclicProj hG (f x))
            (v := unicyclicProj hG (f y)) (w := f y)
          rw [unicyclic_dist_eq_of_proj_ne hG hsame]; omega
    · obtain ⟨w, hw⟩ := (hT.connected (f x) (f y)).exists_walk_length_eq_dist
      rw [← hw]; simpa using G.dist_le (w.map (Hom.ofLE (deleteEdges_le _)))
  let fG : Copy (htGraph t) G :=
    ((Hom.ofLE (deleteEdges_le {ec})).toCopy Function.injective_id).comp f.toCopy
  exact connected_of_isom_ht hG.1 ht1 hgcd fG fun x y ↦ by
    have h1 := edist_eq_of_isAcyclic_of_copy hT.isAcyclic (htGraph_connected t).preconnected
      f.toCopy x y
    change (htGraph t).edist x y = T.edist (f x) (f y) at h1
    change (htGraph t).edist x y = G.edist (f x) (f y)
    rw [h1, ← (hT.connected (f x) (f y)).coe_dist_eq_edist, ← (hG.1 (f x) (f y)).coe_dist_eq_edist,
      hf_isom x y]
private lemma exists_cycle_reach {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {u : V} {c : G.Walk u u} (hc : c.IsCycle) (hn : 6 ≤ c.length) (v : V) : ∃ x
    ∈ cycleVerts G, (G.distGraph 3).Reachable v x := by
  let e := isoCycleGraphOfIsCycle c hc
  suffices hrec : ∀ d : ℕ, ∀ w : V, G.dist w (unicyclicProj hG w) = d →
      ∃ x ∈ cycleVerts G, (G.distGraph 3).Reachable w x from hrec _ v rfl
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro w hwd; let z := unicyclicProj hG w; have hzC := unicyclicProj_mem_cycleVerts hG w
    by_cases hd0 : d = 0
    · exact ⟨w, (hG.1.dist_eq_zero_iff.mp (hwd.trans hd0)) ▸ hzC, Reachable.refl w⟩
    · by_cases hd3 : 3 ≤ d
      · obtain ⟨p, _, hplen⟩ := (reachable_deleteEdges_unicyclicProj hG w).exists_path_of_dist
        have hplen_d : p.length = d := by
          rw [hplen, ← unicyclic_dist_eq_of_proj_eq hG (unicyclicProj_idem hG w).symm, hwd]
        let w' := p.getVert 3
        have hw'_proj : unicyclicProj hG w' = z :=
          ((reachable_deleteEdges_cycleEdges_iff hG).mp ⟨p.take 3⟩).symm
        have hd_ww' : G.dist w w' ≤ 3 := by
          have hw3 : (p.take 3).length = 3 := (by simp [hplen_d, hd3])
          simpa [w', hplen_d, hd3, hw3] using
            G.dist_le ((p.take 3).map (Hom.ofLE (deleteEdges_le _)))
        have hd_w'z : G.dist w' z ≤ d - 3 := by
          simpa [w', hplen_d, hd3] using G.dist_le ((p.drop 3).map (Hom.ofLE (deleteEdges_le _)))
        have htri : d ≤ G.dist w w' + G.dist w' z := hwd ▸ hG.1.dist_triangle
        have hadj3 : (G.distGraph 3).Adj w w' :=
          (hG.1.distGraph_adj_iff_of_pos (by omega)).mpr (by omega)
        obtain ⟨x, hxC, hrx⟩ := ih (G.dist w' (unicyclicProj hG w'))
          (by rw [hw'_proj]; omega) w' rfl
        exact ⟨x, hxC, hadj3.reachable.trans hrx⟩
      · have hzH := c.mem_verts_toSubgraph.mpr ((mem_cycleVerts_iff_of_isCycle hG hc).mp hzC)
        let iz : Fin c.length := e.symm ⟨z, hzH⟩
        have hiz_eq : c.getVert iz.1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzH⟩)
        let j : Fin c.length := ⟨(iz.1 + (3 - d)) % c.length, Nat.mod_lt _ (by omega)⟩
        let x := c.getVert j.1; have hxC : x ∈ cycleVerts G := ⟨u, c, hc, c.getVert_mem_support _⟩
        have hzx_dist : G.dist z x = 3 - d := by
          rw [← hiz_eq, cycle_vert_dist_eq hG c hc iz j]
          exact cycleGraph_dist_mod_add hn iz (by omega)
        have hproj_ne : unicyclicProj hG w ≠ unicyclicProj hG x := by
          rw [unicyclicProj_eq_self_of_mem hG hxC]
          intro heq; rw [← heq, SimpleGraph.dist_self] at hzx_dist; omega
        have hwx3 : G.dist w x = 3 := by
          rw [unicyclic_dist_eq_of_proj_ne hG hproj_ne, unicyclicProj_eq_self_of_mem hG hxC,
            SimpleGraph.dist_self, hwd]
          change d + G.dist z x + 0 = 3; omega
        exact ⟨x, hxC, ((hG.1.distGraph_adj_iff_of_pos (by omega)).mpr hwx3).reachable⟩
private lemma reach_cycle_mod_eq {n : ℕ} (hn : 6 ≤ n) {i j : Fin n} (hmod : i.1 % 3 = j.1 % 3) :
    ((cycleGraph n).distGraph 3).Reachable i j := by
  have hconn : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩; exact connected_cycleGraph_add_one
  have hto_base : ∀ k : ℕ, (hk : k < n) →
      ((cycleGraph n).distGraph 3).Reachable ⟨k, hk⟩ ⟨k % 3, by omega⟩ := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk; by_cases hk3 : k < 3
      · rw [(Fin.ext (Nat.mod_eq_of_lt hk3) : (⟨k % 3, by omega⟩ : Fin n) = ⟨k, hk⟩)]
      · have heq : (⟨k, hk⟩ : Fin n) = ⟨((k - 3) + 3) % n, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp; rw [show k - 3 + 3 = k by omega, Nat.mod_eq_of_lt hk])
        have hadj : ((cycleGraph n).distGraph 3).Adj ⟨k - 3, by omega⟩ ⟨k, hk⟩ := by
          rw [heq]; exact (hconn.distGraph_adj_iff_of_pos (by omega)).mpr
            (cycleGraph_dist_mod_add hn ⟨k - 3, by omega⟩ le_rfl)
        have hm : (k - 3) % 3 = k % 3 := by
          conv_rhs => rw [show k = (k - 3) + 3 by omega, Nat.add_mod_right]
        have hrec := ih (k - 3) (by omega) (by omega)
        rw [(Fin.ext hm : (⟨(k - 3) % 3, by omega⟩ : Fin n) = ⟨k % 3, by omega⟩)] at hrec
        exact hadj.symm.reachable.trans hrec
  exact (hto_base i.1 i.2).trans ((Fin.ext hmod :
    (⟨i.1 % 3, by omega⟩ : Fin n) = ⟨j.1 % 3, by omega⟩) ▸ (hto_base j.1 j.2).symm)

/-- For a unicyclic graph `G` whose unique cycle `c` satisfies `6 ≤ c.length` and `3 ∣ c.length`,
`D_3(G)` is connected iff `G` has two inner nodes whose distance is not divisible by `3`. -/
theorem distGraph_three_connected_iff_not_dvd_of_isUnicyclic_of_gcd_eq_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {u : V} {c : G.Walk u u} (hc :
    c.IsCycle) (hn : 6 ≤ c.length) (hgcd : Nat.gcd c.length 3 = 3) : (G.distGraph 3).Connected ↔ ∃ a
    b : V, IsInnerNode G a ∧ IsInnerNode G b ∧ ¬ 3 ∣ G.dist a b := by
  have hdvd : 3 ∣ c.length := hgcd ▸ Nat.gcd_dvd_left c.length 3
  refine ⟨fun hD3 ↦ ?_, fun ⟨a, b, ha, hb, hndvd⟩ ↦ ?_⟩
  · by_contra! hall; exact unicyclic_not_conn_all_dvd hG hc hn hdvd hall hD3
  · let pa := unicyclicProj hG a; let pb := unicyclicProj hG b
    have hpaC : pa ∈ cycleVerts G := unicyclicProj_mem_cycleVerts hG a
    have hpbC : pb ∈ cycleVerts G := unicyclicProj_mem_cycleVerts hG b
    have hpaI := proj_isInnerNode hG ha; have hpbI := proj_isInnerNode hG hb
    by_cases hproj_dvd : 3 ∣ G.dist pa pb
    · by_cases hsame : pa = pb
      · exact connected_of_same_proj hG hc hn hpaC ha hb rfl hsame.symm hndvd
      · have hdecomp := unicyclic_dist_eq_of_proj_ne hG hsame
        change G.dist a b = G.dist a pa + G.dist pa pb + G.dist b pb at hdecomp
        by_cases ha_dvd : 3 ∣ G.dist a pa
        · exact connected_of_same_proj hG hc hn hpbC hb hpbI
            rfl (unicyclicProj_eq_self_of_mem hG hpbC) (by change ¬ 3 ∣ G.dist b pb; omega)
        · exact connected_of_same_proj hG hc hn hpaC ha hpaI
            rfl (unicyclicProj_eq_self_of_mem hG hpaC) ha_dvd
    · let e := isoCycleGraphOfIsCycle c hc
      let emb := ((isTInduced_toSubgraph_of_isCycle hG hc 3).distGraphEmbedding
        (le_rfl : 3 ≤ 3)).toHom.comp (e.distGraph 3).toCopy.toHom
      have hcoset : ∀ i j : Fin c.length, i.1 % 3 = j.1 % 3 →
          (G.distGraph 3).Reachable (c.getVert i.1) (c.getVert j.1) := fun i j hmod ↦
        (reach_cycle_mod_eq hn hmod).map emb
      have hmerge_at : ∀ z : V, z ∈ cycleVerts G → IsInnerNode G z →
          ∃ i : Fin c.length, c.getVert i.1 = z ∧ (G.distGraph 3).Reachable
            (c.getVert ((i.1 + 1) % 3)) (c.getVert ((i.1 + 2) % 3)) := fun z hzC hzI ↦ by
        obtain ⟨w, hw_not, hzw_adj⟩ := exists_noncycle_adj hG hc hzC hzI
        have hzH := c.mem_verts_toSubgraph.mpr ((mem_cycleVerts_iff_of_isCycle hG hc).mp hzC)
        let i : Fin c.length := e.symm ⟨z, hzH⟩
        have hiz : c.getVert i.1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzH⟩)
        have hw_proj : unicyclicProj hG w = z := by
          have hnot_ec : s(z, w) ∉ cycleEdges G := fun ⟨_, c', hc', he'⟩ ↦
            hw_not ⟨_, c', hc', c'.snd_mem_support_of_mem_edges he'⟩
          exact ((reachable_deleteEdges_cycleEdges_iff hG).mp
            ((deleteEdges_adj.mpr ⟨hzw_adj, hnot_ec⟩).reachable)).symm.trans
            (unicyclicProj_eq_self_of_mem hG hzC)
        have hdist_wz : G.dist w z = 1 := dist_eq_one_iff_adj.mpr hzw_adj.symm
        let j1 : Fin c.length := ⟨(i.1 + c.length - 2) % c.length, Nat.mod_lt _ (by omega)⟩
        let j2 : Fin c.length := ⟨(i.1 + 2) % c.length, Nat.mod_lt _ (by omega)⟩
        have hzj1 : G.dist z (c.getVert j1.1) = 2 := by
          rw [← hiz, cycle_vert_dist_eq hG c hc i j1]; exact cycleGraph_dist_mod_sub hn i (by omega)
        have hzj2 : G.dist z (c.getVert j2.1) = 2 := by
          rw [← hiz, cycle_vert_dist_eq hG c hc i j2]; exact cycleGraph_dist_mod_add hn i (by omega)
        have hw_adj_j : ∀ j : Fin c.length, G.dist z (c.getVert j.1) = 2 →
            (G.distGraph 3).Adj w (c.getVert j.1) := fun j hzj2' ↦ by
          have hjC : c.getVert j.1 ∈ cycleVerts G := ⟨u, c, hc, c.getVert_mem_support j.1⟩
          have hp_ne : unicyclicProj hG w ≠ unicyclicProj hG (c.getVert j.1) := by
            rw [hw_proj, unicyclicProj_eq_self_of_mem hG hjC]
            intro heq; rw [← heq, SimpleGraph.dist_self] at hzj2'; omega
          refine (hG.1.distGraph_adj_iff_of_pos (by omega)).mpr ?_
          rw [unicyclic_dist_eq_of_proj_ne hG hp_ne, hw_proj, unicyclicProj_eq_self_of_mem hG hjC,
            SimpleGraph.dist_self, hdist_wz, hzj2']
        have hm1 : (⟨(i.1 + 1) % 3, by omega⟩ : Fin c.length).1 % 3 = j1.1 % 3 := by
          dsimp only [j1]; rw [Nat.mod_mod_of_dvd _ hdvd]; omega
        have hm2 : j2.1 % 3 = (⟨(i.1 + 2) % 3, by omega⟩ : Fin c.length).1 % 3 := by
          dsimp only [j2]; rw [Nat.mod_mod_of_dvd _ hdvd]; omega
        exact ⟨i, hiz, ((hcoset ⟨(i.1 + 1) % 3, by omega⟩ j1 hm1).trans
          ((hw_adj_j j1 hzj1).symm.reachable.trans (hw_adj_j j2 hzj2).reachable)).trans
          (hcoset j2 ⟨(i.1 + 2) % 3, by omega⟩ hm2)⟩
      obtain ⟨ia, hia, hra⟩ := hmerge_at pa hpaC hpaI
      obtain ⟨ib, hib, hrb⟩ := hmerge_at pb hpbC hpbI
      have hmod_ne : ia.1 % 3 ≠ ib.1 % 3 := fun hmeq ↦ hproj_dvd <| by
        rwa [← hia, ← hib, cycle_vert_dist_eq hG c hc ia ib,
          cycleGraph_dvd_three_dist_iff (by omega) hdvd]
      let base : Fin 3 → V := fun r ↦ c.getVert r.1
      obtain ⟨ra, hra_def⟩ : ∃ ra : Fin 3, ra = ⟨ia.1 % 3, by omega⟩ := ⟨_, rfl⟩
      obtain ⟨rb, hrb_def⟩ : ∃ rb : Fin 3, rb = ⟨ib.1 % 3, by omega⟩ := ⟨_, rfl⟩
      have hrab_ne : ra ≠ rb := fun h ↦ hmod_ne (congrArg Fin.val (hra_def.symm.trans
        (h.trans hrb_def)))
      have hbp : ∀ (r : Fin 3) (i : Fin c.length), r = ⟨i.1 % 3, by omega⟩ →
          (G.distGraph 3).Reachable (c.getVert ((i.1 + 1) % 3)) (c.getVert ((i.1 + 2) % 3)) →
          (G.distGraph 3).Reachable (base ⟨(r.1 + 1) % 3, by omega⟩)
            (base ⟨(r.1 + 2) % 3, by omega⟩) := fun r i hr hi ↦ by
        have h1 : (r.1 + 1) % 3 = (i.1 + 1) % 3 := (by rw [hr]; dsimp; omega)
        have h2 : (r.1 + 2) % 3 = (i.1 + 2) % 3 := (by rw [hr]; dsimp; omega)
        dsimp only [base]; rwa [h1, h2]
      have hbase_pair_a := hbp ra ia hra_def hra; have hbase_pair_b := hbp rb ib hrb_def hrb
      have hall_base : ∀ r : Fin 3, (G.distGraph 3).Reachable (base 0) (base r) := by
        fin_cases ra <;> fin_cases rb <;> try exact False.elim (hrab_ne rfl)
        all_goals
          dsimp at hbase_pair_a hbase_pair_b
          change (G.distGraph 3).Reachable _ _ at hbase_pair_a hbase_pair_b
          intro r; fin_cases r <;> dsimp
          · exact Reachable.refl _
          · first
              | exact hbase_pair_a
              | exact hbase_pair_b
              | exact hbase_pair_b.symm.trans hbase_pair_a.symm
              | exact hbase_pair_a.symm.trans hbase_pair_b.symm
          · first
              | exact hbase_pair_a.symm
              | exact hbase_pair_b.symm
              | exact hbase_pair_b.trans hbase_pair_a
              | exact hbase_pair_a.trans hbase_pair_b
      have hall_cyc : ∀ x ∈ cycleVerts G, (G.distGraph 3).Reachable (base 0) x := fun x hxC ↦ by
        have hxH := c.mem_verts_toSubgraph.mpr ((mem_cycleVerts_iff_of_isCycle hG hc).mp hxC)
        let ix : Fin c.length := e.symm ⟨x, hxH⟩
        have hix : c.getVert ix.1 = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxH⟩)
        rw [← hix]; exact (hall_base ⟨ix.1 % 3, by omega⟩).trans
          (hcoset ⟨ix.1 % 3, by omega⟩ ix (by dsimp; omega))
      let _ : Nonempty V := hG.1.nonempty; refine ⟨fun x y ↦ ?_⟩
      obtain ⟨cx, hcxC, hrx⟩ := exists_cycle_reach hG hc hn x
      obtain ⟨cy, hcyC, hry⟩ := exists_cycle_reach hG hc hn y
      exact (hrx.trans ((hall_cyc cx hcxC).symm.trans (hall_cyc cy hcyC))).trans hry.symm

/-- For a unicyclic graph `G` with unique cycle `c` of length `6 ≤ c.length` and
`Nat.gcd c.length 3 = 3`, `D_3(G)` is connected iff `G` contains two inner nodes at distance
`3 * k + 1` or `3 * k + 2` for some `k : ℕ`. -/
theorem distGraph_three_connected_iff_of_isUnicyclic_of_gcd_eq_three {V : Type*} [Fintype V] {G :
    SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) {u : V} {c : G.Walk u u} (hc :
    c.IsCycle) (hn : 6 ≤ c.length) (hgcd : Nat.gcd c.length 3 = 3) : (G.distGraph 3).Connected ↔ ∃ a
    b : V, IsInnerNode G a ∧ IsInnerNode G b ∧ ∃ k : ℕ, G.dist a b = 3 * k + 1 ∨ G.dist a b = 3 * k
    + 2 := by
  simp_rw [distGraph_three_connected_iff_not_dvd_of_isUnicyclic_of_gcd_eq_three hG hc hn hgcd,
    not_dvd_three_iff_exists_mod]

/-- Unoriented `SimpleCycle G` version of
`distGraph_three_connected_iff_of_isUnicyclic_of_gcd_eq_three`. -/
theorem distGraph_three_connected_iff_of_isUnicyclic_simpleCycle_gcd_eq_three {V : Type*} [Fintype
    V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) (γ : SimpleCycle G) (hn : 6 ≤
    γ.length) (hgcd : Nat.gcd γ.length 3 = 3) : (G.distGraph 3).Connected ↔ ∃ a b : V, IsInnerNode G
    a ∧ IsInnerNode G b ∧ ∃ k : ℕ, G.dist a b = 3 * k + 1 ∨ G.dist a b = 3 * k + 2 := by
  obtain ⟨u, c, hc, rfl⟩ := γ.exists_ofWalk_eq; rw [SimpleCycle.length_ofWalk] at hn hgcd
  exact distGraph_three_connected_iff_of_isUnicyclic_of_gcd_eq_three hG hc hn hgcd
end UnicyclicDivisibleByThree

/-! ### 5. Explicit $C_6$ Model Graphs and $C_9$ Proof-Step Witness -/
section ConcreteUnicyclicModels

/-- Adjacency for `cycleGraph n` (`0..n-1`) plus leaves `n` at `r₁` and `n + 1` at `r₂`. -/
def cyclePlusTwoLeavesAdj (n r₁ r₂ : ℕ) (u v : Fin (n + 2)) : Prop :=
  if hu : u.1 < n then if hv : v.1 < n then (cycleGraph n).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩
    else (v.1 = n ∧ u.1 = r₁) ∨ (v.1 = n + 1 ∧ u.1 = r₂)
  else if v.1 < n then (u.1 = n ∧ v.1 = r₁) ∨ (u.1 = n + 1 ∧ v.1 = r₂) else False

/-- Decidable adjacency instance for `cyclePlusTwoLeavesAdj`. -/
instance instDecCyclePlusAdj (n r₁ r₂ : ℕ) :
    DecidableRel (cyclePlusTwoLeavesAdj n r₁ r₂) := fun _ _ ↦ by
  unfold cyclePlusTwoLeavesAdj; infer_instance

/-- Simple graph on `Fin (n + 2)` formed by `cycleGraph n` plus pendant leaves at `r₁, r₂`. -/
def cyclePlusTwoLeaves (n r₁ r₂ : ℕ) : SimpleGraph (Fin (n + 2)) where
  Adj := cyclePlusTwoLeavesAdj n r₁ r₂
  symm := ⟨fun _ _ h ↦ by
    unfold cyclePlusTwoLeavesAdj at h ⊢; split_ifs at h ⊢
    · exact (cycleGraph n).adj_symm h
    all_goals exact h⟩
  loopless := ⟨fun _ h ↦ by
    unfold cyclePlusTwoLeavesAdj at h; split_ifs at h; exact SimpleGraph.irrefl (cycleGraph n) h⟩

/-- Decidable adjacency instance for `cyclePlusTwoLeaves`. -/
instance instDecidableRelCyclePlusTwoLeaves (n r₁ r₂ : ℕ) :
    DecidableRel (cyclePlusTwoLeaves n r₁ r₂).Adj :=
  instDecCyclePlusAdj n r₁ r₂
private def cycleEmbedPlus (n r₁ r₂ : ℕ) : cycleGraph n ↪g cyclePlusTwoLeaves n r₁ r₂ where
  toEmbedding := ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  map_rel_iff' {i j} := by
    change cyclePlusTwoLeavesAdj n r₁ r₂ ⟨i.1, _⟩ ⟨j.1, _⟩ ↔ (cycleGraph n).Adj i j
    simp [cyclePlusTwoLeavesAdj, i.2, j.2]
private lemma cyclePlus_connected {n r₁ r₂ : ℕ} (hn : 3 ≤ n) (hr₁ : r₁ < n) (hr₂ : r₂ < n) :
    (cyclePlusTwoLeaves n r₁ r₂).Connected := by
  have hconn_cyc : (cycleGraph n).Connected := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩; exact connected_cycleGraph_add_one
  let emb := (cycleEmbedPlus n r₁ r₂).toHom
  let z0 : Fin (n + 2) := ⟨0, by omega⟩; let _ : Nonempty (Fin (n + 2)) := ⟨z0⟩
  have hto0 : ∀ x : Fin (n + 2), (cyclePlusTwoLeaves n r₁ r₂).Reachable z0 x := fun x ↦ by
    by_cases hx : x.1 < n
    · exact (hconn_cyc ⟨0, by omega⟩ ⟨x.1, hx⟩).map emb
    · by_cases hxn : x.1 = n
      · have hadj : (cyclePlusTwoLeaves n r₁ r₂).Adj ⟨r₁, by omega⟩ x := by
          change cyclePlusTwoLeavesAdj n r₁ r₂ _ _; simp [cyclePlusTwoLeavesAdj, hr₁, hxn]
        exact ((hconn_cyc ⟨0, by omega⟩ ⟨r₁, hr₁⟩).map emb).trans hadj.reachable
      · have hxn1 : x.1 = n + 1 := (by omega)
        have hadj : (cyclePlusTwoLeaves n r₁ r₂).Adj ⟨r₂, by omega⟩ x := by
          change cyclePlusTwoLeavesAdj n r₁ r₂ _ _; simp [cyclePlusTwoLeavesAdj, hr₂, hxn1]
        exact ((hconn_cyc ⟨0, by omega⟩ ⟨r₂, hr₂⟩).map emb).trans hadj.reachable
  exact ⟨fun u v ↦ (hto0 u).symm.trans (hto0 v)⟩
private lemma exists_cycle_cyclePlus {n r₁ r₂ : ℕ} (hn : 3 ≤ n) : ∃ (u : Fin (n + 2)) (c :
    (cyclePlusTwoLeaves n r₁ r₂).Walk u u), c.IsCycle ∧ c.length = n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  let emb := cycleEmbedPlus (m + 3) r₁ r₂
  exact ⟨emb 0, (cycleGraph.cycle m).map emb.toHom, cycleGraph.isCycle_cycle.map emb.injective,
    by simp⟩

/-- Unicyclic $8$-vertex graph: $C_6$ (`0..5`) with leaves `6, 7` at adjacent vertices `0, 1`. -/
def c6AdjLeavesGraph : SimpleGraph (Fin 8) := cyclePlusTwoLeaves 6 0 1

/-- Definitional unfolding of `c6AdjLeavesGraph`. -/
theorem c6AdjLeavesGraph_def : c6AdjLeavesGraph.Adj = cyclePlusTwoLeavesAdj 6 0 1 := rfl
@[simp, grind =]
theorem c6AdjLeavesGraph_adj {u v : Fin 8} :
    c6AdjLeavesGraph.Adj u v ↔ cyclePlusTwoLeavesAdj 6 0 1 u v := Iff.rfl

/-- Decidable adjacency instance for `c6AdjLeavesGraph`. -/
instance instDecidableRelC6AdjLeavesGraphAdj : DecidableRel c6AdjLeavesGraph.Adj :=
  instDecCyclePlusAdj 6 0 1
/-- `c6AdjLeavesGraph` is unicyclic. -/
theorem c6AdjLeavesGraph_isUnicyclic : c6AdjLeavesGraph.IsUnicyclic :=
  isUnicyclic_iff.mpr ⟨cyclePlus_connected (by omega) (by omega) (by omega), by decide⟩
/-- The $3$-distance graph of `c6AdjLeavesGraph` is connected. -/
theorem distGraph_three_c6AdjLeavesGraph_connected : (c6AdjLeavesGraph.distGraph 3).Connected := by
  obtain ⟨u, c, hc, hclen⟩ := exists_cycle_cyclePlus (n := 6) (r₁ := 0) (r₂ := 1) (by omega)
  refine (distGraph_three_connected_iff_not_dvd_of_isUnicyclic_of_gcd_eq_three
    c6AdjLeavesGraph_isUnicyclic hc (hclen ▸ le_rfl) (hclen ▸ by decide)).mpr
    ⟨0, 1, isInnerNode_iff_degree.mpr (by decide), isInnerNode_iff_degree.mpr (by decide), ?_⟩
  rw [dist_eq_one_iff_adj.mpr (by decide : c6AdjLeavesGraph.Adj 0 1)]; omega

/-- Unicyclic $8$-vertex graph: $C_6$ (`0..5`) with leaves `6, 7` at vertices `0, 2`. -/
def c6DistTwoLeavesGraph : SimpleGraph (Fin 8) := cyclePlusTwoLeaves 6 0 2
/-- Definitional unfolding of `c6DistTwoLeavesGraph`. -/
theorem c6DistTwoLeavesGraph_def : c6DistTwoLeavesGraph.Adj = cyclePlusTwoLeavesAdj 6 0 2 := rfl
@[simp, grind =]
theorem c6DistTwoLeavesGraph_adj {u v : Fin 8} :
    c6DistTwoLeavesGraph.Adj u v ↔ cyclePlusTwoLeavesAdj 6 0 2 u v := Iff.rfl
/-- Decidable adjacency instance for `c6DistTwoLeavesGraph`. -/
instance instDecidableRelC6DistTwoLeavesGraphAdj : DecidableRel c6DistTwoLeavesGraph.Adj :=
  instDecCyclePlusAdj 6 0 2
/-- `c6DistTwoLeavesGraph` is unicyclic. -/
theorem c6DistTwoLeavesGraph_isUnicyclic : c6DistTwoLeavesGraph.IsUnicyclic :=
  isUnicyclic_iff.mpr ⟨cyclePlus_connected (by omega) (by omega) (by omega), by decide⟩
/-- The $3$-distance graph of `c6DistTwoLeavesGraph` is connected. -/
theorem distGraph_three_c6DistTwoLeavesGraph_connected : (c6DistTwoLeavesGraph.distGraph
    3).Connected := by
  obtain ⟨u, c, hc, hclen⟩ := exists_cycle_cyclePlus (n := 6) (r₁ := 0) (r₂ := 2) (by omega)
  refine (distGraph_three_connected_iff_not_dvd_of_isUnicyclic_of_gcd_eq_three
    c6DistTwoLeavesGraph_isUnicyclic hc (hclen ▸ le_rfl) (hclen ▸ by decide)).mpr
    ⟨0, 2, isInnerNode_iff_degree.mpr (by decide), isInnerNode_iff_degree.mpr (by decide), ?_⟩
  have hle2 : c6DistTwoLeavesGraph.dist 0 2 ≤ 2 :=
    (c6DistTwoLeavesGraph.dist_le (Walk.cons (by decide : c6DistTwoLeavesGraph.Adj 0 1)
      (Walk.cons (by decide : c6DistTwoLeavesGraph.Adj 1 2) .nil))).trans_eq rfl
  have hpos := c6DistTwoLeavesGraph_isUnicyclic.1.pos_dist_of_ne (u := 0) (v := 2) (by decide)
  have hne1 : c6DistTwoLeavesGraph.dist 0 2 ≠ 1 := fun h1 ↦
    absurd (dist_eq_one_iff_adj.mp h1) (by decide)
  omega

/-- Unicyclic $11$-vertex graph: $C_9$ (`0..8`) with pendant leaves `9` at `0` and `10` at `4`. -/
def c9TwoLeavesGraph : SimpleGraph (Fin 11) := cyclePlusTwoLeaves 9 0 4
/-- Definitional unfolding of `c9TwoLeavesGraph`. -/
theorem c9TwoLeavesGraph_def : c9TwoLeavesGraph.Adj = cyclePlusTwoLeavesAdj 9 0 4 := rfl
@[simp, grind =]
theorem c9TwoLeavesGraph_adj {u v : Fin 11} :
    c9TwoLeavesGraph.Adj u v ↔ cyclePlusTwoLeavesAdj 9 0 4 u v := Iff.rfl
/-- Decidable adjacency instance for `c9TwoLeavesGraph`. -/
instance instDecidableRelC9TwoLeavesGraphAdj : DecidableRel c9TwoLeavesGraph.Adj :=
  instDecCyclePlusAdj 9 0 4
/-- `c9TwoLeavesGraph` is unicyclic. -/
theorem c9TwoLeavesGraph_isUnicyclic : c9TwoLeavesGraph.IsUnicyclic :=
  isUnicyclic_iff.mpr ⟨cyclePlus_connected (by omega) (by omega) (by omega), by decide⟩
/-- `c9TwoLeavesGraph` contains a cycle of length `9`. -/
theorem exists_isCycle_length_nine_c9TwoLeavesGraph :
    ∃ (u : Fin 11) (c : c9TwoLeavesGraph.Walk u u), c.IsCycle ∧ c.length = 9 :=
  exists_cycle_cyclePlus (n := 9) (r₁ := 0) (r₂ := 4) (by omega)
/-- Vertex `0` is an inner node of `c9TwoLeavesGraph`. -/
theorem isInnerNode_c9TwoLeavesGraph_zero : IsInnerNode c9TwoLeavesGraph 0 :=
  isInnerNode_iff_degree.mpr (by decide)
/-- Vertex `4` is an inner node of `c9TwoLeavesGraph`. -/
theorem isInnerNode_c9TwoLeavesGraph_four : IsInnerNode c9TwoLeavesGraph 4 :=
  isInnerNode_iff_degree.mpr (by decide)

/-- Distance between inner nodes `0` and `4` in `c9TwoLeavesGraph` is `4`. -/
theorem c9TwoLeavesGraph_dist_zero_four : c9TwoLeavesGraph.dist 0 4 = 4 := by
  refine le_antisymm ((c9TwoLeavesGraph.dist_le (Walk.cons (by decide : c9TwoLeavesGraph.Adj 0 1)
    (Walk.cons (by decide : c9TwoLeavesGraph.Adj 1 2)
      (Walk.cons (by decide : c9TwoLeavesGraph.Adj 2 3)
        (Walk.cons (by decide : c9TwoLeavesGraph.Adj 3 4) .nil))))).trans_eq rfl) ?_
  let lvl : Fin 11 → ℕ
    | 0 | 9 => 0 | 1 | 8 => 1 | 2 | 7 => 2 | 3 | 6 => 3 | 4 | 5 | 10 => 4
  have hstep : ∀ u v : Fin 11, c9TwoLeavesGraph.Adj u v → lvl v ≤ lvl u + 1 := (by decide)
  have hwalk : ∀ {a b : Fin 11} (p : c9TwoLeavesGraph.Walk a b), lvl b ≤ lvl a + p.length :=
    fun p ↦ by
      induction p with
      | nil => simp
      | @cons x y _ hadj _ ih => have := hstep x y hadj; simp only [Walk.length_cons]; omega
  obtain ⟨p, hp⟩ := c9TwoLeavesGraph_isUnicyclic.1.exists_walk_length_eq_dist 0 4
  have h4 := hwalk p; change 4 ≤ 0 + p.length at h4; omega

/-- The $3$-distance graph of `c9TwoLeavesGraph` is connected. -/
theorem distGraph_three_c9TwoLeavesGraph_connected : (c9TwoLeavesGraph.distGraph 3).Connected := by
  obtain ⟨u, c, hc, hclen⟩ := exists_isCycle_length_nine_c9TwoLeavesGraph
  refine (distGraph_three_connected_iff_not_dvd_of_isUnicyclic_of_gcd_eq_three
    c9TwoLeavesGraph_isUnicyclic hc (hclen ▸ by decide) (hclen ▸ by decide)).mpr
    ⟨0, 4, isInnerNode_c9TwoLeavesGraph_zero, isInnerNode_c9TwoLeavesGraph_four, ?_⟩
  rw [c9TwoLeavesGraph_dist_zero_four]; omega

/-- `c9TwoLeavesGraph` admits no induced embedding of `htGraph t` when `Nat.gcd t 3 = 1`. -/
theorem not_exists_htGraph_embedding_c9TwoLeavesGraph : ¬∃ t : ℕ, Nat.gcd t 3 = 1 ∧ Nonempty
    (htGraph t ↪g c9TwoLeavesGraph) := by
  rintro ⟨t, hgcd, ⟨f⟩⟩; have hcard := Fintype.card_le_of_injective f f.injective
  rw [card_htVert, Fintype.card_fin] at hcard
  have ht1 : 1 ≤ t := by by_contra ht0; rw [show t = 0 by omega] at hgcd; simp at hgcd
  let u0 : HtVert t := .u ⟨0, by omega⟩; let ut : HtVert t := .u ⟨t, by omega⟩
  have hdeg3_all : ∀ v : Fin 11, 3 ≤ c9TwoLeavesGraph.degree v → v = 0 ∨ v = 4 := (by decide)
  have hdeg3_in_c9 : ∀ v : Fin 11, (∃ x y z : Fin 11, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      c9TwoLeavesGraph.Adj v x ∧ c9TwoLeavesGraph.Adj v y ∧ c9TwoLeavesGraph.Adj v z) →
      v = 0 ∨ v = 4 := fun v ⟨x, y, z, hxy, hxz, hyz, hvx, hvy, hvz⟩ ↦ by
    refine hdeg3_all v ?_; rw [← card_neighborFinset_eq_degree]
    have hsub : ({x, y, z} : Finset (Fin 11)) ⊆ c9TwoLeavesGraph.neighborFinset v := fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> exact (mem_neighborFinset _ _ _).mpr ‹_›
    have hc3 : ({x, y, z} : Finset (Fin 11)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
    exact hc3 ▸ Finset.card_le_card hsub
  have hu0_3 := hdeg3_in_c9 (f u0) ⟨f .a2, f .a3, f (.u ⟨1, by omega⟩),
    f.injective.ne (by intro h; nomatch h), f.injective.ne (by intro h; nomatch h),
    f.injective.ne (by intro h; nomatch h),
    f.map_rel_iff.mpr (htGraph_adj.mpr (rfl : (0 : ℕ) = 0)),
    f.map_rel_iff.mpr (htGraph_adj.mpr (rfl : (0 : ℕ) = 0)),
    f.map_rel_iff.mpr (htGraph_adj.mpr (Or.inl rfl))⟩
  have hut_3 := hdeg3_in_c9 (f ut) ⟨f .b2, f .b3, f (.u ⟨t - 1, by omega⟩),
    f.injective.ne (by intro h; nomatch h), f.injective.ne (by intro h; nomatch h),
    f.injective.ne (by intro h; nomatch h),
    f.map_rel_iff.mpr (htGraph_adj.mpr (rfl : t = t)),
    f.map_rel_iff.mpr (htGraph_adj.mpr (rfl : t = t)),
    f.map_rel_iff.mpr (htGraph_adj.mpr (Or.inr (by dsimp; omega)))⟩
  have hfu_ne : f u0 ≠ f ut := f.injective.ne fun h ↦ by
    have := Fin.mk.inj (HtVert.u.inj h); omega
  have hdist_fu : c9TwoLeavesGraph.dist (f u0) (f ut) = 4 := by
    rcases hu0_3 with h0 | h4 <;> rcases hut_3 with h0' | h4'
    · exact False.elim (hfu_ne (h0.trans h0'.symm))
    · rw [h0, h4', c9TwoLeavesGraph_dist_zero_four]
    · rw [h4, h0', SimpleGraph.dist_comm, c9TwoLeavesGraph_dist_zero_four]
    · exact False.elim (hfu_ne (h4.trans h4'.symm))
  have h4_le_t : 4 ≤ t := by
    by_contra hlt4; rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl
    · have hadj := f.map_rel_iff.mpr (htGraph_adj.mpr (Or.inl rfl) : (htGraph 1).Adj u0 ut)
      have := dist_eq_one_iff_adj.mpr hadj; omega
    · have h01 := f.map_rel_iff.mpr (htGraph_adj.mpr (Or.inl rfl) : (htGraph 2).Adj u0 (.u 1))
      have h12 := f.map_rel_iff.mpr (htGraph_adj.mpr (Or.inl rfl) : (htGraph 2).Adj (.u 1) ut)
      have hle2 : c9TwoLeavesGraph.dist (f u0) (f ut) ≤ 2 :=
        (c9TwoLeavesGraph.dist_le (Walk.cons h01 (Walk.cons h12 .nil))).trans_eq rfl
      omega
    · simp at hgcd
  obtain rfl : t = 4 := by omega
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp [card_htVert]⟩
  let iso : htGraph 4 ≃g c9TwoLeavesGraph :=
    { toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := f.map_rel_iff }
  exact c9TwoLeavesGraph_isUnicyclic.not_isAcyclic
    (iso.isAcyclic_iff.mp (htGraph_isTree 4).isAcyclic)

/-- `c9TwoLeavesGraph` contains no $3$-induced copy of `htGraph t` when `Nat.gcd t 3 = 1`. -/
theorem not_exists_hasThreeInducedCopy_htGraph_c9TwoLeavesGraph : ¬∃ t : ℕ, Nat.gcd t 3 = 1 ∧
    HasThreeInducedCopy (htGraph t) c9TwoLeavesGraph := by
  rintro ⟨t, hgcd, ⟨f, hf⟩⟩
  have hInd1 := ((isTInducedCopy_iff_toSubgraph f).mp hf).isInduced (by omega)
  let emb : htGraph t ↪g c9TwoLeavesGraph :=
    { toEmbedding := f.toEmbedding
      map_rel_iff' := fun {x y} ↦
        ⟨fun hadj ↦ f.isoToSubgraph.map_rel_iff.mp
          (hInd1 (f.isoToSubgraph x).2 (f.isoToSubgraph y).2 hadj), f.toHom.map_adj⟩ }
  exact not_exists_htGraph_embedding_c9TwoLeavesGraph ⟨t, hgcd, ⟨emb⟩⟩
end ConcreteUnicyclicModels

end Papers.arxiv_2403_06132
