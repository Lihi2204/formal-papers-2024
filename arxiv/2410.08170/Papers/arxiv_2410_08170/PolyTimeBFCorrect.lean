module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D Ellis Hershkowitz, Richard Z Huang,
   "Simple Length-Constrained Minimum Spanning Trees", arXiv:2410.08170,
   https://arxiv.org/abs/2410.08170. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08170.PolyTimeBellmanFord
import Mathlib.Tactic.Linarith

/-!
# Correctness of Deterministic Bellman-Ford and Nearest-Sampled Selection

This module proves that the deterministic polynomial-time Bellman-Ford subroutines defined in
`Papers.arxiv_2410_08170.PolyTimeBellmanFord` satisfy every hypothesis of `diameter_prob_with_ge`
and `expectedWeight_with_le` from `Diameter.lean` and `WeightAnalysis.lean`.

## Main results

* `bfDistFromLayers_eq_hopDist`: Bellman-Ford computes exact `h`-hop shortest-path distances
  `d^(h)(u, v)` on any valid `LCMSTInstance`.
* `detPathGraph_le`, `detPathGraph_edist_le`, `detPathGraph_edgeWeightSum_le`: reconstructed
  path subgraphs lie in `G`, have hop distance `≤ h`, and have edge-weight sum `≤ d^(h)(u, v)`.
* `detNearestRaw_eq_detNearest`, `detNearest_mem`, `detNearest_min`: deterministic nearest
  sampled vertex selection lies in `S` and minimizes `d^(h)(u, ·)` over `S`.
-/

public section

namespace Papers.arxiv_2410_08170

open SimpleGraph

/-- Natural-number total edge weight of a graph walk. -/
def walkWeightNat {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℕ) :
    ∀ {u v : V}, G.Walk u v → ℕ
  | _, _, .nil => 0
  | u, _, .cons (v := x) _ rest => w s(u, x) + walkWeightNat w rest

private lemma walkWeightNat_cast {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℕ)
    {u v : V} (p : G.Walk u v) :
    (walkWeightNat w p : ℝ) = walkWeight (fun e => (w e : ℝ)) p := by
  induction p with
  | nil => simp [walkWeightNat, walkWeight_nil]
  | cons _ rest ih => simp [walkWeightNat, walkWeight_cons, ih]

private lemma walkWeightNat_concat {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℕ)
    {u x v : V} (p : G.Walk u x) (hadj : G.Adj x v) :
    walkWeightNat w (p.concat hadj) = walkWeightNat w p + w s(x, v) := by
  induction p with
  | nil =>
    change walkWeightNat w (Walk.cons hadj Walk.nil) = 0 + w s(_, _)
    simp [walkWeightNat]
  | cons _ rest ih =>
    simp [walkWeightNat, ih, add_assoc]

private lemma bfBetter_le_left {a b : Option (ℕ × ℕ)} {p : ℕ × ℕ} (ha : a = some p) :
    ∃ q, bfBetter a b = some q ∧ q.1 ≤ p.1 := by
  subst ha
  cases b with
  | none => exact ⟨p, bfBetter_some_none p, le_rfl⟩
  | some pb =>
    rw [bfBetter_some_some]
    split_ifs with h
    · exact ⟨pb, rfl, h.le⟩
    · exact ⟨p, rfl, le_rfl⟩

private lemma bfBetter_le_right {a b : Option (ℕ × ℕ)} {p : ℕ × ℕ} (hb : b = some p) :
    ∃ q, bfBetter a b = some q ∧ q.1 ≤ p.1 := by
  subst hb
  cases a with
  | none => exact ⟨p, bfBetter_none_left (some p), le_rfl⟩
  | some pa =>
    rw [bfBetter_some_some]
    split_ifs with h
    · exact ⟨p, rfl, le_rfl⟩
    · exact ⟨pa, rfl, by omega⟩

private lemma bfNextEntry_fold_mono (adj : List (List (Option ℕ)))
    (cur : List (Option (ℕ × ℕ))) (v : ℕ) (xs : List ℕ) (acc : Option (ℕ × ℕ)) :
    ∀ p, acc = some p → ∃ q,
      xs.foldl (fun best x =>
        if x == v then best
        else (cur.getD x none).elim best fun px =>
          ((adj.getD x []).getD v none).elim best fun wxv =>
            bfBetter best (some (px.1 + wxv, x))) acc = some q ∧ q.1 ≤ p.1 := by
  induction xs generalizing acc with
  | nil => intro p hp; exact ⟨p, hp, le_rfl⟩
  | cons x xs ih =>
    intro p hp
    simp only [List.foldl_cons]
    have h1 : ∃ r, (if x == v then acc
        else (cur.getD x none).elim acc fun px =>
          ((adj.getD x []).getD v none).elim acc fun wxv =>
            bfBetter acc (some (px.1 + wxv, x))) = some r ∧ r.1 ≤ p.1 := by
      split_ifs
      · exact ⟨p, hp, le_rfl⟩
      · cases cur.getD x none with
        | none => exact ⟨p, hp, le_rfl⟩
        | some px =>
          cases (adj.getD x []).getD v none with
          | none => exact ⟨p, hp, le_rfl⟩
          | some wxv =>
            dsimp only [Option.elim_some]
            exact bfBetter_le_left hp
    obtain ⟨r, hr, hrle⟩ := h1
    obtain ⟨q, hq, hqle⟩ := ih _ r hr
    exact ⟨q, hq, hqle.trans hrle⟩

private lemma bfNextEntry_fold_le_mem (adj : List (List (Option ℕ)))
    (cur : List (Option (ℕ × ℕ))) (v : ℕ) (xs : List ℕ) (acc : Option (ℕ × ℕ))
    {x : ℕ} (hx : x ∈ xs) (hne : x ≠ v) {px : ℕ × ℕ} (hcx : cur.getD x none = some px)
    {wxv : ℕ} (hax : (adj.getD x []).getD v none = some wxv) :
    ∃ q, xs.foldl (fun best y =>
      if y == v then best
      else (cur.getD y none).elim best fun py =>
        ((adj.getD y []).getD v none).elim best fun wyv =>
          bfBetter best (some (py.1 + wyv, y))) acc = some q ∧ q.1 ≤ px.1 + wxv := by
  induction xs generalizing acc with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · have hne' : (x == v) = false := beq_false_of_ne hne
      simp only [hne', Bool.false_eq_true, ↓reduceIte, hcx, hax, Option.elim_some]
      obtain ⟨r, hr, hrle⟩ := bfBetter_le_right (a := acc) rfl
      obtain ⟨q, hq, hqle⟩ := bfNextEntry_fold_mono adj cur v ys _ r hr
      exact ⟨q, hq, hqle.trans hrle⟩
    · exact ih _ hmem

private lemma bfNextEntry_fold_sound (adj : List (List (Option ℕ)))
    (cur : List (Option (ℕ × ℕ))) (v : ℕ) (xs : List ℕ) (acc : Option (ℕ × ℕ))
    {p : ℕ × ℕ}
    (hp : xs.foldl (fun best x =>
      if x == v then best
      else (cur.getD x none).elim best fun px =>
        ((adj.getD x []).getD v none).elim best fun wxv =>
          bfBetter best (some (px.1 + wxv, x))) acc = some p) :
    acc = some p ∨ ∃ x ∈ xs, x ≠ v ∧ ∃ px wxv, cur.getD x none = some px ∧
      (adj.getD x []).getD v none = some wxv ∧ p = (px.1 + wxv, x) := by
  induction xs generalizing acc with
  | nil => exact Or.inl hp
  | cons x xs ih =>
    simp only [List.foldl_cons] at hp
    rcases ih _ hp with hstep | ⟨y, hy, hne, py, wyv, hcy, hay, heq⟩
    · by_cases hxv : (x == v) = true
      · rw [ite_eq_left hxv] at hstep; exact Or.inl hstep
      · rw [ite_eq_right hxv] at hstep
        cases hcx : cur.getD x none with
        | none => rw [hcx] at hstep; exact Or.inl hstep
        | some px =>
          rw [hcx] at hstep
          cases hax : (adj.getD x []).getD v none with
          | none => rw [hax] at hstep; exact Or.inl hstep
          | some wxv =>
            rw [hax] at hstep
            dsimp only [Option.elim_some] at hstep
            rcases bfBetter_mem hstep with h1 | h2
            · exact Or.inl h1.symm
            · rw [Option.some.injEq] at h2
              exact Or.inr ⟨x, List.mem_cons_self, by simpa [beq_iff_eq] using hxv,
                px, wxv, hcx, hax, h2⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem x hy, hne, py, wyv, hcy, hay, heq⟩

private lemma bfLayers_spec {inst : LCMSTInstance} (hv : inst.Valid) (u : Fin inst.adj.length)
    (k : ℕ) :
    let step := fun layers => bfNextLayer inst.adj (layers.headD []) :: layers
    let ls := step^[k] [bfInit inst.adj.length u.val]
    ls.length = k + 1 ∧
    (∀ layer ∈ ls, layer.length = inst.adj.length) ∧
    (∀ v : Fin inst.adj.length, ∀ w : inst.graph.Walk u v, w.length ≤ k →
      ∃ p, (ls.headD []).getD v.val none = some p ∧ p.1 ≤ walkWeightNat inst.edgeWeightNat w) ∧
    (∀ i < k,
      let hiLayer := ls.getD i []
      let loLayer := ls.getD (i + 1) []
      ∀ v : Fin inst.adj.length, ∀ p, hiLayer.getD v.val none = some p →
        ∃ (prev : Fin inst.adj.length), prev.val = p.2 ∧
          ((prev = v ∧ ∃ q, loLayer.getD v.val none = some q ∧ q.1 = p.1) ∨
           (inst.graph.Adj prev v ∧ ∃ q, loLayer.getD prev.val none = some q ∧
             p.1 = q.1 + inst.edgeWeightNat s(prev, v)))) ∧
    (∀ v : Fin inst.adj.length, ∀ p, (ls.getD k []).getD v.val none = some p →
      v = u ∧ p = (0, u.val)) := by
  intro step
  induction k with
  | zero =>
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro layer hlayer
      simp only [Function.iterate_zero, id_eq, List.mem_singleton] at hlayer
      subst hlayer; simp [bfInit_eq]
    · intro v w hw
      cases w with
      | nil =>
        refine ⟨(0, u.val), ?_, le_rfl⟩
        simp only [Function.iterate_zero, id_eq, List.headD_cons, bfInit_eq]
        rw [list_getD_of_lt _ _ _ (by simp [u.isLt]), List.getElem_map, List.getElem_range]
        simp
      | cons _ _ => simp at hw
    · intro i hi; omega
    · intro v p hp
      simp only [Function.iterate_zero, id_eq] at hp
      rw [list_getD_of_lt [bfInit inst.adj.length u.val] 0 [] (by simp),
        List.getElem_cons_zero, bfInit_eq] at hp
      rw [list_getD_of_lt _ _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range] at hp
      by_cases hvu : (v.val == u.val) = true
      · rw [ite_eq_left hvu] at hp
        have hv_eq : v = u := Fin.ext (beq_iff_eq.mp hvu)
        simp only [Option.some.injEq] at hp
        exact ⟨hv_eq, hp.symm⟩
      · rw [ite_eq_right hvu] at hp; cases hp
  | succ k ih =>
    obtain ⟨hlen, hsq, hopt, htrans, hbase⟩ := ih
    set prevLs := step^[k] [bfInit inst.adj.length u.val]
    set cur := prevLs.headD []
    have hcur_eq : cur = prevLs.getD 0 [] := by
      dsimp only [cur]
      cases hpl : prevLs with
      | nil => rw [hpl] at hlen; simp at hlen
      | cons hd tl =>
        simp
    have hls_eq :
        step^[k + 1] [bfInit inst.adj.length u.val] = bfNextLayer inst.adj cur :: prevLs := by
      rw [Function.iterate_succ_apply']
    rw [hls_eq]
    refine ⟨by simp [hlen], ?_, ?_, ?_, ?_⟩
    · intro layer hlayer
      simp only [List.mem_cons] at hlayer
      rcases hlayer with rfl | hmem
      · simp [bfNextLayer_eq]
      · exact hsq layer hmem
    · intro v w hw
      have hhead : ((bfNextLayer inst.adj cur :: prevLs).headD []).getD v.val none =
          bfNextEntry inst.adj cur v.val := by
        simp only [List.headD_cons, bfNextLayer_eq]
        rw [list_getD_of_lt _ _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range]
      rw [hhead]
      by_cases hw_le : w.length ≤ k
      · obtain ⟨p0, hp0, hp0le⟩ := hopt v w hw_le
        have hinit : ((cur.getD v.val none).map fun q => (q.1, v.val)) = some (p0.1, v.val) := by
          rw [hp0]; rfl
        rw [bfNextEntry_eq]
        obtain ⟨q, hq, hqle⟩ := bfNextEntry_fold_mono inst.adj cur v.val
          (List.range inst.adj.length) _ (p0.1, v.val) hinit
        exact ⟨q, hq, hqle.trans hp0le⟩
      · have hw_eq : w.length = k + 1 := by omega
        cases w with
        | nil => simp at hw_eq
        | cons hadj rest =>
          have hrev_len : (Walk.cons hadj rest).reverse.length = k + 1 := by
            simpa [SimpleGraph.Walk.length_reverse] using hw_eq
          cases hrev : (Walk.cons hadj rest).reverse with
          | nil => rw [hrev] at hrev_len; simp at hrev_len
          | @cons _ x _ hadj_vx qrev =>
            have hconc : Walk.cons hadj rest = qrev.reverse.concat hadj_vx.symm := by
              have h1 := congrArg SimpleGraph.Walk.reverse hrev
              rw [SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.reverse_cons,
                ← SimpleGraph.Walk.concat_eq_append] at h1
              exact h1
            have hq_len : qrev.reverse.length ≤ k := by
              have := congrArg SimpleGraph.Walk.length hconc
              rw [SimpleGraph.Walk.length_concat] at this
              omega
            obtain ⟨px, hpx, hpxle⟩ := hopt x qrev.reverse hq_len
            have hax : (inst.adj.getD x.val []).getD v.val none =
                some (inst.edgeWeightNat s(x, v)) := by
              have his : (inst.weightMat x v).isSome := hv.adj_iff.mp hadj_vx.symm
              have hwt := hv.edgeWeightNat_eq x v
              rw [← inst.weightMat_eq x v]
              cases hwm : inst.weightMat x v with
              | none => rw [hwm] at his; simp at his
              | some w0 =>
                rw [hwm] at hwt
                simpa using congrArg some hwt.symm
            rw [bfNextEntry_eq]
            obtain ⟨r, hr, hrle⟩ := bfNextEntry_fold_le_mem inst.adj cur v.val
              (List.range inst.adj.length) _ (List.mem_range.mpr x.isLt)
              (fun heq => hadj_vx.symm.ne (Fin.ext heq)) hpx hax
            refine ⟨r, hr, hrle.trans ?_⟩
            rw [hconc, walkWeightNat_concat]
            exact Nat.add_le_add_right hpxle _
    · intro i hi
      cases i with
      | zero =>
        dsimp only
        intro v p hp
        have hget0 : (bfNextLayer inst.adj cur :: prevLs).getD 0 [] = bfNextLayer inst.adj cur :=
          list_getD_of_lt _ 0 [] (by simp)
        have hget1 : (bfNextLayer inst.adj cur :: prevLs).getD 1 [] = prevLs.getD 0 [] := by
          rw [list_getD_of_lt _ 1 [] (by simp; omega),
            list_getD_of_lt prevLs 0 [] (by omega)]
          rfl
        change ((bfNextLayer inst.adj cur :: prevLs).getD 0 []).getD v.val none = some p at hp
        rw [hget0, bfNextLayer_eq] at hp
        rw [list_getD_of_lt _ _ _ (by simp [v.isLt]), List.getElem_map, List.getElem_range,
          bfNextEntry_eq] at hp
        rcases bfNextEntry_fold_sound inst.adj cur v.val (List.range inst.adj.length) _ hp with
          hstay | ⟨x, hx_mem, hne, px, wxv, hcx, hax, rfl⟩
        · cases hcv : cur.getD v.val none with
          | none => rw [hcv] at hstay; cases hstay
          | some q =>
            rw [hcv] at hstay
            simp only [Option.map_some, Option.some.injEq] at hstay
            subst hstay
            refine ⟨v, rfl, Or.inl ⟨rfl, q, ?_, rfl⟩⟩
            change ((bfNextLayer inst.adj cur :: prevLs).getD 1 []).getD v.val none = some q
            rwa [hget1, ← hcur_eq]
        · have hx_lt : x < inst.adj.length := List.mem_range.mp hx_mem
          let prev : Fin inst.adj.length := ⟨x, hx_lt⟩
          have hadj : inst.graph.Adj prev v := by
            rw [hv.adj_iff, inst.weightMat_eq]
            rw [hax]; rfl
          have hwt : inst.edgeWeightNat s(prev, v) = wxv := by
            rw [hv.edgeWeightNat_eq, inst.weightMat_eq, hax]; rfl
          refine ⟨prev, rfl, Or.inr ⟨hadj, px, ?_, by rw [hwt]⟩⟩
          change ((bfNextLayer inst.adj cur :: prevLs).getD 1 []).getD prev.val none = some px
          rwa [hget1, ← hcur_eq]
      | succ i' =>
        have hgetA : (bfNextLayer inst.adj cur :: prevLs).getD (i' + 1) [] = prevLs.getD i' [] := by
          rw [list_getD_of_lt _ (i' + 1) [] (by simp; omega),
            list_getD_of_lt prevLs i' [] (by omega)]
          rfl
        have hgetB : (bfNextLayer inst.adj cur :: prevLs).getD (i' + 2) [] =
            prevLs.getD (i' + 1) [] := by
          rw [list_getD_of_lt _ (i' + 2) [] (by simp; omega),
            list_getD_of_lt prevLs (i' + 1) [] (by omega)]
          rfl
        simpa only [hgetA, hgetB] using htrans i' (by omega)
    · intro v p hp
      have hgetK : (bfNextLayer inst.adj cur :: prevLs).getD (k + 1) [] = prevLs.getD k [] := by
        rw [list_getD_of_lt _ (k + 1) [] (by simp; omega),
          list_getD_of_lt prevLs k [] (by omega)]
        rfl
      rw [hgetK] at hp
      exact hbase v p hp

private lemma bfReconstructEdges_spec {inst : LCMSTInstance} (hv : inst.Valid)
    (u v : Fin inst.adj.length) {p : ℕ × ℕ}
    (hp : ((bfLayers inst.adj inst.hopBound u.val).headD []).getD v.val none = some p) :
    ∃ w : inst.graph.Walk u v,
      w.length ≤ min inst.hopBound inst.adj.length ∧
      walkWeightNat inst.edgeWeightNat w = p.1 ∧
      ∀ e ∈ w.edges, ∃ a b : Fin inst.adj.length, e = s(a, b) ∧
        (a.val, b.val) ∈ bfReconstructEdges (bfLayers inst.adj inst.hopBound u.val) v.val ∧
        inst.graph.Adj a b := by
  set K := min inst.hopBound inst.adj.length
  set ls := bfLayers inst.adj inst.hopBound u.val
  have hls_def : ls = (fun layers => bfNextLayer inst.adj (layers.headD []) :: layers)^[K]
      [bfInit inst.adj.length u.val] := bfLayers_eq _ _ _
  obtain ⟨hlen, _, _, htrans, hbase⟩ := bfLayers_spec hv u K
  rw [← hls_def] at hlen htrans hbase
  have hprefix : ∀ m ≤ K,
      ∃ (cur : Fin inst.adj.length) (q : ℕ × ℕ) (w : inst.graph.Walk cur v),
        ((ls.take m).foldl bfReconstructStep (v.val, [])).1 = cur.val ∧
        (ls.getD m []).getD cur.val none = some q ∧
        w.length ≤ m ∧
        p.1 = q.1 + walkWeightNat inst.edgeWeightNat w ∧
        (∀ e ∈ w.edges, ∃ a b : Fin inst.adj.length, e = s(a, b) ∧
          (a.val, b.val) ∈ ((ls.take m).foldl bfReconstructStep (v.val, [])).2 ∧
          inst.graph.Adj a b) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : (ls.getD 0 []).getD v.val none = some p := by
        cases hls : ls with
        | nil => rw [hls] at hlen; simp at hlen
        | cons hd tl =>
          rw [hls] at hp
          simpa [list_getD_of_lt (hd :: tl) 0 [] (by simp)] using hp
      exact ⟨v, p, .nil, rfl, h0, le_rfl, by simp [walkWeightNat], by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨cur, q, w, hcur_eq, hq_at, hw_len, hwt_eq, hedges⟩ := ih (by omega)
      have htake : ls.take (m + 1) = ls.take m ++ [ls.getD m []] := by
        rw [List.take_succ_eq_append_getElem (by omega), list_getD_of_lt ls m [] (by omega)]
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (ls.take m).foldl bfReconstructStep (v.val, [])
      have hacc1 : acc.1 = cur.val := hcur_eq
      obtain ⟨prev, hprev_val, hcase⟩ := htrans m (by omega) cur q hq_at
      rw [bfReconstructStep_eq, hacc1, hq_at]
      dsimp only [Option.elim_some]
      rcases hcase with ⟨rfl, q', hq', hqeq⟩ | ⟨hadj, q', hq', hqeq⟩
      · have hbeq : (q.2 == prev.val) = true := beq_iff_eq.mpr hprev_val.symm
        rw [ite_eq_left hbeq]
        exact ⟨prev, q', w, hacc1, hq', hw_len.trans (Nat.le_succ m),
          by rw [hwt_eq, hqeq], hedges⟩
      · have hne : q.2 ≠ cur.val := by
          rw [← hprev_val]
          intro heq
          exact hadj.ne (Fin.ext heq)
        have hbeq : (q.2 == cur.val) = false := beq_false_of_ne hne
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        refine ⟨prev, q', Walk.cons hadj w, hprev_val.symm, hq',
          by simp only [Walk.length_cons]; omega, ?_, ?_⟩
        · simp only [walkWeightNat]
          omega
        · intro e he
          simp only [Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he'
          · exact ⟨prev, cur, rfl, by simp [hprev_val], hadj⟩
          · obtain ⟨a, b, hab, hmem, hadj_ab⟩ := hedges e he'
            exact ⟨a, b, hab, List.mem_cons_of_mem _ hmem, hadj_ab⟩
  obtain ⟨cur, q, w, _, hqK, hw_len, hwt_eq, hedges⟩ := hprefix K le_rfl
  obtain ⟨rfl, rfl⟩ := hbase cur q hqK
  have hlen1 : ls.length - 1 = K := by omega
  refine ⟨w, hw_len, by simpa [walkWeightNat] using hwt_eq.symm, ?_⟩
  simpa only [bfReconstructEdges_eq, hlen1] using hedges

private lemma bfReconstructEdges_valid_edges {inst : LCMSTInstance} (hv : inst.Valid)
    (u v : Fin inst.adj.length) {a b : ℕ}
    (hmem : (a, b) ∈ bfReconstructEdges (bfLayers inst.adj inst.hopBound u.val) v.val) :
    ∃ (a' b' : Fin inst.adj.length), a'.val = a ∧ b'.val = b ∧ inst.graph.Adj a' b' := by
  set K := min inst.hopBound inst.adj.length
  set ls := bfLayers inst.adj inst.hopBound u.val
  have hls_def : ls = (fun layers => bfNextLayer inst.adj (layers.headD []) :: layers)^[K]
      [bfInit inst.adj.length u.val] := bfLayers_eq _ _ _
  obtain ⟨hlen, _, _, htrans, _⟩ := bfLayers_spec hv u K
  rw [← hls_def] at hlen htrans
  have hlen1 : ls.length - 1 = K := by omega
  rw [bfReconstructEdges_eq, hlen1] at hmem
  suffices ∀ m ≤ K,
      (∀ e ∈ ((ls.take m).foldl bfReconstructStep (v.val, [])).2,
        ∃ a' b' : Fin inst.adj.length, a'.val = e.1 ∧ b'.val = e.2 ∧ inst.graph.Adj a' b') ∧
      ((ls.take m).foldl bfReconstructStep (v.val, [])).1 < inst.adj.length by
    exact (this K le_rfl).1 (a, b) hmem
  intro m
  induction m with
  | zero => intro _; exact ⟨by simp, v.isLt⟩
  | succ m ih =>
    intro hm
    obtain ⟨hed, hlt⟩ := ih (by omega)
    have htake : ls.take (m + 1) = ls.take m ++ [ls.getD m []] := by
      rw [List.take_succ_eq_append_getElem (by omega), list_getD_of_lt ls m [] (by omega)]
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc := (ls.take m).foldl bfReconstructStep (v.val, [])
    let cur : Fin inst.adj.length := ⟨acc.1, hlt⟩
    rw [bfReconstructStep_eq]
    cases hq : (ls.getD m []).getD acc.1 none with
    | none => exact ⟨hed, hlt⟩
    | some q =>
      dsimp only [Option.elim_some]
      obtain ⟨prev, hprev_val, hcase⟩ := htrans m (by omega) cur q hq
      by_cases hbeq : (q.2 == acc.1) = true
      · rw [ite_eq_left hbeq]; exact ⟨hed, hlt⟩
      · rw [ite_eq_right hbeq]
        have hne : prev ≠ cur := by
          intro heq
          apply hbeq
          exact beq_iff_eq.mpr (hprev_val.symm.trans (congrArg Fin.val heq))
        have hadj : inst.graph.Adj prev cur := by
          rcases hcase with ⟨heq, _⟩ | ⟨hadj, _⟩
          · exact (hne heq).elim
          · exact hadj
        refine ⟨?_, hprev_val ▸ prev.isLt⟩
        intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | he'
        · exact ⟨prev, cur, hprev_val, rfl, hadj⟩
        · exact hed e he'

/-- Reconstructed Bellman-Ford paths are subgraphs of `inst.graph`. -/
lemma detPathGraph_le {inst : LCMSTInstance} (hv : inst.Valid) (u v : Fin inst.adj.length) :
    detPathGraph inst u v ≤ inst.graph := by
  intro x y hxy
  rw [detPathGraph_eq, edgeListGraph_adj_iff] at hxy
  rcases hxy.2 with h1 | h2
  · obtain ⟨a', b', ha, hb, hadj⟩ := bfReconstructEdges_valid_edges hv u v h1
    have hxa : x = a' := Fin.ext ha.symm
    have hyb : y = b' := Fin.ext hb.symm
    rwa [hxa, hyb]
  · obtain ⟨a', b', ha, hb, hadj⟩ := bfReconstructEdges_valid_edges hv u v h2
    have hya : y = a' := Fin.ext ha.symm
    have hxb : x = b' := Fin.ext hb.symm
    rw [hxb, hya]
    exact hadj.symm

/-- Exact optimality of Bellman-Ford `h`-hop distances against `hopDist`. -/
lemma bfDistFromLayers_eq_hopDist {inst : LCMSTInstance} (hv : inst.Valid)
    (u v : Fin inst.adj.length) :
    ∃ d : ℕ, bfDistFromLayers (bfLayers inst.adj inst.hopBound u.val) v.val = some d ∧
      (d : ℝ) = hopDist inst.graph inst.edgeWeight inst.hopBound u v := by
  have hed_le : inst.graph.edist u v ≤ (inst.hopBound : ℕ∞) := by
    obtain ⟨T, hT, _⟩ := exists_optSpanningTree hv.feasible inst.edgeWeight
    exact (SimpleGraph.edist_anti hT.le).trans (SimpleGraph.edist_le_ediam.trans hT.ediam_le)
  obtain ⟨w_min, hw_len, hw_eq⟩ := exists_minHopWalk hed_le inst.edgeWeight
  let w_bp := w_min.bypass
  have hbp_len_h : w_bp.length ≤ inst.hopBound :=
    (SimpleGraph.Walk.length_bypass_le_length w_min).trans hw_len
  have hbp_len_n : w_bp.length ≤ inst.adj.length := by
    have hpath := w_min.bypass_isPath
    have hcard : w_bp.support.length ≤ Fintype.card (Fin inst.adj.length) :=
      hpath.support_nodup.length_le_card
    simp only [SimpleGraph.Walk.length_support, Fintype.card_fin] at hcard
    omega
  have hbp_len : w_bp.length ≤ min inst.hopBound inst.adj.length := le_min hbp_len_h hbp_len_n
  have hbp_wt : walkWeight inst.edgeWeight w_bp ≤ walkWeight inst.edgeWeight w_min :=
    walkWeight_bypass_le inst.edgeWeight_nonneg w_min
  set K := min inst.hopBound inst.adj.length
  have hls_def : bfLayers inst.adj inst.hopBound u.val =
      (fun layers => bfNextLayer inst.adj (layers.headD []) :: layers)^[K]
        [bfInit inst.adj.length u.val] := bfLayers_eq _ _ _
  obtain ⟨_, _, hopt, _, _⟩ := bfLayers_spec hv u K
  rw [← hls_def] at hopt
  obtain ⟨p, hp, hple⟩ := hopt v w_bp hbp_len
  obtain ⟨w_rec, hw_rec_len, hw_rec_wt, _⟩ := bfReconstructEdges_spec hv u v hp
  have hdist_eq : bfDistFromLayers (bfLayers inst.adj inst.hopBound u.val) v.val = some p.1 := by
    rw [bfDistFromLayers_eq, hp]; rfl
  refine ⟨p.1, hdist_eq, le_antisymm ?_ ?_⟩
  · have hcast : walkWeight inst.edgeWeight w_bp = (walkWeightNat inst.edgeWeightNat w_bp : ℝ) := by
      have hfun : inst.edgeWeight = fun e => (inst.edgeWeightNat e : ℝ) :=
        funext inst.edgeWeight_eq_cast
      rw [hfun, walkWeightNat_cast]
    calc (p.1 : ℝ)
        ≤ (walkWeightNat inst.edgeWeightNat w_bp : ℝ) := by exact_mod_cast hple
      _ = walkWeight inst.edgeWeight w_bp := hcast.symm
      _ ≤ walkWeight inst.edgeWeight w_min := hbp_wt
      _ = hopDist inst.graph inst.edgeWeight inst.hopBound u v := hw_eq
  · have hle_h : w_rec.length ≤ inst.hopBound := hw_rec_len.trans (Nat.min_le_left _ _)
    have hcast :
        walkWeight inst.edgeWeight w_rec = (walkWeightNat inst.edgeWeightNat w_rec : ℝ) := by
      have hfun : inst.edgeWeight = fun e => (inst.edgeWeightNat e : ℝ) :=
        funext inst.edgeWeight_eq_cast
      rw [hfun, walkWeightNat_cast]
    calc hopDist inst.graph inst.edgeWeight inst.hopBound u v
        ≤ walkWeight inst.edgeWeight w_rec :=
          hopDist_le_walkWeight inst.graph inst.edgeWeight w_rec hle_h
      _ = (walkWeightNat inst.edgeWeightNat w_rec : ℝ) := hcast
      _ = (p.1 : ℝ) := by exact_mod_cast hw_rec_wt

/-- Reconstructed Bellman-Ford paths satisfy the `h`-hop distance bound. -/
lemma detPathGraph_edist_le {inst : LCMSTInstance} (hv : inst.Valid) (u v : Fin inst.adj.length) :
    (detPathGraph inst u v).edist u v ≤ (inst.hopBound : ℕ∞) := by
  obtain ⟨d, hd, _⟩ := bfDistFromLayers_eq_hopDist hv u v
  rw [bfDistFromLayers_eq] at hd
  cases hp : ((bfLayers inst.adj inst.hopBound u.val).headD []).getD v.val none with
  | none => rw [hp] at hd; cases hd
  | some p =>
    obtain ⟨w_rec, hw_rec_len, _, hedges⟩ := bfReconstructEdges_spec hv u v hp
    have hlift : ∀ {x y : Fin inst.adj.length} (q : inst.graph.Walk x y),
        (∀ e ∈ q.edges, ∃ a b : Fin inst.adj.length, e = s(a, b) ∧
          (a.val, b.val) ∈ bfReconstructEdges (bfLayers inst.adj inst.hopBound u.val) v.val ∧
          inst.graph.Adj a b) →
        ∃ q' : (detPathGraph inst u v).Walk x y, q'.length = q.length := by
      intro x y q
      induction q with
      | nil => intro _; exact ⟨.nil, rfl⟩
      | @cons x z y hadj rest ih =>
        intro hq
        have hhead := hq s(x, z) (by simp)
        obtain ⟨a, b, hab, hmem, _⟩ := hhead
        have hadj' : (detPathGraph inst u v).Adj x z := by
          rw [detPathGraph_eq, edgeListGraph_adj_iff]
          refine ⟨hadj.ne, ?_⟩
          rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl hmem
          · exact Or.inr hmem
        obtain ⟨rest', hrest'⟩ := ih (fun e he => hq e (List.mem_cons_of_mem _ he))
        exact ⟨Walk.cons hadj' rest', by simp [hrest']⟩
    obtain ⟨w', hw'⟩ := hlift w_rec hedges
    calc (detPathGraph inst u v).edist u v
        ≤ (w'.length : ℕ∞) := SimpleGraph.edist_le w'
      _ = (w_rec.length : ℕ∞) := by rw [hw']
      _ ≤ (inst.hopBound : ℕ∞) := by
          exact_mod_cast (hw_rec_len.trans (Nat.min_le_left _ _))

/-- Reconstructed Bellman-Ford path weight is bounded by `hopDist`. -/
lemma detPathGraph_edgeWeightSum_le {inst : LCMSTInstance} (hv : inst.Valid)
    (u v : Fin inst.adj.length) :
    (detPathGraph inst u v).edgeWeightSum inst.edgeWeight ≤
      hopDist inst.graph inst.edgeWeight inst.hopBound u v := by
  classical
  obtain ⟨d, hd, hdeq⟩ := bfDistFromLayers_eq_hopDist hv u v
  rw [bfDistFromLayers_eq] at hd
  cases hp : ((bfLayers inst.adj inst.hopBound u.val).headD []).getD v.val none with
  | none => rw [hp] at hd; cases hd
  | some p =>
    rw [hp] at hd
    simp only [Option.map_some, Option.some.injEq] at hd
    subst hd
    set K := min inst.hopBound inst.adj.length
    set ls := bfLayers inst.adj inst.hopBound u.val
    have hls_def : ls = (fun layers => bfNextLayer inst.adj (layers.headD []) :: layers)^[K]
        [bfInit inst.adj.length u.val] := bfLayers_eq _ _ _
    obtain ⟨hlen, _, _, htrans, hbase⟩ := bfLayers_spec hv u K
    rw [← hls_def] at hlen htrans hbase
    have hsum_edges :
        ∀ m ≤ K,
          ∃ (cur : Fin inst.adj.length) (q : ℕ × ℕ),
            ((ls.take m).foldl bfReconstructStep (v.val, [])).1 = cur.val ∧
            (ls.getD m []).getD cur.val none = some q ∧
            p.1 = q.1 + ((((ls.take m).foldl bfReconstructStep (v.val, [])).2).map fun e =>
              if ha : e.1 < inst.adj.length then
                if hb : e.2 < inst.adj.length then
                  inst.edgeWeightNat s(⟨e.1, ha⟩, ⟨e.2, hb⟩)
                else 0
              else 0).sum := by
      intro m
      induction m with
      | zero =>
        intro _
        have h0 : (ls.getD 0 []).getD v.val none = some p := by
          cases hls : ls with
          | nil => rw [hls] at hlen; simp at hlen
          | cons hd tl =>
            rw [hls] at hp
            simpa [list_getD_of_lt (hd :: tl) 0 [] (by simp)] using hp
        exact ⟨v, p, rfl, h0, by simp⟩
      | succ m ih =>
        intro hm
        obtain ⟨cur, q, hcur_eq, hq_at, hsum_eq⟩ := ih (by omega)
        have htake : ls.take (m + 1) = ls.take m ++ [ls.getD m []] := by
          rw [List.take_succ_eq_append_getElem (by omega), list_getD_of_lt ls m [] (by omega)]
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨prev, hprev_val, hcase⟩ := htrans m (by omega) cur q hq_at
        rw [bfReconstructStep_eq, hcur_eq, hq_at]
        dsimp only [Option.elim_some]
        rcases hcase with ⟨rfl, q', hq', hqeq⟩ | ⟨hadj, q', hq', hqeq⟩
        · have hbeq : (q.2 == prev.val) = true := beq_iff_eq.mpr hprev_val.symm
          rw [ite_eq_left hbeq]
          exact ⟨prev, q', hcur_eq, hq', by omega⟩
        · have hne : q.2 ≠ cur.val := by
            rw [← hprev_val]
            intro heq
            exact hadj.ne (Fin.ext heq)
          have hbeq : (q.2 == cur.val) = false := beq_false_of_ne hne
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          refine ⟨prev, q', hprev_val.symm, hq', ?_⟩
          simp only [List.map_cons, List.sum_cons, hprev_val.symm, prev.isLt, cur.isLt,
            ↓reduceDIte, Fin.eta]
          omega
    obtain ⟨cur, q, _, hqK, hsum_K⟩ := hsum_edges K le_rfl
    obtain ⟨rfl, rfl⟩ := hbase cur q hqK
    have hlen1 : ls.length - 1 = K := by omega
    set edges := bfReconstructEdges ls v.val
    have hsum_eq : (edges.map fun e =>
        if ha : e.1 < inst.adj.length then
          if hb : e.2 < inst.adj.length then
            inst.edgeWeightNat s(⟨e.1, ha⟩, ⟨e.2, hb⟩)
          else 0
        else 0).sum = p.1 := by
      have h1 : edges = ((ls.take K).foldl bfReconstructStep (v.val, [])).2 := by
        simp [edges, bfReconstructEdges_eq, hlen1]
      rw [h1]
      omega
    rw [← hdeq, SimpleGraph.edgeWeightSum_eq_sum_edgeFinset]
    let toSym2 : ℕ × ℕ → Option (Sym2 (Fin inst.adj.length)) := fun e =>
      if ha : e.1 < inst.adj.length then
        if hb : e.2 < inst.adj.length then some s(⟨e.1, ha⟩, ⟨e.2, hb⟩) else none
      else none
    have hsub : (detPathGraph inst cur v).edgeFinset ⊆ (edges.filterMap toSym2).toFinset := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ x y =>
        rw [SimpleGraph.mem_edgeSet, detPathGraph_eq, edgeListGraph_adj_iff] at he
        rw [List.mem_toFinset, List.mem_filterMap]
        rcases he.2 with h1 | h2
        · refine ⟨(x.val, y.val), h1, ?_⟩
          simp [toSym2, x.isLt, y.isLt]
        · refine ⟨(y.val, x.val), h2, ?_⟩
          simp [toSym2, x.isLt, y.isLt, Sym2.eq_swap]
    calc
      ∑ e ∈ (detPathGraph inst cur v).edgeFinset, inst.edgeWeight e
        ≤ ∑ e ∈ (edges.filterMap toSym2).toFinset, inst.edgeWeight e :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => inst.edgeWeight_nonneg e
      _ ≤ ((edges.filterMap toSym2).map inst.edgeWeight).sum := by
          have hnodup_sum : ∀ l : List (Sym2 (Fin inst.adj.length)),
              ∑ e ∈ l.toFinset, inst.edgeWeight e ≤ (l.map inst.edgeWeight).sum := by
            intro l
            induction l with
            | nil => simp
            | cons a l ih =>
              simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
              by_cases ha : a ∈ l.toFinset
              · rw [Finset.insert_eq_of_mem ha]
                linarith [inst.edgeWeight_nonneg a]
              · rw [Finset.sum_insert ha]
                linarith
          exact hnodup_sum _
      _ = ((edges.map fun e =>
            if ha : e.1 < inst.adj.length then
              if hb : e.2 < inst.adj.length then
                inst.edgeWeightNat s(⟨e.1, ha⟩, ⟨e.2, hb⟩)
              else 0
            else 0).sum : ℝ) := by
          rw [Nat.cast_list_sum]
          have hfm : ∀ l : List (ℕ × ℕ),
              ((l.filterMap toSym2).map inst.edgeWeight).sum =
                (l.map fun e =>
                  ((if ha : e.1 < inst.adj.length then
                      if hb : e.2 < inst.adj.length then
                        inst.edgeWeightNat s(⟨e.1, ha⟩, ⟨e.2, hb⟩)
                      else 0
                    else 0 : ℕ) : ℝ)).sum := by
            intro l
            induction l with
            | nil => simp
            | cons e l ih =>
              simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
              by_cases ha : e.1 < inst.adj.length
              · by_cases hb : e.2 < inst.adj.length
                · simp [toSym2, ha, hb, inst.edgeWeight_eq_cast, ih]
                · simp [toSym2, ha, hb, ih]
              · simp [toSym2, ha, ih]
          simpa only [List.map_map, Function.comp_def] using hfm edges
      _ = (p.1 : ℝ) := by rw [hsum_eq]

private lemma detNearestRaw_spec {inst : LCMSTInstance} (hv : inst.Valid)
    (sampledBits : List Bool) (hlen : sampledBits.length = inst.adj.length)
    (hne : ∃ s : Fin inst.adj.length, sampledBits.getD s.val false = true)
    (fallback : ℕ) (u : Fin inst.adj.length) :
    ∃ s : Fin inst.adj.length,
      detNearestRaw (allBfLayers inst.adj inst.hopBound) sampledBits fallback u.val = s.val ∧
      sampledBits.getD s.val false = true ∧
      ∀ v : Fin inst.adj.length, sampledBits.getD v.val false = true →
        hopDist inst.graph inst.edgeWeight inst.hopBound u s ≤
          hopDist inst.graph inst.edgeWeight inst.hopBound u v := by
  set tables := allBfLayers inst.adj inst.hopBound
  have hlayer : tables.getD u.val [] = bfLayers inst.adj inst.hopBound u.val := by
    rw [show tables = (List.range inst.adj.length).map (bfLayers inst.adj inst.hopBound) from
      allBfLayers_eq _ _]
    rw [list_getD_of_lt _ _ _ (by simp [u.isLt]), List.getElem_map, List.getElem_range]
  let step : Option (ℕ × ℕ) → ℕ → Option (ℕ × ℕ) := fun acc v =>
    if sampledBits.getD v false then
      (bfDistFromLayers (tables.getD u.val []) v).elim acc fun dv =>
        bfBetter acc (some (dv, v))
    else acc
  have hfold : ∀ (xs : List ℕ), (∀ x ∈ xs, x < inst.adj.length) →
      (∀ acc : Option (ℕ × ℕ),
        (∀ p, acc = some p → ∃ s : Fin inst.adj.length, p.2 = s.val ∧
          sampledBits.getD s.val false = true ∧
          (p.1 : ℝ) = hopDist inst.graph inst.edgeWeight inst.hopBound u s) →
        (∀ p, xs.foldl step acc = some p → ∃ s : Fin inst.adj.length, p.2 = s.val ∧
          sampledBits.getD s.val false = true ∧
          (p.1 : ℝ) = hopDist inst.graph inst.edgeWeight inst.hopBound u s) ∧
        (∀ p, acc = some p → ∃ q, xs.foldl step acc = some q ∧ q.1 ≤ p.1) ∧
        (∀ x ∈ xs, sampledBits.getD x false = true →
          ∀ hx : x < inst.adj.length, ∃ q, xs.foldl step acc = some q ∧
            (q.1 : ℝ) ≤ hopDist inst.graph inst.edgeWeight inst.hopBound u ⟨x, hx⟩)) := by
    intro xs
    induction xs with
    | nil =>
      intro _ acc hacc
      exact ⟨hacc, fun p hp => ⟨p, hp, le_rfl⟩, by simp⟩
    | cons x xs ih =>
      intro hxs acc hacc
      have hx_lt : x < inst.adj.length := hxs x List.mem_cons_self
      have hxs' : ∀ y ∈ xs, y < inst.adj.length := fun y hy => hxs y (List.mem_cons_of_mem x hy)
      have hacc1 : ∀ p, step acc x = some p → ∃ s : Fin inst.adj.length, p.2 = s.val ∧
          sampledBits.getD s.val false = true ∧
          (p.1 : ℝ) = hopDist inst.graph inst.edgeWeight inst.hopBound u s := by
        intro p hp
        dsimp only [step] at hp
        by_cases hbx : sampledBits.getD x false = true
        · rw [ite_eq_left hbx] at hp
          obtain ⟨d, hd, hdeq⟩ := bfDistFromLayers_eq_hopDist hv u ⟨x, hx_lt⟩
          rw [hlayer, hd] at hp
          dsimp only [Option.elim_some] at hp
          rcases bfBetter_mem hp with h1 | h2
          · exact hacc p h1.symm
          · rw [Option.some.injEq] at h2
            subst h2
            exact ⟨⟨x, hx_lt⟩, rfl, hbx, hdeq⟩
        · rw [ite_eq_right hbx] at hp
          exact hacc p hp
      obtain ⟨h1, h2, h3⟩ := ih hxs' (step acc x) hacc1
      refine ⟨h1, ?_, ?_⟩
      · intro p hp
        have hstep_le : ∃ r, step acc x = some r ∧ r.1 ≤ p.1 := by
          dsimp only [step]
          by_cases hbx : sampledBits.getD x false = true
          · rw [ite_eq_left hbx]
            obtain ⟨d, hd, _⟩ := bfDistFromLayers_eq_hopDist hv u ⟨x, hx_lt⟩
            rw [hlayer, hd]
            dsimp only [Option.elim_some]
            exact bfBetter_le_left hp
          · rw [ite_eq_right hbx]
            exact ⟨p, hp, le_rfl⟩
        obtain ⟨r, hr, hrle⟩ := hstep_le
        obtain ⟨q, hq, hqle⟩ := h2 r hr
        exact ⟨q, hq, hqle.trans hrle⟩
      · intro y hy hby hy_lt
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy'
        · rw [List.foldl_cons]
          have hstep_r : ∃ r, step acc y = some r ∧
              (r.1 : ℝ) ≤ hopDist inst.graph inst.edgeWeight inst.hopBound u ⟨y, hy_lt⟩ := by
            dsimp only [step]
            rw [ite_eq_left hby]
            obtain ⟨d, hd, hdeq⟩ := bfDistFromLayers_eq_hopDist hv u ⟨y, hy_lt⟩
            rw [hlayer, hd]
            dsimp only [Option.elim_some]
            obtain ⟨r, hr, hrle⟩ := bfBetter_le_right (a := acc) rfl
            refine ⟨r, hr, ?_⟩
            rw [← hdeq]
            exact_mod_cast hrle
          obtain ⟨r, hr, hrle⟩ := hstep_r
          obtain ⟨q, hq, hqle⟩ := h2 r hr
          exact ⟨q, hq, le_trans (by exact_mod_cast hqle) hrle⟩
        · rw [List.foldl_cons]
          exact h3 y hy' hby hy_lt
  obtain ⟨hs_sound, _, hs_min⟩ := hfold (List.range sampledBits.length)
    (fun x hx => hlen ▸ List.mem_range.mp hx) none (by simp)
  obtain ⟨s0, hs0⟩ := hne
  have hs0_mem : s0.val ∈ List.range sampledBits.length :=
    List.mem_range.mpr (by omega)
  obtain ⟨q, hq, _⟩ := hs_min s0.val hs0_mem hs0 s0.isLt
  obtain ⟨s, hs_val, hs_bit, hs_dist⟩ := hs_sound q hq
  refine ⟨s, ?_, hs_bit, ?_⟩
  · rw [detNearestRaw_eq]
    change ((List.range sampledBits.length).foldl step none).elim fallback Prod.snd = s.val
    rw [hq]
    exact hs_val
  · intro v hv_bit
    have hv_mem : v.val ∈ List.range sampledBits.length :=
      List.mem_range.mpr (by omega)
    obtain ⟨q', hq', hq'le⟩ := hs_min v.val hv_mem hv_bit v.isLt
    rw [hq, Option.some.injEq] at hq'
    subst hq'
    rwa [← hs_dist]

/-- `detNearestRaw` agrees with `detNearest` on the decoded active set. -/
lemma detNearestRaw_eq_detNearest {inst : LCMSTInstance} (hv : inst.Valid)
    (sampledBits : List Bool) (hlen : sampledBits.length = inst.adj.length)
    (u : Fin inst.adj.length)
    (hne : (decodeActive inst.adj.length sampledBits).Nonempty) :
    detNearestRaw (allBfLayers inst.adj inst.hopBound) sampledBits inst.root u.val =
      (detNearest inst (decodeActive inst.adj.length sampledBits) u).val := by
  let S := decodeActive inst.adj.length sampledBits
  let bits' := (List.range inst.adj.length).map fun v =>
    if h : v < inst.adj.length then decide (⟨v, h⟩ ∈ S) else false
  have hbits_eq : sampledBits = bits' := by
    apply List.ext_getElem (by simp [bits', hlen])
    intro i hi1 _
    have hi : i < inst.adj.length := by omega
    simp only [bits', List.getElem_map, List.getElem_range, hi, ↓reduceDIte]
    have hmem : (⟨i, hi⟩ : Fin inst.adj.length) ∈ S ↔ sampledBits.getD i false = true :=
      mem_decodeActive_iff inst.adj.length sampledBits ⟨i, hi⟩
    rw [list_getD_of_lt sampledBits i false hi1] at hmem
    cases hval : sampledBits[i]
    · simp [hmem, hval]
    · simp [hmem, hval]
  obtain ⟨s0, hs0⟩ := hne
  have hs0' : sampledBits.getD s0.val false = true :=
    (mem_decodeActive_iff inst.adj.length sampledBits s0).mp hs0
  obtain ⟨s, hs_eq, _, _⟩ := detNearestRaw_spec hv sampledBits hlen ⟨s0, hs0'⟩ inst.root u
  rw [detNearest_eq]
  change detNearestRaw (allBfLayers inst.adj inst.hopBound) sampledBits inst.root u.val =
    (if h : detNearestRaw (allBfLayers inst.adj inst.hopBound) bits' inst.root u.val <
        inst.adj.length then (⟨_, h⟩ : Fin inst.adj.length) else u).val
  rw [← hbits_eq, hs_eq, dite_eq_left s.isLt]

/-- `detNearest` returns a member of `S` whenever `S` is nonempty. -/
lemma detNearest_mem {inst : LCMSTInstance} (hv : inst.Valid)
    (S : Finset (Fin inst.adj.length)) (hS : S.Nonempty) (u : Fin inst.adj.length) :
    detNearest inst S u ∈ S := by
  let bits := (List.range inst.adj.length).map fun v =>
    if h : v < inst.adj.length then decide (⟨v, h⟩ ∈ S) else false
  have hbits_len : bits.length = inst.adj.length := by simp [bits]
  have hbits_get : ∀ v : Fin inst.adj.length, bits.getD v.val false = decide (v ∈ S) := by
    intro v
    rw [list_getD_of_lt bits v.val false (by rw [hbits_len]; exact v.isLt)]
    simp [bits, v.isLt]
  obtain ⟨s0, hs0⟩ := hS
  have hne : ∃ s : Fin inst.adj.length, bits.getD s.val false = true :=
    ⟨s0, by rw [hbits_get, decide_eq_true_eq]; exact hs0⟩
  obtain ⟨s, hs_eq, hs_bit, _⟩ := detNearestRaw_spec hv bits hbits_len hne inst.root u
  rw [detNearest_eq]
  change (if h : detNearestRaw (allBfLayers inst.adj inst.hopBound) bits inst.root u.val <
      inst.adj.length then ⟨_, h⟩ else u) ∈ S
  rw [hs_eq, dite_eq_left s.isLt]
  rw [hbits_get, decide_eq_true_eq] at hs_bit
  exact hs_bit

/-- `detNearest` minimizes `hopDist` over all `v ∈ S`. -/
lemma detNearest_min {inst : LCMSTInstance} (hv : inst.Valid)
    (S : Finset (Fin inst.adj.length)) (hS : S.Nonempty) (u v : Fin inst.adj.length)
    (hvS : v ∈ S) :
    hopDist inst.graph inst.edgeWeight inst.hopBound u (detNearest inst S u) ≤
      hopDist inst.graph inst.edgeWeight inst.hopBound u v := by
  let bits := (List.range inst.adj.length).map fun x =>
    if h : x < inst.adj.length then decide (⟨x, h⟩ ∈ S) else false
  have hbits_len : bits.length = inst.adj.length := by simp [bits]
  have hbits_get : ∀ x : Fin inst.adj.length, bits.getD x.val false = decide (x ∈ S) := by
    intro x
    rw [list_getD_of_lt bits x.val false (by rw [hbits_len]; exact x.isLt)]
    simp [bits, x.isLt]
  obtain ⟨s0, hs0⟩ := hS
  have hne : ∃ s : Fin inst.adj.length, bits.getD s.val false = true :=
    ⟨s0, by rw [hbits_get, decide_eq_true_eq]; exact hs0⟩
  obtain ⟨s, hs_eq, _, hs_min⟩ := detNearestRaw_spec hv bits hbits_len hne inst.root u
  have hdet_eq : detNearest inst S u = s := by
    rw [detNearest_eq]
    change (if h : detNearestRaw (allBfLayers inst.adj inst.hopBound) bits inst.root u.val <
        inst.adj.length then ⟨_, h⟩ else u) = s
    rw [hs_eq, dite_eq_left s.isLt]
  rw [hdet_eq]
  exact hs_min v (by rw [hbits_get, decide_eq_true_eq]; exact hvS)

end Papers.arxiv_2410_08170
