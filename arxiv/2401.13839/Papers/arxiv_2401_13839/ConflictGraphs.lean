module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Kowalik, "Edge-coloring sparse
   graphs with $\Delta$ colors in quasilinear time", arXiv:2401.13839,
   https://arxiv.org/abs/2401.13839. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13839.AlgorithmicVAL
import Mathlib.Tactic.Linarith

/-!
# Non-Interaction Claim and 2-Hop Conflict Graph $Q$

Formalization of the non-interaction claim (`main.tex:638-660`) and the 2-hop conflict graph
maximal independent set subroutine (`main.tex:661-666`) inside the proof of Lemma 11
(`lem:chrobak-nishizeki`) of Łukasz Kowalik,
*Edge-coloring sparse graphs with $\Delta$ colors in quasilinear time* (`arXiv:2401.13839`):

- Closed neighborhood `closedNhd` and the non-interaction theorem
  `no_interaction_of_disjoint_closedNhd_and_endpoints`.
- 2-hop conflict degree bound `card_twoHop_edges_le` (`≤ D^3 - 1`) and greedy maximal
  independent set `greedyMISQ` / `greedyMISQ_spec`.
-/

public section

namespace Papers.arxiv_2401_13839

open SimpleGraph Cslib.Algorithms.Lean

section NonInteraction

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}

/-- The closed neighborhood `N[x] = {x} ∪ N(x)` (`main.tex:565`). -/
def closedNhd [DecidableEq V] (x : V) : Finset V :=
  insert x (G.neighborFinset x)

/-- Membership characterization of `closedNhd`. -/
theorem mem_closedNhd [DecidableEq V] {x v : V} : v ∈ closedNhd G x ↔ v = x ∨ G.Adj x v := by
  simp [closedNhd, G.mem_neighborFinset]

/-- Cardinality bound `|N[x]| ≤ G.degree x + 1`. -/
theorem card_closedNhd_le [DecidableEq V] (x : V) : (closedNhd G x).card ≤ G.degree x + 1 := by
  rw [closedNhd, ← G.card_neighborFinset_eq_degree x]
  exact Finset.card_insert_le _ _

/-- **Non-interaction Claim** (`main.tex:638-660`):
let `e = (x, y)` (`x`-weak) and `e' = (x', y')` (`x'`-weak) be two uncolored edges of the same
alternating-path type under `π` (with `G.maxDegree ≤ D`). Suppose:
- `(i)` `N[x] ∩ N[x'] = ∅`, and
- `(ii)` `P_e` does not end in `N[x']` and `P_{e'}` does not end in `N[x]`.

Then coloring `e` via `algorithmicVALM` produces `π'` such that:
1. `π'.color s(x', z') = π.color s(x', z')` and `π'.usedColors z' = π.usedColors z'` for all
   `z' ∈ N(x')` (hence `e'` stays uncolored and its alternating-path type is unchanged by `(V5)`),
2. no edge of `P_{e'}` is recolored by coloring `e`, and
3. the maximal alternating path computed by `algorithmicVALM` for `e'` under `π'` equals `P_{e'}`
   vertex-for-vertex. -/
theorem no_interaction_of_disjoint_closedNhd_and_endpoints [DecidableEq V] (hD : G.maxDegree ≤ D)
    (π : PartialEdgeColoring G D) {x y x' y' : V}
    (hw : IsWeakAt G D x y) (hn : π.color s(x, y) = none)
    (hw' : IsWeakAt G D x' y') (hn' : π.color s(x', y') = none)
    (hsame : (algorithmicVALTypeM G π x y none).ret = (algorithmicVALTypeM G π x' y' none).ret)
    (hdisj : Disjoint (closedNhd G x) (closedNhd G x'))
    (hPe_end : ∀ hne :
        (algorithmicVALM G hD π hw hn none (fun _ h ↦ nomatch h)).ret.altPathVertices ≠ [],
      ((algorithmicVALM G hD π hw hn none
          (fun _ h ↦ nomatch h)).ret.altPathVertices).getLast hne ∉
        closedNhd G x')
    (hPe'_end : ∀ hne :
        (algorithmicVALM G hD π hw' hn' none (fun _ h ↦ nomatch h)).ret.altPathVertices ≠ [],
      ((algorithmicVALM G hD π hw' hn' none
          (fun _ h ↦ nomatch h)).ret.altPathVertices).getLast hne ∉
        closedNhd G x) :
    let out := (algorithmicVALM G hD π hw hn none (fun _ h ↦ nomatch h)).ret
    let out' := (algorithmicVALM G hD π hw' hn' none (fun _ h ↦ nomatch h)).ret
    let π' := out.coloring
    (∀ z' : V, G.Adj x' z' → π'.color s(x', z') = π.color s(x', z')) ∧
    (∀ z' : V, G.Adj x' z' → π'.usedColors z' = π.usedColors z') ∧
    (algorithmicVALTypeM G π' x' y' none).ret = (algorithmicVALTypeM G π x' y' none).ret ∧
    (∀ edge ∈ pathEdges out'.altPathVertices, π'.color edge = π.color edge) ∧
    (∃ hn'_after : π'.color s(x', y') = none,
      (algorithmicVALM G hD π' hw' hn'_after none
          (fun _ h ↦ nomatch h)).ret.altPathVertices =
        out'.altPathVertices) := by
  intro out out' π'
  have hspec := algorithmicVALM_spec G hD π hw hn none (fun _ h ↦ nomatch h)
  have hspec' := algorithmicVALM_spec G hD π hw' hn' none (fun _ h ↦ nomatch h)
  have htype_eq : out.altType = out'.altType := by
    rw [hspec.2.2.2.2.2, hspec'.2.2.2.2.2, hsame]
  have hx_not_in' : x ∉ closedNhd G x' :=
    Finset.disjoint_left.mp hdisj ((mem_closedNhd G).mpr (Or.inl rfl))
  have hx'_not_in : x' ∉ closedNhd G x :=
    Finset.disjoint_right.mp hdisj ((mem_closedNhd G).mpr (Or.inl rfl))
  have hx_ne_x' : x ≠ x' := fun h ↦ hx_not_in' ((mem_closedNhd G).mpr (Or.inl h))
  -- Step 1: `π'.color s(x', z') = π.color s(x', z')` for all `z' ∈ N(x')`.
  have hinc_eq : ∀ z' : V, G.Adj x' z' → π'.color s(x', z') = π.color s(x', z') := by
    intro z' hz'
    apply hspec.2.2.2.1 s(x', z')
    · intro hx_mem
      rw [Sym2.mem_iff] at hx_mem
      rcases hx_mem with rfl | rfl
      · exact hx_ne_x' rfl
      · exact hx_not_in' ((mem_closedNhd G).mpr (Or.inr hz'))
    · intro hmemP
      rcases hspec.2.2.1 with ⟨hPnil, htnone⟩ | ⟨c, cFree, hne, hcu, hcf, _, hPeq, hteq⟩
      · rw [hPnil, pathEdges_nil] at hmemP; exact List.not_mem_nil hmemP
      · -- `out.altType = some {c, cFree} = out'.altType`, so `out'` is also in the non-empty case!
        rcases hspec'.2.2.1 with ⟨_, htnone'⟩ | ⟨c', cFree', hne', hcu', hcf', _, hPeq', hteq'⟩
        · rw [hteq, htnone'] at htype_eq; exact altTypePair_ne_none hne htype_eq
        · have hx'_in_P : x' ∈ out.altPathVertices :=
            mem_of_mem_pathEdges hmemP (Sym2.mem_mk_left x' z')
          have hx'_ne_last : x' ≠ out.altPathVertices.getLast
              (hPeq.symm ▸ altPath_ne_nil π x c cFree) := by
            intro heq
            exact hPe_end (hPeq.symm ▸ altPath_ne_nil π x c cFree)
              (heq ▸ (mem_closedNhd G).mpr (Or.inl rfl))
          have hboth := altPath_mem_usedColors_of_ne_endpoints π (hPeq ▸ hx'_in_P) hx_ne_x'.symm
            (by convert hx'_ne_last using 2; exact hPeq.symm)
          -- `{c, cFree} = {c', cFree'}`, so `cFree' ∈ {c, cFree}` is used at `x'`, contradicting
          -- `hcf'`!
          have hset_eq : ({c, cFree} : Finset (Fin D)) = {c', cFree'} := by
            rw [hteq, hteq', altTypePair_eq_iff] at htype_eq
            rcases htype_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Finset.pair_comm _ _
          have hcFree'_in : cFree' ∈ ({c, cFree} : Finset (Fin D)) :=
            hset_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcFree'_in
          rcases hcFree'_in with rfl | rfl
          · exact (π.mem_freeColors.mp hcf') hboth.1
          · exact (π.mem_freeColors.mp hcf') hboth.2
  -- Step 2: `π'.usedColors z' = π.usedColors z'` for all `z' ∈ N(x')`.
  have hused_eq : ∀ z' : V, G.Adj x' z' → π'.usedColors z' = π.usedColors z' := by
    intro z' hz'
    have hz'_in' : z' ∈ closedNhd G x' := (mem_closedNhd G).mpr (Or.inr hz')
    have hz'_not_in : z' ∉ closedNhd G x := Finset.disjoint_right.mp hdisj hz'_in'
    rw [mem_closedNhd] at hz'_not_in
    push Not at hz'_not_in
    apply hspec.2.2.2.2.1 z' hz'_not_in.1 hz'_not_in.2
    intro hneP heq
    exact hPe_end hneP (heq ▸ hz'_in')
  -- Step 3: type of `e'` unchanged by `(V5)`.
  have htype_inv : (algorithmicVALTypeM G π' x' y' none).ret =
      (algorithmicVALTypeM G π x' y' none).ret :=
    algorithmicVALTypeM_congr G hw'.1 hinc_eq hused_eq none
  -- Step 4: no edge of `out'.altPathVertices` is recolored!
  have hPe'_disj_Pe : ∀ v ∈ out.altPathVertices, v ∉ out'.altPathVertices := by
    rcases hspec.2.2.1 with ⟨hPnil, _⟩ | ⟨c, cFree, hne, _, hcf, _, hPeq, hteq⟩
    · intro v hv; rw [hPnil] at hv; exact False.elim (List.not_mem_nil hv)
    · rcases hspec'.2.2.1 with ⟨hPnil', _⟩ | ⟨c', cFree', hne', _, hcf', _, hPeq', hteq'⟩
      · intro v _ hv'; rw [hPnil'] at hv'; exact False.elim (List.not_mem_nil hv')
      · have hset_eq : ({c', cFree'} : Finset (Fin D)) = {c, cFree} := by
          rw [hteq, hteq', altTypePair_eq_iff] at htype_eq
          rcases htype_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Finset.pair_comm _ _
        have hx'_ne_w : x' ≠ (altPath π x c cFree).getLast (altPath_ne_nil π x c cFree) := by
          intro heq
          have hget_eq : ∀ (L : List V), L = altPath π x c cFree → ∀ (hL : L ≠ []),
              L.getLast hL = (altPath π x c cFree).getLast (altPath_ne_nil π x c cFree) := by
            rintro _ rfl _; rfl
          exact hPe_end (hPeq.symm ▸ altPath_ne_nil π x c cFree)
            (by rw [hget_eq _ hPeq _, ← heq]; exact (mem_closedNhd G).mpr (Or.inl rfl))
        rw [hPeq, hPeq']
        exact altPath_disjoint_of_ne_endpoints π hne rfl hset_eq hcf hcf' hne hne' hx_ne_x'.symm
          hx'_ne_w
  have hPe'_edges_eq : ∀ edge ∈ pathEdges out'.altPathVertices, π'.color edge = π.color edge := by
    intro edge hedge
    apply hspec.2.2.2.1 edge
    · -- `x ∉ edge`: otherwise `x ∈ out'.altPathVertices`, so `x` is an interior vertex of `P_{e'}`,
      -- contradicting `cFree ∈ freeColors x`!
      intro hx_mem
      have hx_in_P' : x ∈ out'.altPathVertices := mem_of_mem_pathEdges hedge hx_mem
      rcases hspec'.2.2.1 with ⟨hPnil', _⟩ | ⟨c', cFree', hne', _, hcf', _, hPeq', hteq'⟩
      · rw [hPnil'] at hx_in_P'; exact List.not_mem_nil hx_in_P'
      · rcases hspec.2.2.1 with ⟨_, htnone⟩ | ⟨c, cFree, hne, _, hcf, _, hPeq, hteq⟩
        · rw [htnone, hteq'] at htype_eq; exact altTypePair_ne_none hne' htype_eq.symm
        · have hx_ne_w' : x ≠ (altPath π x' c' cFree').getLast (altPath_ne_nil π x' c' cFree') := by
            intro heq
            have hget_eq' : ∀ (L : List V), L = altPath π x' c' cFree' → ∀ (hL : L ≠ []),
                L.getLast hL =
                  (altPath π x' c' cFree').getLast (altPath_ne_nil π x' c' cFree') := by
              rintro _ rfl _; rfl
            exact hPe'_end (hPeq'.symm ▸ altPath_ne_nil π x' c' cFree')
              (by rw [hget_eq' _ hPeq' _, ← heq]; exact (mem_closedNhd G).mpr (Or.inl rfl))
          have hboth' :=
            altPath_mem_usedColors_of_ne_endpoints π (hPeq' ▸ hx_in_P') hx_ne_x' hx_ne_w'
          have hset_eq : ({c, cFree} : Finset (Fin D)) = {c', cFree'} := by
            rw [hteq, hteq', altTypePair_eq_iff] at htype_eq
            rcases htype_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Finset.pair_comm _ _
          have hcFree_in : cFree ∈ ({c', cFree'} : Finset (Fin D)) :=
            hset_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcFree_in
          rcases hcFree_in with rfl | rfl
          · exact (π.mem_freeColors.mp hcf) hboth'.1
          · exact (π.mem_freeColors.mp hcf) hboth'.2
    · intro hmemP
      induction edge using Sym2.ind with
      | _ u v =>
        exact hPe'_disj_Pe u (mem_of_mem_pathEdges hmemP (Sym2.mem_mk_left u v))
          (mem_of_mem_pathEdges hedge (Sym2.mem_mk_left u v))
  -- Step 5: `e'` is still uncolored and `algorithmicVALM` on `π'` produces the EXACT SAME
  -- `altPathVertices`!
  have hn'_after : π'.color s(x', y') = none := by
    rw [hinc_eq y' hw'.1, hn']
  refine ⟨hinc_eq, hused_eq, htype_inv, hPe'_edges_eq, hn'_after, ?_⟩
  have hspec'_after :=
    algorithmicVALM_spec G hD π' hw' hn'_after none (fun _ h ↦ nomatch h)
  -- Notice `findMinimalActiveFanM` and `chooseFreeColorM` agree on `π'` and `π` at `(x', y')`!
  have hfan_eq : (findMinimalActiveFanM G π' x' y').ret = (findMinimalActiveFanM G π x' y').ret :=
    findMinimalActiveFanM_congr G hw'.1 hinc_eq hused_eq
  have hux'_eq : π'.usedColors x' = π.usedColors x' := PartialEdgeColoring.usedColors_congr hinc_eq
  rcases hspec'.2.2.1 with ⟨hPnil', htnone'⟩ | ⟨c', cFree', hne', hcu', hcf', _, hPeq', hteq'⟩
  · -- `out'.altType = none`, so `out'_after.altType = none`, hence `altPathVertices = []`.
    rw [hPnil']
    rcases hspec'_after.2.2.1 with ⟨h1, _⟩ | ⟨_, _, hnea, _, _, _, _, hteq_a⟩
    · exact h1
    · rw [hspec'_after.2.2.2.2.2, htype_inv, ← hspec'.2.2.2.2.2, htnone'] at hteq_a
      exact False.elim (altTypePair_ne_none hnea hteq_a.symm)
  · -- Non-empty case: the colors for `π'` match `(c', cFree')` and `altPath` is unchanged.
    rcases hspec'_after.2.2.1 with ⟨_, htnone_a⟩ | ⟨ca, cFa, hnea, hcua, hcfa, _, hPeq_a, hteq_a⟩
    · rw [hspec'_after.2.2.2.2.2, htype_inv, ← hspec'.2.2.2.2.2, hteq'] at htnone_a
      exact False.elim (altTypePair_ne_none hne' htnone_a)
    · -- Since `{ca, cFa} = {c', cFree'}` and `usedColors x'` agrees, `ca = c'` and `cFa = cFree'`.
      have hsame_t : altTypePair hnea = altTypePair hne' := by
        rw [← hteq_a, hspec'_after.2.2.2.2.2, htype_inv, ← hspec'.2.2.2.2.2, hteq']
      rw [altTypePair_eq_iff] at hsame_t
      have hca_eq : ca = c' ∧ cFa = cFree' := by
        rcases hsame_t with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, h2⟩
        · subst h1; subst h2
          rw [hux'_eq] at hcua
          exact False.elim ((π.mem_freeColors.mp hcf') hcua)
      rw [hPeq_a, hPeq', hca_eq.1, hca_eq.2]
      -- Now prove `altPath π' x' c' cFree' = altPath π x' c' cFree'` by comparing step-by-step!
      -- Every vertex `v ∈ altPath π x' c' cFree'` has its incident `c'`/`cFree'` edges unchanged,
      -- and at `w'`, `π'.usedColors w' = π.usedColors w'` (since `w' ∉ closedNhd x` and `w' ∉
      -- out.altPathVertices`)!
      set P' := altPath π x' c' cFree'
      set P'_a := altPath π' x' c' cFree'
      have hagree : ∀ k (hk : k < P'.length),
          ∃ hk_a : k < P'_a.length, P'_a[k]'hk_a = P'[k]'hk := by
        intro k
        induction k with
        | zero =>
          intro hk
          refine ⟨List.length_pos_of_ne_nil (altPath_ne_nil π' x' c' cFree'), ?_⟩
          obtain ⟨t1, ht1⟩ := head_altPath π x' c' cFree'
          obtain ⟨t2, ht2⟩ := head_altPath π' x' c' cFree'
          simp [P', P'_a, ht1, ht2]
        | succ m ih =>
          intro hm
          obtain ⟨hm_a, hmeq⟩ := ih (by omega)
          have hstep := altPath_step_color π x' c' cFree' m hm
          have he_mem : s(P'[m]'(by omega), P'[m + 1]'hm) ∈ pathEdges P' :=
            (mem_pathEdges_iff P' _).mpr ⟨m, hm, rfl⟩
          have hcol_after : π'.color s(P'_a[m]'hm_a, P'[m + 1]'hm) =
              some (if Even m then c' else cFree') := by
            rw [hmeq, hPe'_edges_eq _ (hPeq'.symm ▸ he_mem)]
            exact hstep.2
          have hadj_after : G.Adj (P'_a[m]'hm_a) (P'[m + 1]'hm) := hmeq ▸ hstep.1
          have hm1 : m + 1 < P'_a.length := by
            by_contra hge
            have hml : m = P'_a.length - 1 := by omega
            have hlf := last_free_altPath π' hne'
              (by rw [PartialEdgeColoring.freeColors_eq_of_usedColors_eq hux'_eq]; exact hcf')
            rw [List.getLast_eq_getElem] at hlf
            have hlf' : (if Even m then c' else cFree') ∈ π'.freeColors (P'_a[m]'hm_a) := by
              simp only [hml]; exact hlf
            exact (π'.mem_freeColors_iff_forall.mp hlf') _ hadj_after hcol_after
          have hstep_a := altPath_step_color π' x' c' cFree' m hm1
          exact ⟨hm1, π'.eq_of_color_eq hstep_a.2 hcol_after⟩
      have hlen_eq : P'_a.length = P'.length := by
        have hpos : 0 < P'.length := List.length_pos_of_ne_nil (altPath_ne_nil π x' c' cFree')
        obtain ⟨hL_a, hLeq⟩ := hagree (P'.length - 1) (by omega)
        by_contra hne_len
        have hgt : P'.length - 1 + 1 < P'_a.length := by omega
        have hstep_end := altPath_step_color π' x' c' cFree' (P'.length - 1) hgt
        set w' := P'.getLast (altPath_ne_nil π x' c' cFree')
        have hw'_eq : P'_a[P'.length - 1]'hL_a = w' := by
          rw [hLeq]; exact (List.getLast_eq_getElem (altPath_ne_nil π x' c' cFree')).symm
        have hw'_not_in : w' ∉ closedNhd G x := by
          have hget_eq' : ∀ (L : List V), L = P' → ∀ (hL : L ≠ []), L.getLast hL = w' := by
            rintro _ rfl _; rfl
          rw [← hget_eq' _ hPeq' (hPeq'.symm ▸ altPath_ne_nil π x' c' cFree')]
          exact hPe'_end (hPeq'.symm ▸ altPath_ne_nil π x' c' cFree')
        rw [mem_closedNhd] at hw'_not_in
        push Not at hw'_not_in
        have hw'_used_eq : π'.usedColors w' = π.usedColors w' := by
          apply hspec.2.2.2.2.1 w' hw'_not_in.1 hw'_not_in.2
          intro hneP heq
          exact hPe'_disj_Pe w' (heq ▸ List.getLast_mem hneP)
            (hPeq'.symm ▸ List.getLast_mem (altPath_ne_nil π x' c' cFree'))
        have hlf := last_free_altPath π hne' hcf'
        have hlf' : (if Even (P'.length - 1) then c' else cFree') ∈ π'.freeColors w' := by
          rw [PartialEdgeColoring.freeColors_eq_of_usedColors_eq hw'_used_eq]
          exact hlf
        change G.Adj (P'_a[P'.length - 1]'hL_a) _ ∧
          π'.color s(P'_a[P'.length - 1]'hL_a, _) = _ at hstep_end
        rw [hw'_eq] at hstep_end
        exact (π'.mem_freeColors_iff_forall.mp hlf') _ hstep_end.1 hstep_end.2
      exact List.ext_getElem hlen_eq fun i hi₁ hi₂ ↦ (hagree i hi₂).2

end NonInteraction

section ConflictGraphQ

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **2-hop conflict degree bound** (`main.tex:663-664`): for `G.maxDegree ≤ D` (`1 ≤ D`) and any
edge `s(x, y) ∈ G.edgeFinset`, the number of OTHER edges `e' ∈ G.edgeFinset \ {s(x, y)}` having
at least one endpoint `x'` with `N[x] ∩ N[x'] ≠ ∅` is at most `D ^ 3 - 1`. -/
theorem card_twoHop_edges_le [DecidableEq V] {D : ℕ} (hD : G.maxDegree ≤ D) (hD1 : 1 ≤ D)
    {x y : V} (hxy : G.Adj x y) :
    (G.edgeFinset.filter fun e' ↦ e' ≠ s(x, y) ∧
      ∃ x' ∈ e', ¬ Disjoint (closedNhd G x) (closedNhd G x')).card ≤ D ^ 3 - 1 := by
  classical
  let A₁ : Finset V := G.neighborFinset x
  let A₂ : Finset V := (A₁.biUnion fun u ↦ G.neighborFinset u) \ insert x A₁
  let V₂ : Finset V := insert x (A₁ ∪ A₂)
  -- Any `x'` with `¬ Disjoint (closedNhd G x) (closedNhd G x')` lies in `V₂`.
  have hmem_V₂ : ∀ x' : V, ¬ Disjoint (closedNhd G x) (closedNhd G x') → x' ∈ V₂ := by
    intro x' hnd
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨z, hz1, hz2⟩ := hnd
    rw [mem_closedNhd] at hz1 hz2
    simp only [V₂, A₂, A₁, Finset.mem_insert, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_biUnion, G.mem_neighborFinset]
    by_cases h1 : x' = x
    · exact Or.inl h1
    · by_cases h2 : G.Adj x x'
      · exact Or.inr (Or.inl h2)
      · rcases hz1 with rfl | hxz
        · rcases hz2 with rfl | hxz'
          · exact False.elim (h1 rfl)
          · exact False.elim (h2 hxz'.symm)
        · rcases hz2 with rfl | hzx'
          · exact False.elim (h2 hxz)
          · exact Or.inr (Or.inr ⟨⟨z, hxz, hzx'.symm⟩, by tauto⟩)
  let E_in : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ∃ u ∈ V₂, u ∈ e
  let E_both : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ∀ u ∈ e, u ∈ V₂
  -- Handshaking identity on `V₂`: `∑ u ∈ V₂, G.degree u = E_in.card + E_both.card`.
  have hdeg_sum : ∑ u ∈ V₂, G.degree u = E_in.card + E_both.card := by
    have hsum_inc : ∀ u : V, G.degree u = (G.edgeFinset.filter fun e ↦ u ∈ e).card := by
      intro u
      rw [← G.card_incidenceFinset_eq_degree u]
      congr 1; ext e
      rw [SimpleGraph.mem_incidenceFinset, Finset.mem_filter, mem_edgeFinset]
      rfl
    simp_rw [hsum_inc, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hper_e : ∀ e ∈ G.edgeFinset,
        (∑ u ∈ V₂, if u ∈ e then 1 else 0) =
          (if ∃ u ∈ V₂, u ∈ e then 1 else 0) + (if ∀ u ∈ e, u ∈ V₂ then 1 else 0) := by
      intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ a b =>
        have hab : a ≠ b := G.ne_of_adj he
        have hsum_ab : (∑ u ∈ V₂, if u ∈ s(a, b) then 1 else 0) =
            (if a ∈ V₂ then 1 else 0) + (if b ∈ V₂ then 1 else 0) := by
          have hfilt : (V₂.filter fun u ↦ u ∈ s(a, b)) =
              ({a, b} : Finset V).filter (· ∈ V₂) := by
            ext u; simp [Sym2.mem_iff, and_comm]
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, hfilt]
          by_cases ha : a ∈ V₂ <;> by_cases hb : b ∈ V₂
          · have : ({a, b} : Finset V).filter (· ∈ V₂) = {a, b} := by
              ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
            rw [this, Finset.card_pair hab]; simp [ha, hb]
          · have : ({a, b} : Finset V).filter (· ∈ V₂) = {a} := by
              ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hu⟩
                · rfl
                · exact False.elim (hb hu)
              · rintro rfl; exact ⟨Or.inl rfl, ha⟩
            rw [this]; simp [ha, hb]
          · have : ({a, b} : Finset V).filter (· ∈ V₂) = {b} := by
              ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hu⟩
                · exact False.elim (ha hu)
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, hb⟩
            rw [this]; simp [ha, hb]
          · have : ({a, b} : Finset V).filter (· ∈ V₂) = ∅ := by
              ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                Finset.notMem_empty, iff_false, not_and]
              rintro (rfl | rfl) <;> assumption
            rw [this]; simp [ha, hb]
        rw [hsum_ab]
        by_cases ha : a ∈ V₂ <;> by_cases hb : b ∈ V₂
        · have h1 : ∃ u ∈ V₂, u ∈ s(a, b) := ⟨a, ha, Sym2.mem_mk_left a b⟩
          have h2 : ∀ u ∈ s(a, b), u ∈ V₂ := fun u hu ↦ by
            rw [Sym2.mem_iff] at hu; rcases hu with rfl | rfl <;> assumption
          rw [ite_eq_left_of_eq_true _ _ (eq_true ha), ite_eq_left_of_eq_true _ _ (eq_true hb),
            ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
        · have h1 : ∃ u ∈ V₂, u ∈ s(a, b) := ⟨a, ha, Sym2.mem_mk_left a b⟩
          have h2 : ¬ ∀ u ∈ s(a, b), u ∈ V₂ := fun h ↦ hb (h b (Sym2.mem_mk_right a b))
          rw [ite_eq_left_of_eq_true _ _ (eq_true ha), ite_eq_right_of_eq_false _ _ (eq_false hb),
            ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
        · have h1 : ∃ u ∈ V₂, u ∈ s(a, b) := ⟨b, hb, Sym2.mem_mk_right a b⟩
          have h2 : ¬ ∀ u ∈ s(a, b), u ∈ V₂ := fun h ↦ ha (h a (Sym2.mem_mk_left a b))
          rw [ite_eq_right_of_eq_false _ _ (eq_false ha), ite_eq_left_of_eq_true _ _ (eq_true hb),
            ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
        · have h1 : ¬ ∃ u ∈ V₂, u ∈ s(a, b) := by
            rintro ⟨u, hu, hmem⟩
            rw [Sym2.mem_iff] at hmem; rcases hmem with rfl | rfl <;> contradiction
          have h2 : ¬ ∀ u ∈ s(a, b), u ∈ V₂ := fun h ↦ ha (h a (Sym2.mem_mk_left a b))
          rw [ite_eq_right_of_eq_false _ _ (eq_false ha),
            ite_eq_right_of_eq_false _ _ (eq_false hb),
            ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false h2)]
    rw [Finset.sum_congr rfl hper_e, Finset.sum_add_distrib]
    simp [E_in, E_both]
  -- Lower bound `E_both.card ≥ G.degree x + A₂.card`!
  have hE_both_ge : G.degree x + A₂.card ≤ E_both.card := by
    let E_star : Finset (Sym2 V) := A₁.image fun u ↦ s(x, u)
    have hpar : ∀ w ∈ A₂, ∃ u ∈ A₁, G.Adj u w := by
      intro w hw
      simp only [A₂, Finset.mem_sdiff, Finset.mem_biUnion, G.mem_neighborFinset] at hw
      obtain ⟨⟨u, hu, huw⟩, _⟩ := hw
      exact ⟨u, hu, huw⟩
    let E_two : Finset (Sym2 V) := A₂.attach.image fun w ↦ s((hpar w.1 w.2).choose, w.1)
    have hE_star_sub : E_star ⊆ E_both := by
      intro e he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
      refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr ((G.mem_neighborFinset x u).mp hu), ?_⟩
      intro v hv
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hu)
    have hE_two_sub : E_two ⊆ E_both := by
      intro e he
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he
      have hspec := (hpar w.1 w.2).choose_spec
      refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hspec.2, ?_⟩
      intro v hv
      rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hspec.1)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ w.2)
    have hdisj_E : Disjoint E_star E_two := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨w, _, heq⟩ := Finset.mem_image.mp h2
      have hw_not : w.1 ∉ insert x A₁ := (Finset.mem_sdiff.mp w.2).2
      have hpar_in : (hpar w.1 w.2).choose ∈ A₁ := (hpar w.1 w.2).choose_spec.1
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h2'⟩ | ⟨_, h2'⟩
      · exact hw_not (h2' ▸ Finset.mem_insert_of_mem hu)
      · exact hw_not (h2' ▸ Finset.mem_insert_self _ _)
    have hE_star_card : E_star.card = G.degree x := by
      rw [← G.card_neighborFinset_eq_degree x]
      refine Finset.card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq ↦ ?_
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
      · exact h
      · exact False.elim (G.loopless.irrefl x (h2 ▸ (G.mem_neighborFinset x u₁).mp hu₁))
    have hE_two_card : E_two.card = A₂.card := by
      rw [← Finset.card_attach (s := A₂)]
      refine Finset.card_image_of_injOn fun w₁ _ w₂ _ heq ↦ ?_
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨_, h2⟩
      · exact Subtype.ext h
      · have hnot : w₁.1 ∉ insert x A₁ := (Finset.mem_sdiff.mp w₁.2).2
        have hin : (hpar w₂.1 w₂.2).choose ∈ A₁ := (hpar w₂.1 w₂.2).choose_spec.1
        exact False.elim (hnot (h2 ▸ Finset.mem_insert_of_mem hin))
    calc G.degree x + A₂.card
        = E_star.card + E_two.card := by rw [hE_star_card, hE_two_card]
      _ = (E_star ∪ E_two).card := (Finset.card_union_of_disjoint hdisj_E).symm
      _ ≤ E_both.card := Finset.card_le_card (Finset.union_subset hE_star_sub hE_two_sub)
  -- Upper bound `∑ u ∈ V₂, G.degree u` and `A₂.card`.
  have hx_not_A12 : x ∉ A₁ ∪ A₂ := by
    simp only [A₁, A₂, Finset.mem_union, G.mem_neighborFinset, Finset.mem_sdiff,
      Finset.mem_insert, true_or, not_true_eq_false, and_false, or_false]
    exact G.loopless.irrefl x
  have hdisj_A12 : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact (Finset.mem_sdiff.mp hu2).2 (Finset.mem_insert_of_mem hu1)
  have hV2_sum : ∑ u ∈ V₂, G.degree u =
      G.degree x + (∑ u ∈ A₁, G.degree u) + (∑ w ∈ A₂, G.degree w) := by
    rw [Finset.sum_insert hx_not_A12, Finset.sum_union hdisj_A12, add_assoc]
  have hA1_card : A₁.card ≤ D := by
    rw [G.card_neighborFinset_eq_degree x]; exact (G.degree_le_maxDegree x).trans hD
  have hA2_card : A₂.card ≤ D * (D - 1) := by
    have hsub : A₂ ⊆ A₁.biUnion fun u ↦ (G.neighborFinset u).erase x := by
      intro w hw
      simp only [A₂, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert] at hw
      obtain ⟨⟨u, hu, huw⟩, hnot⟩ := hw
      push Not at hnot
      exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_erase.mpr ⟨hnot.1, huw⟩⟩
    calc A₂.card ≤ (A₁.biUnion fun u ↦ (G.neighborFinset u).erase x).card :=
      Finset.card_le_card hsub
      _ ≤ ∑ u ∈ A₁, ((G.neighborFinset u).erase x).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ A₁, (D - 1) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hx_in : x ∈ G.neighborFinset u :=
            (G.mem_neighborFinset u x).mpr ((G.mem_neighborFinset x u).mp hu).symm
          rw [Finset.card_erase_of_mem hx_in, G.card_neighborFinset_eq_degree u]
          have hdu := (G.degree_le_maxDegree u).trans hD
          omega
      _ = A₁.card * (D - 1) := by simp
      _ ≤ D * (D - 1) := Nat.mul_le_mul_right _ hA1_card
  have hsum_A1_le : ∑ u ∈ A₁, G.degree u ≤ D * D :=
    (Finset.sum_le_sum fun u _ ↦ (G.degree_le_maxDegree u).trans hD).trans
      (by simp [Nat.mul_le_mul_right _ hA1_card])
  have hsum_A2_le : ∑ w ∈ A₂, G.degree w ≤ A₂.card * D :=
    (Finset.sum_le_sum fun w _ ↦ (G.degree_le_maxDegree w).trans hD).trans (by simp)
  have hE_in_le : E_in.card ≤ D ^ 3 := by
    have h1 : E_in.card + A₂.card ≤ (∑ u ∈ A₁, G.degree u) + (∑ w ∈ A₂, G.degree w) := by omega
    have h2 : E_in.card ≤ D * D + A₂.card * (D - 1) := by
      have hmul : A₂.card * D = A₂.card * (D - 1) + A₂.card := by
        cases D with
        | zero => omega
        | succ d => simp [Nat.mul_succ]
      omega
    have h3 : D * D + D * (D - 1) * (D - 1) ≤ D ^ 3 := by
      cases D with
      | zero => omega
      | succ d =>
        simp only [Nat.add_sub_cancel]
        nlinarith
    have h4 : A₂.card * (D - 1) ≤ D * (D - 1) * (D - 1) := Nat.mul_le_mul_right _ hA2_card
    omega
  -- Finally, our target set is a subset of `E_in.erase s(x, y)`!
  have hsxy_in : s(x, y) ∈ E_in :=
    Finset.mem_filter.mpr
      ⟨mem_edgeFinset.mpr hxy, x, Finset.mem_insert_self _ _, Sym2.mem_mk_left x y⟩
  have hsub_target : (G.edgeFinset.filter fun e' ↦ e' ≠ s(x, y) ∧
      ∃ x' ∈ e', ¬ Disjoint (closedNhd G x) (closedNhd G x')) ⊆ E_in.erase s(x, y) := by
    intro e' he'
    simp only [Finset.mem_filter, Finset.mem_erase, E_in] at he' ⊢
    obtain ⟨he'_mem, hne, x', hx'e, hnd⟩ := he'
    exact ⟨hne, he'_mem, x', hmem_V₂ x' hnd, hx'e⟩
  calc (G.edgeFinset.filter fun e' ↦ e' ≠ s(x, y) ∧
          ∃ x' ∈ e', ¬ Disjoint (closedNhd G x) (closedNhd G x')).card
      ≤ (E_in.erase s(x, y)).card := Finset.card_le_card hsub_target
    _ = E_in.card - 1 := Finset.card_erase_of_mem hsxy_in
    _ ≤ D ^ 3 - 1 := Nat.sub_le_sub_right hE_in_le 1

/-- Greedy maximal independent set on the 2-hop conflict graph `Q`: scans `E_t`, maintaining the
blocked vertex set `⋃_{e ∈ S} N[e.1]` in `O(D)` ticks per edge (`main.tex:662-665`). -/
def greedyMISQAux [DecidableEq V] :
    List (V × V) → Finset V → List (V × V) → TimeM ℕ (List (V × V))
  | [], _, acc => pure acc.reverse
  | e :: rest, blocked, acc => do
    TimeM.tick ((closedNhd G e.1).card + 1)
    if Disjoint (closedNhd G e.1) blocked then
      TimeM.tick ((closedNhd G e.1).card)
      greedyMISQAux rest (blocked ∪ closedNhd G e.1) (e :: acc)
    else
      greedyMISQAux rest blocked acc

/-- Run `greedyMISQAux` from the empty blocked set. -/
def greedyMISQ [DecidableEq V] (Et : List (V × V)) : TimeM ℕ (List (V × V)) :=
  greedyMISQAux G Et ∅ []

private theorem greedyMISQAux_spec [DecidableEq V] {D : ℕ} (hD : G.maxDegree ≤ D) :
    ∀ (L : List (V × V)) (blocked : Finset V) (acc : List (V × V)),
      (∀ e ∈ acc, closedNhd G e.1 ⊆ blocked) →
      (∀ v ∈ blocked, ∃ e ∈ acc, v ∈ closedNhd G e.1) →
      acc.Pairwise (fun e₁ e₂ ↦ Disjoint (closedNhd G e₁.1) (closedNhd G e₂.1)) →
      let res := greedyMISQAux G L blocked acc
      res.time ≤ (2 * D + 3) * L.length ∧
      (∀ e ∈ res.ret, e ∈ acc ∨ e ∈ L) ∧
      res.ret.Pairwise (fun e₁ e₂ ↦ Disjoint (closedNhd G e₁.1) (closedNhd G e₂.1)) ∧
      (∀ e ∈ L, ∃ e' ∈ res.ret, ¬ Disjoint (closedNhd G e.1) (closedNhd G e'.1)) ∧
      (∀ e ∈ acc, e ∈ res.ret) ∧
      (acc.Nodup → L.Nodup → (∀ e ∈ L, e ∉ acc) → res.ret.Nodup)
  | [], blocked, acc, _, _, hpw => by
    simp only [greedyMISQAux, TimeM.ret_pure, TimeM.time_pure, List.length_nil, mul_zero, le_refl,
      List.mem_reverse, List.not_mem_nil, or_false, imp_self, implies_true, IsEmpty.forall_iff,
      true_and]
    refine ⟨?_, fun h _ _ ↦ List.nodup_reverse.mpr h⟩
    rw [List.pairwise_reverse]
    exact hpw.imp fun h ↦ h.symm
  | e :: rest, blocked, acc, hsub, hcov, hpw => by
    unfold greedyMISQAux
    have hcard : (closedNhd G e.1).card ≤ D + 1 :=
      (card_closedNhd_le G e.1).trans
        (Nat.add_le_add_right ((G.degree_le_maxDegree e.1).trans hD) 1)
    split_ifs with hdisj
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      have hpw' : (e :: acc).Pairwise (fun e₁ e₂ ↦ Disjoint (closedNhd G e₁.1) (closedNhd G e₂.1))
        := by
        refine List.pairwise_cons.mpr ⟨fun e' he' ↦ Disjoint.mono_right (hsub e' he') hdisj, hpw⟩
      have hsub' : ∀ a ∈ e :: acc, closedNhd G a.1 ⊆ blocked ∪ closedNhd G e.1 := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact Finset.subset_union_right
        · exact (hsub a ha').trans Finset.subset_union_left
      have hcov' : ∀ v ∈ blocked ∪ closedNhd G e.1, ∃ a ∈ e :: acc, v ∈ closedNhd G a.1 := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · obtain ⟨a, ha, hva⟩ := hcov v hv1
          exact ⟨a, List.mem_cons_of_mem _ ha, hva⟩
        · exact ⟨e, List.mem_cons_self, hv2⟩
      have ih := greedyMISQAux_spec hD rest (blocked ∪ closedNhd G e.1) (e :: acc) hsub' hcov' hpw'
      refine ⟨?_, ?_, ih.2.2.1, ?_, ?_, ?_⟩
      · have iht := ih.1; simp only [List.length_cons]; nlinarith
      · intro a ha
        rcases ih.2.1 a ha with h1 | h2
        · rcases List.mem_cons.mp h1 with rfl | h1'
          · exact Or.inr List.mem_cons_self
          · exact Or.inl h1'
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · refine ⟨a, ih.2.2.2.2.1 a List.mem_cons_self, ?_⟩
          rw [Finset.not_disjoint_iff]
          exact ⟨a.1, (mem_closedNhd G).mpr (Or.inl rfl), (mem_closedNhd G).mpr (Or.inl rfl)⟩
        · exact ih.2.2.2.1 a ha'
      · intro a ha; exact ih.2.2.2.2.1 a (List.mem_cons_of_mem _ ha)
      · intro hacc hL hdisjL
        rw [List.nodup_cons] at hL
        exact ih.2.2.2.2.2 (List.nodup_cons.mpr ⟨hdisjL e List.mem_cons_self, hacc⟩) hL.2
          fun a ha hm ↦ by
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact hL.1 ha
            · exact hdisjL a (List.mem_cons_of_mem _ ha) hm'
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      have ih := greedyMISQAux_spec hD rest blocked acc hsub hcov hpw
      refine ⟨?_, ?_, ih.2.2.1, ?_, ih.2.2.2.2.1, ?_⟩
      · have iht := ih.1; simp only [List.length_cons]; nlinarith
      · intro a ha
        rcases ih.2.1 a ha with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · rw [Finset.not_disjoint_iff] at hdisj
          obtain ⟨v, hve, hvb⟩ := hdisj
          obtain ⟨e', he'_acc, hve'⟩ := hcov v hvb
          refine ⟨e', ih.2.2.2.2.1 e' he'_acc, ?_⟩
          rw [Finset.not_disjoint_iff]
          exact ⟨v, hve, hve'⟩
        · exact ih.2.2.2.1 a ha'
      · intro hacc hL hdisjL
        rw [List.nodup_cons] at hL
        exact ih.2.2.2.2.2 hacc hL.2 fun a ha ↦ hdisjL a (List.mem_cons_of_mem _ ha)

/-- Specification of `greedyMISQ`: produces a pairwise `closedNhd`-disjoint subset `S ⊆ Et` with
`Et.length ≤ S.length * D ^ 3` in time at most `(2 * D + 3) * Et.length`. -/
theorem greedyMISQ_spec [DecidableEq V] {D : ℕ} (hD : G.maxDegree ≤ D) (hD1 : 1 ≤ D)
    (Et : List (V × V)) (hadj : ∀ e ∈ Et, G.Adj e.1 e.2)
    (huniq : (Et.map fun e ↦ s(e.1, e.2)).Nodup) :
    let res := greedyMISQ G Et
    res.time ≤ (2 * D + 3) * Et.length ∧
    res.ret.Nodup ∧
    (∀ e ∈ res.ret, e ∈ Et) ∧
    res.ret.Pairwise (fun e₁ e₂ ↦ Disjoint (closedNhd G e₁.1) (closedNhd G e₂.1)) ∧
    Et.length ≤ res.ret.length * D ^ 3 := by
  have hEt_nd : Et.Nodup := List.Nodup.of_map _ huniq
  have h := greedyMISQAux_spec G hD Et ∅ [] (by simp) (by simp) List.Pairwise.nil
  refine ⟨h.1, h.2.2.2.2.2 List.nodup_nil hEt_nd (by simp),
    fun e he ↦ (h.2.1 e he).resolve_left (List.not_mem_nil), h.2.2.1, ?_⟩
  -- Every `e ∈ Et` conflicts with some `e' ∈ res.ret`; each `e' ∈ res.ret` conflicts with at most
  -- `D^3` edges of `Et`!
  classical
  have hsub : Et.toFinset ⊆ (greedyMISQ G Et).ret.toFinset.biUnion fun e' ↦
      Et.toFinset.filter fun e ↦ ¬ Disjoint (closedNhd G e.1) (closedNhd G e'.1) := by
    intro e he
    obtain ⟨e', he', hconf⟩ := h.2.2.2.1 e (List.mem_toFinset.mp he)
    exact Finset.mem_biUnion.mpr ⟨e', List.mem_toFinset.mpr he',
      Finset.mem_filter.mpr ⟨he, hconf⟩⟩
  have hper_e' : ∀ e' ∈ (greedyMISQ G Et).ret.toFinset,
      (Et.toFinset.filter fun e ↦ ¬ Disjoint (closedNhd G e.1) (closedNhd G e'.1)).card ≤
        D ^ 3 := by
    intro e' he'
    have he'_Et : e' ∈ Et := (h.2.1 e' (List.mem_toFinset.mp he')).resolve_left (List.not_mem_nil)
    have hsplit :
        (Et.toFinset.filter fun e ↦ ¬ Disjoint (closedNhd G e.1) (closedNhd G e'.1)).card ≤
        ((Et.toFinset.erase e').filter fun e ↦ ¬ Disjoint (closedNhd G e.1)
          (closedNhd G e'.1)).card + 1 := by
      have hsub1 : (Et.toFinset.filter fun e ↦ ¬ Disjoint (closedNhd G e.1) (closedNhd G e'.1)) ⊆
          insert e' ((Et.toFinset.erase e').filter fun e ↦ ¬ Disjoint (closedNhd G e.1)
            (closedNhd G e'.1)) := by
        intro e he
        rw [Finset.mem_filter] at he
        by_cases heq : e = e'
        · exact Finset.mem_insert.mpr (Or.inl heq)
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨heq, he.1⟩,
          he.2⟩)
      exact (Finset.card_le_card hsub1).trans (Finset.card_insert_le _ _)
    have hmap_le : ((Et.toFinset.erase e').filter fun e ↦
        ¬ Disjoint (closedNhd G e.1) (closedNhd G e'.1)).card ≤ D ^ 3 - 1 := by
      have hinj : Set.InjOn (fun e : V × V ↦ s(e.1, e.2)) (Et.toFinset : Set (V × V)) := by
        intro a ha b hb heq
        rw [Finset.mem_coe, List.mem_toFinset, List.mem_iff_getElem] at ha hb
        obtain ⟨i, hi, rfl⟩ := ha
        obtain ⟨j, hj, rfl⟩ := hb
        have hinj_m := List.nodup_iff_injective_getElem.mp huniq
        have h1 : (Et.map fun e ↦ s(e.1, e.2))[i]'(by simpa using hi) =
            (Et.map fun e ↦ s(e.1, e.2))[j]'(by simpa using hj) := by
          simpa using heq
        have hij := hinj_m (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) h1
        simp only [Fin.mk.injEq] at hij
        subst hij; rfl
      refine (Finset.card_le_card_of_injOn (fun e : V × V ↦ s(e.1, e.2)) ?_
        (hinj.mono fun a ha ↦ Finset.mem_erase.mp (Finset.mem_filter.mp ha).1 |>.2)).trans
        (card_twoHop_edges_le G hD hD1 (hadj e' he'_Et))
      intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, List.mem_toFinset] at he ⊢
      obtain ⟨⟨hne, he_Et⟩, hnd⟩ := he
      refine ⟨mem_edgeFinset.mpr (hadj e he_Et),
        fun hsym ↦ hne (hinj (Finset.mem_coe.mpr (List.mem_toFinset.mpr he_Et))
          (Finset.mem_coe.mpr (List.mem_toFinset.mpr he'_Et)) hsym),
        e.1, Sym2.mem_mk_left e.1 e.2, fun hd ↦ hnd hd.symm⟩
    have hD3 : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D hD1
    omega
  calc Et.length
      = Et.toFinset.card := (List.toFinset_card_of_nodup hEt_nd).symm
    _ ≤ ((greedyMISQ G Et).ret.toFinset.biUnion fun e' ↦
          Et.toFinset.filter fun e ↦ ¬ Disjoint (closedNhd G e.1) (closedNhd G e'.1)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ e' ∈ (greedyMISQ G Et).ret.toFinset,
          (Et.toFinset.filter fun e ↦ ¬ Disjoint (closedNhd G e.1) (closedNhd G e'.1)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _e' ∈ (greedyMISQ G Et).ret.toFinset, D ^ 3 := Finset.sum_le_sum hper_e'
    _ = (greedyMISQ G Et).ret.length * D ^ 3 := by
        unfold greedyMISQ
        rw [Finset.sum_const, smul_eq_mul,
          List.toFinset_card_of_nodup (h.2.2.2.2.2 List.nodup_nil hEt_nd (by simp))]

end ConflictGraphQ

end Papers.arxiv_2401_13839
