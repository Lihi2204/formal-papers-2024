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

public import Papers.arxiv_2401_13839.Fans
import Mathlib.Tactic.Linarith

/-!
# Algorithmic Vizing Adjacency Lemma (VAL) and Vizing's Theorem

Formalization of Theorem 2 (`th:VAL`, `main.tex:216-220`) and Theorem (`th:weak-edge-coloring`,
`main.tex:567-598`) of Łukasz Kowalik,
*Edge-coloring sparse graphs with $\Delta$ colors in quasilinear time* (`arXiv:2401.13839`):

- `VALOutput`, `algorithmicVALTypeM` (`(V4)` and `(V5)`), `algorithmicVALM`, and
  `algorithmicVALM_spec` establishing `O(D + |P|)` running time and properties `(V1)`–`(V5)`.
- Theorem 2 (Vizing Adjacency Lemma, `th:VAL`, `main.tex:216-220`): `vizing_adjacency_lemma`,
  plus Vizing's theorem `vizing_edgeColorable_succ` as an immediate corollary.
-/

public section

namespace Papers.arxiv_2401_13839

open SimpleGraph Cslib.Algorithms.Lean

section AlgorithmicVAL

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}

/-- Output of Algorithmic VAL (`th:weak-edge-coloring`, `main.tex:567-579`): the updated partial
coloring, the maximal alternating path `P` (empty when `(A1)` holds), and its `AltType`. -/
@[ext]
structure VALOutput (G : SimpleGraph V) (D : ℕ) where
  /-- The extended partial `D`-edge-coloring. -/
  coloring : PartialEdgeColoring G D
  /-- The maximal alternating path `P` used (empty list `[]` if no Kempe swap was needed). -/
  altPathVertices : List V
  /-- The unordered color-pair type of `P` (`none` when `P = []`). -/
  altType : AltType D

/-- Choose the alternating free color `c' ∈ freeColors x`: uses `cOpt` if supplied (1 tick),
otherwise takes the first color in `freeColorList π x` (`D + 1` ticks). -/
def chooseFreeColorM (π : PartialEdgeColoring G D) (x : V) (cOpt : Option (Fin D)) :
    TimeM ℕ (Option (Fin D)) :=
  match cOpt with
  | some c' => do TimeM.tick 1; pure (some c')
  | none => do TimeM.tick (D + 1); pure (π.freeColorList x).head?

/-- Determine the `AltType` of the maximal alternating path `P` that Algorithmic VAL uses for
`(x, y)` (without tracing or swapping `P`) in time `O(D)` — implements **(V4)** and **(V5)** of
Theorem (`th:weak-edge-coloring`, `main.tex:576-577, 597`). -/
noncomputable def algorithmicVALTypeM (π : PartialEdgeColoring G D) (x y : V)
    (cOpt : Option (Fin D)) : TimeM ℕ (AltType D) := do
  let fanM := findMinimalActiveFanM G π x y
  TimeM.tick fanM.time
  match fanM.ret with
  | none => pure none
  | some res =>
    if res.isA1 then
      pure none
    else
      let c'Opt ← chooseFreeColorM G π x cOpt
      match c'Opt with
      | none => pure none
      | some c' =>
        TimeM.tick 1
        if hne : res.ys ≠ [] then
          if c' ∈ π.freeColors (res.ys.getLast hne) then
            pure none
          else if hcc' : res.witnessColor ≠ c' then
            pure (altTypePair hcc')
          else
            pure none
        else
          pure none

/-- **Property (V4)** (`main.tex:576`): `algorithmicVALTypeM` runs in `O(D)` time (at most
`4 * D + 3` ticks). -/
theorem algorithmicVALTypeM_time_le (hD : G.maxDegree ≤ D) {π : PartialEdgeColoring G D}
    {x y : V} (hweak : IsWeakAt G D x y) (hnone : π.color s(x, y) = none)
    (cOpt : Option (Fin D)) :
    (algorithmicVALTypeM G π x y cOpt).time ≤ 4 * D + 3 := by
  obtain ⟨res, hret, _, _, _, _, _, htime⟩ := findMinimalActiveFanM_spec G hD hweak hnone
  unfold algorithmicVALTypeM
  simp only [TimeM.time_bind, TimeM.time_tick, hret]
  cases res.isA1
  · simp only [Bool.false_eq_true, ↓reduceIte, TimeM.time_bind]
    have hct : (chooseFreeColorM G π x cOpt).time ≤ D + 1 := by
      cases cOpt <;> simp [chooseFreeColorM]
    cases (chooseFreeColorM G π x cOpt).ret with
    | none => simp only [TimeM.time_pure]; omega
    | some c' =>
      simp only [TimeM.time_bind, TimeM.time_tick]
      split_ifs <;> simp only [TimeM.time_pure] <;> omega
  · simp only [↓reduceIte, TimeM.time_pure]; omega

/-- **Property (V5)** (`main.tex:577`): the alternating-path type determined by
`algorithmicVALTypeM` depends only on `{(π(xz), π(z)) | z ∈ N(x)}`. -/
theorem algorithmicVALTypeM_congr {π₁ π₂ : PartialEdgeColoring G D} {x y : V} (hadj : G.Adj x y)
    (hxz : ∀ z : V, G.Adj x z → π₁.color s(x, z) = π₂.color s(x, z))
    (huz : ∀ z : V, G.Adj x z → π₁.usedColors z = π₂.usedColors z)
    (cOpt : Option (Fin D)) :
    (algorithmicVALTypeM G π₁ x y cOpt).ret = (algorithmicVALTypeM G π₂ x y cOpt).ret := by
  unfold algorithmicVALTypeM
  have hux : π₁.usedColors x = π₂.usedColors x := PartialEdgeColoring.usedColors_congr hxz
  have hfan : (findMinimalActiveFanM G π₁ x y).ret = (findMinimalActiveFanM G π₂ x y).ret :=
    findMinimalActiveFanM_congr G hadj hxz huz
  have hch : (chooseFreeColorM G π₁ x cOpt).ret = (chooseFreeColorM G π₂ x cOpt).ret := by
    cases cOpt with
    | some c' => rfl
    | none =>
      simp only [chooseFreeColorM, TimeM.ret_bind, TimeM.ret_pure]
      rw [PartialEdgeColoring.freeColorList_congr hux]
  simp only [TimeM.ret_bind, hfan]
  cases hfr : (findMinimalActiveFanM G π₂ x y).ret with
  | none => rfl
  | some res =>
    dsimp only
    cases res.isA1
    · simp only [Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, hch]
      cases (chooseFreeColorM G π₂ x cOpt).ret with
      | none => rfl
      | some c' =>
        simp only [TimeM.ret_bind]
        by_cases hne : res.ys ≠ []
        · have hy_adj : G.Adj x (res.ys.getLast hne) :=
            findMinimalActiveFanM_adj_of_mem G hadj hfr _ (List.getLast_mem hne)
          have hfree_eq : (c' ∈ π₁.freeColors (res.ys.getLast hne)) ↔
              (c' ∈ π₂.freeColors (res.ys.getLast hne)) := by
            rw [PartialEdgeColoring.freeColors_eq_of_usedColors_eq (huz _ hy_adj)]
          simp only [hfree_eq]
        · simp only [hne, ↓reduceDIte]
    · simp only [↓reduceIte]

/-- Helper: after swapping `(c, c')` along `P = altPath π x c c'`, if `ys` is a minimal active
fan failing `(A1)` on `c'` with `c ∈ free(ys[i]) ∩ free(ys.getLast)` (`i + 1 < ys.length`),
then choosing `j = if w = ys[i] then ys.length - 1 else i` preserves `IsFan` on `ys.take (j + 1)`
and makes `c` free at both `x` and `ys[j]`. -/
private theorem swap_preserves_fan [DecidableEq V] {π : PartialEdgeColoring G D} {x : V}
    {ys : List V} {c c' : Fin D} (hmin : IsMinimalActiveFan G π x ys)
    (hc'_x : c' ∈ π.freeColors x) (hc'_not_last : c' ∉ π.freeColors (ys.getLast hmin.1.nonempty))
    (hc_used_x : c ∈ π.usedColors x)
    {i : ℕ} (hi : i + 1 < ys.length)
    (hci : c ∈ π.freeColors (ys[i]'(by omega)))
    (hck : c ∈ π.freeColors (ys.getLast hmin.1.nonempty)) :
    let hne_cc' : c ≠ c' := fun h ↦ (π.mem_freeColors.mp hc'_x) (h ▸ hc_used_x)
    let P := altPath π x c c'
    let w := P.getLast (altPath_ne_nil π x c c')
    let j := if w = ys[i]'(by omega) then ys.length - 1 else i
    let π' := swapAltPath π hne_cc' hc'_x
    ∃ hj : j < ys.length,
      IsFan G π' x (ys.take (j + 1)) ∧
      c ∈ π'.freeColors x ∧
      c ∈ π'.freeColors (ys[j]'hj) := by
  classical
  intro hne_cc' P w j π'
  have hF := hmin.1
  have hdrop := hmin.2.2
  have hlen2 : 1 < ys.length := by omega
  have hdrop_not : ¬ IsActiveFan G π x ys.dropLast := hdrop hlen2
  have hP_len2 : 2 ≤ P.length := two_le_length_altPath_of_mem_usedColors π hc_used_x
  -- Every `ys[t]` (`t < ys.length`) has `c' ∉ π.freeColors ys[t]`.
  have hc'_not_any : ∀ (t : ℕ) (ht : t < ys.length), c' ∉ π.freeColors (ys[t]'ht) := by
    intro t ht hmem
    by_cases htl : t = ys.length - 1
    · rw [List.getLast_eq_getElem] at hc'_not_last
      exact hc'_not_last (by subst htl; exact hmem)
    · have ht_drop : t < ys.dropLast.length := by rw [List.length_dropLast]; omega
      exact hdrop_not (Or.inl ⟨ys.dropLast[t]'ht_drop, List.getElem_mem ht_drop,
        ⟨c', Finset.mem_inter.mpr ⟨by rwa [List.getElem_dropLast], hc'_x⟩⟩⟩)
  -- For `t < ys.length - 1` with `t ≠ i`, `c ∉ π.freeColors ys[t]`.
  have hc_unique_drop : ∀ (t : ℕ) (ht : t + 1 < ys.length), t ≠ i →
      c ∉ π.freeColors (ys[t]'(by omega)) := by
    intro t ht hti hmem
    have ht_drop : t < ys.dropLast.length := by rw [List.length_dropLast]; omega
    have hi_drop : i < ys.dropLast.length := by rw [List.length_dropLast]; omega
    exact hdrop_not (Or.inr ⟨t, i, ht_drop, hi_drop, hti,
      ⟨c, Finset.mem_inter.mpr ⟨by rwa [List.getElem_dropLast], by rwa [List.getElem_dropLast]⟩⟩⟩)
  -- Crucially: `w` cannot be `ys[t]` for any `t < ys.length - 1` with `t ≠ i`!
  have hw_not_other : ∀ (t : ℕ) (ht : t + 1 < ys.length), t ≠ i → w ≠ ys[t]'(by omega) := by
    intro t ht hti hw_eq
    have hlf : (if Even (P.length - 1) then c else c') ∈ π.freeColors w :=
      last_free_altPath π hne_cc' hc'_x
    rw [hw_eq] at hlf
    by_cases hev : Even (P.length - 1)
    · simp only [hev, ↓reduceIte] at hlf
      exact hc_unique_drop t ht hti hlf
    · simp only [hev, ↓reduceIte] at hlf
      exact hc'_not_any t (by omega) hlf
  have hcx' : c ∈ π'.freeColors x := cUsed_mem_freeColors_swapAltPath π hne_cc' hc'_x
  have hne_x : ∀ (t : ℕ) (ht : t < ys.length), ys[t]'ht ≠ x := fun t ht ↦
    (G.ne_of_adj (hF.adj _ (List.getElem_mem ht))).symm
  -- No edge `s(x, ys[r])` can have color `c'` (since `c' ∈ freeColors x`).
  have hnot_c' : ∀ (r : ℕ) (hr : r < ys.length), π.color s(x, ys[r]'hr) ≠ some c' := fun r hr ↦
    (π.mem_freeColors_iff_forall.mp hc'_x) (ys[r]'hr) (hF.adj _ (List.getElem_mem hr))
  -- Any edge `s(x, ys[r])` with `π.color s(x, ys[r]) ≠ some c` is NOT in `pathEdges P`.
  have hnot_path_of_ne_c : ∀ (r : ℕ) (hr : r < ys.length),
      π.color s(x, ys[r]'hr) ≠ some c → s(x, ys[r]'hr) ∉ pathEdges P := by
    intro r hr hnc hmem
    rcases color_mem_of_mem_pathEdges_altPath π hmem with hc1 | hc2
    · exact hnc hc1
    · exact hnot_c' r hr hc2
  by_cases hwi : w = ys[i]'(by omega)
  · -- Case `w = ys[i]`: choose `j = ys.length - 1` (the full fan `ys`)!
    have hj_eq : j = ys.length - 1 := by simp only [j, hwi, ↓reduceIte]
    have hj : j < ys.length := by omega
    refine ⟨hj, ?_, hcx', ?_⟩
    · have htake : ys.take (j + 1) = ys := by
        rw [show j + 1 = ys.length by omega, List.take_length]
      rw [htake]
      have hci_w : c ∈ π.freeColors ((altPath π x c c').getLast (altPath_ne_nil π x c c')) := by
        change c ∈ π.freeColors w; rw [hwi]; exact hci
      have hfree_yi : π'.freeColors (ys[i]'(by omega)) =
          insert c' ((π.freeColors (ys[i]'(by omega))).erase c) := by
        have h := freeColors_swapAltPath_last_of_cUsed_free π hne_cc' hc'_x hP_len2 hci_w
        simpa [π', P, w, hwi] using h
      have hfree_other : ∀ (t : ℕ) (ht : t < ys.length), t ≠ i →
          π'.freeColors (ys[t]'ht) = π.freeColors (ys[t]'ht) := by
        intro t ht hti
        have hwt : ys[t]'ht ≠ w := by
          rw [hwi]
          intro heq
          have hinj := List.nodup_iff_injective_getElem.mp hF.nodup
          have := hinj (a₁ := ⟨t, ht⟩) (a₂ := ⟨i, by omega⟩) heq
          exact hti (Fin.mk.inj this)
        exact PartialEdgeColoring.freeColors_eq_of_usedColors_eq
          (usedColors_swapAltPath_of_ne_endpoints π hne_cc' hc'_x (hne_x t ht) hwt)
      refine ⟨hF.nonempty, hF.nodup, hF.adj, ?_, ?_, hF.deg_lt⟩
      · intro h0
        have hnone := hF.first_uncolored h0
        have hnp : s(x, ys[0]'h0) ∉ pathEdges P :=
          hnot_path_of_ne_c 0 h0 (by rw [hnone]; exact fun h ↦ nomatch h)
        rw [color_swapAltPath_of_notMem π hne_cc' hc'_x hnp, hnone]
      · intro r hr hr1
        obtain ⟨col, hcol, t, ht, hfr⟩ := hF.fan_color r hr hr1
        by_cases hcol_c : col = c
        · subst hcol_c
          -- Then `t = i` (by uniqueness of `c` in `ys.dropLast`), and `s(x, ys[r])` is the first
          -- edge of `P`!
          have hti : t = i := by
            by_contra hne_ti
            exact hc_unique_drop t (by omega) hne_ti hfr
          subst hti
          have hmem_P : s(x, ys[r]'hr) ∈ pathEdges P := by
            have h0 : P[0]'(by omega) = x := by
              obtain ⟨tail, htail⟩ := head_altPath π x col c'
              simp [P, htail]
            have hstep0 : π.color s(P[0]'(by omega), P[1]'(by omega)) =
                some (if Even 0 then col else c') :=
              (altPath_step_color π x col c' 0 (by change 0 + 1 < P.length; omega)).2
            simp only [Even.zero, ↓reduceIte, h0] at hstep0
            have hreq : ys[r]'hr = P[1]'(by omega) := π.eq_of_color_eq hcol hstep0
            rw [mem_pathEdges_iff]
            exact ⟨0, by omega, by rw [h0, hreq]⟩
          refine ⟨c', ?_, t, ht, ?_⟩
          · exact color_swapAltPath_of_mem_cUsed π hne_cc' hc'_x hmem_P hcol
          · rw [hfree_yi]; exact Finset.mem_insert_self _ _
        · have hnp : s(x, ys[r]'hr) ∉ pathEdges P :=
            hnot_path_of_ne_c r hr (by rw [hcol]; exact fun h ↦ hcol_c (Option.some.inj h))
          refine ⟨col, by rw [color_swapAltPath_of_notMem π hne_cc' hc'_x hnp, hcol], t, ht, ?_⟩
          by_cases hti : t = i
          · subst hti
            rw [hfree_yi]
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hcol_c, hfr⟩)
          · rw [hfree_other t (Nat.lt_trans ht hr) hti]; exact hfr
    · -- `c ∈ π'.freeColors (ys[j])` where `j = ys.length - 1 ≠ i`!
      have hne_last_w : ys[j]'hj ≠ w := by
        rw [hwi]
        intro heq
        have hinj := List.nodup_iff_injective_getElem.mp hF.nodup
        have := hinj (a₁ := ⟨j, hj⟩) (a₂ := ⟨i, by omega⟩) heq
        simp only [Fin.mk.injEq] at this
        omega
      rw [PartialEdgeColoring.freeColors_eq_of_usedColors_eq
        (usedColors_swapAltPath_of_ne_endpoints π hne_cc' hc'_x (hne_x j hj) hne_last_w)]
      rw [List.getLast_eq_getElem] at hck
      simp only [hj_eq]
      exact hck
  · -- Case `w ≠ ys[i]`: choose `j = i`! No vertex in `ys.take (i + 1)` is `w`, and no edge
    -- `s(x, ys[r])` (`r ≤ i`) has color `c`!
    have hj_eq : j = i := by simp only [j, hwi, ↓reduceIte]
    have hj : j < ys.length := by omega
    have hfree_le : ∀ (t : ℕ) (ht : t ≤ i),
        π'.freeColors (ys[t]'(by omega)) = π.freeColors (ys[t]'(by omega)) := by
      intro t ht
      have hwt : ys[t]'(by omega) ≠ w := by
        by_cases hti : t = i
        · subst hti; exact Ne.symm hwi
        · exact Ne.symm (hw_not_other t (by omega) hti)
      exact PartialEdgeColoring.freeColors_eq_of_usedColors_eq
        (usedColors_swapAltPath_of_ne_endpoints π hne_cc' hc'_x (hne_x t (by omega)) hwt)
    refine ⟨hj, ?_, hcx', ?_⟩
    · have hF_pre : IsFan G π x (ys.take (j + 1)) := hF.take G hj
      refine ⟨hF_pre.nonempty, hF_pre.nodup, hF_pre.adj, ?_, ?_, hF_pre.deg_lt⟩
      · intro h0
        have hnone := hF.first_uncolored (by omega)
        have hnp : s(x, ys[0]'(by omega)) ∉ pathEdges P :=
          hnot_path_of_ne_c 0 (by omega) (by rw [hnone]; exact fun h ↦ nomatch h)
        rw [List.getElem_take, color_swapAltPath_of_notMem π hne_cc' hc'_x hnp, hnone]
      · intro r hr hr1
        have hr_le : r ≤ i := by rw [List.length_take] at hr; omega
        obtain ⟨col, hcol, t, ht, hfr⟩ := hF_pre.fan_color r hr hr1
        rw [List.getElem_take] at hcol hfr
        have hcol_ne_c : col ≠ c := by
          rintro rfl
          exact hc_unique_drop t (by omega) (by omega) hfr
        have hnp : s(x, ys[r]'(by omega)) ∉ pathEdges P :=
          hnot_path_of_ne_c r (by omega) (by rw [hcol]; exact fun h ↦ hcol_ne_c (Option.some.inj h))
        refine ⟨col, ?_, t, ht, ?_⟩
        · rw [List.getElem_take, color_swapAltPath_of_notMem π hne_cc' hc'_x hnp, hcol]
        · rw [List.getElem_take, hfree_le t (by omega)]; exact hfr
    · simp only [hj_eq]
      rw [hfree_le i le_rfl]
      exact hci

/-- Scan `ys` from index `0` to find an index `i < ys.length - 1` where `c ∈ π.freeColors ys[i]`,
charging `1` tick per step (`main.tex:592`). -/
def findEarlierFreeIdx (π : PartialEdgeColoring G D) (c : Fin D) :
    List V → ℕ → TimeM ℕ (Option ℕ)
  | [], _ => pure none
  | y :: rest, idx => do
    TimeM.tick 1
    if c ∈ π.freeColors y then
      pure (some idx)
    else
      findEarlierFreeIdx π c rest (idx + 1)

private theorem findEarlierFreeIdx_spec (π : PartialEdgeColoring G D) (c : Fin D) :
    ∀ (l : List V) (base : ℕ),
      (findEarlierFreeIdx G π c l base).time ≤ l.length ∧
      match (findEarlierFreeIdx G π c l base).ret with
      | none => ∀ y ∈ l, c ∉ π.freeColors y
      | some idx => ∃ h : idx - base < l.length, base ≤ idx ∧ c ∈ π.freeColors (l[idx - base]'h)
  | [], base => by simp [findEarlierFreeIdx, TimeM.ret_pure, TimeM.time_pure]
  | y :: rest, base => by
    unfold findEarlierFreeIdx
    split_ifs with h
    · simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
        add_zero, List.length_cons]
      exact ⟨by omega, ⟨by omega, le_rfl, by simpa using h⟩⟩
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, List.length_cons]
      have ih := findEarlierFreeIdx_spec π c rest (base + 1)
      refine ⟨by omega, ?_⟩
      cases hret : (findEarlierFreeIdx G π c rest (base + 1)).ret with
      | none =>
        rw [hret] at ih
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact h
        · exact ih.2 z hz'
      | some idx =>
        rw [hret] at ih
        obtain ⟨hlt, hle, hmem⟩ := ih.2
        refine ⟨by omega, by omega, ?_⟩
        have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
        simpa [hsub] using hmem

/-- Existence of the earlier free index returned by `findEarlierFreeIdx` under `(A2)`. -/
private theorem findEarlierFreeIdx_exists {π : PartialEdgeColoring G D} {c : Fin D} {ys : List V}
    (ha2 : ∃ (i : ℕ) (hi : i + 1 < ys.length), c ∈ π.freeColors (ys[i]'(by omega))) :
    ∃ i : ℕ, (findEarlierFreeIdx G π c ys.dropLast 0).ret = some i ∧
      ∃ hi : i + 1 < ys.length, c ∈ π.freeColors (ys[i]'(by omega)) := by
  have hidx_spec := findEarlierFreeIdx_spec G π c ys.dropLast 0
  cases hret : (findEarlierFreeIdx G π c ys.dropLast 0).ret with
  | none =>
    rw [hret] at hidx_spec
    obtain ⟨i₀, hi₀, hc0⟩ := ha2
    have hi₀_drop : i₀ < ys.dropLast.length := by rw [List.length_dropLast]; omega
    have hmem : ys[i₀]'(by omega) ∈ ys.dropLast := by
      rw [← List.getElem_dropLast hi₀_drop]; exact List.getElem_mem hi₀_drop
    exact False.elim (hidx_spec.2 _ hmem hc0)
  | some i =>
    rw [hret] at hidx_spec
    obtain ⟨hlt, _, hmem⟩ := hidx_spec.2
    simp only [Nat.sub_zero] at hlt hmem
    have hi1 : i + 1 < ys.length := by rw [List.length_dropLast] at hlt; omega
    rw [List.getElem_dropLast hlt] at hmem
    exact ⟨i, rfl, hi1, hmem⟩

/-- Existence of the free color chosen by `chooseFreeColorM` when `xy` is uncolored. -/
private theorem chooseFreeColorM_exists (hD : G.maxDegree ≤ D) (π : PartialEdgeColoring G D)
    {x y : V} (hweak : IsWeakAt G D x y) (hnone : π.color s(x, y) = none)
    (cOpt : Option (Fin D)) (hcOpt : ∀ c', cOpt = some c' → c' ∈ π.freeColors x) :
    ∃ c' : Fin D, (chooseFreeColorM G π x cOpt).ret = some c' ∧ c' ∈ π.freeColors x := by
  cases cOpt with
  | some c' =>
    exact ⟨c', by simp [chooseFreeColorM], hcOpt c' rfl⟩
  | none =>
    have hne_free : (π.freeColors x).Nonempty :=
      π.freeColors_nonempty_of_uncolored hweak.1 hnone ((G.degree_le_maxDegree x).trans hD)
    have hne_list : π.freeColorList x ≠ [] := by
      obtain ⟨c₀, hc₀⟩ := hne_free
      exact List.ne_nil_of_mem ((π.mem_freeColorList).mpr hc₀)
    cases hfl : π.freeColorList x with
    | nil => exact False.elim (hne_list hfl)
    | cons c' rest =>
      refine ⟨c', by simp [chooseFreeColorM, hfl], ?_⟩
      exact (π.mem_freeColorList).mp (hfl ▸ List.mem_cons_self)

/-- **Theorem (Algorithmic VAL)** (`th:weak-edge-coloring`, `main.tex:567-579`): given an uncolored
`(D, x)`-weak edge `e = xy` (with `G.maxDegree ≤ D`) and an optional caller-specified color
`cOpt` free at `x`, extends `π` to color `π.coloredEdges ∪ {s(x, y)}` in `O(D + |P|)` steps. -/
noncomputable def algorithmicVALM [DecidableEq V] (hD : G.maxDegree ≤ D)
    (π : PartialEdgeColoring G D) {x y : V} (hweak : IsWeakAt G D x y)
    (hnone : π.color s(x, y) = none) (cOpt : Option (Fin D))
    (hcOpt : ∀ c', cOpt = some c' → c' ∈ π.freeColors x) : TimeM ℕ (VALOutput G D) := do
  let fanResM := findMinimalActiveFanM G π x y
  TimeM.tick fanResM.time
  have hspec := findMinimalActiveFanM_spec G hD hweak hnone
  let res : FanBuildResult V D := hspec.choose
  have hres := hspec.choose_spec
  have hne : res.ys ≠ [] := by obtain ⟨h, _⟩ := hres.2; exact h
  have hres2 : res.ys[0]'(List.length_pos_of_ne_nil hne) = y ∧
      IsMinimalActiveFan G π x res.ys ∧
      (res.isA1 = true →
        res.witnessColor ∈ π.freeColors (res.ys.getLast hne) ∧
        res.witnessColor ∈ π.freeColors x) ∧
      (res.isA1 = false →
        ∃ (i : ℕ) (hi : i + 1 < res.ys.length),
          res.witnessColor ∈ π.freeColors (res.ys[i]'(by omega)) ∧
          res.witnessColor ∈ π.freeColors (res.ys.getLast hne)) ∧
      (findMinimalActiveFanM G π x y).time ≤ 3 * D + 1 := by
    obtain ⟨_, h⟩ := hres.2; exact h
  have hmin : IsMinimalActiveFan G π x res.ys := hres2.2.1
  if ha1 : res.isA1 = true then
    let π' ← rotateFanM G π x res.ys res.witnessColor hmin.1
      (hres2.2.2.1 ha1).2 (hres2.2.2.1 ha1).1
    pure ⟨π', [], none⟩
  else
    have ha1_false : res.isA1 = false := Bool.eq_false_iff.mpr ha1
    let hc'M := chooseFreeColorM G π x cOpt
    TimeM.tick hc'M.time
    let c' : Fin D := (chooseFreeColorM_exists G hD π hweak hnone cOpt hcOpt).choose
    have hc'_spec := (chooseFreeColorM_exists G hD π hweak hnone cOpt hcOpt).choose_spec
    TimeM.tick 1
    if hc'k : c' ∈ π.freeColors (res.ys.getLast hne) then
      let π' ← rotateFanM G π x res.ys c' hmin.1 hc'_spec.2 hc'k
      pure ⟨π', [], none⟩
    else
      let idxM := findEarlierFreeIdx G π res.witnessColor res.ys.dropLast 0
      TimeM.tick idxM.time
      have ha2 := hres2.2.2.2.1 ha1_false
      have hi_ex := findEarlierFreeIdx_exists G (by
        obtain ⟨i₀, hi₀, hc0, _⟩ := ha2; exact ⟨i₀, hi₀, hc0⟩)
      let i : ℕ := hi_ex.choose
      have hi_spec := hi_ex.choose_spec
      have hi1 : i + 1 < res.ys.length := hi_spec.2.choose
      have hci : res.witnessColor ∈ π.freeColors (res.ys[i]'(by omega)) := hi_spec.2.choose_spec
      have hck : res.witnessColor ∈ π.freeColors (res.ys.getLast hne) :=
        ha2.choose_spec.choose_spec.2
      have hc_used : res.witnessColor ∈ π.usedColors x := by
        by_contra hfree
        have hlen2 : 1 < res.ys.length := by omega
        have hi_drop : i < res.ys.dropLast.length := by rw [List.length_dropLast]; omega
        exact hmin.2.2 hlen2 (Or.inl ⟨res.ys.dropLast[i]'hi_drop, List.getElem_mem hi_drop,
          ⟨res.witnessColor, Finset.mem_inter.mpr
            ⟨by rwa [List.getElem_dropLast], π.mem_freeColors.mpr hfree⟩⟩⟩)
      have hne_cc' : res.witnessColor ≠ c' := fun h ↦
        (π.mem_freeColors.mp hc'_spec.2) (by change c' ∈ π.usedColors x; rw [← h]; exact hc_used)
      let PM := traceAltPathM π x res.witnessColor c'
      TimeM.tick PM.time
      let swapM := swapAltPathM π hne_cc' hc'_spec.2
      TimeM.tick swapM.time
      let P := altPath π x res.witnessColor c'
      let πSwap := swapAltPath π hne_cc' hc'_spec.2
      have hswap_fan := swap_preserves_fan G hmin hc'_spec.2 hc'k hc_used hi1 hci hck
      let w := P.getLast (altPath_ne_nil π x res.witnessColor c')
      let j := if w = res.ys[i]'(by omega) then res.ys.length - 1 else i
      have hj : j < res.ys.length := hswap_fan.choose
      have hF_swap := hswap_fan.choose_spec.1
      have hcx_swap := hswap_fan.choose_spec.2.1
      have hcj_swap := hswap_fan.choose_spec.2.2
      have hys_sub_last : (res.ys.take (j + 1)).getLast hF_swap.nonempty = res.ys[j]'hj := by
        rw [List.getLast_eq_getElem, List.getElem_take]
        congr 1
        rw [List.length_take]; omega
      let π' ← rotateFanM G πSwap x (res.ys.take (j + 1)) res.witnessColor hF_swap hcx_swap
        (hys_sub_last.symm ▸ hcj_swap)
      pure ⟨π', P, altTypePair hne_cc'⟩

/-- **Theorem (Algorithmic VAL)** (`th:weak-edge-coloring`, `main.tex:567-579`): complete
correctness, `O(D + |P|)` running time (`≤ 8 * D + 2 * |E(P)| + 7`), and properties `(V1)`–`(V5)`
of `algorithmicVALM`. -/
theorem algorithmicVALM_spec [DecidableEq V] (hD : G.maxDegree ≤ D)
    (π : PartialEdgeColoring G D) {x y : V} (hweak : IsWeakAt G D x y)
    (hnone : π.color s(x, y) = none) (cOpt : Option (Fin D))
    (hcOpt : ∀ c', cOpt = some c' → c' ∈ π.freeColors x) :
    let run := algorithmicVALM G hD π hweak hnone cOpt hcOpt
    let out := run.ret
    -- Coloring extends `π.coloredEdges` by `{s(x, y)}`.
    out.coloring.coloredEdges = insert s(x, y) π.coloredEdges ∧
    -- Running time `O(D + |P|)`.
    run.time ≤ 8 * D + 2 * (pathEdges out.altPathVertices).length + 7 ∧
    -- Structure of `P` and `(V1)`: either `P = []` (`altType = none`) or `P = altPath π x c c'`
    -- with `c ≠ c'`, `c ∈ usedColors x`, `c' ∈ freeColors x`, matching `cOpt` when given.
    ((out.altPathVertices = [] ∧ out.altType = none) ∨
      ∃ (c c' : Fin D) (hne : c ≠ c'),
        c ∈ π.usedColors x ∧ c' ∈ π.freeColors x ∧
        (∀ c₀, cOpt = some c₀ → c' = c₀) ∧
        out.altPathVertices = altPath π x c c' ∧
        out.altType = altTypePair hne) ∧
    -- `(V2)`: `π'` differs from `π` only on edges incident to `x` and edges of `P`.
    (∀ e : Sym2 V, x ∉ e → e ∉ pathEdges out.altPathVertices →
      out.coloring.color e = π.color e) ∧
    -- `(V3)`: `usedColors` changes only inside `N[x]` or at the far endpoint of `P`.
    (∀ v : V, v ≠ x → ¬ G.Adj x v →
      (∀ hne : out.altPathVertices ≠ [], v ≠ out.altPathVertices.getLast hne) →
      out.coloring.usedColors v = π.usedColors v) ∧
    -- `(V4)`: `out.altType` equals the `O(D)`-computable type from `algorithmicVALTypeM`.
    out.altType = (algorithmicVALTypeM G π x y cOpt).ret := by
  set hspec := findMinimalActiveFanM_spec G hD hweak hnone
  set res := hspec.choose
  have hres := hspec.choose_spec
  obtain ⟨hne, hy0, hmin, ha1_spec, ha2_spec, hft⟩ := hres.2
  have hys_le_D : res.ys.length ≤ D := by
    have hsub : res.ys.toFinset ⊆ G.neighborFinset x := by
      intro z hz
      exact (G.mem_neighborFinset x z).mpr (hmin.1.adj z (List.mem_toFinset.mp hz))
    calc res.ys.length = res.ys.toFinset.card := (List.toFinset_card_of_nodup hmin.1.nodup).symm
      _ ≤ (G.neighborFinset x).card := Finset.card_le_card hsub
      _ = G.degree x := G.card_neighborFinset_eq_degree x
      _ ≤ D := (G.degree_le_maxDegree x).trans hD
  by_cases ha1 : res.isA1 = true
  · -- Case `(A1)` directly from `findMinimalActiveFanM`
    have hrun : algorithmicVALM G hD π hweak hnone cOpt hcOpt =
        (do TimeM.tick (findMinimalActiveFanM G π x y).time
            let π' ← rotateFanM G π x res.ys res.witnessColor hmin.1
              (ha1_spec ha1).2 (ha1_spec ha1).1
            pure ⟨π', [], none⟩) := by
      unfold algorithmicVALM
      dsimp only
      congr 1; funext _
      exact dite_eq_left ha1
    have hret_eq : (algorithmicVALM G hD π hweak hnone cOpt hcOpt).ret =
        ⟨(rotateFanM G π x res.ys res.witnessColor hmin.1
            (ha1_spec ha1).2 (ha1_spec ha1).1).ret, [], none⟩ := by
      rw [hrun]; simp only [TimeM.ret_bind, TimeM.ret_pure]
    have htime_eq : (algorithmicVALM G hD π hweak hnone cOpt hcOpt).time =
        (findMinimalActiveFanM G π x y).time +
        (rotateFanM G π x res.ys res.witnessColor hmin.1
            (ha1_spec ha1).2 (ha1_spec ha1).1).time := by
      rw [hrun]; simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    dsimp only
    rw [hret_eq, htime_eq]
    have hrot := rotateFanM_spec G π x res.ys res.witnessColor hmin.1
      (ha1_spec ha1).2 (ha1_spec ha1).1
    refine ⟨?_, ?_, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
    · rw [hrot.1, hy0]
    · have hrt := hrot.2.2.2
      simp only [pathEdges_nil, List.length_nil]
      omega
    · intro e hxe _; exact hrot.2.1 e hxe
    · intro v hvx hna _; exact hrot.2.2.1 v hvx hna
    · dsimp only
      unfold algorithmicVALTypeM
      have hfan_ret : (findMinimalActiveFanM G π x y).ret = some res := hres.1
      rw [TimeM.ret_bind, hfan_ret]
      dsimp only
      simp only [ha1, ↓reduceIte, TimeM.ret_pure]
  · -- Case `res.isA1 = false`
    have ha1_false : res.isA1 = false := Bool.eq_false_iff.mpr ha1
    set hc'M := chooseFreeColorM G π x cOpt
    have hc'M_time : hc'M.time ≤ D + 1 := by
      cases cOpt <;> simp [hc'M, chooseFreeColorM]
    set c' := (chooseFreeColorM_exists G hD π hweak hnone cOpt hcOpt).choose
    have hc'_spec := (chooseFreeColorM_exists G hD π hweak hnone cOpt hcOpt).choose_spec
    by_cases hc'k : c' ∈ π.freeColors (res.ys.getLast hne)
    · -- Subcase `c' ∈ freeColors (res.ys.getLast)`: immediate rotation with `P = []`
      have hrun : algorithmicVALM G hD π hweak hnone cOpt hcOpt =
          (do TimeM.tick (findMinimalActiveFanM G π x y).time
              TimeM.tick hc'M.time
              TimeM.tick 1
              let π' ← rotateFanM G π x res.ys c' hmin.1 hc'_spec.2 hc'k
              pure ⟨π', [], none⟩) := by
        unfold algorithmicVALM
        dsimp only
        congr 1; funext _
        rw [dite_eq_right ha1]
        congr 1; funext _; congr 1; funext _
        exact dite_eq_left hc'k
      have hret_eq : (algorithmicVALM G hD π hweak hnone cOpt hcOpt).ret =
          ⟨(rotateFanM G π x res.ys c' hmin.1 hc'_spec.2 hc'k).ret, [], none⟩ := by
        rw [hrun]; simp only [TimeM.ret_bind, TimeM.ret_pure]
      have htime_eq : (algorithmicVALM G hD π hweak hnone cOpt hcOpt).time =
          (findMinimalActiveFanM G π x y).time + (hc'M.time +
          (1 + (rotateFanM G π x res.ys c' hmin.1 hc'_spec.2 hc'k).time)) := by
        rw [hrun]; simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      dsimp only
      rw [hret_eq, htime_eq]
      have hrot := rotateFanM_spec G π x res.ys c' hmin.1 hc'_spec.2 hc'k
      refine ⟨?_, ?_, Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
      · rw [hrot.1, hy0]
      · have hrt := hrot.2.2.2
        simp only [pathEdges_nil, List.length_nil]; omega
      · intro e hxe _; exact hrot.2.1 e hxe
      · intro v hvx hna _; exact hrot.2.2.1 v hvx hna
      · dsimp only
        unfold algorithmicVALTypeM
        have hfan_ret : (findMinimalActiveFanM G π x y).ret = some res := hres.1
        have hc'ret : (chooseFreeColorM G π x cOpt).ret = some c' := hc'_spec.1
        rw [TimeM.ret_bind, hfan_ret]
        dsimp only
        simp only [ha1_false, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind]
        rw [hc'ret]
        dsimp only
        rw [TimeM.ret_bind, dite_eq_left hne]
        simp only [hc'k, ↓reduceIte, TimeM.ret_pure]
    · -- Subcase Kempe swap along `P = altPath π x res.witnessColor c'` then rotate `F_j`!
      have hc_used : res.witnessColor ∈ π.usedColors x := by
        by_contra hfree
        obtain ⟨i₀, hi₀, hci₀, _⟩ := ha2_spec ha1_false
        have hi₀' : i₀ + 1 < res.ys.length := hi₀
        have hi₀_drop : i₀ < res.ys.dropLast.length := by rw [List.length_dropLast]; omega
        exact hmin.2.2 (by omega) (Or.inl ⟨res.ys.dropLast[i₀]'hi₀_drop,
          List.getElem_mem hi₀_drop, ⟨res.witnessColor, Finset.mem_inter.mpr
            ⟨by rwa [List.getElem_dropLast], π.mem_freeColors.mpr hfree⟩⟩⟩)
      have hne_cc' : res.witnessColor ≠ c' := fun h ↦
        (π.mem_freeColors.mp hc'_spec.2) (by change c' ∈ π.usedColors x; rw [← h]; exact hc_used)
      have hi_ex := findEarlierFreeIdx_exists G (by
        obtain ⟨i₀, hi₀, hc0, _⟩ := ha2_spec ha1_false; exact ⟨i₀, hi₀, hc0⟩)
      let i : ℕ := hi_ex.choose
      have hi1 : i + 1 < res.ys.length := hi_ex.choose_spec.2.choose
      have hci : res.witnessColor ∈ π.freeColors (res.ys[i]'(by omega)) :=
        hi_ex.choose_spec.2.choose_spec
      have hck : res.witnessColor ∈ π.freeColors (res.ys.getLast hne) :=
        (ha2_spec ha1_false).choose_spec.choose_spec.2
      have hswap_fan := swap_preserves_fan G hmin hc'_spec.2 hc'k hc_used hi1 hci hck
      let w := (altPath π x res.witnessColor c').getLast
        (altPath_ne_nil π x res.witnessColor c')
      let j : ℕ := if w = res.ys[i]'(by omega) then res.ys.length - 1 else i
      have hj : j < res.ys.length := hswap_fan.choose
      have hF_s := hswap_fan.choose_spec.1
      have hcx_s := hswap_fan.choose_spec.2.1
      have hcj_s_raw := hswap_fan.choose_spec.2.2
      have hys_sub_last : (res.ys.take (j + 1)).getLast hF_s.nonempty = res.ys[j]'hj := by
        rw [List.getLast_eq_getElem, List.getElem_take]
        congr 1
        rw [List.length_take]; omega
      have hcj_s : res.witnessColor ∈ (swapAltPath π hne_cc' hc'_spec.2).freeColors
          ((res.ys.take (j + 1)).getLast hF_s.nonempty) := hys_sub_last.symm ▸ hcj_s_raw
      have hrun : algorithmicVALM G hD π hweak hnone cOpt hcOpt =
          (do TimeM.tick (findMinimalActiveFanM G π x y).time
              TimeM.tick hc'M.time
              TimeM.tick 1
              TimeM.tick (findEarlierFreeIdx G π res.witnessColor res.ys.dropLast 0).time
              TimeM.tick (traceAltPathM π x res.witnessColor c').time
              TimeM.tick (swapAltPathM π hne_cc' hc'_spec.2).time
              let π' ← rotateFanM G (swapAltPath π hne_cc' hc'_spec.2) x (res.ys.take (j + 1))
                res.witnessColor hF_s hcx_s hcj_s
              pure ⟨π', altPath π x res.witnessColor c', altTypePair hne_cc'⟩) := by
        unfold algorithmicVALM
        dsimp only
        congr 1; funext _
        rw [dite_eq_right ha1]
        congr 1; funext _; congr 1; funext _
        exact dite_eq_right hc'k
      have hret_eq : (algorithmicVALM G hD π hweak hnone cOpt hcOpt).ret =
          ⟨(rotateFanM G (swapAltPath π hne_cc' hc'_spec.2) x (res.ys.take (j + 1))
            res.witnessColor hF_s hcx_s hcj_s).ret,
            altPath π x res.witnessColor c', altTypePair hne_cc'⟩ := by
        rw [hrun]; simp only [TimeM.ret_bind, TimeM.ret_pure]
      have htime_eq : (algorithmicVALM G hD π hweak hnone cOpt hcOpt).time =
          (findMinimalActiveFanM G π x y).time + (hc'M.time + (1 +
          ((findEarlierFreeIdx G π res.witnessColor res.ys.dropLast 0).time +
          ((traceAltPathM π x res.witnessColor c').time +
          ((swapAltPathM π hne_cc' hc'_spec.2).time +
          (rotateFanM G (swapAltPath π hne_cc' hc'_spec.2) x (res.ys.take (j + 1))
            res.witnessColor hF_s hcx_s hcj_s).time))))) := by
        rw [hrun]; simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      dsimp only
      rw [hret_eq, htime_eq]
      have htrace_t := traceAltPathM_time_le π x res.witnessColor c'
      have hswap_t := swapAltPathM_time π hne_cc' hc'_spec.2
      have hrot := rotateFanM_spec G (swapAltPath π hne_cc' hc'_spec.2) x (res.ys.take (j + 1))
        res.witnessColor hF_s hcx_s hcj_s
      have hidx_t : (findEarlierFreeIdx G π res.witnessColor res.ys.dropLast 0).time ≤
          res.ys.dropLast.length :=
        (findEarlierFreeIdx_spec G π res.witnessColor res.ys.dropLast 0).1
      have hys_sub_0 : ∀ (j : ℕ) (h0 : 0 < (res.ys.take (j + 1)).length),
          (res.ys.take (j + 1))[0]'h0 = y := by
        intro j h0; rw [List.getElem_take]; exact hy0
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hrot.1, hys_sub_0, coloredEdges_swapAltPath]
      · have hrt := hrot.2.2.2
        have htake_le : (res.ys.take (j + 1)).length ≤ D := by
          rw [List.length_take]; exact (Nat.min_le_right _ _).trans hys_le_D
        have hdrop_le : res.ys.dropLast.length ≤ D := by
          rw [List.length_dropLast]; omega
        dsimp only
        omega
      · refine Or.inr ⟨res.witnessColor, c', hne_cc', hc_used, hc'_spec.2, ?_, rfl, rfl⟩
        intro c₀ hc₀
        have h1 : (chooseFreeColorM G π x cOpt).ret = some c' := hc'_spec.1
        rw [hc₀] at h1
        simp only [chooseFreeColorM, TimeM.ret_bind, TimeM.ret_pure,
          Option.some.injEq] at h1
        exact h1.symm
      · intro e hxe hneP
        rw [hrot.2.1 e hxe]
        exact color_swapAltPath_of_notMem π hne_cc' hc'_spec.2 hneP
      · intro v hvx hna hnw
        rw [hrot.2.2.1 v hvx hna]
        exact usedColors_swapAltPath_of_ne_endpoints π hne_cc' hc'_spec.2 hvx
          (hnw (altPath_ne_nil π x res.witnessColor c'))
      · dsimp only
        unfold algorithmicVALTypeM
        have hfan_ret : (findMinimalActiveFanM G π x y).ret = some res := hres.1
        have hc'ret : (chooseFreeColorM G π x cOpt).ret = some c' := hc'_spec.1
        rw [TimeM.ret_bind, hfan_ret]
        dsimp only
        simp only [ha1_false, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind]
        rw [hc'ret]
        dsimp only
        rw [TimeM.ret_bind, dite_eq_left hne]
        simp only [hc'k, ↓reduceIte]
        rw [dite_eq_left hne_cc', TimeM.ret_pure]

/-- **Theorem 2 (Vizing Adjacency Lemma, VAL)** (`th:VAL`, `main.tex:216-220`):
let `G` be a finite simple graph with `G.maxDegree ≤ D` and let `e = s(x, y)` be a `(D, x)`-weak
edge. Then any partial `D`-edge-coloring `π` leaving `e` uncolored can be extended to a partial
`D`-edge-coloring `π'` that colors `π.coloredEdges ∪ {e}`. -/
theorem vizing_adjacency_lemma [DecidableEq V] (hD : G.maxDegree ≤ D) (π : PartialEdgeColoring G D)
    {x y : V} (hweak : IsWeakAt G D x y) (hnone : π.color s(x, y) = none) :
    ∃ π' : PartialEdgeColoring G D, π'.coloredEdges = insert s(x, y) π.coloredEdges := by
  have h := algorithmicVALM_spec G hD π hweak hnone none (fun _ h ↦ nomatch h)
  exact ⟨(algorithmicVALM G hD π hweak hnone none _).ret.coloring, h.1⟩

/-- Immediate corollary of VAL: **Vizing's Theorem** (`main.tex:131, 225-226`) — every finite
simple graph `G` is `(Δ(G) + 1)`-edge-colorable (`G.EdgeColorable (G.maxDegree + 1)`). -/
theorem vizing_edgeColorable_succ : G.EdgeColorable (G.maxDegree + 1) := by
  classical
  have hex : ∀ k : ℕ, ∀ π : PartialEdgeColoring G (G.maxDegree + 1),
      π.uncoloredEdges.card = k →
      ∃ π' : PartialEdgeColoring G (G.maxDegree + 1), π'.uncoloredEdges = ∅ := by
    intro k
    induction k with
    | zero =>
      intro π hk
      exact ⟨π, Finset.card_eq_zero.mp hk⟩
    | succ k ih =>
      intro π hk
      have hne : π.uncoloredEdges.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, he⟩ := hne
      rw [π.mem_uncoloredEdges] at he
      induction e using Sym2.ind with
      | _ u v =>
        have hweak : IsWeakAt G (G.maxDegree + 1) u v :=
          isWeakAt_of_maxDegree_lt G (Nat.lt_succ_self _) he.1
        obtain ⟨π₁, hπ₁⟩ := vizing_adjacency_lemma G (Nat.le_succ _) π hweak he.2
        have hnot_col : s(u, v) ∉ π.coloredEdges := by
          rw [π.mem_coloredEdges]; simp [he.2]
        have hcard_col : π₁.coloredEdges.card = π.coloredEdges.card + 1 := by
          rw [hπ₁, Finset.card_insert_of_notMem hnot_col]
        have h1 := π.card_coloredEdges_add_uncoloredEdges
        have h2 := π₁.card_coloredEdges_add_uncoloredEdges
        exact ih π₁ (by omega)
  obtain ⟨π_full, hfull⟩ := hex (PartialEdgeColoring.empty G (G.maxDegree + 1)).uncoloredEdges.card
    (PartialEdgeColoring.empty G (G.maxDegree + 1)) rfl
  refine ⟨π_full.toEdgeColoring fun e he ↦ ?_⟩
  by_contra hns
  have hnone : π_full.color e = none := Option.not_isSome_iff_eq_none.mp hns
  have hmem : e ∈ π_full.uncoloredEdges := π_full.mem_uncoloredEdges.mpr ⟨he, hnone⟩
  rw [hfull] at hmem
  exact Finset.notMem_empty e hmem

end AlgorithmicVAL

end Papers.arxiv_2401_13839
