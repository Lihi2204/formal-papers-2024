module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish Chandramouleeswaran, Prajakta
   Nimbhorkar, Nidhi Rathi, "Fair Division in a Variable Setting", arXiv:2410.14421,
   https://arxiv.org/abs/2410.14421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14421.PMRClauses
import Mathlib.Data.List.GetD

/-!
# Edge Classification and Swap Helpers for `buildPMRInst`

This module proves the low-level matching-swap helper, closed-form evaluation lemmas for
`pmrIdleFn` and `pmrClausePQs`, exact neighbor classification for every vertex zone of
`buildPMRInst`, and the universal `no_idle_cycle_swap` lemma used in `PMRHardness.lean`.

## Main definitions

* `pmrMatchOfFn`: builds a matching list of length `pmrNumVerts ne` from `f : ℕ → ℕ`.
* `pmrExitVertex`: the active entry/exit vertex (`base(e)` or `base(e) + L - 1`) for edge `e`.

## Main results

* `pmrStep_of_fn_swap`: proves `I.PMRStep m1 m2` directly from a pointwise 2-element swap.
* `edge_from_zero`, `edge_to_zero`, `edge_from_guard`, `edge_to_guard`, `edge_from_rot`,
  `edge_to_rot`, `edge_cycle_same`, `edge_cycle_diff`: exact neighbor characterizations.
* `no_idle_cycle_swap`: no 4-cycle swap can occur between two idle cycle vertices.
-/

public section

namespace Papers.arxiv_2410_14421

open Cslib.Complexity
open Cslib.Complexity.NCL

/-! ### Pointwise Matching Construction and Swap Helper -/

/-- Build a length-`pmrNumVerts ne` matching list from a function `f : ℕ → ℕ`. -/
@[expose] def pmrMatchOfFn (ne : ℕ) (f : ℕ → ℕ) : List ℕ :=
  (List.range (pmrNumVerts ne)).map f

/-- Length of `pmrMatchOfFn ne f`. -/
theorem pmrMatchOfFn_length (ne : ℕ) (f : ℕ → ℕ) :
    (pmrMatchOfFn ne f).length = pmrNumVerts ne := by
  simp [pmrMatchOfFn]

/-- Pointwise evaluation of `pmrMatchOfFn ne f`. -/
theorem pmrMatchOfFn_getD (ne : ℕ) (f : ℕ → ℕ) {a : ℕ} (ha : a < pmrNumVerts ne) :
    (pmrMatchOfFn ne f).getD a 0 = f a := by
  rw [List.getD_eq_getElem _ _ (by simp [pmrMatchOfFn, ha])]
  simp [pmrMatchOfFn]

/-- Extensionality for matchings of length `I.n`. -/
theorem pmrMatch_ext {n : ℕ} {m1 m2 : List ℕ} (h1 : m1.length = n) (h2 : m2.length = n)
    (h : ∀ a < n, m1.getD a 0 = m2.getD a 0) : m1 = m2 := by
  refine List.ext_getElem (by omega) fun a ha1 ha2 => ?_
  have := h a (by omega)
  rwa [List.getD_eq_getElem _ _ ha1, List.getD_eq_getElem _ _ ha2] at this

/-- `pmrIdleMatching ne bits` equals `pmrMatchOfFn ne (pmrIdleFn ne ...)`. -/
theorem pmrIdleMatching_eq_ofFn (ne : ℕ) (bits : List Bool) :
    pmrIdleMatching ne bits = pmrMatchOfFn ne (pmrIdleFn ne fun e => bits.getD e.val false) := by
  refine pmrMatch_ext (pmrIdleMatching_length ne bits) (pmrMatchOfFn_length ne _) fun a ha => ?_
  rw [pmrMatchOfFn_getD _ _ ha,
    List.getD_eq_getElem _ _ (by rw [pmrIdleMatching_length]; exact ha)]
  exact pmrIdleMatching_getElem ne bits a _

/-- Prove `I.PMRStep m1 m2` directly from a valid matching `m1` and a pointwise swap at `i ≠ j`. -/
theorem pmrStep_of_fn_swap {I : PMRInstance} {f g : ℕ → ℕ} {m1 m2 : List ℕ}
    (hm1 : I.IsPerfectMatching m1) (hf : ∀ a < I.n, m1.getD a 0 = f a)
    (hLen2 : m2.length = I.n) (hg : ∀ a < I.n, m2.getD a 0 = g a)
    (i j : ℕ) (hi : i < I.n) (hj : j < I.n) (hij : i ≠ j)
    (hgi : g i = f j) (hgj : g j = f i)
    (hgrest : ∀ k < I.n, k ≠ i → k ≠ j → g k = f k)
    (he1 : (i, f j) ∈ I.edges) (he2 : (j, f i) ∈ I.edges) :
    I.PMRStep m1 m2 := by
  have hLen1 : m1.length = I.n := hm1.length_eq
  have hm2 : I.IsPerfectMatching m2 := by
    rw [PMRInstance.isPerfectMatching_iff, PMRInstance.perm_range_iff_length_and_forall_mem]
    refine ⟨⟨hLen2, fun y hy => ?_⟩, fun k hk => ?_⟩
    · have hyMem : y ∈ m1 := hm1.1.symm.subset (List.mem_range.2 hy)
      obtain ⟨a, ha, hay⟩ := List.mem_iff_getElem.1 hyMem
      have haN : a < I.n := by omega
      have hfa : f a = y := by rw [← hf a haN, List.getD_eq_getElem _ _ ha, hay]
      by_cases hai : a = i
      · subst hai
        have hEq : m2[j]'(by omega) = y := by
          rw [← List.getD_eq_getElem _ 0 (by omega), hg j hj, hgj, hfa]
        rw [← hEq]; exact List.getElem_mem _
      · by_cases haj : a = j
        · subst haj
          have hEq : m2[i]'(by omega) = y := by
            rw [← List.getD_eq_getElem _ 0 (by omega), hg i hi, hgi, hfa]
          rw [← hEq]; exact List.getElem_mem _
        · have hEq : m2[a]'(by omega) = y := by
            rw [← List.getD_eq_getElem _ 0 (by omega), hg a haN, hgrest a haN hai haj, hfa]
          rw [← hEq]; exact List.getElem_mem _
    · have hkN : k < I.n := by omega
      have hmk : m2[k] = g k := by rw [← List.getD_eq_getElem _ 0 hk, hg k hkN]
      rw [hmk]
      by_cases hki : k = i
      · subst hki; rw [hgi]; exact he1
      · by_cases hkj : k = j
        · subst hkj; rw [hgj]; exact he2
        · rw [hgrest k hkN hki hkj, ← hf k hkN, List.getD_eq_getElem _ _ (by omega)]
          exact hm1.2 k (by omega)
  refine ⟨hm1, hm2, i, j, hi, hj, hij, ?_, ?_, fun k hk hki hkj => ?_⟩
  · rw [hg i hi, hgi, hf j hj]
  · rw [hg j hj, hgj, hf i hi]
  · rw [hg k hk, hgrest k hk hki hkj, hf k hk]

/-! ### Cycle, Guard, Rotator, and `pmrIdleFn` Evaluation Lemmas -/

/-- Active entry/exit vertex on cycle `C_e` for orientation `dir`: `base(e)` if `false`,
`base(e) + L - 1` if `true`. -/
@[expose] def pmrExitVertex (ne e : ℕ) (dir : Bool) : ℕ :=
  if dir then pmrBase ne e + (pmrCycleLen ne - 1) else pmrBase ne e

/-- Expansion lemma for `pmrExitVertex`. -/
theorem pmrExitVertex_eq (ne e : ℕ) (dir : Bool) :
    pmrExitVertex ne e dir =
      if dir then pmrBase ne e + (pmrCycleLen ne - 1) else pmrBase ne e := rfl

/-- Tight bounds on `pmrLitPos e ci k`: `2 ≤ pmrLitPos e ci k` and `+ 3 < pmrCycleLen ne`. -/
theorem pmrLitPos_strict_bounds {ne e ci k : ℕ} (he : e < ne) (hci : ci < 16) (hk : k < 4) :
    2 ≤ pmrLitPos e ci k ∧ pmrLitPos e ci k + 3 < pmrCycleLen ne := by
  rw [pmrLitPos_eq, pmrCycleLen_eq]; omega

/-- Every cycle vertex lies strictly inside `[1, 1 + ne * L)`. -/
theorem pmrBase_add_range {ne e r : ℕ} (he : e < ne) (hr : r < pmrCycleLen ne) :
    1 ≤ pmrBase ne e + r ∧ pmrBase ne e + r < 1 + ne * pmrCycleLen ne := by
  rw [pmrBase_eq]
  have hmul : (e + 1) * pmrCycleLen ne ≤ ne * pmrCycleLen ne := Nat.mul_le_mul_right _ he
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

/-- `pmrExitVertex ne e dir` lies strictly in the cycle zone `[1, 1 + ne * L)`. -/
theorem pmrExitVertex_range {ne e : ℕ} (he : e < ne) (dir : Bool) :
    1 ≤ pmrExitVertex ne e dir ∧ pmrExitVertex ne e dir < 1 + ne * pmrCycleLen ne := by
  have hL := pmrCycleLen_pos ne
  unfold pmrExitVertex; split_ifs
  · exact pmrBase_add_range he (by omega)
  · simpa using pmrBase_add_range he (show 0 < pmrCycleLen ne by omega)

/-- Guard vertices lie in `[1 + ne * L, 1 + ne * L + 16 * ne)`. -/
theorem pmrGuard_range {ne e ci : ℕ} (he : e < ne) (hci : ci < 16) :
    1 + ne * pmrCycleLen ne ≤ pmrGuard ne e ci ∧
      pmrGuard ne e ci < 1 + ne * pmrCycleLen ne + 16 * ne := by
  rw [pmrGuard_eq]; omega

/-- Rotator vertices lie in `[1 + ne * L + 16 * ne, pmrNumVerts ne)`. -/
theorem pmrRot_range {ne e ci : ℕ} (he : e < ne) (hci : ci < 16) :
    1 + ne * pmrCycleLen ne + 16 * ne ≤ pmrRot ne e ci ∧
      pmrRot ne e ci < pmrNumVerts ne := by
  rw [pmrRot_eq, pmrNumVerts_eq]; omega

/-- `pmrIdleFn` fixes `0`. -/
theorem pmrIdleFn_zero (ne : ℕ) (s : Fin ne → Bool) : pmrIdleFn ne s 0 = 0 := by
  simp [pmrIdleFn_eq]

/-- Pointwise evaluation of `pmrIdleFn` on cycle vertex `pmrBase ne e + r`. -/
theorem pmrIdleFn_cycle {ne e r : ℕ} (s : Fin ne → Bool) (he : e < ne)
    (hr : r < pmrCycleLen ne) :
    pmrIdleFn ne s (pmrBase ne e + r) =
      if s ⟨e, he⟩ then pmrBase ne e + (if r + 1 < pmrCycleLen ne then r + 1 else 0)
      else pmrBase ne e + r := by
  have hBnd := pmrBase_add_range he hr
  have hL : 0 < pmrCycleLen ne := by rw [pmrCycleLen_eq]; omega
  have hne0 : pmrBase ne e + r ≠ 0 := by omega
  have hdiv : (pmrBase ne e + r - 1) / pmrCycleLen ne = e := by
    rw [pmrBase_eq]
    rw [show 1 + e * pmrCycleLen ne + r - 1 = pmrCycleLen ne * e + r by
      rw [Nat.mul_comm]; omega, Nat.mul_add_div hL, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : (pmrBase ne e + r - 1) % pmrCycleLen ne = r := by
    rw [pmrBase_eq]
    rw [show 1 + e * pmrCycleLen ne + r - 1 = pmrCycleLen ne * e + r by
      rw [Nat.mul_comm]; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  rw [pmrIdleFn_eq]
  dsimp only
  rw [dite_eq_right hne0, dite_eq_left hBnd.2]
  simp only [hdiv, hmod]

/-- `pmrIdleFn` fixes every guard vertex. -/
theorem pmrIdleFn_guard {ne e ci : ℕ} (s : Fin ne → Bool) (he : e < ne) (hci : ci < 16) :
    pmrIdleFn ne s (pmrGuard ne e ci) = pmrGuard ne e ci := by
  have hR := pmrGuard_range he hci
  rw [pmrIdleFn_eq]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- `pmrIdleFn` fixes every rotator vertex. -/
theorem pmrIdleFn_rot {ne e ci : ℕ} (s : Fin ne → Bool) (he : e < ne) (hci : ci < 16) :
    pmrIdleFn ne s (pmrRot ne e ci) = pmrRot ne e ci := by
  have hR := pmrRot_range he hci
  rw [pmrIdleFn_eq]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Under `pmrIdleFn ne s`, the active exit vertex of `e` is always matched to `pmrBase ne e`. -/
theorem pmrIdleFn_exit {ne e : ℕ} (s : Fin ne → Bool) (he : e < ne) :
    pmrIdleFn ne s (pmrExitVertex ne e (s ⟨e, he⟩)) = pmrBase ne e := by
  have hL := pmrCycleLen_pos ne
  unfold pmrExitVertex
  cases hs : s ⟨e, he⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h := pmrIdleFn_cycle s he (show 0 < pmrCycleLen ne by omega)
    simpa [hs] using h
  · simp only [↓reduceIte]
    have h := pmrIdleFn_cycle s he (show pmrCycleLen ne - 1 < pmrCycleLen ne by omega)
    rw [hs] at h
    have hlt : ¬(pmrCycleLen ne - 1 + 1 < pmrCycleLen ne) := by omega
    simpa [hlt] using h

/-- `pmrIdleFn` determines the configuration `s` uniquely. -/
theorem pmrIdleFn_inj_config {ne : ℕ} {s1 s2 : Fin ne → Bool}
    (h : ∀ a < pmrNumVerts ne, pmrIdleFn ne s1 a = pmrIdleFn ne s2 a) : s1 = s2 := by
  funext e
  have hL := pmrCycleLen_pos ne
  have h1 := pmrIdleFn_cycle s1 e.isLt (show 0 < pmrCycleLen ne by omega)
  have h2 := pmrIdleFn_cycle s2 e.isLt (show 0 < pmrCycleLen ne by omega)
  have hEq := h (pmrBase ne e.val + 0) (pmrBase_add_lt_numVerts e.isLt (by omega))
  rw [h1, h2] at hEq
  cases hs1 : s1 e <;> cases hs2 : s2 e <;> simp_all <;> omega

/-! ### Exact `pmrClausePQs` and `pmrChainEdges` Indexing -/

/-- Length of `pmrClausePQs ne e ci cl`. -/
theorem pmrClausePQs_length (ne e ci : ℕ) (cl : List (ℕ × Bool)) :
    (pmrClausePQs ne e ci cl).length = cl.length + 2 := by
  rw [pmrClausePQs_eq]
  rw [List.cons_append, List.length_cons, List.length_append, List.length_map, List.length_range,
    List.length_singleton]

/-- Entry `0` of `pmrClausePQs` is `(guard, guard)`. -/
theorem pmrClausePQs_getD_zero (ne e ci : ℕ) (cl : List (ℕ × Bool)) :
    (pmrClausePQs ne e ci cl).getD 0 (0, 0) = (pmrGuard ne e ci, pmrGuard ne e ci) := by
  rw [pmrClausePQs_eq, List.cons_append]; rfl

/-- Entry `k + 1` (`k < cl.length`) of `pmrClausePQs` is literal `k`'s `(pos, pos + d)` pair. -/
theorem pmrClausePQs_getD_lit (ne e ci : ℕ) (cl : List (ℕ × Bool)) {k : ℕ} (hk : k < cl.length) :
    (pmrClausePQs ne e ci cl).getD (k + 1) (0, 0) =
      let lit := cl.getD k (0, false)
      let pos := pmrBase ne lit.1 + pmrLitPos e ci k
      (pos, if lit.2 then pos + 1 else pos) := by
  rw [pmrClausePQs_eq]
  rw [List.cons_append, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_cons_succ,
    List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact hk),
    List.getElem_map, List.getElem_range]

/-- Last entry `cl.length + 1` of `pmrClausePQs` is `(rot, rot)`. -/
theorem pmrClausePQs_getD_last (ne e ci : ℕ) (cl : List (ℕ × Bool)) :
    (pmrClausePQs ne e ci cl).getD (cl.length + 1) (0, 0) =
      (pmrRot ne e ci, pmrRot ne e ci) := by
  rw [pmrClausePQs_eq]
  rw [List.cons_append, List.getD_eq_getElem _ _ (by simp), List.getElem_cons_succ,
    List.getElem_append_right (by simp)]
  simp

/-- Exact membership characterization of `pmrChainEdges b L pqs`. -/
theorem mem_pmrChainEdges_iff (b L : ℕ) (pqs : List (ℕ × ℕ)) (x y : ℕ) :
    (x, y) ∈ pmrChainEdges b L pqs ↔
      ∃ t < pqs.length,
        (x = (pqs.getD t (0, 0)).1 ∧
          y = if t = 0 then 0 else (pqs.getD (t - 1) (0, 0)).2) ∨
        ((x = b ∨ x = b + (L - 1)) ∧ y = (pqs.getD t (0, 0)).2) := by
  rw [pmrChainEdges_eq]
  rw [List.mem_flatMap]
  have hZipLen : ((0 :: pqs.map Prod.snd).zip pqs).length = pqs.length := by
    simp
  constructor
  · rintro ⟨r, hrZip, hrMem⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hrZip
    have htP : t < pqs.length := by omega
    have hfst : ((0 :: pqs.map Prod.snd).zip pqs)[t].1 =
        if t = 0 then 0 else (pqs.getD (t - 1) (0, 0)).2 := by
      rw [List.getElem_zip]
      cases t with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem_cons_succ,
          List.getElem_map]
        rw [List.getD_eq_getElem _ _ (by omega)]
    have hsnd : ((0 :: pqs.map Prod.snd).zip pqs)[t].2 = pqs.getD t (0, 0) := by
      rw [List.getElem_zip, List.getD_eq_getElem _ _ htP]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hrMem
    refine ⟨t, htP, ?_⟩
    rcases hrMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨by rw [hsnd], hfst⟩
    · exact Or.inr ⟨Or.inl rfl, by rw [hsnd]⟩
    · exact Or.inr ⟨Or.inr rfl, by rw [hsnd]⟩
  · rintro ⟨t, htP, ⟨rfl, rfl⟩ | ⟨hx, rfl⟩⟩
    · refine ⟨((0 :: pqs.map Prod.snd).zip pqs)[t]'(by omega), List.getElem_mem _, ?_⟩
      simp only [List.getElem_zip, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      left
      refine ⟨by rw [List.getD_eq_getElem _ _ htP], ?_⟩
      cases t with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem_cons_succ,
          List.getElem_map]
        rw [List.getD_eq_getElem _ _ (by omega)]
    · refine ⟨((0 :: pqs.map Prod.snd).zip pqs)[t]'(by omega), List.getElem_mem _, ?_⟩
      simp only [List.getElem_zip, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      rw [List.getD_eq_getElem _ _ htP]
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- Helper: every `(p, q)` in `pmrClausePQs ne e ci cl` has `p ≥ 1` and `q ≥ 1`. -/
theorem pmrClausePQs_pos {ne e ci t : ℕ} {cl : List (ℕ × Bool)}
    (ht : t < (pmrClausePQs ne e ci cl).length) :
    1 ≤ ((pmrClausePQs ne e ci cl).getD t (0, 0)).1 ∧
      1 ≤ ((pmrClausePQs ne e ci cl).getD t (0, 0)).2 := by
  rw [pmrClausePQs_length] at ht
  by_cases ht0 : t = 0
  · subst ht0; rw [pmrClausePQs_getD_zero, pmrGuard_eq]; omega
  · by_cases htl : t = cl.length + 1
    · subst htl; rw [pmrClausePQs_getD_last, pmrRot_eq]; omega
    · have hk : t - 1 < cl.length := by omega
      have hEq : t = (t - 1) + 1 := by omega
      rw [hEq, pmrClausePQs_getD_lit ne e ci cl hk]
      dsimp only
      rw [pmrBase_eq]; split_ifs <;> omega

/-! ### Exact Neighbor Classification for Every Vertex Zone of `buildPMRInst x` -/

section NeighborClassification

variable (x : AndOrNCL.Instance)

/-- Outgoing neighbors of `0` in `buildPMRInst x`. -/
theorem edge_from_zero (b : ℕ) :
    (0, b) ∈ (buildPMRInst x).edges ↔
      b = 0 ∨ ∃ e < x.initial.length, b = pmrBase x.initial.length e := by
  rw [mem_buildPMRInst_edges_iff]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨e, he, _, rfl⟩ | ⟨e, _, h | h, _⟩ | ⟨e, _, r, _, h, _⟩ |
      ⟨e, _, ci, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨e, he, ci, hlt, hci, ⟨r, _, h, _⟩ | hch⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨e, he, rfl⟩
    · rw [pmrBase_eq] at h; omega
    · rw [pmrBase_eq] at h; omega
    · rw [pmrBase_eq] at h; omega
    · rw [pmrGuard_eq] at h; omega
    · rw [pmrRot_eq] at h; omega
    · rw [pmrBase_eq] at h; omega
    · rw [mem_pmrChainEdges_iff] at hch
      obtain ⟨t, ht, ⟨hx, _⟩ | ⟨hx | hx, _⟩⟩ := hch
      · have := (pmrClausePQs_pos ht).1; omega
      · rw [pmrBase_eq] at hx; omega
      · rw [pmrBase_eq] at hx; omega
  · rintro (rfl | ⟨e, he, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨e, he, rfl, rfl⟩)

/-- Incoming neighbors of `0` in `buildPMRInst x`. -/
theorem edge_to_zero (a : ℕ) :
    (a, 0) ∈ (buildPMRInst x).edges ↔
      a = 0 ∨
      (∃ e < x.initial.length,
        a = pmrBase x.initial.length e ∨
          a = pmrBase x.initial.length e + (pmrCycleLen x.initial.length - 1)) ∨
      (∃ e < x.initial.length, ∃ ci < (edgeClauses x.graph e).length,
        a = pmrGuard x.initial.length e ci) := by
  rw [mem_buildPMRInst_edges_iff]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨e, _, _, h⟩ | ⟨e, he, h, _⟩ | ⟨e, _, r, _, _, h | h⟩ |
      ⟨e, _, ci, _, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨e, he, ci, hlt, hci, ⟨r, _, _, h⟩ | hch⟩)
    · exact Or.inl rfl
    · rw [pmrBase_eq] at h; omega
    · exact Or.inr (Or.inl ⟨e, he, h⟩)
    · rw [pmrBase_eq] at h; omega
    · rw [pmrBase_eq] at h; omega
    · rw [pmrGuard_eq] at h; omega
    · rw [pmrRot_eq] at h; omega
    · rw [pmrRot_eq] at h; omega
    · rw [mem_pmrChainEdges_iff] at hch
      obtain ⟨t, ht, ⟨rfl, hy⟩ | ⟨_, hy⟩⟩ := hch
      · by_cases ht0 : t = 0
        · subst ht0
          rw [pmrClausePQs_getD_zero]
          exact Or.inr (Or.inr ⟨e, he, ci, hlt, rfl⟩)
        · rw [ite_eq_right ht0] at hy
          have hpos := (pmrClausePQs_pos (ne := x.initial.length) (e := e) (ci := ci)
            (cl := (edgeClauses x.graph e).getD ci []) (t := t - 1) (by omega)).2
          omega
      · have := (pmrClausePQs_pos ht).2; omega
  · rintro (rfl | ⟨e, he, h⟩ | ⟨e, he, ci, hlt, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨e, he, h, rfl⟩))
    · have hci : ci < 16 := lt_of_lt_of_le hlt (edgeClauses_length_le x.graph e)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, ci, hlt, hci, Or.inr ?_⟩))))
      rw [mem_pmrChainEdges_iff]
      refine ⟨0, by rw [pmrClausePQs_length]; omega, Or.inl ⟨?_, rfl⟩⟩
      rw [pmrClausePQs_getD_zero]

/-- Every literal entry `(p, q)` at index `k + 1` of `pmrClausePQs` lies in `[1, 1 + ne * L)`. -/
theorem pmrClausePQs_lit_range {ne e ci k : ℕ} {cl : List (ℕ × Bool)}
    (he : e < ne) (hci : ci < 16) (hk : k < cl.length) (hclLen : cl.length ≤ 4)
    (hlitLt : (cl.getD k (0, false)).1 < ne) :
    let pq := (pmrClausePQs ne e ci cl).getD (k + 1) (0, 0)
    1 ≤ pq.1 ∧ pq.1 < 1 + ne * pmrCycleLen ne ∧
      1 ≤ pq.2 ∧ pq.2 < 1 + ne * pmrCycleLen ne := by
  rw [pmrClausePQs_getD_lit ne e ci cl hk]
  dsimp only
  have hB := pmrLitPos_strict_bounds (ne := ne) he hci (by omega : k < 4)
  have h1 := pmrBase_add_range hlitLt (by omega : pmrLitPos e ci k < pmrCycleLen ne)
  have h2 := pmrBase_add_range hlitLt (by omega : pmrLitPos e ci k + 1 < pmrCycleLen ne)
  split_ifs
  · refine ⟨h1.1, h1.2, by omega, ?_⟩; rw [Nat.add_assoc]; exact h2.2
  · exact ⟨h1.1, h1.2, h1.1, h1.2⟩

private theorem pmrClausePQs_lit_range_of_mem {g : AndOrGraph} (hv : g.Valid)
    {ne e' ci' k : ℕ} (hlen : ne = g.edgeCount) (he' : e' < ne) (hci' : ci' < 16)
    (hlt' : ci' < (edgeClauses g e').length)
    (hk : k < ((edgeClauses g e').getD ci' []).length) :
    let p := (pmrClausePQs ne e' ci' ((edgeClauses g e').getD ci' [])).getD (k + 1) (0, 0)
    1 ≤ p.1 ∧ p.1 < 1 + ne * pmrCycleLen ne ∧ 1 ≤ p.2 ∧ p.2 < 1 + ne * pmrCycleLen ne := by
  have heC : e' < g.edgeCount := by omega
  let cl' := (edgeClauses g e').getD ci' []
  have hclMem : cl' ∈ edgeClauses g e' := by
    dsimp only [cl']; rw [List.getD_eq_getElem _ _ hlt']; exact List.getElem_mem hlt'
  obtain ⟨hclLen, _, hclProp⟩ := edgeClauses_clause_props hv heC hclMem
  have hlitMem : cl'.getD k (0, false) ∈ cl' := by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  have hlitLt : (cl'.getD k (0, false)).1 < ne := by
    have := (hclProp _ hlitMem).1; omega
  exact pmrClausePQs_lit_range he' hci' hk hclLen hlitLt

/-- Outgoing neighbors of guard vertex `pmrGuard ne e ci` in `buildPMRInst x`. -/
theorem edge_from_guard (hv : x.graph.Valid) (hlen : x.initial.length = x.graph.edgeCount)
    {e ci : ℕ} (he : e < x.initial.length) (hci : ci < 16) (b : ℕ) :
    (pmrGuard x.initial.length e ci, b) ∈ (buildPMRInst x).edges ↔
      b = pmrGuard x.initial.length e ci ∨ (ci < (edgeClauses x.graph e).length ∧ b = 0) := by
  have hG := pmrGuard_range he hci
  rw [mem_buildPMRInst_edges_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨e', he', h | h, _⟩ | ⟨e', he', r', hr', h, _⟩ |
      ⟨e', he', ci', hci', ⟨h, rfl⟩ | ⟨h, _⟩⟩ |
      ⟨e', he', ci', hlt', hci', ⟨r', hr', h, _⟩ | hch⟩)
    · omega
    · omega
    · have := pmrBase_add_range he'
        (show 0 < pmrCycleLen x.initial.length by have := pmrCycleLen_pos x.initial.length; omega)
      omega
    · have := pmrBase_add_range he'
        (show pmrCycleLen x.initial.length - 1 < pmrCycleLen x.initial.length by
          have := pmrCycleLen_pos x.initial.length; omega)
      omega
    · have := pmrBase_add_range he' hr'; omega
    · obtain ⟨rfl, rfl⟩ := pmrGuard_inj hci hci' h; exact Or.inl rfl
    · have := pmrRot_range he' hci'; omega
    · have := pmrBase_add_range he' hr'; omega
    · rw [mem_pmrChainEdges_iff] at hch
      obtain ⟨t, ht, ⟨hx, rfl⟩ | ⟨hx | hx, _⟩⟩ := hch
      · let cl' := (edgeClauses x.graph e').getD ci' []
        rw [pmrClausePQs_length] at ht
        change t < cl'.length + 2 at ht
        by_cases ht0 : t = 0
        · subst ht0; rw [pmrClausePQs_getD_zero] at hx
          obtain ⟨rfl, rfl⟩ := pmrGuard_inj hci hci' hx
          exact Or.inr ⟨hlt', rfl⟩
        · by_cases htl : t = cl'.length + 1
          · subst htl; rw [pmrClausePQs_getD_last] at hx
            have := pmrRot_range he' hci'; omega
          · have hk : t - 1 < cl'.length := by omega
            have hEq : t = (t - 1) + 1 := by omega
            rw [hEq] at hx
            have hLR := pmrClausePQs_lit_range_of_mem hv hlen he' hci' hlt' hk
            dsimp only at hLR; omega
      · have hL := pmrCycleLen_pos x.initial.length
        have := pmrBase_add_range he' (show 0 < pmrCycleLen x.initial.length by omega)
        omega
      · have hL := pmrCycleLen_pos x.initial.length
        have := pmrBase_add_range he'
          (show pmrCycleLen x.initial.length - 1 < pmrCycleLen x.initial.length by omega)
        omega
  · rintro (rfl | ⟨hlt, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, ci, hci, Or.inl ⟨rfl, rfl⟩⟩))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, ci, hlt, hci, Or.inr ?_⟩))))
      rw [mem_pmrChainEdges_iff]
      refine ⟨0, by rw [pmrClausePQs_length]; omega, Or.inl ⟨?_, rfl⟩⟩
      rw [pmrClausePQs_getD_zero]

/-- Incoming neighbors of guard vertex `pmrGuard x.initial.length e ci` in `buildPMRInst x`. -/
theorem edge_to_guard (hv : x.graph.Valid) (hlen : x.initial.length = x.graph.edgeCount)
    {e ci : ℕ} (he : e < x.initial.length) (hci : ci < 16) (a : ℕ) :
    (a, pmrGuard x.initial.length e ci) ∈ (buildPMRInst x).edges →
      a = pmrGuard x.initial.length e ci ∨
      (ci < (edgeClauses x.graph e).length ∧
        (a = pmrBase x.initial.length e ∨
          a = pmrBase x.initial.length e + (pmrCycleLen x.initial.length - 1) ∨
          a = ((pmrClausePQs x.initial.length e ci
                ((edgeClauses x.graph e).getD ci [])).getD 1 (0, 0)).1)) := by
  have hG := pmrGuard_range he hci
  rw [mem_buildPMRInst_edges_iff]
  rintro (⟨_, h⟩ | ⟨e', he', _, h⟩ | ⟨_, _, _, h⟩ | ⟨e', he', r', hr', _, h | h⟩ |
    ⟨e', he', ci', hci', ⟨rfl, h⟩ | ⟨_, h⟩⟩ |
    ⟨e', he', ci', hlt', hci', ⟨_, _, _, h⟩ | hch⟩)
  · omega
  · have := pmrBase_add_range he'
      (show 0 < pmrCycleLen x.initial.length by
        have := pmrCycleLen_pos x.initial.length; omega)
    omega
  · omega
  · have := pmrBase_add_range he' hr'; omega
  · have := pmrBase_add_range he'
      (show (if r' + 1 < pmrCycleLen x.initial.length then r' + 1 else 0) <
        pmrCycleLen x.initial.length by
        have := pmrCycleLen_pos x.initial.length; split_ifs <;> omega)
    omega
  · obtain ⟨rfl, rfl⟩ := pmrGuard_inj hci hci' h; exact Or.inl rfl
  · have := pmrRot_range he' hci'; omega
  · have := pmrRot_range he' hci'; omega
  · rw [mem_pmrChainEdges_iff] at hch
    let cl' := (edgeClauses x.graph e').getD ci' []
    obtain ⟨t, ht, ⟨rfl, hy⟩ | ⟨ha, hy⟩⟩ := hch
    · rw [pmrClausePQs_length] at ht
      change t < cl'.length + 2 at ht
      by_cases ht0 : t = 0
      · subst ht0; simp at hy; omega
      · rw [ite_eq_right ht0] at hy
        by_cases ht1 : t = 1
        · subst ht1
          rw [show (1 : ℕ) - 1 = 0 from rfl, pmrClausePQs_getD_zero] at hy
          obtain ⟨rfl, rfl⟩ := pmrGuard_inj hci hci' hy
          exact Or.inr ⟨hlt', Or.inr (Or.inr rfl)⟩
        · have hk : t - 2 < cl'.length := by omega
          have hEq : t - 1 = (t - 2) + 1 := by omega
          rw [hEq] at hy
          have hLR := pmrClausePQs_lit_range_of_mem hv hlen he' hci' hlt' hk
          dsimp only at hLR; omega
    · rw [pmrClausePQs_length] at ht
      change t < cl'.length + 2 at ht
      by_cases ht0 : t = 0
      · subst ht0; rw [pmrClausePQs_getD_zero] at hy
        obtain ⟨rfl, rfl⟩ := pmrGuard_inj hci hci' hy
        rcases ha with rfl | rfl
        · exact Or.inr ⟨hlt', Or.inl rfl⟩
        · exact Or.inr ⟨hlt', Or.inr (Or.inl rfl)⟩
      · by_cases htl : t = cl'.length + 1
        · subst htl; rw [pmrClausePQs_getD_last] at hy
          have := pmrRot_range he' hci'; omega
        · have hk : t - 1 < cl'.length := by omega
          have hEq : t = (t - 1) + 1 := by omega
          rw [hEq] at hy
          have hLR := pmrClausePQs_lit_range_of_mem hv hlen he' hci' hlt' hk
          dsimp only at hLR; omega

/-- Outgoing neighbors of rotator vertex `pmrRot x.initial.length e ci` in `buildPMRInst x`. -/
theorem edge_from_rot (hv : x.graph.Valid) (hlen : x.initial.length = x.graph.edgeCount)
    {e ci : ℕ} (he : e < x.initial.length) (hci : ci < 16) (b : ℕ) :
    (pmrRot x.initial.length e ci, b) ∈ (buildPMRInst x).edges ↔
      b = pmrRot x.initial.length e ci ∨
      (ci < (edgeClauses x.graph e).length ∧
        b = ((pmrClausePQs x.initial.length e ci ((edgeClauses x.graph e).getD ci [])).getD
          ((edgeClauses x.graph e).getD ci []).length (0, 0)).2) := by
  have hR := pmrRot_range he hci
  rw [mem_buildPMRInst_edges_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨e', he', h | h, _⟩ | ⟨e', he', r', hr', h, _⟩ |
      ⟨e', he', ci', hci', ⟨h, _⟩ | ⟨h, rfl⟩⟩ |
      ⟨e', he', ci', hlt', hci', ⟨r', hr', h, _⟩ | hch⟩)
    · omega
    · omega
    · have := pmrBase_add_range he'
        (show 0 < pmrCycleLen x.initial.length by have := pmrCycleLen_pos x.initial.length; omega)
      omega
    · have := pmrBase_add_range he'
        (show pmrCycleLen x.initial.length - 1 < pmrCycleLen x.initial.length by
          have := pmrCycleLen_pos x.initial.length; omega)
      omega
    · have := pmrBase_add_range he' hr'; omega
    · have := pmrGuard_range he' hci'; omega
    · obtain ⟨rfl, rfl⟩ := pmrRot_inj hci hci' h; exact Or.inl rfl
    · have := pmrBase_add_range he' hr'; omega
    · rw [mem_pmrChainEdges_iff] at hch
      obtain ⟨t, ht, ⟨hx, rfl⟩ | ⟨hx | hx, _⟩⟩ := hch
      · let cl' := (edgeClauses x.graph e').getD ci' []
        rw [pmrClausePQs_length] at ht
        change t < cl'.length + 2 at ht
        by_cases ht0 : t = 0
        · subst ht0; rw [pmrClausePQs_getD_zero] at hx
          have := pmrGuard_range he' hci'; omega
        · by_cases htl : t = cl'.length + 1
          · subst htl; rw [pmrClausePQs_getD_last] at hx
            obtain ⟨rfl, rfl⟩ := pmrRot_inj hci hci' hx
            exact Or.inr ⟨hlt', by simp [cl']⟩
          · have hk : t - 1 < cl'.length := by omega
            have hEq : t = (t - 1) + 1 := by omega
            rw [hEq] at hx
            have hLR := pmrClausePQs_lit_range_of_mem hv hlen he' hci' hlt' hk
            dsimp only at hLR; omega
      · have hL := pmrCycleLen_pos x.initial.length
        have := pmrBase_add_range he' (show 0 < pmrCycleLen x.initial.length by omega)
        omega
      · have hL := pmrCycleLen_pos x.initial.length
        have := pmrBase_add_range he'
          (show pmrCycleLen x.initial.length - 1 < pmrCycleLen x.initial.length by omega)
        omega
  · rintro (rfl | ⟨hlt, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, ci, hci, Or.inr ⟨rfl, rfl⟩⟩))))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, he, ci, hlt, hci, Or.inr ?_⟩))))
      rw [mem_pmrChainEdges_iff]
      refine ⟨((edgeClauses x.graph e).getD ci []).length + 1,
        by rw [pmrClausePQs_length]; omega, Or.inl ⟨?_, by simp⟩⟩
      rw [pmrClausePQs_getD_last]

/-- Incoming neighbors of rotator vertex `pmrRot x.initial.length e ci` in `buildPMRInst x`. -/
theorem edge_to_rot (hv : x.graph.Valid) (hlen : x.initial.length = x.graph.edgeCount)
    {e ci : ℕ} (he : e < x.initial.length) (hci : ci < 16) (a : ℕ) :
    (a, pmrRot x.initial.length e ci) ∈ (buildPMRInst x).edges ↔
      a = pmrRot x.initial.length e ci ∨
      (ci < (edgeClauses x.graph e).length ∧
        ∃ r < pmrCycleLen x.initial.length, a = pmrBase x.initial.length e + r) := by
  have hR := pmrRot_range he hci
  have hL := pmrCycleLen_pos x.initial.length
  rw [mem_buildPMRInst_edges_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨e', he', _, h⟩ | ⟨_, _, _, h⟩ | ⟨e', he', r', hr', _, h | h⟩ |
      ⟨e', he', ci', hci', ⟨_, h⟩ | ⟨rfl, h⟩⟩ |
      ⟨e', he', ci', hlt', hci', ⟨r', hr', rfl, h⟩ | hch⟩)
    · omega
    · have := pmrBase_add_range he' (show 0 < pmrCycleLen x.initial.length by omega); omega
    · omega
    · have := pmrBase_add_range he' hr'; omega
    · have := pmrBase_add_range he'
        (show (if r' + 1 < pmrCycleLen x.initial.length then r' + 1 else 0) <
        pmrCycleLen x.initial.length by split_ifs <;> omega)
      omega
    · have := pmrGuard_range he' hci'; omega
    · obtain ⟨rfl, rfl⟩ := pmrRot_inj hci hci' h; exact Or.inl rfl
    · obtain ⟨rfl, rfl⟩ := pmrRot_inj hci hci' h
      exact Or.inr ⟨hlt', r', hr', rfl⟩
    · rw [mem_pmrChainEdges_iff] at hch
      let cl' := (edgeClauses x.graph e').getD ci' []
      obtain ⟨t, ht, ⟨_, hy⟩ | ⟨ha, hy⟩⟩ := hch
      · rw [pmrClausePQs_length] at ht
        change t < cl'.length + 2 at ht
        by_cases ht0 : t = 0
        · subst ht0; simp at hy; omega
        · rw [ite_eq_right ht0] at hy
          by_cases ht1 : t = 1
          · subst ht1
            rw [show (1 : ℕ) - 1 = 0 from rfl, pmrClausePQs_getD_zero] at hy
            have := pmrGuard_range he' hci'; omega
          · have hk : t - 2 < cl'.length := by omega
            have hEq : t - 1 = (t - 2) + 1 := by omega
            rw [hEq] at hy
            have hLR := pmrClausePQs_lit_range_of_mem hv hlen he' hci' hlt' hk
            dsimp only at hLR; omega
      · rw [pmrClausePQs_length] at ht
        change t < cl'.length + 2 at ht
        by_cases ht0 : t = 0
        · subst ht0; rw [pmrClausePQs_getD_zero] at hy
          have := pmrGuard_range he' hci'; omega
        · by_cases htl : t = cl'.length + 1
          · subst htl; rw [pmrClausePQs_getD_last] at hy
            obtain ⟨rfl, rfl⟩ := pmrRot_inj hci hci' hy
            rcases ha with rfl | rfl
            · exact Or.inr ⟨hlt', 0, by omega, by simp⟩
            · exact Or.inr ⟨hlt', pmrCycleLen x.initial.length - 1, by omega, rfl⟩
          · have hk : t - 1 < cl'.length := by omega
            have hEq : t = (t - 1) + 1 := by omega
            rw [hEq] at hy
            have hLR := pmrClausePQs_lit_range_of_mem hv hlen he' hci' hlt' hk
            dsimp only at hLR; omega
  · rintro (rfl | ⟨hlt, r, hr, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, he, ci, hci, Or.inr ⟨rfl, rfl⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨e, he, ci, hlt, hci, Or.inl ⟨r, hr, rfl, rfl⟩⟩))))

/-- Characterization of any cycle-to-cycle edge `(base(ea) + ra, base(eb) + rb)` in
`buildPMRInst x`. Thanks to `mergeClause` deduplication (`(cl.map Prod.fst).Nodup`), every chain
edge between two cycle vertices always connects *distinct* cycles (`ea ≠ eb`). -/
theorem edge_cycle_cycle (hv : x.graph.Valid) (hlen : x.initial.length = x.graph.edgeCount)
    {ea eb ra rb : ℕ}
    (hea : ea < x.initial.length) (heb : eb < x.initial.length)
    (hra : ra < pmrCycleLen x.initial.length) (hrb : rb < pmrCycleLen x.initial.length) :
    (pmrBase x.initial.length ea + ra, pmrBase x.initial.length eb + rb) ∈ (buildPMRInst x).edges ↔
      (ea = eb ∧ (rb = ra ∨ rb = if ra + 1 < pmrCycleLen x.initial.length then ra + 1 else 0)) ∨
      (ea ≠ eb ∧
        ((∃ ci < (edgeClauses x.graph ea).length,
            ∃ k < ((edgeClauses x.graph ea).getD ci []).length,
            (ra = 0 ∨ ra = pmrCycleLen x.initial.length - 1) ∧
            (((edgeClauses x.graph ea).getD ci []).getD k (0, false)).1 = eb ∧
            rb = pmrLitPos ea ci k +
              if (((edgeClauses x.graph ea).getD ci []).getD k (0, false)).2 then 1 else 0) ∨
          (∃ e' < x.initial.length, ∃ ci < (edgeClauses x.graph e').length,
            ∃ k, k + 1 < ((edgeClauses x.graph e').getD ci []).length ∧
            (((edgeClauses x.graph e').getD ci []).getD (k + 1) (0, false)).1 = ea ∧
            ra = pmrLitPos e' ci (k + 1) ∧
            (((edgeClauses x.graph e').getD ci []).getD k (0, false)).1 = eb ∧
            rb = pmrLitPos e' ci k +
              if (((edgeClauses x.graph e').getD ci []).getD k (0, false)).2 then 1 else 0))) := by
  have hL := pmrCycleLen_pos x.initial.length
  have hRa := pmrBase_add_range hea hra
  have hRb := pmrBase_add_range heb hrb
  rw [mem_buildPMRInst_edges_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, h⟩ | ⟨e', he', r', hr', ha, hb | hb⟩ |
      ⟨e', he', ci', hci', ⟨h, _⟩ | ⟨h, _⟩⟩ |
      ⟨e', he', ci', hlt', hci', ⟨_, _, _, h⟩ | hch⟩)
    · omega
    · omega
    · omega
    · obtain ⟨rfl, rfl⟩ := pmrBase_add_inj hra hr' ha
      obtain ⟨rfl, rfl⟩ := pmrBase_add_inj hrb hr' hb
      exact Or.inl ⟨rfl, Or.inl rfl⟩
    · obtain ⟨rfl, rfl⟩ := pmrBase_add_inj hra hr' ha
      have hNextLt :
          (if ra + 1 < pmrCycleLen x.initial.length then ra + 1 else 0) <
            pmrCycleLen x.initial.length := by split_ifs <;> omega
      obtain ⟨rfl, rfl⟩ := pmrBase_add_inj hrb hNextLt hb
      exact Or.inl ⟨rfl, Or.inr rfl⟩
    · have := pmrGuard_range he' hci'; omega
    · have := pmrRot_range he' hci'; omega
    · have := pmrRot_range he' hci'; omega
    · rw [mem_pmrChainEdges_iff] at hch
      have heC : e' < x.graph.edgeCount := by omega
      let cl' := (edgeClauses x.graph e').getD ci' []
      have hclMem : cl' ∈ edgeClauses x.graph e' := by
        dsimp only [cl']; rw [List.getD_eq_getElem _ _ hlt']; exact List.getElem_mem hlt'
      obtain ⟨hclLen, hclNd, hclProp⟩ := edgeClauses_clause_props hv heC hclMem
      obtain ⟨t, ht, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := hch
      · rw [pmrClausePQs_length] at ht
        change t < cl'.length + 2 at ht
        by_cases ht0 : t = 0
        · subst ht0; simp at hb; omega
        · rw [ite_eq_right ht0] at hb
          by_cases ht1 : t = 1
          · subst ht1; rw [show (1 : ℕ) - 1 = 0 from rfl, pmrClausePQs_getD_zero] at hb
            have := pmrGuard_range he' hci'; omega
          · by_cases htl : t = cl'.length + 1
            · subst htl; rw [pmrClausePQs_getD_last] at ha
              have := pmrRot_range he' hci'; omega
            · let k := t - 2
              have hk1 : k + 1 < cl'.length := by omega
              have hta : t = (k + 1) + 1 := by omega
              have htb : t - 1 = k + 1 := by omega
              rw [hta, pmrClausePQs_getD_lit x.initial.length e' ci' cl' hk1] at ha
              rw [htb, pmrClausePQs_getD_lit x.initial.length e' ci' cl' (by omega)] at hb
              dsimp only at ha hb
              have hB1 :=
                pmrLitPos_strict_bounds (ne := x.initial.length) he' hci' (by omega : k + 1 < 4)
              have hB0 :=
                pmrLitPos_strict_bounds (ne := x.initial.length) he' hci' (by omega : k < 4)
              obtain ⟨heaEq, hraEq⟩ := pmrBase_add_inj hra (by omega) ha
              have hEqB : pmrBase x.initial.length eb + rb =
                  pmrBase x.initial.length (cl'.getD k (0, false)).1 +
                  (pmrLitPos e' ci' k + if (cl'.getD k (0, false)).2 then 1 else 0) := by
                split_ifs at hb ⊢ <;> omega
              obtain ⟨hebEq, hrbEq⟩ := pmrBase_add_inj hrb
                (by split_ifs <;> omega) hEqB
              have hne : ea ≠ eb := by
                rw [heaEq, hebEq]
                intro hSame
                have hInj := List.nodup_iff_injective_getElem.1 hclNd
                have hLenMap : (cl'.map Prod.fst).length = cl'.length := by simp
                have hEqIdx := @hInj ⟨k + 1, by omega⟩ ⟨k, by omega⟩ (by
                  simp only [List.getElem_map]
                  rw [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ (by omega)] at hSame
                  exact hSame)
                simp only [Fin.mk.injEq] at hEqIdx
                omega
              exact Or.inr ⟨hne, Or.inr ⟨e', he', ci', hlt', k, hk1,
                heaEq.symm, hraEq, hebEq.symm, hrbEq⟩⟩
      · rw [pmrClausePQs_length] at ht
        change t < cl'.length + 2 at ht
        by_cases ht0 : t = 0
        · subst ht0; rw [pmrClausePQs_getD_zero] at hb
          have := pmrGuard_range he' hci'; omega
        · by_cases htl : t = cl'.length + 1
          · subst htl; rw [pmrClausePQs_getD_last] at hb
            have := pmrRot_range he' hci'; omega
          · let k := t - 1
            have hk : k < cl'.length := by omega
            have htEq : t = k + 1 := by omega
            rw [htEq, pmrClausePQs_getD_lit x.initial.length e' ci' cl' hk] at hb
            dsimp only at hb
            have hB0 :=
              pmrLitPos_strict_bounds (ne := x.initial.length) he' hci' (by omega : k < 4)
            have hEqB : pmrBase x.initial.length eb + rb =
                pmrBase x.initial.length (cl'.getD k (0, false)).1 +
                (pmrLitPos e' ci' k + if (cl'.getD k (0, false)).2 then 1 else 0) := by
              split_ifs at hb ⊢ <;> omega
            obtain ⟨hebEq, hrbEq⟩ := pmrBase_add_inj hrb (by split_ifs <;> omega) hEqB
            have hLitNe : (cl'.getD k (0, false)).1 ≠ e' := by
              have hmem : cl'.getD k (0, false) ∈ cl' := by
                rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
              exact (hclProp _ hmem).2.1
            rcases ha with ha0 | haL
            · have ha0' : pmrBase x.initial.length ea + ra = pmrBase x.initial.length e' + 0 :=
                by simpa using ha0
              obtain ⟨rfl, rfl⟩ := pmrBase_add_inj hra (by omega) ha0'
              exact Or.inr ⟨by omega, Or.inl ⟨ci', hlt', k, hk, Or.inl rfl, hebEq.symm, hrbEq⟩⟩
            · obtain ⟨rfl, rfl⟩ := pmrBase_add_inj hra (by omega) haL
              exact Or.inr ⟨by omega, Or.inl ⟨ci', hlt', k, hk, Or.inr rfl, hebEq.symm, hrbEq⟩⟩
  · rintro (⟨rfl, hrbEq⟩ | ⟨_, ⟨ci, hlt, k, hk, hraEq, hebEq, rfl⟩ |
      ⟨e', he', ci, hlt, k, hk1, heaEq, rfl, hebEq, rfl⟩⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ea, hea, ra, hra, rfl,
        hrbEq.imp (fun h => by rw [h]) (fun h => by rw [h])⟩)))
    · have hci : ci < 16 := lt_of_lt_of_le hlt (edgeClauses_length_le x.graph ea)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ea, hea, ci, hlt, hci, Or.inr ?_⟩))))
      rw [mem_pmrChainEdges_iff]
      refine ⟨k + 1, by rw [pmrClausePQs_length]; omega, Or.inr ⟨?_, ?_⟩⟩
      · rcases hraEq with rfl | rfl
        · exact Or.inl (by simp)
        · exact Or.inr rfl
      · rw [pmrClausePQs_getD_lit x.initial.length ea ci _ hk]
        dsimp only; rw [hebEq]; split_ifs <;> omega
    · have hci : ci < 16 := lt_of_lt_of_le hlt (edgeClauses_length_le x.graph e')
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e', he', ci, hlt, hci, Or.inr ?_⟩))))
      rw [mem_pmrChainEdges_iff]
      refine ⟨k + 2, by rw [pmrClausePQs_length]; omega, Or.inl ⟨?_, ?_⟩⟩
      · rw [show k + 2 = (k + 1) + 1 from rfl, pmrClausePQs_getD_lit x.initial.length e' ci _ hk1]
        dsimp only; rw [heaEq]
      · rw [ite_eq_right (Nat.succ_ne_zero (k + 1)), show k + 2 - 1 = k + 1 from rfl,
          pmrClausePQs_getD_lit x.initial.length e' ci _ (by omega)]
        dsimp only; rw [hebEq]; split_ifs <;> omega

/-- Specialized same-cycle edge characterization: ONLY cycle edges exist within `C_e`! -/
theorem edge_cycle_same (hv : x.graph.Valid) (hlen : x.initial.length = x.graph.edgeCount)
    {e ra rb : ℕ} (he : e < x.initial.length)
    (hra : ra < pmrCycleLen x.initial.length) (hrb : rb < pmrCycleLen x.initial.length) :
    (pmrBase x.initial.length e + ra, pmrBase x.initial.length e + rb) ∈ (buildPMRInst x).edges ↔
      rb = ra ∨ rb = if ra + 1 < pmrCycleLen x.initial.length then ra + 1 else 0 := by
  rw [edge_cycle_cycle x hv hlen he he hra hrb]
  simp

/-- **Universal No-Idle-Cycle-Swap Lemma**: two distinct cycle vertices `i, j` both matched to
their idle `pmrIdleFn` partners can NEVER form a 4-cycle swap in `buildPMRInst x`. -/
theorem no_idle_cycle_swap (hv : x.graph.Valid) (hlen : x.initial.length = x.graph.edgeCount)
    (s : Fin x.initial.length → Bool)
    {ea eb ra rb : ℕ} (hea : ea < x.initial.length) (heb : eb < x.initial.length)
    (hra : ra < pmrCycleLen x.initial.length) (hrb : rb < pmrCycleLen x.initial.length)
    (hne : pmrBase x.initial.length ea + ra ≠ pmrBase x.initial.length eb + rb)
    (he1 : (pmrBase x.initial.length ea + ra,
      pmrIdleFn x.initial.length s (pmrBase x.initial.length eb + rb)) ∈ (buildPMRInst x).edges)
    (he2 : (pmrBase x.initial.length eb + rb,
      pmrIdleFn x.initial.length s (pmrBase x.initial.length ea + ra)) ∈ (buildPMRInst x).edges) :
    False := by
  have hL := pmrCycleLen_pos x.initial.length
  rw [pmrIdleFn_cycle s heb hrb] at he1
  rw [pmrIdleFn_cycle s hea hra] at he2
  let ra' :=
    if s ⟨ea, hea⟩ then (if ra + 1 < pmrCycleLen x.initial.length then ra + 1 else 0) else ra
  let rb' :=
    if s ⟨eb, heb⟩ then (if rb + 1 < pmrCycleLen x.initial.length then rb + 1 else 0) else rb
  have hra' : ra' < (pmrCycleLen x.initial.length) := by dsimp only [ra']; split_ifs <;> omega
  have hrb' : rb' < (pmrCycleLen x.initial.length) := by dsimp only [rb']; split_ifs <;> omega
  have he1' :
      (pmrBase x.initial.length ea + ra, pmrBase x.initial.length eb + rb') ∈
        (buildPMRInst x).edges := by
    dsimp only [rb'] at he1 ⊢; split_ifs at he1 ⊢ <;> exact he1
  have he2' :
      (pmrBase x.initial.length eb + rb, pmrBase x.initial.length ea + ra') ∈
        (buildPMRInst x).edges := by
    dsimp only [ra'] at he2 ⊢; split_ifs at he2 ⊢ <;> exact he2
  rw [edge_cycle_cycle x hv hlen hea heb hra hrb'] at he1'
  rw [edge_cycle_cycle x hv hlen heb hea hrb hra'] at he2'
  rcases he1' with ⟨rfl, h1⟩ | ⟨hneE, h1⟩
  · -- Same cycle `ea = eb`: pure cycle edges cannot form a 4-cycle since `L ≥ 3`.
    rcases he2' with ⟨_, h2⟩ | ⟨hneE, _⟩
    · have hrne : ra ≠ rb := fun h => hne (by rw [h])
      cases hdir : s ⟨ea, hea⟩ <;>
        simp only [ra', rb', hdir, Bool.false_eq_true, ↓reduceIte] at h1 h2
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> (try split_ifs at h1 h2) <;> omega
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> split_ifs at h1 h2 <;> omega
    · exact hneE rfl
  · -- Distinct cycles `ea ≠ eb`: both `(a, b')` and `(b, a')` are cross-cycle chain edges.
    rcases he2' with ⟨hEq, _⟩ | ⟨_, h2⟩
    · exact hneE hEq.symm
    · rcases h1 with ⟨ci1, hlt1, k1, hk1, hraEnd, _, hrb'Eq⟩ |
        ⟨e1, he1L, ci1, hlt1, k1, hk1, _, hraEq, _, hrb'Eq⟩
      · -- `(a, b')` is exit-to-literal (`ra ∈ {0, L - 1}`), so `ra' ∈ {0, 1, L - 1}`.
        have hci1 : ci1 < 16 := lt_of_lt_of_le hlt1 (edgeClauses_length_le x.graph ea)
        have hcl1Len : ((edgeClauses x.graph ea).getD ci1 []).length ≤ 4 := by
          have hmem : (edgeClauses x.graph ea).getD ci1 [] ∈ edgeClauses x.graph ea := by
            rw [List.getD_eq_getElem _ _ hlt1]; exact List.getElem_mem hlt1
          exact (edgeClauses_clause_props hv (by omega) hmem).1
        have hB1 :=
          pmrLitPos_strict_bounds (ne := x.initial.length) hea hci1 (by omega : k1 < 4)
        have hra'Out : ra' ≤ 1 ∨ ra' = (pmrCycleLen x.initial.length) - 1 := by
          dsimp only [ra']; rcases hraEnd with rfl | rfl <;> split_ifs <;> omega
        rcases h2 with ⟨ci2, hlt2, k2, hk2, _, _, hra'Eq⟩ |
            ⟨e2, he2L, ci2, hlt2, k2, hk2, _, _, _, hra'Eq⟩
        · have hci2 : ci2 < 16 := lt_of_lt_of_le hlt2 (edgeClauses_length_le x.graph eb)
          have hcl2Len : ((edgeClauses x.graph eb).getD ci2 []).length ≤ 4 := by
            have hmem : (edgeClauses x.graph eb).getD ci2 [] ∈ edgeClauses x.graph eb := by
              rw [List.getD_eq_getElem _ _ hlt2]; exact List.getElem_mem hlt2
            exact (edgeClauses_clause_props hv (by omega) hmem).1
          have hB2 :=
            pmrLitPos_strict_bounds (ne := x.initial.length) heb hci2 (by omega : k2 < 4)
          split_ifs at hra'Eq <;> omega
        · have hci2 : ci2 < 16 := lt_of_lt_of_le hlt2 (edgeClauses_length_le x.graph e2)
          have hcl2Len : ((edgeClauses x.graph e2).getD ci2 []).length ≤ 4 := by
            have hmem : (edgeClauses x.graph e2).getD ci2 [] ∈ edgeClauses x.graph e2 := by
              rw [List.getD_eq_getElem _ _ hlt2]; exact List.getElem_mem hlt2
            exact (edgeClauses_clause_props hv (by omega) hmem).1
          have hB2 :=
            pmrLitPos_strict_bounds (ne := x.initial.length) he2L hci2 (by omega : k2 < 4)
          split_ifs at hra'Eq <;> omega
      · -- `(a, b')` is literal-to-literal: `ra = pmrLitPos e1 ci1 (k1+1)`.
        have hci1 : ci1 < 16 := lt_of_lt_of_le hlt1 (edgeClauses_length_le x.graph e1)
        have hcl1Len : ((edgeClauses x.graph e1).getD ci1 []).length ≤ 4 := by
          have hmem : (edgeClauses x.graph e1).getD ci1 [] ∈ edgeClauses x.graph e1 := by
            rw [List.getD_eq_getElem _ _ hlt1]; exact List.getElem_mem hlt1
          exact (edgeClauses_clause_props hv (by omega) hmem).1
        have hB1 :=
          pmrLitPos_strict_bounds (ne := x.initial.length) he1L hci1 (by omega : k1 < 4)
        have hB1' :=
          pmrLitPos_strict_bounds (ne := x.initial.length) he1L hci1 (by omega : k1 + 1 < 4)
        -- From `rb'` and `rb`, deduce `1 ≤ rb ≤ L - 3`.
        have hrbNotEnd : rb ≠ 0 ∧ rb ≠ (pmrCycleLen x.initial.length) - 1 := by
          dsimp only [rb'] at hrb'Eq; split_ifs at hrb'Eq <;> omega
        rcases h2 with ⟨_, _, _, _, hrbEnd, _, _⟩ |
            ⟨e2, he2L, ci2, hlt2, k2, hk2, _, hrbEq, _, hra'Eq⟩
        · rcases hrbEnd with h | h <;> omega
        · -- Both literal-to-literal: `pmrLitPos_near_inj` forces `k2+1 = k1` and `k1+1 = k2`.
          have hci2 : ci2 < 16 := lt_of_lt_of_le hlt2 (edgeClauses_length_le x.graph e2)
          have hcl2Len : ((edgeClauses x.graph e2).getD ci2 []).length ≤ 4 := by
            have hmem : (edgeClauses x.graph e2).getD ci2 [] ∈ edgeClauses x.graph e2 := by
              rw [List.getD_eq_getElem _ _ hlt2]; exact List.getElem_mem hlt2
            exact (edgeClauses_clause_props hv (by omega) hmem).1
          -- From `rb = pmrLitPos e2 ci2 (k2+1)` (`% 3 = 2`) and `rb' = pmrLitPos e1 ci1 k1 + d1`:
          have hrbMod : rb % 3 = 2 := by rw [hrbEq]; exact pmrLitPos_mod3 _ _ _
          have hpos1Mod : pmrLitPos e1 ci1 k1 % 3 = 2 := pmrLitPos_mod3 _ _ _
          have hEq1 : pmrLitPos e2 ci2 (k2 + 1) = pmrLitPos e1 ci1 k1 := by
            dsimp only [rb'] at hrb'Eq
            rw [hrbEq] at hrb'Eq
            split_ifs at hrb'Eq <;> omega
          obtain ⟨rfl, rfl, hkEq1⟩ := pmrLitPos_inj hci1 hci2 (by omega) (by omega) hEq1.symm
          -- From `ra' = pmrLitPos e1 ci1 (k1+1) + da` and `ra' = pmrLitPos e1 ci1 k2 + d2`:
          have hEq2 : pmrLitPos e1 ci1 (k1 + 1) + (if s ⟨ea, hea⟩ then 1 else 0) =
              pmrLitPos e1 ci1 k2 +
                (if (((edgeClauses x.graph e1).getD ci1 []).getD k2 (0, false)).2
                  then 1 else 0) := by
            dsimp only [ra'] at hra'Eq
            rw [hraEq] at hra'Eq
            split_ifs at hra'Eq ⊢ <;> omega
          obtain ⟨_, _, hkEq2, _⟩ := pmrLitPos_near_inj hci1 hci1 (by omega) (by omega)
            (by split_ifs <;> omega) (by split_ifs <;> omega) hEq2
          omega

end NeighborClassification

end Papers.arxiv_2410_14421
