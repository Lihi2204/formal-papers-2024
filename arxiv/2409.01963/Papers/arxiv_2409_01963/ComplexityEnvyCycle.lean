module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Nidhi Rathi, "Achieving
   Maximin Share and EFX/EF1 Guarantees Simultaneously", arXiv:2409.01963,
   https://arxiv.org/abs/2409.01963. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01963.ComplexityMatching
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Executable Envy-Cycle Elimination and Correctness (Algorithm 3 & Lemma `lem:envy-cycle`)

This module implements the executable envy-cycle elimination procedure (Algorithm 3 /
Lemma `lem:envy-cycle`, `main.tex:691-705`) for Hannaneh Akrami and Nidhi Rathi,
*Achieving Maximin Share and EFX/EF1 Guarantees Simultaneously* (`arXiv:2409.01963`), and proves
its correctness and termination within `(m + 1) * (n^2 + 1)` steps. The companion module
`Papers.arxiv_2409_01963.ComplexityEnvyCyclePoly` certifies that `envyCycleEliminationRaw` runs
in `ComputableInPolyTime`.

## Main definitions

* `Papers.arxiv_2409_01963.envyCycleStepRaw`: single step of envy-cycle elimination.
* `Papers.arxiv_2409_01963.envyCycleEliminationRaw`: full envy-cycle elimination routine
  returning a complete allocation.

## Main results

* `Papers.arxiv_2409_01963.envyCycleEliminationRaw_spec`: correctness — validity, completeness,
  agent-wise monotonicity, and `α`-`EF1` preservation (`α ≤ 1`).
-/

public section

namespace Papers.arxiv_2409_01963

open Cslib.GameTheory.FairDivision.Indivisible

section EnvyCyclePolyTime

/-- Boolean envy relation on raw partial allocations: `i` envies `j` under `V` and `pa`. -/
@[expose] def enviesRaw (V : RawInstance) (pa : List (Option ℕ)) (i j : ℕ) : Bool :=
  let row := V.getD i []
  decide (rawAllocVal row pa i < rawAllocVal row pa j)

/-- Whether agent `j` is an envy-graph source (no agent `i < V.length` envies `j`). -/
@[expose] def isEnvySourceRaw (V : RawInstance) (pa : List (Option ℕ)) (j : ℕ) : Bool :=
  (List.range V.length).all fun i => !enviesRaw V pa i j

/-- Predecessor pointer in the envy graph: first agent `i < V.length` envying `j` (or `0`). -/
@[expose] def envyPrevRaw (V : RawInstance) (pa : List (Option ℕ)) (j : ℕ) : ℕ :=
  ((List.range V.length).find? fun i => enviesRaw V pa i j).getD 0

/-- Trace `n = V.length` predecessor steps backwards from agent `0`, prepending each predecessor so
consecutive entries `(w[k], w[k+1])` point forward along envy edges (`w[k]` envies `w[k+1]`). -/
@[expose] def envyWalkRaw (V : RawInstance) (pa : List (Option ℕ)) : List ℕ :=
  (List.range V.length).foldl (fun acc _ => envyPrevRaw V pa (acc.headD 0) :: acc) [0]

/-- Extract a simple directed cycle from a length-`n + 1` walk `w` on `{0, ..., n - 1}` by taking
the slice `[k₁, k₂)` at the first repeated vertex `w[k₂] = w[k₁]` (`k₁ < k₂`). -/
@[expose] def extractCycleRaw (w : List ℕ) : List ℕ :=
  match (List.range w.length).find? fun k₂ =>
    (w.take k₂).any fun x => x == w.getD k₂ 0
  with
  | none => []
  | some k₂ =>
    let pref := w.take k₂
    let target := w.getD k₂ 0
    match (List.range k₂).find? fun k₁ => w.getD k₁ 0 == target with
    | none => []
    | some k₁ => pref.drop k₁

/-- Rotate bundles along a directed cycle `cyc = [c₀, ..., c_{L-1}]`: every good owned by
`c_{(r+1) mod L}` is reassigned to `c_r`. -/
@[expose] def rotateAlongCycleRaw (cyc : List ℕ) (pa : List (Option ℕ)) : List (Option ℕ) :=
  let edges := cyc.zip (cyc.tail ++ [cyc.headD 0])
  pa.map fun o =>
    match o with
    | none => none
    | some b =>
      match edges.find? fun e => e.2 == b with
      | none => some b
      | some e => some e.1

/-- One step of polynomial-time envy-cycle elimination (Algorithm 3): if an unallocated good `g`
exists, assign `g` to an envy-graph source if one exists, otherwise rotate bundles along a simple
directed envy cycle. -/
@[expose] def envyCycleStepRaw (V : RawInstance) (pa : List (Option ℕ)) : List (Option ℕ) :=
  match (List.range pa.length).find? fun g => (pa.getD g none).isNone with
  | none => pa
  | some g =>
    match (List.range V.length).find? fun s => isEnvySourceRaw V pa s with
    | some s =>
      (List.range pa.length).map fun idx =>
        if idx == g then some s else pa.getD idx none
    | none =>
      rotateAlongCycleRaw (extractCycleRaw (envyWalkRaw V pa)) pa

/-- Full polynomial-time envy-cycle elimination (Algorithm 3 / Lemma `lem:envy-cycle`): iterates
`envyCycleStepRaw V` for `(pa.length + 1) * (V.length * V.length + 1)` steps. -/
@[expose] def envyCycleEliminationRaw (V : RawInstance) (pa : List (Option ℕ)) :
    List (Option ℕ) :=
  (envyCycleStepRaw V)^[(pa.length + 1) * (V.length * V.length + 1)] pa

theorem envyPrevRaw_le (V : RawInstance) (pa : List (Option ℕ)) (j : ℕ) :
    envyPrevRaw V pa j ≤ V.length := by
  unfold envyPrevRaw
  cases hf : (List.range V.length).find? _ with
  | none => exact Nat.zero_le _
  | some a => exact le_of_lt (List.mem_range.1 (List.mem_of_find?_eq_some hf))

theorem mem_extractCycleRaw_mem (w : List ℕ) {x : ℕ} (hx : x ∈ extractCycleRaw w) : x ∈ w := by
  unfold extractCycleRaw at hx
  cases hfk2 : (List.range w.length).find? _ with
  | none => rw [hfk2] at hx; cases hx
  | some k₂ =>
    rw [hfk2] at hx; dsimp only at hx
    cases hfk1 : (List.range k₂).find? _ with
    | none => rw [hfk1] at hx; cases hx
    | some k₁ =>
      rw [hfk1] at hx
      exact List.mem_of_mem_take (List.mem_of_mem_drop hx)

theorem rotateAlongCycleRaw_length (cyc : List ℕ) (pa : List (Option ℕ)) :
    (rotateAlongCycleRaw cyc pa).length = pa.length := by
  simp [rotateAlongCycleRaw]

theorem mem_rotateAlongCycleRaw_cases (cyc : List ℕ) (pa : List (Option ℕ)) {o : Option ℕ}
    (ho : o ∈ rotateAlongCycleRaw cyc pa) :
    o = none ∨ o ∈ pa ∨ ∃ a ∈ cyc, o = some a := by
  unfold rotateAlongCycleRaw at ho
  obtain ⟨o0, ho0, rfl⟩ := List.mem_map.1 ho
  cases o0 with
  | none => exact Or.inl rfl
  | some b =>
    dsimp only
    cases hfe : (cyc.zip (cyc.tail ++ [cyc.headD 0])).find? (fun e => e.2 == b) with
    | none => exact Or.inr (Or.inl ho0)
    | some e =>
      exact Or.inr (Or.inr ⟨e.1, (List.of_mem_zip (List.mem_of_find?_eq_some hfe)).1, rfl⟩)

theorem envyCycleStepRaw_eq_match (V : RawInstance) (pa : List (Option ℕ)) :
    envyCycleStepRaw V pa =
      match (List.range pa.length).find? fun g => (pa.getD g none).isNone with
      | none => pa
      | some g =>
        match (List.range V.length).find? fun s => isEnvySourceRaw V pa s with
        | some s =>
          (List.range pa.length).map fun idx =>
            if idx == g then some s else pa.getD idx none
        | none =>
          rotateAlongCycleRaw (extractCycleRaw (envyWalkRaw V pa)) pa := rfl

theorem extractCycleRaw_eq_match (w : List ℕ) :
    extractCycleRaw w =
      match (List.range w.length).find? fun k₂ =>
        (w.take k₂).any fun x => x == w.getD k₂ 0
      with
      | none => []
      | some k₂ =>
        match (List.range k₂).find? fun k₁ => w.getD k₁ 0 == w.getD k₂ 0 with
        | none => []
        | some k₁ => (w.take k₂).drop k₁ := rfl

private theorem envyWalkRaw_spec {n m : ℕ} (hn : 0 < n) (V : RawInstance)
    (hV : IsValidInstance n m V) (pa : List (Option ℕ))
    (hnosrc : ∀ j < n, ∃ i < n, enviesRaw V pa i j = true) :
    let w := envyWalkRaw V pa
    w.length = n + 1 ∧
      (∀ x ∈ w, x < n) ∧
      (∀ (k : ℕ) (hk : k + 1 < w.length),
        enviesRaw V pa (w[k]'(by omega)) (w[k + 1]'hk) = true) := by
  have hprev : ∀ j < n, envyPrevRaw V pa j < n ∧ enviesRaw V pa (envyPrevRaw V pa j) j = true := by
    intro j hj
    unfold envyPrevRaw
    rw [hV.1]
    cases hf : (List.range n).find? fun i => enviesRaw V pa i j with
    | none =>
      exfalso
      obtain ⟨i, hi, henv⟩ := hnosrc j hj
      exact List.find?_eq_none.1 hf i (List.mem_range.2 hi) henv
    | some i =>
      have hfs := List.find?_some hf
      exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some hf), hfs⟩
  have hgen : ∀ (t : ℕ),
      let w := (List.range t).foldl (fun acc _ => envyPrevRaw V pa (acc.headD 0) :: acc) [0]
      w.length = t + 1 ∧
        (∀ x ∈ w, x < n) ∧
        (∀ (k : ℕ) (hk : k + 1 < w.length),
          enviesRaw V pa (w[k]'(by omega)) (w[k + 1]'hk) = true) := by
    intro t; induction t with
    | zero =>
      refine ⟨rfl, fun x hx => ?_, fun k hk => by simp at hk⟩
      rcases List.mem_singleton.1 hx with rfl
      exact hn
    | succ t ih =>
      obtain ⟨hlen, hbd, hedg⟩ := ih
      set w := (List.range t).foldl (fun acc _ => envyPrevRaw V pa (acc.headD 0) :: acc) [0]
      have hfold : (List.range (t + 1)).foldl
          (fun acc _ => envyPrevRaw V pa (acc.headD 0) :: acc) [0] =
          envyPrevRaw V pa (w.headD 0) :: w := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      suffices ∀ L : List ℕ, L = envyPrevRaw V pa (w.headD 0) :: w →
          L.length = t + 1 + 1 ∧ (∀ x ∈ L, x < n) ∧
            ∀ (k : ℕ) (hk : k + 1 < L.length),
              enviesRaw V pa (L[k]'(by omega)) (L[k + 1]'hk) = true by
        exact this _ hfold
      rintro _ rfl
      have hw_ne : w ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      cases hw : w with
      | nil => exact absurd hw hw_ne
      | cons hd tl =>
        have hhd_lt : hd < n := hbd hd (hw ▸ List.mem_cons_self ..)
        obtain ⟨hp_lt, hp_env⟩ := hprev hd hhd_lt
        refine ⟨by simpa [hw] using congrArg Nat.succ hlen, fun x hx => ?_, fun k hk => ?_⟩
        · rcases List.mem_cons.1 hx with rfl | hx'
          · exact hp_lt
          · exact hbd x (hw ▸ hx')
        · cases k with
          | zero =>
            simpa only [List.getElem_cons_zero, List.getElem_cons_succ, List.headD_cons]
              using hp_env
          | succ k =>
            have hk' : k + 1 < w.length := by simpa [hw] using hk
            have h1 := hedg k hk'
            have hget1 : (envyPrevRaw V pa ((hd :: tl).headD 0) :: hd :: tl)[k + 1]'(by omega) =
                w[k]'(by omega) := by
              simp only [List.getElem_cons_succ, hw]
            have hget2 : (envyPrevRaw V pa ((hd :: tl).headD 0) :: hd :: tl)[k + 1 + 1]'hk =
                w[k + 1]'hk' := by
              simp only [List.getElem_cons_succ, hw]
            rw [hget1, hget2]
            exact h1
  simpa [envyWalkRaw, hV.1] using hgen n

private theorem extractCycleRaw_spec {n : ℕ} (w : List ℕ) (hlen : w.length = n + 1)
    (hbd : ∀ x ∈ w, x < n)
    (hstep : ∀ (k : ℕ) (hk : k + 1 < w.length), w[k]'(by omega) ≠ w[k + 1]'hk) :
    let cyc := extractCycleRaw w
    2 ≤ cyc.length ∧ cyc.Nodup ∧ (∀ x ∈ cyc, x < n) ∧
      ∀ (P : ℕ → ℕ → Prop),
        (∀ r (hr : r + 1 < w.length), P (w[r]'(by omega)) (w[r + 1]'hr)) →
        ∀ e ∈ cyc.zip (cyc.tail ++ [cyc.headD 0]), P e.1 e.2 := by
  unfold extractCycleRaw
  -- Pigeonhole: `w` has length `n + 1` and values `< n`, so `w` is not `Nodup`.
  have hnot_nd : ¬ w.Nodup := by
    intro hnd
    have hcard : w.toFinset.card = w.length := List.toFinset_card_of_nodup hnd
    have hsub : w.toFinset ⊆ Finset.range n := by
      intro x hx
      exact Finset.mem_range.2 (hbd x (List.mem_toFinset.1 hx))
    have hle : w.toFinset.card ≤ n := by
      simpa [Finset.card_range] using Finset.card_le_card hsub
    omega
  -- Hence there exists a duplicate index `k₂ < w.length`.
  have hex_dup : ∃ k₂ < w.length, ((w.take k₂).any fun x => x == w.getD k₂ 0) = true := by
    by_contra hall
    push Not at hall
    apply hnot_nd
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    dsimp only at hab
    by_contra hne
    have hne' : a ≠ b := fun h => hne (Fin.ext h)
    wlog hlt : a < b generalizing a b
    · exact this b hb a ha hab.symm (Ne.symm hne) (Ne.symm hne') (by omega)
    have hmem : w[a]'ha ∈ w.take b := by
      have ha_take : a < (w.take b).length := by rw [List.length_take]; omega
      have hget : (w.take b)[a]'ha_take = w[a]'ha := List.getElem_take
      rw [← hget]
      exact List.getElem_mem ha_take
    have htrue : ((w.take b).any fun x => x == w.getD b 0) = true := by
      rw [List.any_eq_true]
      refine ⟨w[a]'ha, hmem, ?_⟩
      rw [List.getD_eq_getElem _ _ hb, beq_iff_eq]
      exact hab
    exact hall b hb htrue
  cases hfk2 : (List.range w.length).find? (fun k₂ =>
      (w.take k₂).any fun x => x == w.getD k₂ 0) with
  | none =>
    exfalso
    obtain ⟨k₂, hk₂, htrue⟩ := hex_dup
    exact List.find?_eq_none.1 hfk2 k₂ (List.mem_range.2 hk₂) htrue
  | some k₂ =>
    dsimp only
    have hk₂_lt : k₂ < w.length := List.mem_range.1 (List.mem_of_find?_eq_some hfk2)
    have hk₂_any : ((w.take k₂).any fun x => x == w.getD k₂ 0) = true := by
      have h := List.find?_some hfk2; exact h
    have htake_nd : (w.take k₂).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      dsimp only at hab
      by_contra hne
      have hne' : a ≠ b := fun h => hne (Fin.ext h)
      wlog hlt : a < b generalizing a b
      · exact this b hb a ha hab.symm (Ne.symm hne) (Ne.symm hne') (by omega)
      have hlen_t : (w.take k₂).length = k₂ := by rw [List.length_take]; omega
      have hb_lt : b < k₂ := by omega
      have ha_lt : a < w.length := by omega
      have hb_w : b < w.length := by omega
      rw [List.getElem_take, List.getElem_take] at hab
      have hmem : w[a]'ha_lt ∈ w.take b := by
        have ha' : a < (w.take b).length := by rw [List.length_take]; omega
        rw [← (List.getElem_take : (w.take b)[a]'ha' = w[a]'ha_lt)]
        exact List.getElem_mem ha'
      have hb_true : ((w.take b).any fun x => x == w.getD b 0) = true := by
        rw [List.any_eq_true]
        refine ⟨w[a]'ha_lt, hmem, ?_⟩
        rw [List.getD_eq_getElem _ _ hb_w, beq_iff_eq]
        exact hab
      obtain ⟨_, l1, l2, hrange, hnot1⟩ := List.find?_eq_some_iff_append.1 hfk2
      have hlen1 : l1.length = k₂ := by
        have hget : (List.range w.length)[l1.length]'(by rw [hrange]; simp) = k₂ := by
          simp [hrange]
        simpa using hget
      have hb_in_l1 : b ∈ l1 := by
        have hget_L : ∀ L : List ℕ, List.range w.length = L → ∀ (hbL : b < L.length),
            L[b]'hbL = b := by
          rintro _ rfl _; exact List.getElem_range _
        have h1 : (l1 ++ k₂ :: l2)[b]'(by rw [← hrange]; simp [hb_w]) = b :=
          hget_L (l1 ++ k₂ :: l2) hrange (by rw [← hrange]; simp [hb_w])
        rw [List.getElem_append_left (by omega)] at h1
        rw [← h1]
        exact List.getElem_mem (by omega)
      have hnot_b := hnot1 b hb_in_l1
      rw [hb_true] at hnot_b
      exact Bool.noConfusion hnot_b
    -- Now `find?` finds `k₁ < k₂` with `w.getD k₁ 0 == w.getD k₂ 0`.
    have hex_k1 : ∃ k₁ < k₂, (w.getD k₁ 0 == w.getD k₂ 0) = true := by
      obtain ⟨x, hx_take, hxeq⟩ := List.any_eq_true.1 hk₂_any
      obtain ⟨k₁, hk₁_len, rfl⟩ := List.getElem_of_mem hx_take
      have hk₁_lt : k₁ < k₂ := by
        have : (w.take k₂).length = k₂ := by rw [List.length_take]; omega
        omega
      refine ⟨k₁, hk₁_lt, ?_⟩
      rw [List.getElem_take] at hxeq
      rw [List.getD_eq_getElem _ _ (by omega : k₁ < w.length)]
      exact hxeq
    cases hfk1 : (List.range k₂).find? (fun k₁ => w.getD k₁ 0 == w.getD k₂ 0) with
    | none =>
      exfalso
      obtain ⟨k₁, hk₁, htrue⟩ := hex_k1
      exact List.find?_eq_none.1 hfk1 k₁ (List.mem_range.2 hk₁) htrue
    | some k₁ =>
      dsimp only
      have hk₁_lt : k₁ < k₂ := List.mem_range.1 (List.mem_of_find?_eq_some hfk1)
      have heq_w : w[k₁]'(by omega) = w[k₂]'hk₂_lt := by
        have h0 := List.find?_some hfk1
        have h := beq_iff_eq.1 h0
        rw [List.getD_eq_getElem _ _ (by omega : k₁ < w.length),
          List.getD_eq_getElem _ _ hk₂_lt] at h
        exact h
      have hk₁_step : k₁ + 1 < k₂ := by
        by_contra hge
        have heq1 : k₁ + 1 = k₂ := by omega
        exact hstep k₁ (by omega) (by simpa [heq1] using heq_w)
      set cyc := (w.take k₂).drop k₁
      have hcyc_len : cyc.length = k₂ - k₁ := by
        simp only [cyc, List.length_drop, List.length_take]
        omega
      have hcyc_nd : cyc.Nodup := htake_nd.sublist (List.drop_sublist k₁ _)
      have hcyc_get : ∀ (r : ℕ) (hr : r < cyc.length),
          cyc[r]'hr = w[k₁ + r]'(by omega) := by
        intro r hr
        simp only [cyc, List.getElem_drop, List.getElem_take]
      refine ⟨by omega, hcyc_nd, fun x hx => hbd x (List.mem_of_mem_take (List.mem_of_mem_drop hx)),
        fun P hP e he => ?_⟩
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem he
      have hr_lt : r < cyc.length := by
        have hlen_zip : (cyc.zip (cyc.tail ++ [cyc.headD 0])).length = cyc.length := by
          rw [List.length_zip, List.length_append, List.length_tail, List.length_singleton]
          omega
        omega
      have htail_len : (cyc.tail ++ [cyc.headD 0]).length = cyc.length := by
        rw [List.length_append, List.length_tail, List.length_singleton]
        omega
      simp only [List.getElem_zip]
      rw [hcyc_get r hr_lt]
      by_cases hlast : r + 1 < cyc.length
      · have htail_get : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx + 1 < L.length),
            L.tail[idx]'(by rw [List.length_tail]; omega) = L[idx + 1]'hidx := by
          intro L; cases L <;> simp
        have h2 : (cyc.tail ++ [cyc.headD 0])[r]'(by omega) = cyc[r + 1]'hlast := by
          rw [List.getElem_append_left (by rw [List.length_tail]; omega)]
          exact htail_get cyc r hlast
        rw [h2, hcyc_get (r + 1) hlast]
        simpa only [Nat.add_assoc] using hP (k₁ + r) (by omega)
      · have hr_eq : r = cyc.length - 1 := by omega
        have h2 : (cyc.tail ++ [cyc.headD 0])[r]'(by omega) = cyc.headD 0 := by
          rw [List.getElem_append_right (by rw [List.length_tail]; omega)]
          simp
        have hhd_eq : cyc.headD 0 = w[k₁]'(by omega) := by
          cases hcyc : cyc with
          | nil => rw [hcyc] at hcyc_len; simp at hcyc_len; omega
          | cons a tl =>
            have h0 := hcyc_get 0 (by rw [hcyc]; simp)
            simpa [hcyc] using h0
        rw [h2, hhd_eq, heq_w]
        have hidx_eq : k₁ + r + 1 = k₂ := by omega
        simpa [hidx_eq] using hP (k₁ + r) (by omega)

private theorem rotateAlongCycleRaw_bundle_perm {n m : ℕ} (pa : List (Option ℕ))
    (hpa : IsValidPartialAlloc n m pa) (cyc : List ℕ) (hcyc_len : 2 ≤ cyc.length)
    (hcyc_nd : cyc.Nodup) (hcyc_bd : ∀ x ∈ cyc, x < n) :
    let pa' := rotateAlongCycleRaw cyc pa
    IsValidPartialAlloc n m pa' ∧
      (∀ g, (pa'.getD g none).isNone = (pa.getD g none).isNone) ∧
      ∃ σ : Fin n → Fin n, Function.Bijective σ ∧
        (∀ i : Fin n,
          (i.val ∈ cyc → (i.val, (σ i).val) ∈ cyc.zip (cyc.tail ++ [cyc.headD 0])) ∧
          (i.val ∉ cyc → σ i = i)) ∧
        ∀ (row : List ℕ) (i : Fin n),
          rawAllocVal row pa' i.val = rawAllocVal row pa (σ i).val ∧
          (∀ g < m, pa'.getD g none = some i.val ↔ pa.getD g none = some (σ i).val) := by
  set edges := cyc.zip (cyc.tail ++ [cyc.headD 0])
  have htail_len : (cyc.tail ++ [cyc.headD 0]).length = cyc.length := by
    rw [List.length_append, List.length_tail, List.length_singleton]; omega
  have hedges_len : edges.length = cyc.length := by
    rw [List.length_zip, htail_len, min_self]
  have hfst_eq : edges.map Prod.fst = cyc := by
    rw [List.map_fst_zip (le_of_eq htail_len.symm)]
  have hsnd_eq : edges.map Prod.snd = cyc.tail ++ [cyc.headD 0] := by
    rw [List.map_snd_zip (le_of_eq htail_len)]
  have hsnd_perm : (cyc.tail ++ [cyc.headD 0]).Perm cyc := by
    cases hcyc : cyc with
    | nil => rw [hcyc] at hcyc_len; simp at hcyc_len
    | cons a tl =>
      simp only [List.tail_cons, List.headD_cons]
      exact List.perm_append_singleton a tl
  have hsnd_nd : (edges.map Prod.snd).Nodup := by
    rw [hsnd_eq]
    exact hsnd_perm.nodup_iff.2 hcyc_nd
  have hfst_nd : (edges.map Prod.fst).Nodup := by
    rw [hfst_eq]; exact hcyc_nd
  have hedge_lt : ∀ e ∈ edges, e.1 < n ∧ e.2 < n := by
    intro e he
    have h1 : e.1 ∈ cyc := hfst_eq ▸ List.mem_map_of_mem he
    have h2 : e.2 ∈ cyc := hsnd_perm.mem_iff.1 (hsnd_eq ▸ List.mem_map_of_mem he)
    exact ⟨hcyc_bd _ h1, hcyc_bd _ h2⟩
  have hedge_inj1 : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁.1 = e₂.1 → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ h1
    obtain ⟨r₁, hr₁, rfl⟩ := List.getElem_of_mem he₁
    obtain ⟨r₂, hr₂, rfl⟩ := List.getElem_of_mem he₂
    have hinj := List.nodup_iff_injective_getElem.1 hfst_nd
    have hlen1 : (edges.map Prod.fst).length = edges.length := List.length_map ..
    have heq := hinj (a₁ := ⟨r₁, hlen1.symm ▸ hr₁⟩) (a₂ := ⟨r₂, hlen1.symm ▸ hr₂⟩) (by
      simpa only [List.getElem_map] using h1)
    have hr : r₁ = r₂ := congrArg Fin.val heq
    subst hr; rfl
  have hedge_inj2 : ∀ e₁ ∈ edges, ∀ e₂ ∈ edges, e₁.2 = e₂.2 → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ h2
    obtain ⟨r₁, hr₁, rfl⟩ := List.getElem_of_mem he₁
    obtain ⟨r₂, hr₂, rfl⟩ := List.getElem_of_mem he₂
    have hinj := List.nodup_iff_injective_getElem.1 hsnd_nd
    have hlen2 : (edges.map Prod.snd).length = edges.length := List.length_map ..
    have heq := hinj (a₁ := ⟨r₁, hlen2.symm ▸ hr₁⟩) (a₂ := ⟨r₂, hlen2.symm ▸ hr₂⟩) (by
      simpa only [List.getElem_map] using h2)
    have hr : r₁ = r₂ := congrArg Fin.val heq
    subst hr; rfl
  -- Define `σ : Fin n → Fin n` via `edges.find? (·.1 == i.val)`.
  let σ : Fin n → Fin n := fun i =>
    match h : edges.find? fun e => e.1 == i.val with
    | none => i
    | some e => ⟨e.2, (hedge_lt e (List.mem_of_find?_eq_some h)).2⟩
  have hσ_mem : ∀ i : Fin n, i.val ∈ cyc → (i.val, (σ i).val) ∈ edges := by
    intro i hi
    have hex : ∃ e ∈ edges, e.1 = i.val := by
      have : i.val ∈ edges.map Prod.fst := hfst_eq.symm ▸ hi
      obtain ⟨e, he, he1⟩ := List.mem_map.1 this
      exact ⟨e, he, he1⟩
    dsimp only [σ]
    split
    · rename_i hnone
      obtain ⟨e, he, he1⟩ := hex
      exact absurd (beq_iff_eq.2 he1) (List.find?_eq_none.1 hnone e he)
    · rename_i e hsome
      have heM := List.mem_of_find?_eq_some hsome
      have hs0 := List.find?_some hsome
      have he1 : e.1 = i.val := beq_iff_eq.1 hs0
      rcases e with ⟨a, b⟩
      dsimp only at he1 ⊢
      subst he1
      exact heM
  have hσ_not_mem : ∀ i : Fin n, i.val ∉ cyc → σ i = i := by
    intro i hi
    dsimp only [σ]
    split
    · rfl
    · rename_i e hsome
      have hs0 := List.find?_some hsome
      have he1 : e.1 = i.val := beq_iff_eq.1 hs0
      have hmem : e.1 ∈ cyc := hfst_eq ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some hsome)
      exact absurd (he1 ▸ hmem) hi
  have hσ_inj : Function.Injective σ := by
    intro i j hij
    by_cases hi : i.val ∈ cyc <;> by_cases hj : j.val ∈ cyc
    · have hei := hσ_mem i hi
      have hej := hσ_mem j hj
      have h := hedge_inj2 _ hei _ hej (congrArg Fin.val hij)
      exact Fin.ext (congrArg Prod.fst h)
    · exfalso
      rw [hσ_not_mem j hj] at hij
      have hei := hσ_mem i hi
      have hj_in : j.val ∈ cyc :=
        hsnd_perm.mem_iff.1 (hsnd_eq ▸ List.mem_map.2 ⟨_, hei, congrArg Fin.val hij⟩)
      exact hj hj_in
    · exfalso
      rw [hσ_not_mem i hi] at hij
      have hej := hσ_mem j hj
      have hi_in : i.val ∈ cyc :=
        hsnd_perm.mem_iff.1 (hsnd_eq ▸ List.mem_map.2 ⟨_, hej, congrArg Fin.val hij.symm⟩)
      exact hi hi_in
    · rw [hσ_not_mem i hi, hσ_not_mem j hj] at hij
      exact hij
  have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.1 hσ_inj
  -- Characterize the elementwise map `rotOpt`.
  let rotOpt : Option ℕ → Option ℕ := fun o =>
    match o with
    | none => none
    | some b =>
      match edges.find? fun e => e.2 == b with
      | none => some b
      | some e => some e.1
  have hrot_eq : ∀ (b : ℕ) (hb : b < n) (i : Fin n),
      rotOpt (some b) = some i.val ↔ b = (σ i).val := by
    intro b hb i
    dsimp only [rotOpt]
    cases hf : edges.find? (fun e => e.2 == b) with
    | none =>
      have hb_not : b ∉ cyc := by
        intro hbc
        have hb_snd : b ∈ edges.map Prod.snd := hsnd_eq.symm ▸ hsnd_perm.mem_iff.2 hbc
        obtain ⟨e, he, he2⟩ := List.mem_map.1 hb_snd
        exact List.find?_eq_none.1 hf e he (beq_iff_eq.2 he2)
      simp only [Option.some.injEq]
      constructor
      · intro hbi
        have hi_not : i.val ∉ cyc := hbi ▸ hb_not
        rw [hσ_not_mem i hi_not]
        exact hbi
      · intro hbi
        by_cases hi : i.val ∈ cyc
        · exfalso
          have hei := hσ_mem i hi
          have hmem : (σ i).val ∈ cyc :=
            hsnd_perm.mem_iff.1 (hsnd_eq ▸ List.mem_map.2 ⟨_, hei, rfl⟩)
          exact hb_not (hbi ▸ hmem)
        · rw [hσ_not_mem i hi] at hbi
          exact hbi
    | some e =>
      have heM := List.mem_of_find?_eq_some hf
      have hf0 := List.find?_some hf
      have he2 : e.2 = b := beq_iff_eq.1 hf0
      simp only [Option.some.injEq]
      constructor
      · intro he1
        have hi_in : i.val ∈ cyc := he1 ▸ (hfst_eq ▸ List.mem_map_of_mem heM)
        have hei := hσ_mem i hi_in
        have heq := hedge_inj1 _ heM _ hei he1
        have := congrArg Prod.snd heq
        omega
      · intro hbi
        have hbi_in : b ∈ cyc := he2 ▸ (hsnd_perm.mem_iff.1 (hsnd_eq ▸ List.mem_map_of_mem heM))
        by_cases hi : i.val ∈ cyc
        · have hei := hσ_mem i hi
          have heq := hedge_inj2 _ heM _ hei (he2.trans hbi)
          exact congrArg Prod.fst heq
        · rw [hσ_not_mem i hi] at hbi
          exact absurd (hbi ▸ hbi_in) hi
  refine ⟨?_, ?_, σ, hσ_bij, fun i => ⟨hσ_mem i, hσ_not_mem i⟩, fun row i => ?_⟩
  · -- Validity
    refine ⟨by simp [rotateAlongCycleRaw, hpa.1], fun o' ho' a heq => ?_⟩
    subst heq
    obtain ⟨o, ho, hmap⟩ := List.mem_map.1 ho'
    cases o with
    | none => cases hmap
    | some b =>
      dsimp only at hmap
      cases hf : (cyc.zip (cyc.tail ++ [cyc.headD 0])).find? (fun e => e.2 == b) with
      | none =>
        rw [hf] at hmap
        injection hmap with hba
        subst hba
        exact hpa.2 (some b) ho b rfl
      | some e =>
        rw [hf] at hmap
        injection hmap with hea
        subst hea
        exact (hedge_lt e (List.mem_of_find?_eq_some hf)).1
  · -- `isNone` preserved
    intro g
    by_cases hg : g < pa.length
    · have hg' : g < (rotateAlongCycleRaw cyc pa).length := by
        simpa [rotateAlongCycleRaw] using hg
      rw [List.getD_eq_getElem _ _ hg', List.getD_eq_getElem _ _ hg]
      simp only [rotateAlongCycleRaw, List.getElem_map]
      cases pa[g]'hg with
      | none => rfl
      | some b =>
        dsimp only
        cases (cyc.zip (cyc.tail ++ [cyc.headD 0])).find? (fun e => e.2 == b) <;> rfl
    · have hg' : ¬ g < (rotateAlongCycleRaw cyc pa).length := by
        simpa [rotateAlongCycleRaw] using hg
      rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hg'),
        List.getD_eq_default _ _ (Nat.le_of_not_lt hg)]
  · -- Bundle value and elementwise membership
    have hgen_val : ∀ (r : List ℕ) (p : List (Option ℕ)),
        (∀ b, some b ∈ p → b < n) →
        rawAllocVal r (p.map rotOpt) i.val = rawAllocVal r p (σ i).val := by
      intro r; induction r with
      | nil => intro p _; simp [rawAllocVal_nil]
      | cons w r ih =>
        intro p hp
        cases p with
        | nil => simp [rawAllocVal_nil_right]
        | cons o p =>
          rw [List.map_cons, rawAllocVal_cons, rawAllocVal_cons]
          have htail := ih p fun b hb => hp b (List.mem_cons_of_mem _ hb)
          rw [htail]
          cases o with
          | none =>
            have hne1 : (rotOpt none == some i.val) = false := rfl
            have hne2 : ((none : Option ℕ) == some (σ i).val) = false := rfl
            simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte]
          | some b =>
            have hb : b < n := hp b (List.mem_cons_self ..)
            have hiff := hrot_eq b hb i
            rcases eq_or_ne (rotOpt (some b)) (some i.val) with h1 | h1
            · have h2 : b = (σ i).val := hiff.1 h1
              rw [h1, h2]
              simp only [beq_self_eq_true, ↓reduceIte]
            · have h2 : b ≠ (σ i).val := fun h => h1 (hiff.2 h)
              have hne1 : (rotOpt (some b) == some i.val) = false := beq_false_of_ne h1
              have hne2 : (some b == some (σ i).val) = false :=
                beq_false_of_ne fun h => h2 (Option.some.inj h)
              rw [hne1, hne2]
    refine ⟨hgen_val row pa fun b hb => hpa.2 (some b) hb b rfl, fun g hg => ?_⟩
    have hg_pa : g < pa.length := hpa.1.symm ▸ hg
    have hg_pa' : g < (rotateAlongCycleRaw cyc pa).length := by
      simpa [rotateAlongCycleRaw] using hg_pa
    rw [List.getD_eq_getElem _ _ hg_pa', List.getD_eq_getElem _ _ hg_pa]
    simp only [rotateAlongCycleRaw, List.getElem_map]
    cases ho : pa[g]'hg_pa with
    | none => simp
    | some b =>
      have hb : b < n := hpa.2 (some b) (ho ▸ List.getElem_mem hg_pa) b rfl
      simpa only [Option.some.injEq] using hrot_eq b hb i

private def unassignedCountRaw (pa : List (Option ℕ)) : ℕ :=
  (pa.filter Option.isNone).length

private def envyEdgesFinset {n : ℕ} (V : RawInstance) (pa : List (Option ℕ)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => enviesRaw V pa p.1.val p.2.val = true

private theorem envyCycleStepRaw_spec {n m : ℕ} (hn : 0 < n) (V : RawInstance)
    (hV : IsValidInstance n m V) (pa : List (Option ℕ)) (hpa : IsValidPartialAlloc n m pa)
    {α : ℝ} (hα : α ≤ 1)
    (hef1 : IsApproxEF1 (toAdditiveValuation V hV) α (toBundleAllocation pa hpa)) :
    let pa' := envyCycleStepRaw V pa
    ∃ hpa' : IsValidPartialAlloc n m pa',
      IsApproxEF1 (toAdditiveValuation V hV) α (toBundleAllocation pa' hpa') ∧
      (∀ i < n, rawAllocVal (V.getD i []) pa i ≤ rawAllocVal (V.getD i []) pa' i) ∧
      ((unassignedCountRaw pa = 0 ∧ pa' = pa) ∨
        unassignedCountRaw pa' * (n * n + 1) + (envyEdgesFinset (n := n) V pa').card <
          unassignedCountRaw pa * (n * n + 1) + (envyEdgesFinset (n := n) V pa).card) := by
  let W := toAdditiveValuation V hV
  have hW_eq : ∀ (p : List (Option ℕ)) (hp : IsValidPartialAlloc n m p) (i j : Fin n),
      W.bundleVal i ((toBundleAllocation p hp).bundle j) =
        (rawAllocVal (V.getD i.val []) p j.val : ℝ) := fun p hp i j =>
    bundleVal_toBundleAllocation_eq_rawAllocVal V hV p hp i j
  have hcard_le : ∀ p : List (Option ℕ), (envyEdgesFinset (n := n) V p).card ≤ n * n := fun p => by
    calc
      (envyEdgesFinset (n := n) V p).card ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
        Finset.card_le_univ _
      _ = n * n := by simp [Fintype.card_fin]
  unfold envyCycleStepRaw
  cases hfg : (List.range pa.length).find? (fun g => (pa.getD g none).isNone) with
  | none =>
    have hu0 : unassignedCountRaw pa = 0 := by
      unfold unassignedCountRaw
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro o ho
      obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem ho
      have hnone := List.find?_eq_none.1 hfg g (List.mem_range.2 hg)
      rw [List.getD_eq_getElem _ _ hg] at hnone
      exact hnone
    exact ⟨hpa, hef1, fun _ _ => le_rfl, Or.inl ⟨hu0, rfl⟩⟩
  | some g =>
    dsimp only
    have hg_lt : g < pa.length := List.mem_range.1 (List.mem_of_find?_eq_some hfg)
    have hg_none : (pa.getD g none).isNone = true := by
      have h := List.find?_some hfg; exact h
    have hg_eq_none : pa[g]'hg_lt = none := by
      rw [List.getD_eq_getElem _ _ hg_lt] at hg_none
      cases h : pa[g]'hg_lt with
      | none => rfl
      | some _ => rw [h] at hg_none; simp at hg_none
    have hg_m : g < m := hpa.1 ▸ hg_lt
    cases hfs : (List.range V.length).find? (fun s => isEnvySourceRaw V pa s) with
    | some s =>
      dsimp only
      have hs_lt : s < n := by
        have h1 := List.mem_range.1 (List.mem_of_find?_eq_some hfs)
        have h2 := hV.1
        omega
      have hs_src : isEnvySourceRaw V pa s = true := by
        have h := List.find?_some hfs; exact h
      set pa' := (List.range pa.length).map fun idx => if idx == g then some s else pa.getD idx none
      have hpa'_len : pa'.length = m := by simp [pa', hpa.1]
      have hpa'_len_pa : pa'.length = pa.length := by simp [pa']
      have hpa'_get : ∀ (idx : ℕ) (hidx : idx < pa'.length),
          pa'[idx]'hidx = if idx = g then some s else pa[idx]'(by omega) := by
        intro idx hidx
        simp only [pa', List.getElem_map, List.getElem_range]
        by_cases h : idx = g
        · subst h; simp
        · rw [List.getD_eq_getElem _ _ (by omega : idx < pa.length)]
          simp [h, beq_false_of_ne h]
      have hpa' : IsValidPartialAlloc n m pa' := by
        refine ⟨hpa'_len, fun o' ho' a heq => ?_⟩
        subst heq
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ho'
        rw [hpa'_get idx hidx] at hget
        by_cases h : idx = g
        · simp only [h, ↓reduceIte, Option.some.injEq] at hget
          subst hget; exact hs_lt
        · simp only [h, ↓reduceIte] at hget
          exact hpa.2 (some a) (hget ▸ List.getElem_mem _) a rfl
      -- Bundle relations between `pa'` and `pa`.
      have hbundle_ne : ∀ j : Fin n, j.val ≠ s →
          (toBundleAllocation pa' hpa').bundle j = (toBundleAllocation pa hpa).bundle j := by
        intro j hjs
        ext x
        rw [mem_toBundleAllocation, mem_toBundleAllocation]
        have hx1 : x.val < pa'.length := hpa'_len.symm ▸ x.isLt
        have hx2 : x.val < pa.length := hpa.1.symm ▸ x.isLt
        rw [List.getD_eq_getElem _ _ hx1, List.getD_eq_getElem _ _ hx2, hpa'_get x.val hx1]
        by_cases hxg : x.val = g
        · subst hxg
          simp [hg_eq_none, hjs.symm]
        · simp [hxg]
      have hbundle_s : (toBundleAllocation pa' hpa').bundle ⟨s, hs_lt⟩ =
          insert ⟨g, hg_m⟩ ((toBundleAllocation pa hpa).bundle ⟨s, hs_lt⟩) := by
        ext x
        rw [mem_toBundleAllocation, Finset.mem_insert, mem_toBundleAllocation, Fin.ext_iff]
        have hx1 : x.val < pa'.length := hpa'_len.symm ▸ x.isLt
        have hx2 : x.val < pa.length := hpa.1.symm ▸ x.isLt
        rw [List.getD_eq_getElem _ _ hx1, List.getD_eq_getElem _ _ hx2, hpa'_get x.val hx1]
        by_cases hxg : x.val = g
        · simp [hxg]
        · simp [hxg]
      have hg_not_in_s : (⟨g, hg_m⟩ : Fin m) ∉ (toBundleAllocation pa hpa).bundle ⟨s, hs_lt⟩ := by
        rw [mem_toBundleAllocation, List.getD_eq_getElem _ _ hg_lt, hg_eq_none]
        simp
      have hval_mono : ∀ i < n,
          rawAllocVal (V.getD i []) pa i ≤ rawAllocVal (V.getD i []) pa' i := by
        intro i hi
        have hreal : (rawAllocVal (V.getD i []) pa i : ℝ) ≤
            (rawAllocVal (V.getD i []) pa' i : ℝ) := by
          rw [← hW_eq pa hpa ⟨i, hi⟩ ⟨i, hi⟩, ← hW_eq pa' hpa' ⟨i, hi⟩ ⟨i, hi⟩]
          by_cases his : i = s
          · subst his
            rw [hbundle_s]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert _ _)
              fun _ _ _ => W.weight_nonneg _ _
          · rw [hbundle_ne ⟨i, hi⟩ his]
        exact_mod_cast hreal
      have hef1' : IsApproxEF1 W α (toBundleAllocation pa' hpa') := by
        rw [isApproxEF1_iff]
        intro i j
        have hmono_i : W.bundleVal i ((toBundleAllocation pa hpa).bundle i) ≤
            W.bundleVal i ((toBundleAllocation pa' hpa').bundle i) := by
          rw [hW_eq pa hpa i i, hW_eq pa' hpa' i i]
          exact_mod_cast hval_mono i.val i.isLt
        by_cases hjs : j.val = s
        · have hj_eq : j = ⟨s, hs_lt⟩ := Fin.ext hjs
          subst hj_eq
          right
          refine ⟨⟨g, hg_m⟩, by rw [hbundle_s]; exact Finset.mem_insert_self .., ?_⟩
          have herase : ((toBundleAllocation pa' hpa').bundle ⟨s, hs_lt⟩).erase ⟨g, hg_m⟩ =
              (toBundleAllocation pa hpa).bundle ⟨s, hs_lt⟩ := by
            rw [hbundle_s, Finset.erase_insert hg_not_in_s]
          rw [← Finset.erase_eq, herase]
          -- Since `s` is an envy source, `W.bundleVal i X_s ≤ W.bundleVal i X_i`.
          have hsrc_i : rawAllocVal (V.getD i.val []) pa s ≤
            rawAllocVal (V.getD i.val []) pa i.val := by
            have hall := List.all_eq_true.1 hs_src i.val (List.mem_range.2 (hV.1.symm ▸ i.isLt))
            simp only [enviesRaw, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hall
            exact hall
          have hle_i : W.bundleVal i ((toBundleAllocation pa hpa).bundle ⟨s, hs_lt⟩) ≤
              W.bundleVal i ((toBundleAllocation pa hpa).bundle i) := by
            rw [hW_eq pa hpa i ⟨s, hs_lt⟩, hW_eq pa hpa i i]
            exact_mod_cast hsrc_i
          have hnn := W.bundleVal_nonneg i ((toBundleAllocation pa hpa).bundle ⟨s, hs_lt⟩)
          have hαle : α * W.bundleVal i ((toBundleAllocation pa hpa).bundle ⟨s, hs_lt⟩) ≤
              1 * W.bundleVal i ((toBundleAllocation pa hpa).bundle ⟨s, hs_lt⟩) :=
            mul_le_mul_of_nonneg_right hα hnn
          linarith
        · rw [hbundle_ne j hjs]
          rcases (isApproxEF1_iff W α _).1 hef1 i j with hemp | ⟨x, hx, hbound⟩
          · exact Or.inl (hemp.trans hmono_i)
          · exact Or.inr ⟨x, hx, hbound.trans hmono_i⟩
      have hunass_dec : unassignedCountRaw pa' + 1 = unassignedCountRaw pa := by
        have hcount : ∀ (k : ℕ) (hk : k ≤ pa.length),
            (((List.range k).map fun idx =>
              if idx == g then some s else pa.getD idx none).filter Option.isNone).length +
              (if g < k then 1 else 0) =
            ((pa.take k).filter Option.isNone).length := by
          intro k; induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            rw [List.range_succ, List.map_append, List.filter_append, List.length_append,
              List.map_singleton, List.take_succ_eq_append_getElem (by omega : k < pa.length),
              List.filter_append, List.length_append]
            have ih' := ih (by omega)
            by_cases hkg : k = g
            · subst hkg
              simp only [beq_self_eq_true, ↓reduceIte, List.filter_cons, Option.isNone_some,
                Bool.false_eq_true, List.filter_nil, List.length_nil, Nat.add_zero, hg_eq_none,
                Option.isNone_none, List.length_cons]
              have h1 : ¬ k < k := Nat.lt_irrefl k
              have h2 : k < k + 1 := Nat.lt_succ_self k
              simp only [h1, h2, ↓reduceIte, Nat.add_zero] at ih' ⊢
              omega
            · have hne : (k == g) = false := beq_false_of_ne hkg
              have hiff : (g < k + 1) ↔ (g < k) := by omega
              simp only [hne, Bool.false_eq_true, ↓reduceIte,
                List.getD_eq_getElem _ _ (by omega : k < pa.length), hiff]
              cases hpk : pa[k]'(by omega) with
              | none =>
                simp only [List.filter_cons, Option.isNone_none, ↓reduceIte, List.filter_nil,
                  List.length_cons, List.length_nil]
                omega
              | some a =>
                simp only [List.filter_cons, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
                  List.filter_nil, List.length_nil]
                omega
        have h1 := hcount pa.length le_rfl
        simp only [hg_lt, ↓reduceIte, List.take_length] at h1
        exact h1
      refine ⟨hpa', hef1', hval_mono, Or.inr ?_⟩
      have hc1 := hcard_le pa'
      have : (unassignedCountRaw pa' + 1) * (n * n + 1) =
          unassignedCountRaw pa' * (n * n + 1) + (n * n + 1) := by ring
      rw [← hunass_dec, this]
      omega
    | none =>
      dsimp only
      have hnosrc : ∀ j < n, ∃ i < n, enviesRaw V pa i j = true := by
        intro j hj
        have hfalse : isEnvySourceRaw V pa j = false := by
          cases hb : isEnvySourceRaw V pa j with
          | false => rfl
          | true => exact absurd hb (List.find?_eq_none.1 hfs j (List.mem_range.2 (hV.1.symm ▸ hj)))
        have hnot_all : ¬ ((List.range V.length).all fun i => !enviesRaw V pa i j) = true := by
          rw [← isEnvySourceRaw, hfalse]; simp
        rw [List.all_eq_true] at hnot_all
        push Not at hnot_all
        obtain ⟨i, hi, hne⟩ := hnot_all
        have hilt : i < n := by
          have h1 := List.mem_range.1 hi
          have h2 := hV.1
          omega
        refine ⟨i, hilt, ?_⟩
        cases he : enviesRaw V pa i j with
        | true => rfl
        | false => rw [he] at hne; simp at hne
      obtain ⟨hw_len, hw_bd, hw_env⟩ := envyWalkRaw_spec hn V hV pa hnosrc
      set w := envyWalkRaw V pa
      have hw_ne : ∀ (k : ℕ) (hk : k + 1 < w.length), w[k]'(by omega) ≠ w[k + 1]'hk := by
        intro k hk heq
        have hlt := of_decide_eq_true (hw_env k hk)
        rw [heq] at hlt
        exact Nat.lt_irrefl _ hlt
      obtain ⟨hcyc_len, hcyc_nd, hcyc_bd, hcyc_edges⟩ :=
        extractCycleRaw_spec w hw_len hw_bd hw_ne
      set cyc := extractCycleRaw w
      have hcyc_env : ∀ e ∈ cyc.zip (cyc.tail ++ [cyc.headD 0]), enviesRaw V pa e.1 e.2 = true :=
        hcyc_edges (fun a b => enviesRaw V pa a b = true) hw_env
      obtain ⟨hpa', hisNone, σ, hσ_bij, hσ_prop, hσ_val⟩ :=
        rotateAlongCycleRaw_bundle_perm pa hpa cyc hcyc_len hcyc_nd hcyc_bd
      set pa' := rotateAlongCycleRaw cyc pa
      have hbundle_σ : ∀ j : Fin n,
          (toBundleAllocation pa' hpa').bundle j = (toBundleAllocation pa hpa).bundle (σ j) := by
        intro j
        ext x
        rw [mem_toBundleAllocation, mem_toBundleAllocation]
        exact (hσ_val [] j).2 x.val x.isLt
      have hval_mono : ∀ i < n,
          rawAllocVal (V.getD i []) pa i ≤ rawAllocVal (V.getD i []) pa' i := by
        intro i hi
        rw [(hσ_val (V.getD i []) ⟨i, hi⟩).1]
        by_cases him : i ∈ cyc
        · have he := hcyc_env _ ((hσ_prop ⟨i, hi⟩).1 him)
          unfold enviesRaw at he
          dsimp only at he
          have hlt := of_decide_eq_true he
          omega
        · rw [(hσ_prop ⟨i, hi⟩).2 him]
      have hef1' : IsApproxEF1 W α (toBundleAllocation pa' hpa') := by
        rw [isApproxEF1_iff]
        intro i j
        have hmono_i : W.bundleVal i ((toBundleAllocation pa hpa).bundle i) ≤
            W.bundleVal i ((toBundleAllocation pa' hpa').bundle i) := by
          rw [hW_eq pa hpa i i, hW_eq pa' hpa' i i]
          exact_mod_cast hval_mono i.val i.isLt
        rw [hbundle_σ j]
        rcases (isApproxEF1_iff W α _).1 hef1 i (σ j) with hemp | ⟨x, hx, hbound⟩
        · exact Or.inl (hemp.trans hmono_i)
        · exact Or.inr ⟨x, hx, hbound.trans hmono_i⟩
      have hunass_eq : unassignedCountRaw pa' = unassignedCountRaw pa := by
        have hgen : ∀ (k : ℕ) (hk : k ≤ pa.length),
            ((pa'.take k).filter Option.isNone).length =
              ((pa.take k).filter Option.isNone).length := by
          intro k; induction k with
          | zero => intro _; simp
          | succ k ih =>
            intro hk
            have hk' : k < pa'.length := by rw [hpa'.1, ← hpa.1]; omega
            rw [List.take_succ_eq_append_getElem hk', List.take_succ_eq_append_getElem (by omega),
              List.filter_append, List.filter_append, List.length_append, List.length_append,
              ih (by omega)]
            have hsame := hisNone k
            rw [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ (by omega)] at hsame
            simp only [List.filter_cons, hsame, List.filter_nil]
            split_ifs <;> simp
        have h1 := hgen pa.length le_rfl
        have hlen_eq : pa'.length = pa.length := by rw [hpa'.1, hpa.1]
        unfold unassignedCountRaw
        rw [List.take_length, ← hlen_eq, List.take_length] at h1
        exact h1
      -- Envy edge count strictly decreases via injective map `(i, j) ↦ (i, σ j)`.
      have henvy_dec : (envyEdgesFinset (n := n) V pa').card <
          (envyEdgesFinset (n := n) V pa).card := by
        have hcyc_ne : cyc ≠ [] := by intro h; rw [h] at hcyc_len; simp at hcyc_len
        obtain ⟨c₀, hc₀_mem⟩ : ∃ c₀, c₀ ∈ cyc := List.exists_mem_of_ne_nil cyc hcyc_ne
        have hc₀_lt : c₀ < n := hcyc_bd c₀ hc₀_mem
        let c₀F : Fin n := ⟨c₀, hc₀_lt⟩
        have hc₀_edge : (c₀F, σ c₀F) ∈ envyEdgesFinset (n := n) V pa := by
          simp only [envyEdgesFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hcyc_env _ ((hσ_prop c₀F).1 hc₀_mem)
        let f : Fin n × Fin n → Fin n × Fin n := fun p => (p.1, σ p.2)
        have hf_inj : Function.Injective f := by
          intro p q hpq
          have h1 : p.1 = q.1 := by simpa [f] using congrArg Prod.fst hpq
          have h2 : σ p.2 = σ q.2 := by simpa [f] using congrArg Prod.snd hpq
          exact Prod.ext h1 (hσ_bij.1 h2)
        have hsub : (envyEdgesFinset (n := n) V pa').image f ⊆
            (envyEdgesFinset (n := n) V pa).erase (c₀F, σ c₀F) := by
          intro q hq
          obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.1 hq
          simp only [envyEdgesFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hij
          rw [Finset.mem_erase]
          refine ⟨?_, ?_⟩
          · intro heq
            have hi_eq : i = c₀F := congrArg Prod.fst heq
            have hj_eq : j = c₀F := hσ_bij.1 (congrArg Prod.snd heq)
            subst hi_eq hj_eq
            have hlt := of_decide_eq_true hij
            exact Nat.lt_irrefl _ hlt
          · simp only [envyEdgesFinset, Finset.mem_filter, Finset.mem_univ, true_and, enviesRaw,
              decide_eq_true_eq, f]
            have hlt := of_decide_eq_true hij
            have hmono := hval_mono i.val i.isLt
            have hvalj := (hσ_val (V.getD i.val []) j).1
            rw [hvalj] at hlt
            omega
        have h1 : (envyEdgesFinset (n := n) V pa').card ≤
            ((envyEdgesFinset (n := n) V pa).erase (c₀F, σ c₀F)).card := by
          rw [← Finset.card_image_of_injective _ hf_inj]
          exact Finset.card_le_card hsub
        have h2 := Finset.card_erase_lt_of_mem hc₀_edge
        omega
      refine ⟨hpa', hef1', hval_mono, Or.inr ?_⟩
      rw [hunass_eq]
      omega

/-- **Correctness of `envyCycleEliminationRaw`** (Algorithm 3 & Lemma `lem:envy-cycle`):
given any valid `α`-`EF1` partial allocation `pa` (`α ≤ 1`) of `m` goods to `n > 0` agents,
`envyCycleEliminationRaw V pa` returns a valid **complete** `α`-`EF1` allocation in which every
agent's valuation is at least its valuation in `pa`. -/
theorem envyCycleEliminationRaw_spec {n m : ℕ} (hn : 0 < n) (V : RawInstance)
    (hV : IsValidInstance n m V) (pa : List (Option ℕ)) (hpa : IsValidPartialAlloc n m pa)
    {α : ℝ} (hα : α ≤ 1)
    (hef1 : IsApproxEF1 (toAdditiveValuation V hV) α (toBundleAllocation pa hpa)) :
    let pa' := envyCycleEliminationRaw V pa
    ∃ hpa' : IsValidPartialAlloc n m pa',
      (toBundleAllocation pa' hpa').IsComplete ∧
      IsApproxEF1 (toAdditiveValuation V hV) α (toBundleAllocation pa' hpa') ∧
      (∀ i < n, rawAllocVal (V.getD i []) pa i ≤ rawAllocVal (V.getD i []) pa' i) := by
  let Φ : List (Option ℕ) → ℕ := fun p =>
    unassignedCountRaw p * (n * n + 1) + (envyEdgesFinset (n := n) V p).card
  have hiter : ∀ t : ℕ,
      let p := (envyCycleStepRaw V)^[t] pa
      ∃ hp : IsValidPartialAlloc n m p,
        IsApproxEF1 (toAdditiveValuation V hV) α (toBundleAllocation p hp) ∧
        (∀ i < n, rawAllocVal (V.getD i []) pa i ≤ rawAllocVal (V.getD i []) p i) ∧
        (unassignedCountRaw p = 0 ∨ Φ p + t ≤ Φ pa) := by
    intro t; induction t with
    | zero => exact ⟨hpa, hef1, fun _ _ => le_rfl, Or.inr (by simp)⟩
    | succ t ih =>
      obtain ⟨hp, hp_ef1, hp_mono, hp_pot⟩ := ih
      set p := (envyCycleStepRaw V)^[t] pa
      obtain ⟨hp', hp'_ef1, hp'_mono, hp'_step⟩ := envyCycleStepRaw_spec hn V hV p hp hα hp_ef1
      have hsucc : (envyCycleStepRaw V)^[t + 1] pa = envyCycleStepRaw V p :=
        Function.iterate_succ_apply' ..
      rw [hsucc]
      refine ⟨hp', hp'_ef1, fun i hi => (hp_mono i hi).trans (hp'_mono i hi), ?_⟩
      rcases hp'_step with ⟨hu0, heq⟩ | hdec
      · exact Or.inl (heq.symm ▸ hu0)
      · rcases hp_pot with hu0 | hle
        · exfalso
          -- If `unassignedCountRaw p = 0`, `find?` returns `none`, contradicting `hdec`?
          -- Actually even simpler: `Φ p < n^2 + 1` isn't needed; `unassignedCountRaw p = 0` means
          -- `envyCycleStepRaw V p = p`, so `Φ (envyCycleStepRaw V p) = Φ p`, contradicting `hdec`!
          have hfp : envyCycleStepRaw V p = p := by
            unfold envyCycleStepRaw
            cases hfg : (List.range p.length).find? (fun g => (p.getD g none).isNone) with
            | none => rfl
            | some g =>
              exfalso
              have hg_lt := List.mem_range.1 (List.mem_of_find?_eq_some hfg)
              have hg_none := List.find?_some hfg
              rw [List.getD_eq_getElem _ _ hg_lt] at hg_none
              have hmem : p[g]'hg_lt ∈ p.filter Option.isNone :=
                List.mem_filter.2 ⟨List.getElem_mem hg_lt, hg_none⟩
              have hpos : 0 < unassignedCountRaw p := List.length_pos_of_mem hmem
              omega
          rw [hfp] at hdec
          exact Nat.lt_irrefl _ hdec
        · exact Or.inr (by dsimp only [Φ] at hle ⊢; omega)
  have hΦ_bd : Φ pa < (m + 1) * (n * n + 1) := by
    have hu_le : unassignedCountRaw pa ≤ m := by
      unfold unassignedCountRaw
      exact (List.length_filter_le ..).trans (le_of_eq hpa.1)
    have hc_le : (envyEdgesFinset (n := n) V pa).card ≤ n * n := by
      calc
        (envyEdgesFinset (n := n) V pa).card ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
          Finset.card_le_univ _
        _ = n * n := by simp [Fintype.card_fin]
    have hmul : unassignedCountRaw pa * (n * n + 1) ≤ m * (n * n + 1) :=
      Nat.mul_le_mul_right _ hu_le
    dsimp only [Φ]
    have : (m + 1) * (n * n + 1) = m * (n * n + 1) + (n * n + 1) := by ring
    omega
  obtain ⟨hpa', hpa'_ef1, hpa'_mono, hpa'_term⟩ := hiter ((m + 1) * (n * n + 1))
  have hsteps_eq : (pa.length + 1) * (V.length * V.length + 1) = (m + 1) * (n * n + 1) := by
    rw [hpa.1, hV.1]
  have hpa'_eq : envyCycleEliminationRaw V pa =
      (envyCycleStepRaw V)^[(m + 1) * (n * n + 1)] pa := by
    unfold envyCycleEliminationRaw; rw [hsteps_eq]
  have hu0 : unassignedCountRaw ((envyCycleStepRaw V)^[(m + 1) * (n * n + 1)] pa) = 0 := by
    rcases hpa'_term with h | h
    · exact h
    · omega
  refine ⟨hpa'_eq.symm ▸ hpa', ?_, ?_, ?_⟩
  · -- Completeness: every good `g < m` is assigned to some agent `i < n`.
    intro g
    have hg_len : g.val < ((envyCycleStepRaw V)^[(m + 1) * (n * n + 1)] pa).length :=
      hpa'.1.symm ▸ g.isLt
    cases ho : ((envyCycleStepRaw V)^[(m + 1) * (n * n + 1)] pa)[g.val]'hg_len with
    | none =>
      exfalso
      have hmem : none ∈ ((envyCycleStepRaw V)^[(m + 1) * (n * n + 1)] pa).filter Option.isNone :=
        List.mem_filter.2 ⟨ho ▸ List.getElem_mem hg_len, rfl⟩
      have hpos : 0 < unassignedCountRaw ((envyCycleStepRaw V)^[(m + 1) * (n * n + 1)] pa) :=
        List.length_pos_of_mem hmem
      omega
    | some i =>
      have hi_lt : i < n := hpa'.2 (some i) (ho ▸ List.getElem_mem hg_len) i rfl
      refine ⟨⟨i, hi_lt⟩, ?_⟩
      rw [mem_toBundleAllocation, hpa'_eq, List.getD_eq_getElem _ _ hg_len, ho]
  · have halloc_eq : toBundleAllocation (envyCycleEliminationRaw V pa) (hpa'_eq.symm ▸ hpa') =
        toBundleAllocation ((envyCycleStepRaw V)^[(m + 1) * (n * n + 1)] pa) hpa' := by
      ext i g
      rw [mem_toBundleAllocation, mem_toBundleAllocation, hpa'_eq]
    rw [halloc_eq]
    exact hpa'_ef1
  · intro i hi
    rw [hpa'_eq]
    exact hpa'_mono i hi

end EnvyCyclePolyTime

end Papers.arxiv_2409_01963
