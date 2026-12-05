module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Improved FPT Approximation for Non-metric TSP", arXiv:2407.08392,
   https://arxiv.org/abs/2407.08392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08392.ShortCutStep1
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithm 2 (`ShortCut`), Lemma `lemma_bad`, and the Metric Christofides Base Case
(`arXiv:2407.08392`, Section 3.2)

Completes Algorithm 2 (`shortCut`) and Lemma `lemma_bad` on top of `ShortCutStep1` (`Step 1`) and
`EulerLinear` (`Step 2`), together with the metric Christofides base case (`metricChristofides`)
for `V^b = ∅`:

* **Lemma `lemma_bad` (`exists_adj_good_of_two_bad_occurrences`)**: for any two distinct
  occurrences of a bad vertex `b ∈ V^b` in `T^H`, at least one of the two occurrences is adjacent
  in `T^H` to a good vertex `g ∈ V^g`.
* **Step 3 (`shortcutBadVertices`)**: removes duplicate occurrences of bad vertices in `O(|T^H|)`
  time without increasing cost, keeping every bad vertex once.
* **Step 4 (`shortcutGoodVertices`)**: removes duplicate occurrences of good vertices in `O(|T^H|)`
  time without increasing cost, producing a Hamiltonian tour `IsTour n T`.
* **Algorithm 2 (`shortCut`)**: combines Steps 1–4 in `O(|H|)` time.
* **`metricChristofides`**: `3/2`-approximation in `O(n⁴)` time when `V^b = ∅` (`n ≥ 1`).

## Main definitions

* `Papers.arxiv_2407_08392.shortcutBadVertices`: Step 3 of Algorithm 2 (`O(|w|)` ticks).
* `Papers.arxiv_2407_08392.shortcutGoodVertices`: Step 4 of Algorithm 2 (`O(|w|)` ticks).
* `Papers.arxiv_2407_08392.shortCut`: Algorithm 2 (`ShortCut`) in `TimeM ℕ`.
* `Papers.arxiv_2407_08392.metricChristofides`: metric Christofides `3/2`-approximation for
  `V^b = ∅` (`n ≥ 1`).

## Main results

* `exists_adj_good_of_two_bad_occurrences`: Lemma `lemma_bad` (`arXiv:2407.08392`, Section 3.2).
* `shortCut_spec_and_time`: Algorithm 2 returns a valid tour with `tourCost c T ≤ edgeListCost c H`
  in linear `O(|H|)` time.
* `metricChristofides_spec_and_time`: `metricChristofides` returns a valid tour of cost
  `≤ (3 / 2) · tourCost c opt` in `O(n⁴)` time when `badVertices c = ∅`.
-/

public section

namespace Papers.arxiv_2407_08392

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Euler Cslib.Algorithms.Lean.VertexCover

/-! ### Consecutive-pair indexing and filter-permutation helpers -/

private theorem length_consecutivePairs {α : Type*} (l : List α) :
    l.consecutivePairs.length = l.length - 1 := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tl =>
      simp only [List.consecutivePairs_cons_cons, List.length_cons] at ih ⊢
      omega

private theorem getElem_consecutivePairs {α : Type*} :
    ∀ (l : List α) (i : ℕ) (hi : i < l.consecutivePairs.length),
      l.consecutivePairs[i]'hi =
        (l[i]'(by have := length_consecutivePairs l; omega),
         l[i + 1]'(by have := length_consecutivePairs l; omega))
  | [], _, hi => by simp at hi
  | [_], _, hi => by simp at hi
  | a :: b :: rest, 0, _ => rfl
  | a :: b :: rest, i + 1, hi => by
    simp only [List.consecutivePairs_cons_cons, List.getElem_cons_succ]
    exact getElem_consecutivePairs (b :: rest) i (by simpa using hi)

private theorem perm_filter_map_undirected {α : Type*} {p : α × α → Bool}
    (hp : ∀ a b, p (a, b) = p (b, a)) {H K : List (α × α)}
    (hperm : (H.map undirected).Perm (K.map undirected)) :
    ((H.filter p).map undirected).Perm ((K.filter p).map undirected) := by
  let q : Sym2 α → Bool := Sym2.lift ⟨fun a b => p (a, b), fun a b => hp a b⟩
  have hcomm : ∀ L : List (α × α), (L.filter p).map undirected = (L.map undirected).filter q := by
    intro L; induction L with
    | nil => rfl
    | cons e rest ih =>
      rcases e with ⟨a, b⟩
      have hq : q (undirected (a, b)) = p (a, b) := rfl
      simp only [List.filter_cons, List.map_cons, hq]
      cases p (a, b) <;> simp [ih]
  rw [hcomm H, hcomm K]
  exact hperm.filter q

private theorem count_le_one_of_nodup {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (a : α) : L.count a ≤ 1 := by
  rw [hnd.count]; split_ifs <;> omega

private theorem le_sum_of_mem_nat {a : ℕ} {L : List ℕ} (h : a ∈ L) : a ≤ L.sum := by
  induction L with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | hxs
    · omega
    · have := ih hxs; omega

private theorem four_le_sum_filter_of_four_indices {α : Type*} {L : List α}
    (p : α → Bool) (f : α → ℕ) {i₁ i₂ i₃ i₄ : ℕ}
    (h12 : i₁ < i₂) (h23 : i₂ < i₃) (h34 : i₃ < i₄) (h4 : i₄ < L.length)
    (hp1 : p (L[i₁]'(by omega)) = true) (hp2 : p (L[i₂]'(by omega)) = true)
    (hp3 : p (L[i₃]'(by omega)) = true) (hp4 : p (L[i₄]'h4) = true)
    (hf1 : 1 ≤ f (L[i₁]'(by omega))) (hf2 : 1 ≤ f (L[i₂]'(by omega)))
    (hf3 : 1 ≤ f (L[i₃]'(by omega))) (hf4 : 1 ≤ f (L[i₄]'h4)) :
    4 ≤ ((L.filter p).map f).sum := by
  have hsum_eq : ∀ M : List α,
      ((M.filter p).map f).sum = (M.map fun x => if p x then f x else 0).sum := by
    intro M; induction M with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.filter_cons, List.map_cons]
      cases p a with
      | false => simp [ih]
      | true => simp [ih]
  rw [hsum_eq L]
  have hgen : ∀ (M : List ℕ) (idx : List ℕ), idx.Pairwise (· < ·) →
      (∀ k ∈ idx, ∃ hk : k < M.length, 1 ≤ M[k]'hk) → idx.length ≤ M.sum := by
    intro M; induction M with
    | nil =>
      intro idx _ hall
      cases idx with
      | nil => simp
      | cons k _ => obtain ⟨hk, _⟩ := hall k List.mem_cons_self; simp at hk
    | cons a tl ih =>
      intro idx hpw hall
      cases idx with
      | nil => simp
      | cons k ks =>
        rw [List.pairwise_cons] at hpw
        simp only [List.length_cons, List.sum_cons]
        cases k with
        | zero =>
          obtain ⟨_, ha⟩ := hall 0 List.mem_cons_self
          simp only [List.getElem_cons_zero] at ha
          have hpos : ∀ j ∈ ks, 0 < j := fun j hj => hpw.1 j hj
          let ks' := ks.map (· - 1)
          have hpw' : ks'.Pairwise (· < ·) := by
            rw [List.pairwise_map]
            exact hpw.2.imp_of_mem fun {x y} hx hy hlt => by
              have := hpos x hx; have := hpos y hy; omega
          have hall' : ∀ j ∈ ks', ∃ hj : j < tl.length, 1 ≤ tl[j]'hj := by
            intro j hj
            obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hj
            obtain ⟨hmlt, hm1⟩ := hall m (List.mem_cons_of_mem _ hm)
            have hmpos := hpos m hm
            refine ⟨by simp at hmlt; omega, ?_⟩
            have hget : (a :: tl)[m]'hmlt = tl[m - 1]'(by simp at hmlt; omega) := by
              cases m with
              | zero => omega
              | succ m' => rfl
            rw [← hget]; exact hm1
          have hrec := ih ks' hpw' hall'
          simp only [ks', List.length_map] at hrec
          omega
        | succ k' =>
          have hpos : ∀ j ∈ (k' + 1) :: ks, 0 < j := by
            intro j hj
            rcases List.mem_cons.mp hj with rfl | hks
            · omega
            · have := hpw.1 j hks; omega
          let idx' := ((k' + 1) :: ks).map (· - 1)
          have hpw' : idx'.Pairwise (· < ·) := by
            rw [List.pairwise_map]
            exact (List.pairwise_cons.mpr hpw).imp_of_mem fun {x y} hx hy hlt => by
              have := hpos x hx; have := hpos y hy; omega
          have hall' : ∀ j ∈ idx', ∃ hj : j < tl.length, 1 ≤ tl[j]'hj := by
            intro j hj
            obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hj
            obtain ⟨hmlt, hm1⟩ := hall m hm
            have hmpos := hpos m hm
            refine ⟨by simp at hmlt; omega, ?_⟩
            have hget : (a :: tl)[m]'hmlt = tl[m - 1]'(by simp at hmlt; omega) := by
              cases m with
              | zero => omega
              | succ m' => rfl
            rw [← hget]; exact hm1
          have hrec := ih idx' hpw' hall'
          simp only [idx', List.length_map, List.length_cons] at hrec
          omega
  have hres := hgen (L.map fun x => if p x then f x else 0) [i₁, i₂, i₃, i₄]
    (by simp [h12, h23, h34, lt_trans h12 h23, lt_trans h12 (lt_trans h23 h34), lt_trans h23 h34])
    (by
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · exact ⟨by simp; omega, by simp [hp1, hf1]⟩
      · exact ⟨by simp; omega, by simp [hp2, hf2]⟩
      · exact ⟨by simp; omega, by simp [hp3, hf3]⟩
      · exact ⟨by simp; omega, by simp [hp4, hf4]⟩)
  simpa using hres

/-! ### Lemma `lemma_bad` (`arXiv:2407.08392`, Section 3.2) -/

/-- **Lemma `lemma_bad`** (`arXiv:2407.08392`, Section 3.2): let `w` be an Eulerian circuit of a
loopless multigraph `H'` starting and ending at a good vertex `g₀ ∉ badSet`, such that `H'` has no
bad-bad double edges and every bad vertex has bad-bad degree at most `3`. Then for any two distinct
occurrences `i < j` of a bad vertex `b ∈ badSet` in `w`, both occurrences are strictly interior and
at least one of them is adjacent in `w` to a good vertex (outside `badSet`). -/
theorem exists_adj_good_of_two_bad_occurrences {n : ℕ} {badSet : Finset (Fin n)}
    {H' : List (Fin n × Fin n)} {g0 : Fin n} {w : List (Fin n)}
    (hg0 : g0 ∉ badSet)
    (hw : IsEulerCircuit H' g0 w)
    (hloopless : ∀ e ∈ H', e.1 ≠ e.2)
    (hnoDbl : ((H'.filter fun e => decide (e.1 ∈ badSet ∧ e.2 ∈ badSet)).map undirected).Nodup)
    (hdeg3 : ∀ b ∈ badSet,
      degree (H'.filter fun e => decide (e.1 ∈ badSet ∧ e.2 ∈ badSet)) b ≤ 3)
    {b : Fin n} (hb : b ∈ badSet) {i j : ℕ} (hi : i < w.length) (hj : j < w.length)
    (hlt : i < j) (hwi : w[i]'hi = b) (hwj : w[j]'hj = b) :
    ∃ (h1 : i - 1 < w.length) (h2 : i + 1 < w.length)
      (h3 : j - 1 < w.length) (h4 : j + 1 < w.length),
      0 < i ∧ j + 1 < w.length ∧
      (w[i - 1]'h1 ∉ badSet ∨ w[i + 1]'h2 ∉ badSet ∨
       w[j - 1]'h3 ∉ badSet ∨ w[j + 1]'h4 ∉ badSet) := by
  have hi_pos : 0 < i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    have hhd := hw.head
    cases w with
    | nil => simp at hi
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst hi0; simp only [List.getElem_cons_zero] at hwi
      exact hg0 (hhd ▸ hwi ▸ hb)
  have hj_lt : j + 1 < w.length := by
    by_contra hlast
    have hjeq : j = w.length - 1 := by omega
    have hlst := hw.getLast
    have hne : w ≠ [] := by intro h; simp [h] at hj
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlst
    have hge : w[j]'hj = w.getLast hne := by
      rw [List.getLast_eq_getElem]; congr 1
    exact hg0 (hlst ▸ hge ▸ hwj ▸ hb)
  refine ⟨by omega, by omega, by omega, hj_lt, hi_pos, hj_lt, ?_⟩
  by_contra hall_bad
  push Not at hall_bad
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hall_bad
  let p : Fin n × Fin n → Bool := fun e => decide (e.1 ∈ badSet ∧ e.2 ∈ badSet)
  have hp_symm : ∀ a d, p (a, d) = p (d, a) := by
    intro a d; simp only [p]; by_cases h1 : a ∈ badSet <;> by_cases h2 : d ∈ badSet <;>
      simp [h1, h2]
  have hperm_bad : ((w.consecutivePairs.filter p).map undirected).Perm
      ((H'.filter p).map undirected) := perm_filter_map_undirected hp_symm hw.perm
  have hcp_len : w.consecutivePairs.length = w.length - 1 := length_consecutivePairs w
  -- Rule out `j = i + 1` (would give a self-loop `(b, b)` in `H'`)
  have hj_gt : i + 1 < j := by
    by_contra hle
    have hjeq : j = i + 1 := by omega
    have hmem_cp : (b, b) ∈ w.consecutivePairs := by
      have hi_cp : i < w.consecutivePairs.length := by omega
      have hg := getElem_consecutivePairs w i hi_cp
      have : w.consecutivePairs[i]'hi_cp = (b, b) := by
        rw [hg, hwi]; congr 1; simpa [hjeq] using hwj
      rw [← this]; exact List.getElem_mem hi_cp
    have hmH : undirected (b, b) ∈ H'.map undirected :=
      hw.perm.subset (List.mem_map.mpr ⟨(b, b), hmem_cp, rfl⟩)
    obtain ⟨e, heH, heeq⟩ := List.mem_map.mp hmH
    simp only [undirected, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heeq
    rcases heeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hloopless e heH (h1.trans h2.symm)
    · exact hloopless e heH (h1.trans h2.symm)
  by_cases hgap1 : j = i + 2
  · -- Case 1: one vertex `x = w[i + 1]` between `b^{(1)}` and `b^{(2)}` -> double edge `(b, x)`
    have hnd_cp : ((w.consecutivePairs.filter p).map undirected).Nodup :=
      hperm_bad.nodup_iff.mpr hnoDbl
    let x := w[i + 1]'(by omega)
    have hcount_ge2 : 2 ≤ ((w.consecutivePairs.filter p).map undirected).count
        (undirected (b, x)) := by
      have hcnt_map : ∀ L : List (Fin n × Fin n),
          ((L.filter p).map undirected).count (undirected (b, x)) =
          (L.map fun e =>
            if p e && decide (undirected e = undirected (b, x)) then 1 else 0).sum := by
        intro L; induction L with
        | nil => rfl
        | cons e rest ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          cases p e with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, zero_add]
            exact ih
          | true =>
            simp only [↓reduceIte, List.map_cons, List.count_cons, Bool.true_and, beq_iff_eq]
            rw [ih]
            by_cases hEq : undirected e = undirected (b, x)
            · simp only [hEq, decide_true, ↓reduceIte]; omega
            · simp only [hEq, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
      rw [hcnt_map]
      have hge2 : ∀ (M : List ℕ) (k₁ k₂ : ℕ) (hk₁ : k₁ < M.length) (hk₂ : k₂ < M.length),
          k₁ < k₂ → 1 ≤ M[k₁]'hk₁ → 1 ≤ M[k₂]'hk₂ → 2 ≤ M.sum := by
        intro M; induction M with
        | nil => intro _ _ hk₁; simp at hk₁
        | cons a tl ih =>
          intro k₁ k₂ hk₁ hk₂ hlt12 h1 h2
          simp only [List.sum_cons]
          cases k₁ with
          | zero =>
            cases k₂ with
            | zero => omega
            | succ k₂' =>
              have hle : tl[k₂']'(by simp at hk₂; omega) ≤ tl.sum :=
                le_sum_of_mem_nat (List.getElem_mem _)
              simp only [List.getElem_cons_zero] at h1
              simp only [List.getElem_cons_succ] at h2
              omega
          | succ k₁' =>
            cases k₂ with
            | zero => omega
            | succ k₂' =>
              have := ih k₁' k₂' (by simp at hk₁; omega) (by simp at hk₂; omega) (by omega)
                (by simpa using h1) (by simpa using h2)
              omega
      refine hge2 _ i (i + 1) (by simp; omega) (by simp; omega) (by omega) ?_ ?_
      · simp only [List.getElem_map, getElem_consecutivePairs, hwi]
        have hpe : p (b, x) = true := by simp [p, hb, hb2, x]
        simp [hpe, x]
      · simp only [List.getElem_map, getElem_consecutivePairs]
        have hwi2 : w[i + 1 + 1]'(by omega) = b := by simpa [hgap1] using hwj
        rw [hwi2]
        have hpe : p (x, b) = true := by simp [p, hb, hb2, x]
        have hswap : undirected (x, b) = undirected (b, x) := Sym2.eq_swap
        simp [hpe, hswap, x]
    have hle1 := count_le_one_of_nodup hnd_cp (undirected (b, x))
    omega
  · -- Case 2: at least two vertices between `b^{(1)}` and `b^{(2)}` -> 4 distinct bad-bad edges
    have h4 : 4 ≤ degree (w.consecutivePairs.filter p) b := by
      unfold degree
      refine four_le_sum_filter_of_four_indices p (ends b)
        (i₁ := i - 1) (i₂ := i) (i₃ := j - 1) (i₄ := j)
        (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [getElem_consecutivePairs]; simp only [p, decide_eq_true_eq]
        have h1 : i - 1 + 1 = i := by omega
        exact ⟨hb1, by simpa [h1, hwi] using hb⟩
      · rw [getElem_consecutivePairs]; simp only [p, decide_eq_true_eq]
        exact ⟨hwi ▸ hb, hb2⟩
      · rw [getElem_consecutivePairs]; simp only [p, decide_eq_true_eq]
        have h1 : j - 1 + 1 = j := by omega
        exact ⟨hb3, by simpa [h1, hwj] using hb⟩
      · rw [getElem_consecutivePairs]; simp only [p, decide_eq_true_eq]
        exact ⟨hwj ▸ hb, hb4⟩
      · rw [getElem_consecutivePairs]; unfold ends
        have h1 : i - 1 + 1 = i := by omega
        have h2 : w[i - 1 + 1]'(by omega) = b := by simpa [h1] using hwi
        simp [h2]
      · rw [getElem_consecutivePairs]; unfold ends; simp [hwi]
      · rw [getElem_consecutivePairs]; unfold ends
        have h1 : j - 1 + 1 = j := by omega
        have h2 : w[j - 1 + 1]'(by omega) = b := by simpa [h1] using hwj
        simp [h2]
      · rw [getElem_consecutivePairs]; unfold ends; simp [hwj]
    have hdeg_eq := degree_eq_of_perm hperm_bad b
    have hle3 : degree (H'.filter p) b ≤ 3 := hdeg3 b hb
    omega

/-! ### Step 3 of Algorithm 2: `shortcutBadVertices` (`O(|w|)` time) -/

/-- Pass 1 of Step 3: for each bad vertex occurring in the interior `mid` of `g₀ :: mid ++ [g₀]`,
choose the unique occurrence to keep (preferring one whose both neighbors are bad, which is unique
by Lemma `lemma_bad`, and otherwise the first occurrence). -/
private def findKeepIdxAux {n : ℕ} (isBad : Fin n → Bool) (last : Fin n) :
    ℕ → Fin n → List (Fin n) → (Fin n → ℕ) → (Fin n → Bool) → TimeM ℕ (Fin n → ℕ)
  | _, _, [], keep, _ => pure keep
  | i, prev, cur :: rest, keep, hasSet => do
      let _ ← TimeM.tick 1
      let nxt := rest.headD last
      let keep' :=
        if isBad cur then
          if isBad prev && isBad nxt then fun v => if v = cur then i else keep v
          else if !hasSet cur then fun v => if v = cur then i else keep v
          else keep
        else keep
      let hasSet' :=
        if isBad cur then
          if isBad prev && isBad nxt then fun v => if v = cur then true else hasSet v
          else if !hasSet cur then fun v => if v = cur then true else hasSet v
          else hasSet
        else hasSet
      findKeepIdxAux isBad last (i + 1) cur rest keep' hasSet'

private theorem findKeepIdxAux_time {n : ℕ} (isBad : Fin n → Bool) (last : Fin n)
    (i : ℕ) (prev : Fin n) (mid : List (Fin n)) (keep : Fin n → ℕ) (hasSet : Fin n → Bool) :
    (findKeepIdxAux isBad last i prev mid keep hasSet).time = mid.length := by
  induction mid generalizing i prev keep hasSet with
  | nil => simp [findKeepIdxAux]
  | cons cur rest ih =>
    simp only [findKeepIdxAux, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    omega

/-- Specification of `findKeepIdxAux` on `w = g₀ :: mid ++ [g₀]`: every bad vertex `b ∈ mid` has
`mid[keep b]? = some b`, and every occurrence `j < mid.length` of `b` with `j ≠ keep b` has at
least one good neighbor in `w`. -/
private theorem findKeepIdxAux_spec {n : ℕ} {isBad : Fin n → Bool} {g0 : Fin n}
    (mid : List (Fin n))
    (hlemma : ∀ (j₁ j₂ : ℕ) (h1 : j₁ < mid.length) (h2 : j₂ < mid.length),
      j₁ < j₂ → isBad (mid[j₁]'h1) = true → mid[j₁]'h1 = mid[j₂]'h2 →
      isBad ((g0 :: mid)[j₁]'(by simp; omega)) = false ∨
      isBad ((mid ++ [g0])[j₁ + 1]'(by simp; omega)) = false ∨
      isBad ((g0 :: mid)[j₂]'(by simp; omega)) = false ∨
      isBad ((mid ++ [g0])[j₂ + 1]'(by simp; omega)) = false) :
    let keep := (findKeepIdxAux isBad g0 0 g0 mid (fun _ => 0) (fun _ => false)).ret
    (∀ b, isBad b = true → b ∈ mid → mid[keep b]? = some b) ∧
    (∀ (j : ℕ) (hj : j < mid.length), isBad (mid[j]'hj) = true → j ≠ keep (mid[j]'hj) →
      isBad ((g0 :: mid)[j]'(by simp; omega)) = false ∨
      isBad ((mid ++ [g0])[j + 1]'(by simp; omega)) = false) := by
  have hgen : ∀ (suf pref : List (Fin n)) (prev : Fin n)
      (keep : Fin n → ℕ) (hasSet : Fin n → Bool)
      (hmid : mid = pref ++ suf),
      prev = (g0 :: pref).getLast (List.cons_ne_nil _ _) →
      (∀ b, isBad b = true →
        (hasSet b = true ↔ b ∈ pref) ∧
        (hasSet b = true → mid[keep b]? = some b) ∧
        (∀ j (hj : j < pref.length),
          mid[j]'(by rw [hmid, List.length_append]; omega) = b →
          isBad ((g0 :: mid)[j]'(by rw [hmid]; simp; omega)) = true →
          isBad ((mid ++ [g0])[j + 1]'(by rw [hmid]; simp; omega)) = true →
          keep b = j)) →
      let keepF := (findKeepIdxAux isBad g0 pref.length prev suf keep hasSet).ret
      (∀ b, isBad b = true → b ∈ mid → mid[keepF b]? = some b) ∧
      (∀ (j : ℕ) (hj : j < mid.length), isBad (mid[j]'hj) = true →
        isBad ((g0 :: mid)[j]'(by simp; omega)) = true →
        isBad ((mid ++ [g0])[j + 1]'(by simp; omega)) = true →
        keepF (mid[j]'hj) = j) := by
    intro suf; induction suf with
    | nil =>
      intro pref prev keep hasSet hmid _ hinv
      simp only [List.append_nil] at hmid
      simp only [findKeepIdxAux, TimeM.ret_pure]
      refine ⟨fun b hb hbm => ?_, fun j hj hjb h1 h2 => ?_⟩
      · have hset := (hinv b hb).1.mpr (hmid ▸ hbm)
        exact (hinv b hb).2.1 hset
      · exact (hinv (mid[j]'hj) hjb).2.2 j (hmid ▸ hj) rfl h1 h2
    | cons cur rest ih =>
      intro pref prev keep hasSet hmid hprev hinv
      let nxt := rest.headD g0
      have hmid_cur : mid[pref.length]'(by rw [hmid]; simp) = cur := by simp [hmid]
      have hmid_cur_opt : mid[pref.length]? = some cur :=
        List.getElem?_eq_some_iff.mpr ⟨by rw [hmid]; simp, hmid_cur⟩
      have hprev_eq : prev = (g0 :: mid)[pref.length]'(by rw [hmid]; simp) := by
        rw [hprev]
        apply Option.some.inj
        rw [← List.getLast?_eq_some_getLast, ← List.getElem?_eq_getElem]
        cases pref with
        | nil => simp
        | cons p ps =>
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), List.getLast_eq_getElem]
          simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ,
            List.getElem?_cons_succ, hmid]
          rw [List.getElem?_append_left (by simp), List.getElem?_eq_getElem (by simp)]
      have hnxt_eq : nxt = (mid ++ [g0])[pref.length + 1]'(by rw [hmid]; simp) := by
        cases rest with
        | nil =>
          simp only [nxt, List.headD_nil, hmid, List.append_assoc, List.cons_append,
            List.nil_append]
          rw [List.getElem_append_right (by omega)]
          simp
        | cons r rs =>
          simp only [nxt, List.headD_cons, hmid, List.append_assoc, List.cons_append]
          rw [List.getElem_append_right (by omega)]
          simp
      let keep' :=
        if isBad cur then
          if isBad prev && isBad nxt then fun v => if v = cur then pref.length else keep v
          else if !hasSet cur then fun v => if v = cur then pref.length else keep v
          else keep
        else keep
      let hasSet' :=
        if isBad cur then
          if isBad prev && isBad nxt then fun v => if v = cur then true else hasSet v
          else if !hasSet cur then fun v => if v = cur then true else hasSet v
          else hasSet
        else hasSet
      have hmid' : mid = (pref ++ [cur]) ++ rest := by simp [hmid, List.append_assoc]
      have hlen' : (pref ++ [cur]).length = pref.length + 1 := by simp
      have hprev' : cur = (g0 :: (pref ++ [cur])).getLast (List.cons_ne_nil _ _) := by
        change cur = ((g0 :: pref) ++ [cur]).getLast _
        rw [List.getLast_append_singleton]
      have hinv' : ∀ b, isBad b = true →
          (hasSet' b = true ↔ b ∈ pref ++ [cur]) ∧
          (hasSet' b = true → mid[keep' b]? = some b) ∧
          (∀ j (hj : j < (pref ++ [cur]).length),
            mid[j]'(by rw [hmid', List.length_append]; omega) = b →
            isBad ((g0 :: mid)[j]'(by rw [hmid']; simp; omega)) = true →
            isBad ((mid ++ [g0])[j + 1]'(by rw [hmid']; simp; omega)) = true →
            keep' b = j) := by
        intro b hb
        obtain ⟨hs_iff, hk_ex, hboth⟩ := hinv b hb
        by_cases hbc : b = cur
        · subst hbc
          simp only [keep', hasSet', hb, ↓reduceIte, List.mem_append, List.mem_singleton, or_true,
            iff_true]
          by_cases hbn : (isBad prev && isBad nxt) = true
          · simp only [hbn, ↓reduceIte]
            refine ⟨trivial, fun _ => hmid_cur_opt, fun j hj hmj h1 h2 => ?_⟩
            by_cases hjeq : j = pref.length
            · exact hjeq.symm
            · have hjlt : j < pref.length := by simp at hj; omega
              have hbad_both := Bool.and_eq_true_iff.mp hbn
              have hlem := hlemma j pref.length (by rw [hmid]; simp; omega)
                (by rw [hmid]; simp) hjlt (hmj ▸ hb) (hmj.trans hmid_cur.symm)
              rw [← hprev_eq, ← hnxt_eq] at hlem
              rcases hlem with c1 | c2 | c3 | c4
              · rw [h1] at c1; cases c1
              · rw [h2] at c2; cases c2
              · rw [hbad_both.1] at c3; cases c3
              · rw [hbad_both.2] at c4; cases c4
          · have hbnF : (isBad prev && isBad nxt) = false := Bool.eq_false_iff.mpr hbn
            simp only [hbnF, Bool.false_eq_true, ↓reduceIte]
            cases hs : hasSet b with
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              refine ⟨trivial, fun _ => hmid_cur_opt, fun j hj hmj h1 h2 => ?_⟩
              by_cases hjeq : j = pref.length
              · exact hjeq.symm
              · have hjlt : j < pref.length := by simp at hj; omega
                have hmem_p : b ∈ pref := by
                  rw [← hmj]; simp only [hmid, List.getElem_append_left hjlt]
                  exact List.getElem_mem hjlt
                have := hs_iff.mpr hmem_p; rw [hs] at this; cases this
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              refine ⟨hs, fun _ => hk_ex hs, fun j hj hmj h1 h2 => ?_⟩
              by_cases hjeq : j = pref.length
              · subst hjeq
                rw [← hprev_eq] at h1; rw [← hnxt_eq] at h2
                simp [h1, h2] at hbnF
              · exact hboth j (by simp at hj; omega) hmj h1 h2
        · have hkeq : keep' b = keep b := by
            simp only [keep']; split_ifs <;> simp [hbc]
          have hseq : hasSet' b = hasSet b := by
            simp only [hasSet']; split_ifs <;> simp [hbc]
          rw [hkeq, hseq]
          refine ⟨by rw [hs_iff]; simp [hbc], hk_ex, fun j hj hmj h1 h2 => ?_⟩
          by_cases hjeq : j = pref.length
          · subst hjeq; exact absurd (hmj.symm.trans hmid_cur) hbc
          · exact hboth j (by simp at hj; omega) hmj h1 h2
      have hrec := ih (pref ++ [cur]) cur keep' hasSet' hmid' hprev' hinv'
      simp only [findKeepIdxAux, TimeM.ret_bind, hlen'] at hrec ⊢
      exact hrec
  have hres := hgen mid [] g0 (fun _ => 0) (fun _ => false) rfl rfl (by
    intro b _; refine ⟨by simp, by simp, fun j hj => by simp at hj⟩)
  refine ⟨hres.1, fun j hj hjb hne => ?_⟩
  by_contra hboth
  push Not at hboth
  have h1 : isBad ((g0 :: mid)[j]'(by simp; omega)) = true := Bool.eq_true_of_not_eq_false hboth.1
  have h2 : isBad ((mid ++ [g0])[j + 1]'(by simp; omega)) = true :=
    Bool.eq_true_of_not_eq_false hboth.2
  exact hne (hres.2 j hj hjb h1 h2).symm

/-- Pass 2 of Step 3: skip every interior occurrence of a bad vertex whose index is not `keep b`,
in `mid.length` ticks. -/
private def skipDupBadAux {n : ℕ} (isBad : Fin n → Bool) (keep : Fin n → ℕ) :
    ℕ → List (Fin n) → TimeM ℕ (List (Fin n))
  | _, [] => pure []
  | i, cur :: rest => do
      let _ ← TimeM.tick 1
      if isBad cur && decide (i ≠ keep cur) then
        skipDupBadAux isBad keep (i + 1) rest
      else
        let tl ← skipDupBadAux isBad keep (i + 1) rest
        pure (cur :: tl)

private theorem skipDupBadAux_time {n : ℕ} (isBad : Fin n → Bool) (keep : Fin n → ℕ)
    (i : ℕ) (mid : List (Fin n)) :
    (skipDupBadAux isBad keep i mid).time = mid.length := by
  induction mid generalizing i with
  | nil => simp [skipDupBadAux]
  | cons cur rest ih =>
    simp only [skipDupBadAux, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs <;> simp [ih] <;> omega

/-- **Step 3 of Algorithm 2 (`shortcutBadVertices`)**: given an Eulerian circuit `w` starting and
ending at a good vertex `g₀`, remove duplicate occurrences of every bad vertex in `O(|w|)` time. -/
def shortcutBadVertices {n : ℕ} (isBad : Fin n → Bool) (w : List (Fin n)) :
    TimeM ℕ (List (Fin n)) :=
  match w with
  | [] => pure []
  | [x] => pure [x]
  | g0 :: rest => do
      let mid := rest.dropLast
      let keep ← findKeepIdxAux isBad g0 0 g0 mid (fun _ => 0) (fun _ => false)
      let mid' ← skipDupBadAux isBad keep 0 mid
      pure (g0 :: (mid' ++ [g0]))

theorem shortcutBadVertices_time_le {n : ℕ} (isBad : Fin n → Bool) (w : List (Fin n)) :
    (shortcutBadVertices isBad w).time ≤ 2 * w.length := by
  cases w with
  | nil => simp [shortcutBadVertices]
  | cons g0 rest =>
    cases rest with
    | nil => simp [shortcutBadVertices]
    | cons a tl =>
      simp only [shortcutBadVertices, TimeM.time_bind, TimeM.time_pure, findKeepIdxAux_time,
        skipDupBadAux_time, List.length_dropLast, List.length_cons]
      omega

/-- Specification of Step 3 (`shortcutBadVertices`): preserves start/end `g₀`, all vertices, and
walk cost, while ensuring every bad vertex occurs at most once. -/
private theorem shortcutBadVertices_spec {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0)
    {isBad : Fin n → Bool} (hisBad : ∀ v, isBad v = decide (v ∈ badVertices c))
    {H' : List (Fin n × Fin n)} {g0 : Fin n} {w : List (Fin n)}
    (hg0 : g0 ∈ goodVertices c)
    (hw : IsEulerCircuit H' g0 w)
    (hloopless : ∀ e ∈ H', e.1 ≠ e.2)
    (hnoDbl : ((H'.filter fun e => decide (e.1 ∈ badVertices c ∧ e.2 ∈ badVertices c)).map
      undirected).Nodup)
    (hdeg3 : ∀ b ∈ badVertices c,
      degree (H'.filter fun e => decide (e.1 ∈ badVertices c ∧ e.2 ∈ badVertices c)) b ≤ 3) :
    let w1 := (shortcutBadVertices isBad w).ret
    w1.head? = some g0 ∧
    w1.getLast? = some g0 ∧
    (∀ v ∈ w, v ∈ w1) ∧
    (∀ b ∈ badVertices c, w1.count b ≤ 1) ∧
    edgeListCost c w1.consecutivePairs ≤ edgeListCost c w.consecutivePairs := by
  have hg0_not_bad : g0 ∉ badVertices c := (mem_goodVertices_iff c g0).mp hg0
  cases hw_eq : w with
  | nil => rw [hw_eq] at hw; exact absurd hw.head (by simp)
  | cons x rest =>
    have hxg0 : x = g0 := by rw [hw_eq] at hw; exact Option.some.inj hw.head
    subst x
    cases hrest_eq : rest with
    | nil =>
      simp only [shortcutBadVertices, TimeM.ret_pure, List.head?_cons, List.getLast?_singleton,
        true_and]
      refine ⟨fun v hv => hv, fun b hb => ?_, le_rfl⟩
      have hne : b ≠ g0 := fun hEq => hg0_not_bad (hEq ▸ hb)
      have hcnt0 : [g0].count b = 0 := List.count_eq_zero.mpr (by simp [hne])
      omega
    | cons a tl =>
      have hlast : (a :: tl).getLast? = some g0 := by
        have := hw.getLast
        rw [hw_eq, hrest_eq, List.getLast?_cons_of_ne_nil (List.cons_ne_nil a tl)] at this
        exact this
      let mid := (a :: tl).dropLast
      have hrest_split : a :: tl = mid ++ [g0] := by
        have h1 := List.dropLast_append_getLast (List.cons_ne_nil a tl)
        have h2 : (a :: tl).getLast (List.cons_ne_nil a tl) = g0 := by
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a tl), Option.some.injEq] at hlast
          exact hlast
        rw [h2] at h1; exact h1.symm
      have hw_split : w = g0 :: (mid ++ [g0]) := by rw [hw_eq, hrest_eq, hrest_split]
      have hlemma : ∀ (j₁ j₂ : ℕ) (h1 : j₁ < mid.length) (h2 : j₂ < mid.length),
          j₁ < j₂ → isBad (mid[j₁]'h1) = true → mid[j₁]'h1 = mid[j₂]'h2 →
          isBad ((g0 :: mid)[j₁]'(by simp; omega)) = false ∨
          isBad ((mid ++ [g0])[j₁ + 1]'(by simp; omega)) = false ∨
          isBad ((g0 :: mid)[j₂]'(by simp; omega)) = false ∨
          isBad ((mid ++ [g0])[j₂ + 1]'(by simp; omega)) = false := by
        intro j₁ j₂ h1 h2 hlt hbad1 heq12
        have hb : mid[j₁]'h1 ∈ badVertices c := by simpa [hisBad] using hbad1
        have hw1 : w[j₁ + 1]'(by rw [hw_split]; simp; omega) = mid[j₁]'h1 := by
          simp [hw_split, List.getElem_append_left h1]
        have hw2 : w[j₂ + 1]'(by rw [hw_split]; simp; omega) = mid[j₁]'h1 := by
          simp [hw_split, List.getElem_append_left h2, heq12]
        obtain ⟨_, _, _, _, _, _, hres⟩ := exists_adj_good_of_two_bad_occurrences hg0_not_bad hw
          hloopless hnoDbl hdeg3 hb (i := j₁ + 1) (j := j₂ + 1)
          (by rw [hw_split]; simp; omega) (by rw [hw_split]; simp; omega) (by omega) hw1 hw2
        have hg_left : ∀ (j : ℕ) (hj : j < mid.length),
            w[j]'(by rw [hw_split]; simp; omega) = (g0 :: mid)[j]'(by simp; omega) := by
          intro j hj
          cases j with
          | zero => simp [hw_split]
          | succ j' =>
            simp only [hw_split, List.getElem_cons_succ]
            rw [List.getElem_append_left (by omega)]
        have hg_right : ∀ (j : ℕ) (hj : j < mid.length),
            w[j + 1 + 1]'(by rw [hw_split]; simp; omega) =
            (mid ++ [g0])[j + 1]'(by simp; omega) := by
          intro j hj; simp [hw_split]
        simp only [Nat.add_sub_cancel] at hres
        rw [hg_left j₁ h1, hg_right j₁ h1, hg_left j₂ h2, hg_right j₂ h2] at hres
        rcases hres with c1 | c2 | c3 | c4
        · exact Or.inl (by rw [hisBad]; simp [c1])
        · exact Or.inr (Or.inl (by rw [hisBad]; simp [c2]))
        · exact Or.inr (Or.inr (Or.inl (by rw [hisBad]; simp [c3])))
        · exact Or.inr (Or.inr (Or.inr (by rw [hisBad]; simp [c4])))
      obtain ⟨hkeep_mem, hkeep_good⟩ := findKeepIdxAux_spec mid hlemma
      let keep := (findKeepIdxAux isBad g0 0 g0 mid (fun _ => 0) (fun _ => false)).ret
      let mid' := (skipDupBadAux isBad keep 0 mid).ret
      have hskip_cost : ∀ (suf pref : List (Fin n)) (prev origPrev : Fin n),
          mid = pref ++ suf →
          origPrev = (g0 :: pref).getLast (List.cons_ne_nil _ _) →
          (isBad origPrev = false → isBad prev = false) →
          walkCostR c prev (skipDupBadAux isBad keep pref.length suf).ret g0 ≤
            walkCostR c prev suf g0 := by
        intro suf; induction suf with
        | nil => intro _ _ _ _ _ _; simp [skipDupBadAux]
        | cons cur tail ih =>
          intro pref prev origPrev hmid horig hinv
          have hcur_mid : mid[pref.length]'(by rw [hmid]; simp) = cur := by simp [hmid]
          have horig_eq : origPrev = (g0 :: mid)[pref.length]'(by rw [hmid]; simp) := by
            rw [horig]
            apply Option.some.inj
            rw [← List.getLast?_eq_some_getLast, ← List.getElem?_eq_getElem]
            cases pref with
            | nil => simp
            | cons p ps =>
              rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), List.getLast_eq_getElem]
              simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ,
                List.getElem?_cons_succ, hmid]
              rw [List.getElem?_append_left (by simp), List.getElem?_eq_getElem (by simp)]
          have hmid' : mid = (pref ++ [cur]) ++ tail := by simp [hmid, List.append_assoc]
          have hlen' : (pref ++ [cur]).length = pref.length + 1 := by simp
          have horig' : cur = (g0 :: (pref ++ [cur])).getLast (List.cons_ne_nil _ _) := by
            change cur = ((g0 :: pref) ++ [cur]).getLast _
            rw [List.getLast_append_singleton]
          simp only [skipDupBadAux, TimeM.ret_bind]
          by_cases hskip : (isBad cur && decide (pref.length ≠ keep cur)) = true
          · simp only [hskip, ↓reduceIte]
            obtain ⟨hcur_bad, hne_keep⟩ := Bool.and_eq_true_iff.mp hskip
            simp only [ne_eq, decide_eq_true_eq] at hne_keep
            have hrec := ih (pref ++ [cur]) prev cur hmid' horig'
              (fun hc => by rw [hcur_bad] at hc; cases hc)
            rw [hlen'] at hrec
            have hng := hkeep_good pref.length (by rw [hmid]; simp) (hcur_mid ▸ hcur_bad)
              (by simpa only [hcur_mid] using hne_keep)
            rw [← horig_eq] at hng
            cases tail with
            | nil =>
              simp only [walkCostR_nil, walkCostR_cons] at hrec ⊢
              have htri : c prev g0 ≤ c prev cur + c cur g0 :=
                triangle_ineq_of_good hnonneg hdiag (Or.inr (Or.inl hg0))
              linarith
            | cons nxt tl' =>
              have hnxt_eq : (mid ++ [g0])[pref.length + 1]'(by rw [hmid]; simp) = nxt := by
                simp only [hmid, List.append_assoc, List.cons_append]
                rw [List.getElem_append_right (by omega)]
                simp
              rw [hnxt_eq] at hng
              have hgood_pn : prev ∈ goodVertices c ∨ nxt ∈ goodVertices c := by
                rcases hng with h1 | h2
                · left; rw [mem_goodVertices_iff]
                  have := hinv h1; rw [hisBad] at this; simpa using this
                · right; rw [mem_goodVertices_iff]
                  rw [hisBad] at h2; simpa using h2
              have htri : c prev nxt ≤ c prev cur + c cur nxt :=
                triangle_ineq_of_good hnonneg hdiag (by
                  rcases hgood_pn with h1 | h2
                  · exact Or.inl h1
                  · exact Or.inr (Or.inl h2))
              simp only [walkCostR_cons] at hrec ⊢
              linarith
          · have hskipF : (isBad cur && decide (pref.length ≠ keep cur)) = false :=
              Bool.eq_false_iff.mpr hskip
            simp only [hskipF, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
              walkCostR_cons]
            have hrec := ih (pref ++ [cur]) cur cur hmid' horig' (fun h => h)
            rw [hlen'] at hrec
            linarith
      have hskip_mem : ∀ (k : ℕ) (L : List (Fin n)) (v : Fin n),
          (isBad v = false → v ∈ L → v ∈ (skipDupBadAux isBad keep k L).ret) ∧
          (isBad v = true → ∀ j (hj : j < L.length), L[j]'hj = v → k + j = keep v →
            v ∈ (skipDupBadAux isBad keep k L).ret) ∧
          (isBad v = true → (skipDupBadAux isBad keep k L).ret.count v ≤
            if k ≤ keep v then 1 else 0) := by
        intro k L; induction L generalizing k with
        | nil => intro v; simp [skipDupBadAux]
        | cons cur rest ih =>
          intro v
          simp only [skipDupBadAux, TimeM.ret_bind]
          have hrec := ih (k + 1) v
          by_cases hskip : (isBad cur && decide (k ≠ keep cur)) = true
          · simp only [hskip, ↓reduceIte]
            obtain ⟨hcur_bad, hne_k⟩ := Bool.and_eq_true_iff.mp hskip
            simp only [ne_eq, decide_eq_true_eq] at hne_k
            refine ⟨fun hvf hvm => ?_, fun hvt j hj hLj hkj => ?_, fun hvt => ?_⟩
            · rcases List.mem_cons.mp hvm with rfl | hrest
              · rw [hcur_bad] at hvf; cases hvf
              · exact hrec.1 hvf hrest
            · cases j with
              | zero =>
                simp only [List.getElem_cons_zero, Nat.add_zero] at hLj hkj
                subst hLj; exact absurd hkj hne_k
              | succ j' =>
                exact hrec.2.1 hvt j' (by simp at hj; omega) (by simpa using hLj) (by omega)
            · have h1 := hrec.2.2 hvt
              split_ifs at h1 ⊢ <;> omega
          · have hskipF : (isBad cur && decide (k ≠ keep cur)) = false :=
              Bool.eq_false_iff.mpr hskip
            simp only [hskipF, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
            refine ⟨fun hvf hvm => ?_, fun hvt j hj hLj hkj => ?_, fun hvt => ?_⟩
            · rcases List.mem_cons.mp hvm with rfl | hrest
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hrec.1 hvf hrest)
            · cases j with
              | zero =>
                simp only [List.getElem_cons_zero] at hLj; subst hLj; exact List.mem_cons_self
              | succ j' =>
                exact List.mem_cons_of_mem _
                  (hrec.2.1 hvt j' (by simp at hj; omega) (by simpa using hLj) (by omega))
            · simp only [List.count_cons, beq_iff_eq]
              have h1 := hrec.2.2 hvt
              by_cases hcv : cur = v
              · subst hcv
                have hkeq : k = keep cur := by
                  simp only [hvt, Bool.true_and, decide_eq_false_iff_not, not_not] at hskipF
                  exact hskipF
                have hnotge : ¬ k + 1 ≤ keep cur := by omega
                have hge : k ≤ keep cur := by omega
                simp only [↓reduceIte, hnotge, hge] at h1 ⊢
                omega
              · simp only [hcv, ↓reduceIte, add_zero]
                split_ifs at h1 ⊢ <;> omega
      simp only [shortcutBadVertices, TimeM.ret_bind, TimeM.ret_pure]
      change (g0 :: (mid' ++ [g0])).head? = some g0 ∧
        (g0 :: (mid' ++ [g0])).getLast? = some g0 ∧
        (∀ v ∈ g0 :: (a :: tl), v ∈ g0 :: (mid' ++ [g0])) ∧
        (∀ b ∈ badVertices c, (g0 :: (mid' ++ [g0])).count b ≤ 1) ∧
        edgeListCost c (g0 :: (mid' ++ [g0])).consecutivePairs ≤
          edgeListCost c (g0 :: (a :: tl)).consecutivePairs
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · change ((g0 :: mid') ++ [g0]).getLast? = some g0
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rfl
      · intro v hv
        rw [hrest_split] at hv
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv ⊢
        rcases hv with rfl | hmid_v | rfl
        · exact Or.inl rfl
        · by_cases hvb : isBad v = true
          · obtain ⟨hk, hmk⟩ := List.getElem?_eq_some_iff.mp (hkeep_mem v hvb hmid_v)
            exact Or.inr (Or.inl ((hskip_mem 0 mid v).2.1 hvb (keep v) hk hmk (by omega)))
          · exact Or.inr (Or.inl ((hskip_mem 0 mid v).1 (Bool.eq_false_iff.mpr hvb) hmid_v))
        · exact Or.inl rfl
      · intro b hb
        have hne : b ≠ g0 := fun hEq => hg0_not_bad (hEq ▸ hb)
        have hbt : isBad b = true := by rw [hisBad]; simp [hb]
        have hcnt : mid'.count b ≤ if 0 ≤ keep b then 1 else 0 := (hskip_mem 0 mid b).2.2 hbt
        simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq,
          Ne.symm hne, ↓reduceIte, add_zero]
        split_ifs at hcnt <;> omega
      · rw [hrest_split]
        change edgeListCost c (g0 :: mid' ++ [g0]).consecutivePairs ≤
          edgeListCost c (g0 :: mid ++ [g0]).consecutivePairs
        rw [← walkCostR_eq_edgeListCost_consecutivePairs,
          ← walkCostR_eq_edgeListCost_consecutivePairs]
        exact hskip_cost mid [] g0 g0 rfl rfl (fun h => h)

/-! ### Step 4 of Algorithm 2: `shortcutGoodVertices` (`O(|w|)` time) -/

/-- Single linear pass removing already-visited vertices from `L` in `L.length` ticks. -/
private def skipDupGoodAux {n : ℕ} :
    (Fin n → Bool) → List (Fin n) → TimeM ℕ (List (Fin n))
  | _, [] => pure []
  | seen, x :: rest => do
      let _ ← TimeM.tick 1
      if seen x then
        skipDupGoodAux seen rest
      else
        let tl ← skipDupGoodAux (fun v => if v = x then true else seen v) rest
        pure (x :: tl)

private theorem skipDupGoodAux_time {n : ℕ} (seen : Fin n → Bool) (L : List (Fin n)) :
    (skipDupGoodAux seen L).time = L.length := by
  induction L generalizing seen with
  | nil => simp [skipDupGoodAux]
  | cons x rest ih =>
    simp only [skipDupGoodAux, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs <;> simp [ih] <;> omega

private theorem skipDupGoodAux_spec {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0) :
    ∀ (L : List (Fin n)) (seen : Fin n → Bool) (prev last : Fin n),
      (∀ b ∈ badVertices c, (if seen b then 1 else 0) + L.count b ≤ 1) →
      let out := (skipDupGoodAux seen L).ret
      out.Nodup ∧
      (∀ v, v ∈ out ↔ v ∈ L ∧ seen v = false) ∧
      walkCostR c prev out last ≤ walkCostR c prev L last := by
  intro L; induction L with
  | nil => intro seen prev last _; simp [skipDupGoodAux]
  | cons x rest ih =>
    intro seen prev last hbad1
    simp only [skipDupGoodAux, TimeM.ret_bind]
    cases hsx : seen x with
    | true =>
      have hx_good : x ∈ goodVertices c := by
        rw [mem_goodVertices_iff]
        intro hxb
        have h1 := hbad1 x hxb
        simp only [hsx, ↓reduceIte, List.count_cons_self] at h1
        omega
      have hbad1' : ∀ b ∈ badVertices c, (if seen b then 1 else 0) + rest.count b ≤ 1 := by
        intro b hb
        have h1 := hbad1 b hb
        simp only [List.count_cons] at h1
        omega
      have hrec := ih seen prev last hbad1'
      simp only [↓reduceIte]
      refine ⟨hrec.1, fun v => ?_, ?_⟩
      · rw [hrec.2.1 v]
        simp only [List.mem_cons]
        constructor
        · rintro ⟨hv, hs⟩; exact ⟨Or.inr hv, hs⟩
        · rintro ⟨rfl | hv, hs⟩
          · rw [hsx] at hs; cases hs
          · exact ⟨hv, hs⟩
      · have hskip : walkCostR c prev rest last ≤ walkCostR c prev (x :: rest) last := by
          cases rest with
          | nil =>
            simp only [walkCostR_nil, walkCostR_cons]
            exact triangle_ineq_of_good hnonneg hdiag (Or.inr (Or.inr hx_good))
          | cons y ys =>
            simp only [walkCostR_cons]
            have htri : c prev y ≤ c prev x + c x y :=
              triangle_ineq_of_good hnonneg hdiag (Or.inr (Or.inr hx_good))
            linarith
        exact hrec.2.2.trans hskip
    | false =>
      let seen' : Fin n → Bool := fun v => if v = x then true else seen v
      have hbad1' : ∀ b ∈ badVertices c, (if seen' b then 1 else 0) + rest.count b ≤ 1 := by
        intro b hb
        have h1 := hbad1 b hb
        simp only [List.count_cons, beq_iff_eq] at h1
        by_cases hbx : b = x
        · subst hbx
          simp only [seen', hsx, ↓reduceIte, Bool.false_eq_true, zero_add] at h1 ⊢
          omega
        · simp only [seen', hbx, ↓reduceIte, Ne.symm hbx, add_zero] at h1 ⊢
          omega
      have hrec := ih seen' x last hbad1'
      simp only [Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure]
      refine ⟨List.nodup_cons.mpr ⟨?_, hrec.1⟩, fun v => ?_, ?_⟩
      · intro hxmem
        have := ((hrec.2.1 x).mp hxmem).2
        simp [seen'] at this
      · simp only [List.mem_cons, hrec.2.1 v, seen']
        by_cases hvx : v = x
        · subst hvx; simp [hsx]
        · simp [hvx]
      · simp only [walkCostR_cons]
        linarith [hrec.2.2]

/-- **Step 4 of Algorithm 2 (`shortcutGoodVertices`)**: given a closed walk `w` starting and ending
at `u` in which every bad vertex occurs at most once, remove duplicate vertices in `O(|w|)` time
to obtain a Hamiltonian tour. -/
def shortcutGoodVertices {n : ℕ} (u : Fin n) (w : List (Fin n)) : TimeM ℕ (List (Fin n)) :=
  match w with
  | [] => pure [u]
  | [x] => pure [x]
  | x :: rest => do
      let tl ← skipDupGoodAux (fun v => decide (v = x)) rest.dropLast
      pure (x :: tl)

theorem shortcutGoodVertices_time_le {n : ℕ} (u : Fin n) (w : List (Fin n)) :
    (shortcutGoodVertices u w).time ≤ w.length := by
  cases w with
  | nil => simp [shortcutGoodVertices]
  | cons x rest =>
    cases rest with
    | nil => simp [shortcutGoodVertices]
    | cons a tl =>
      simp only [shortcutGoodVertices, TimeM.time_bind, TimeM.time_pure, skipDupGoodAux_time,
        List.length_dropLast, List.length_cons]
      omega

/-- Specification of Step 4 (`shortcutGoodVertices`): produces a valid tour `IsTour n T` with
`tourCost c T ≤ edgeListCost c w.consecutivePairs`. Works for BOTH the non-metric case (after Step
3) and the metric case (`badVertices c = ∅`). -/
theorem shortcutGoodVertices_spec {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0)
    {u : Fin n} {w : List (Fin n)}
    (hhd : w.head? = some u) (hlst : w.getLast? = some u)
    (hall : ∀ v : Fin n, v ∈ w)
    (hbad_once : ∀ b ∈ badVertices c, w.count b ≤ 1) :
    let T := (shortcutGoodVertices u w).ret
    IsTour n T ∧ tourCost c T ≤ edgeListCost c w.consecutivePairs := by
  cases hw_eq : w with
  | nil => simp [hw_eq] at hhd
  | cons x rest =>
    have hxu : x = u := by simpa [hw_eq] using hhd
    subst x
    cases hrest_eq : rest with
    | nil =>
      simp only [shortcutGoodVertices, TimeM.ret_pure, tourCost_cons_eq_walkCostR,
        walkCostR_nil, hdiag, List.consecutivePairs_singleton, edgeListCost_nil, le_refl, and_true]
      apply isTour_of_perm
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton u) (List.nodup_finRange n)
      ext v
      have hv := hall v
      simp only [hw_eq, hrest_eq, List.mem_singleton] at hv
      simp [hv]
    | cons a tl =>
      have hlast : (a :: tl).getLast? = some u := by
        rw [hw_eq, hrest_eq, List.getLast?_cons_of_ne_nil (List.cons_ne_nil a tl)] at hlst
        exact hlst
      let mid := (a :: tl).dropLast
      have hrest_split : a :: tl = mid ++ [u] := by
        have h1 := List.dropLast_append_getLast (List.cons_ne_nil a tl)
        have h2 : (a :: tl).getLast (List.cons_ne_nil a tl) = u := by
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a tl), Option.some.injEq] at hlast
          exact hlast
        rw [h2] at h1; exact h1.symm
      have hbad1 : ∀ b ∈ badVertices c,
          (if decide (b = u) then 1 else 0) + mid.count b ≤ 1 := by
        intro b hb
        have hc := hbad_once b hb
        rw [hw_eq, hrest_eq, hrest_split] at hc
        simp only [List.count_cons, List.count_append, List.count_nil, beq_iff_eq] at hc
        by_cases hbu : b = u
        · subst hbu; simp at hc
        · simp [hbu, Ne.symm hbu] at hc ⊢; omega
      have hrec := skipDupGoodAux_spec hnonneg hdiag mid (fun v => decide (v = u)) u u hbad1
      simp only [shortcutGoodVertices, TimeM.ret_bind, TimeM.ret_pure]
      refine ⟨?_, ?_⟩
      · refine List.perm_of_nodup_nodup_toFinset_eq ?_ (List.nodup_finRange n) ?_
        · exact List.nodup_cons.mpr ⟨fun hu => by
            have := ((hrec.2.1 u).mp hu).2; simp at this, hrec.1⟩
        · ext v
          simp only [List.mem_toFinset, List.mem_finRange, iff_true]
          by_cases hvu : v = u
          · subst hvu; exact List.mem_cons_self
          · apply List.mem_cons_of_mem
            rw [hrec.2.1 v]
            refine ⟨?_, by simp [hvu]⟩
            have hv := hall v
            rw [hw_eq, hrest_eq, hrest_split] at hv
            simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | hmid | rfl
            · exact absurd rfl hvu
            · exact hmid
            · exact absurd rfl hvu
      · rw [tourCost_cons_eq_walkCostR, hrest_split, List.dropLast_concat]
        change walkCostR c u (skipDupGoodAux (fun v => decide (v = u)) mid).ret u ≤
          edgeListCost c (u :: mid ++ [u]).consecutivePairs
        rw [← walkCostR_eq_edgeListCost_consecutivePairs]
        exact hrec.2.2

/-! ### Algorithm 2 (`ShortCut`) assembly -/

/-- **Algorithm 2 (`ShortCut`)** (`arXiv:2407.08392`, Section 3.2): given an Eulerian multigraph
`H = (C, F, M)` and a good vertex `g₀ ∈ V^g`, performs Steps 1–4 (bad double-edge removal, linear
Eulerian circuit, bad-vertex shortcutting, and good-vertex shortcutting) in `O(|H|)` time. -/
def shortCut {n : ℕ} (isBad : Fin n → Bool) (g0 : Fin n) (C F M : List (Fin n × Fin n)) :
    TimeM ℕ (List (Fin n)) := do
  let (F', M') ← removeBadDoubleEdges isBad C F M
  let H' := C ++ F' ++ M'
  let w ← zipperEulerCircuit H' g0
  let w1 ← shortcutBadVertices isBad w
  shortcutGoodVertices g0 w1

/-- Correctness, cost preservation, and linear `O(|H|)` time bound for Algorithm 2 (`shortCut`). -/
theorem shortCut_spec_and_time {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, c u v = c v u) (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0)
    {isBad : Fin n → Bool} (hisBad : ∀ v, isBad v = decide (v ∈ badVertices c))
    {g0 : Fin n} (hg0 : g0 ∈ goodVertices c)
    {Q : List (List (Fin n))} {F M : List (Fin n × Fin n)}
    (hQflat : Q.flatten.Perm (badVertices c).toList)
    (hVb_ne : (badVertices c).Nonempty)
    (hR_sub : (chainRoots Q).toFinset ⊆ badVertices c)
    (hF : IsRootedSpanningForest (goodVertices c ∪ (chainRoots Q).toFinset)
      (chainRoots Q).toFinset F)
    (hM : (endpoints M).Perm (oddDegreeVerts (badCycleEdges Q ++ F))) :
    IsTour n (shortCut isBad g0 (badCycleEdges Q) F M).ret ∧
    tourCost c (shortCut isBad g0 (badCycleEdges Q) F M).ret ≤
      edgeListCost c (badCycleEdges Q ++ F ++ M) ∧
    (shortCut isBad g0 (badCycleEdges Q) F M).time ≤
      18 * (badCycleEdges Q ++ F ++ M).length + 12 := by
  let C := badCycleEdges Q
  have h1 := removeBadDoubleEdges_spec hsymm hnonneg hdiag hisBad hQflat hVb_ne hR_sub hF hM
  let res1 := (removeBadDoubleEdges isBad C F M).ret
  let H' := C ++ res1.1 ++ res1.2
  have hconn' : ∀ e ∈ H', Relation.EqvGen (fun a b => (a, b) ∈ H') e.1 g0 :=
    fun e _ => h1.2.2.2.1 e.1 g0
  have h2 := zipperEulerCircuit_spec_and_time h1.2.2.1 hconn'
  let w := (zipperEulerCircuit H' g0).ret
  have hw_len : w.length = H'.length + 1 := by
    have hcp : w.consecutivePairs.length = H'.length := by
      have := h2.1.perm.length_eq
      simp only [List.length_map] at this; exact this
    have hhd : w.head? = some g0 := h2.1.head
    have hne : w ≠ [] := by intro h; rw [h] at hhd; simp at hhd
    have hpos : 1 ≤ w.length := List.length_pos_of_ne_nil hne
    have := length_consecutivePairs w
    omega
  have h3 := shortcutBadVertices_spec hnonneg hdiag hisBad hg0 h2.1 h1.2.2.2.2.1
    h1.2.2.2.2.2.1 h1.2.2.2.2.2.2
  let w1 := (shortcutBadVertices isBad w).ret
  have hw1_all : ∀ v : Fin n, v ∈ w1 :=
    fun v => h3.2.2.1 v (mem_of_isEulerCircuit h2.1 (h1.2.2.2.1 v g0))
  have h4 := shortcutGoodVertices_spec hnonneg hdiag h3.1 h3.2.1 hw1_all h3.2.2.2.1
  have hw1_len : w1.length ≤ w.length := by
    dsimp only [w1]
    cases hw_eq : w with
    | nil => simp [shortcutBadVertices]
    | cons x rest =>
      cases hrest_eq : rest with
      | nil => simp [shortcutBadVertices]
      | cons a tl =>
        simp only [shortcutBadVertices, TimeM.ret_bind, TimeM.ret_pure, List.length_cons,
          List.length_append, List.length_nil]
        have hsub : ∀ (k : ℕ) (L : List (Fin n)), (skipDupBadAux isBad
            (findKeepIdxAux isBad x 0 x (a :: tl).dropLast (fun _ => 0) (fun _ => false)).ret
            k L).ret.length ≤ L.length := by
          intro k L; induction L generalizing k with
          | nil => simp [skipDupBadAux]
          | cons y ys ihl =>
            simp only [skipDupBadAux, TimeM.ret_bind, List.length_cons]
            split_ifs
            · exact (ihl (k + 1)).trans (Nat.le_succ _)
            · simp only [TimeM.ret_bind, TimeM.ret_pure, List.length_cons]
              have := ihl (k + 1); omega
        have := hsub 0 (a :: tl).dropLast
        simp only [List.length_dropLast, List.length_cons] at this
        omega
  simp only [shortCut, TimeM.ret_bind, TimeM.time_bind]
  change IsTour n (shortcutGoodVertices g0 w1).ret ∧
    tourCost c (shortcutGoodVertices g0 w1).ret ≤ edgeListCost c (C ++ F ++ M) ∧
    (removeBadDoubleEdges isBad C F M).time +
      ((zipperEulerCircuit H' g0).time +
        ((shortcutBadVertices isBad w).time + (shortcutGoodVertices g0 w1).time)) ≤
    18 * (C ++ F ++ M).length + 12
  refine ⟨h4.1, ?_, ?_⟩
  · have hcost_w : edgeListCost c w.consecutivePairs = edgeListCost c H' :=
      sum_map_consecutivePairs_eq hsymm h2.1
    linarith [h4.2, h3.2.2.2.2, h1.2.1]
  · have ht1 := removeBadDoubleEdges_time isBad C F M
    have ht2 : (zipperEulerCircuit H' g0).time ≤ 12 * H'.length + 6 := h2.2
    have ht3 := shortcutBadVertices_time_le isBad w
    have ht4 := shortcutGoodVertices_time_le g0 w1
    have hH'le : H'.length ≤ (C ++ F ++ M).length := h1.1
    have hCFM : C.length + M.length + F.length = (C ++ F ++ M).length := by
      simp only [List.length_append]; omega
    omega

/-! ### Metric Christofides base case (`V^b = ∅`, `n ≥ 1`) -/

/-- Christofides' `3/2`-approximation algorithm for metric TSP (`badVertices c = ∅`, `n ≥ 1`),
built from `primRootedMSF`, `computeOddDegreeVerts`, `edmondsMinWeightPerfectMatching`,
`zipperEulerCircuit`, and `shortcutGoodVertices`, running in `O(n⁴)` time. -/
noncomputable def metricChristofides {n : ℕ} (hn : 0 < n) (c : Fin n → Fin n → ℝ) :
    TimeM ℕ (List (Fin n)) := do
  let r0 : Fin n := ⟨0, hn⟩
  let F ← primRootedMSF c (List.finRange n) [r0]
  let O ← computeOddDegreeVerts F
  let M ← edmondsMinWeightPerfectMatching c O
  let w ← zipperEulerCircuit (F ++ M) r0
  shortcutGoodVertices r0 w

/-- Any valid tour `opt` on `n ≥ 1` vertices yields a spanning tree (`opt.consecutivePairs`) of
cost `≤ tourCost c opt`. -/
private theorem isRootedSpanningForest_tour_consecutivePairs {n : ℕ} (hn : 0 < n)
    {c : Fin n → Fin n → ℝ} (hnonneg : ∀ u v, 0 ≤ c u v)
    {opt : List (Fin n)} (hopt : IsTour n opt) (r0 : Fin n) :
    IsRootedSpanningForest (List.finRange n).toFinset [r0].toFinset opt.consecutivePairs ∧
    edgeListCost c opt.consecutivePairs ≤ tourCost c opt := by
  have hnd_opt : opt.Nodup := hopt.nodup_iff.mpr (List.nodup_finRange n)
  have hmem_opt : ∀ x : Fin n, x ∈ opt := fun x => hopt.mem_iff.mpr (List.mem_finRange x)
  have hlen_opt : opt.length = n := hopt.length_eq.trans (List.length_finRange)
  have hcp_mem : ∀ (L : List (Fin n)) (e : Fin n × Fin n), L.Nodup → e ∈ L.consecutivePairs →
      e.1 ≠ e.2 := by
    intro L; induction L with
    | nil => intro e _ he; simp at he
    | cons a rest ih =>
      intro e hnd he
      cases rest with
      | nil => simp at he
      | cons b tl =>
        rw [List.nodup_cons] at hnd
        simp only [List.consecutivePairs_cons_cons, List.mem_cons] at he
        rcases he with rfl | htl
        · intro hEq; dsimp only at hEq; exact hnd.1 (hEq ▸ List.mem_cons_self)
        · exact ih e hnd.2 htl
  have hconn_cp : ∀ (L : List (Fin n)) (u v : Fin n), u ∈ L → v ∈ L →
      Relation.EqvGen (fun a b => (a, b) ∈ L.consecutivePairs) u v := by
    intro L; induction L with
    | nil => intro u _ hu; simp at hu
    | cons a rest ih =>
      intro u v hu hv
      cases rest with
      | nil =>
        simp only [List.mem_singleton] at hu hv; subst hu; subst hv; exact .refl _
      | cons b tl =>
        have hmono : ∀ x y, Relation.EqvGen (fun p q => (p, q) ∈ (b :: tl).consecutivePairs) x y →
            Relation.EqvGen (fun p q => (p, q) ∈ (a :: b :: tl).consecutivePairs) x y :=
          fun x y h => Relation.EqvGen.mono (fun _ _ hpq => List.mem_cons_of_mem _ hpq) x y h
        have hab : Relation.EqvGen (fun p q => (p, q) ∈ (a :: b :: tl).consecutivePairs) a b :=
          .rel _ _ List.mem_cons_self
        rcases List.mem_cons.mp hu with rfl | hu'
        · rcases List.mem_cons.mp hv with rfl | hv'
          · exact .refl _
          · exact .trans _ _ _ hab (hmono _ _ (ih b v List.mem_cons_self hv'))
        · rcases List.mem_cons.mp hv with rfl | hv'
          · exact .symm _ _ (.trans _ _ _ hab (hmono _ _ (ih b u List.mem_cons_self hu')))
          · exact hmono _ _ (ih u v hu' hv')
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    exact ⟨by simp, by simp, hcp_mem opt e hnd_opt he⟩
  · rw [length_consecutivePairs, hlen_opt, List.toFinset_card_of_nodup (List.nodup_finRange n),
      List.length_finRange]
    simp; omega
  · intro v _
    exact ⟨r0, by simp, hconn_cp opt v r0 (hmem_opt v) (hmem_opt r0)⟩
  · cases hopt_eq : opt with
    | nil => rw [hopt_eq] at hlen_opt; simp at hlen_opt; omega
    | cons a tl =>
      rw [tourCost_cons_eq_edgeListCost]
      cases tl with
      | nil => simp [hnonneg a a]
      | cons b rest =>
        have hsplit : ∀ (x : Fin n) (L : List (Fin n)) (hne : L ≠ []),
            ((x :: L) ++ [a]).consecutivePairs =
              (x :: L).consecutivePairs ++ [(L.getLast hne, a)] := by
          intro x L
          induction L generalizing x with
          | nil => intro hne; exact absurd rfl hne
          | cons y ys ihl =>
            intro _
            cases ys with
            | nil => simp
            | cons z zs =>
              have hrec := ihl y (List.cons_ne_nil z zs)
              simp only [List.cons_append, List.consecutivePairs_cons_cons,
                List.getLast_cons (List.cons_ne_nil z zs)] at hrec ⊢
              rw [hrec]
        rw [hsplit a (b :: rest) (List.cons_ne_nil b rest), edgeListCost_append,
          edgeListCost_singleton]
        linarith [hnonneg ((b :: rest).getLast (List.cons_ne_nil b rest)) a]

/-- Correctness, `3/2`-approximation ratio, and `O(n⁴)` time bound for `metricChristofides`
when `badVertices c = ∅`. -/
theorem metricChristofides_spec_and_time {n : ℕ} (hn : 0 < n) {c : Fin n → Fin n → ℝ}
    (hsymm : ∀ u v, c u v = c v u) (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0)
    (hmetric : badVertices c = ∅) :
    IsTour n (metricChristofides hn c).ret ∧
    (∀ opt : List (Fin n), IsTour n opt →
      tourCost c (metricChristofides hn c).ret ≤ (3 / 2 : ℝ) * tourCost c opt) ∧
    (metricChristofides hn c).time ≤ 100 * (n ^ 4 + 1) := by
  let r0 : Fin n := ⟨0, hn⟩
  have hF_min := primRootedMSF_isMinRootedSpanningForest hsymm (List.nodup_finRange n)
    (List.nodup_singleton r0) (List.cons_ne_nil _ _) (fun r _ => List.mem_finRange r)
  let F := (primRootedMSF c (List.finRange n) [r0]).ret
  have hFlen : F.length + 1 = n := by
    have h1 := hF_min.1.length_add_card
    rw [List.toFinset_card_of_nodup (List.nodup_finRange n), List.length_finRange] at h1
    simpa using h1
  let O := (computeOddDegreeVerts F).ret
  have hOeq : O = oddDegreeVerts F := computeOddDegreeVerts_ret F
  have hOnd : O.Nodup := hOeq ▸ nodup_oddDegreeVerts F
  have hOev : Even O.length := hOeq ▸ even_length_oddDegreeVerts F
  have hOlen : O.length ≤ n := hOeq ▸ length_oddDegreeVerts_le F
  have hMspec := edmondsMinWeightPerfectMatching_spec hnonneg hsymm hOnd hOev
  let M := (edmondsMinWeightPerfectMatching c O).ret
  have hMlen : M.length ≤ n := by
    have h1 : (endpoints M).length = O.length := hMspec.1.length_eq
    rw [length_endpoints] at h1; omega
  have hev : ∀ v : Fin n, Even (degree (F ++ M) v) :=
    even_degree_append_matching (hOeq ▸ hMspec.1)
  have hconn : ∀ v : Fin n, Relation.EqvGen (fun a b => (a, b) ∈ F ++ M) v r0 := by
    intro v
    obtain ⟨r, hr, hvr⟩ := hF_min.1.reaches_root v (by simp)
    have hrr0 : r = r0 := by simpa using hr
    subst hrr0
    exact Relation.EqvGen.mono (fun _ _ h => List.mem_append.mpr (Or.inl h)) _ _ hvr
  have hEul := zipperEulerCircuit_spec_and_time (H := F ++ M) (u := r0) hev (fun e _ => hconn e.1)
  let w := (zipperEulerCircuit (F ++ M) r0).ret
  have hw_len : w.length = (F ++ M).length + 1 := by
    have hcp : w.consecutivePairs.length = (F ++ M).length := by
      have := hEul.1.perm.length_eq; simp only [List.length_map] at this; exact this
    have hhd : w.head? = some r0 := hEul.1.head
    have hne : w ≠ [] := by intro h; rw [h] at hhd; simp at hhd
    have hpos : 1 ≤ w.length := List.length_pos_of_ne_nil hne
    have := length_consecutivePairs w
    omega
  have hw_all : ∀ v : Fin n, v ∈ w :=
    fun v => mem_of_isEulerCircuit hEul.1 (hconn v)
  have hSC := shortcutGoodVertices_spec hnonneg hdiag hEul.1.head hEul.1.getLast hw_all
    (fun b hb => by rw [hmetric] at hb; simp at hb)
  simp only [metricChristofides, TimeM.ret_bind, TimeM.time_bind]
  change IsTour n (shortcutGoodVertices r0 w).ret ∧
    (∀ opt : List (Fin n), IsTour n opt →
      tourCost c (shortcutGoodVertices r0 w).ret ≤ (3 / 2 : ℝ) * tourCost c opt) ∧
    (primRootedMSF c (List.finRange n) [r0]).time +
      ((computeOddDegreeVerts F).time +
        ((edmondsMinWeightPerfectMatching c O).time +
          ((zipperEulerCircuit (F ++ M) r0).time + (shortcutGoodVertices r0 w).time))) ≤
    100 * (n ^ 4 + 1)
  refine ⟨hSC.1, ?_, ?_⟩
  · intro opt hopt
    obtain ⟨hTopt, hTcost⟩ := isRootedSpanningForest_tour_consecutivePairs hn hnonneg hopt r0
    have hFcost : edgeListCost c F ≤ tourCost c opt :=
      (hF_min.2 opt.consecutivePairs hTopt).trans hTcost
    have hMcost : edgeListCost c M ≤ tourCost c opt / 2 :=
      cost_minPerfectMatching_le_half_opt_of_sep hnonneg hdiag hopt hOnd hOev
        (fun e _ _ heb => by rw [hmetric] at heb; simp at heb) hMspec.2.1
    have hEcost : edgeListCost c w.consecutivePairs = edgeListCost c (F ++ M) :=
      sum_map_consecutivePairs_eq hsymm hEul.1
    rw [edgeListCost_append] at hEcost
    linarith [hSC.2]
  · have ht1 : (primRootedMSF c (List.finRange n) [r0]).time ≤ 4 * n ^ 2 := by
      have := primRootedMSF_time_le c (List.finRange n) [r0] (by simp; omega)
      simpa using this
    have ht2 : (computeOddDegreeVerts F).time = F.length + n := computeOddDegreeVerts_time F
    have ht3 : (edmondsMinWeightPerfectMatching c O).time ≤ 65 * (O.length ^ 4 + 1) :=
      hMspec.2.2
    have hO4 : O.length ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left hOlen 4
    have ht4 : (zipperEulerCircuit (F ++ M) r0).time ≤ 12 * (F ++ M).length + 6 := hEul.2
    have ht5 : (shortcutGoodVertices r0 w).time ≤ w.length := shortcutGoodVertices_time_le r0 w
    have hFMlen : (F ++ M).length ≤ 2 * n := by simp only [List.length_append]; omega
    have hn_le_n2 : n ≤ n ^ 2 := by
      have hpow : n ^ 2 = n * n := by ring
      rw [hpow]; nlinarith
    have hn2_le_n4 : n ^ 2 ≤ n ^ 4 := by
      have hpow : n ^ 4 = n ^ 2 * n ^ 2 := by ring
      rw [hpow]; nlinarith
    have hn_le_n4 : n ≤ n ^ 4 := hn_le_n2.trans hn2_le_n4
    omega

end Papers.arxiv_2407_08392
