module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Cabello, Panos Giannopoulos,
   "Searching in Euclidean Spaces with Predictions", arXiv:2408.04964,
   https://arxiv.org/abs/2408.04964. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04964.Prelims

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Searching in Euclidean Spaces with Predictions — Single-Step Search & Causal Engines

Formalization of Lemma `lem:onestep` (`main.tex:825-845`) from Section 4 of Sergio Cabello and
Panos Giannopoulos, "Searching in Euclidean Spaces with Predictions" (`arXiv:2408.04964`),
together with the fixed-slot causal list-search engine, generic dyadic-state causality, and
low-dimensional snake-grid tour machinery used to prove Theorems `thm:knownc` and `thm:unknownc`.

## Main definitions

* `Papers.arxiv_2408_04964.firstHit`: least index in a candidate list achieving `f q ≤ τ`.
* `Papers.arxiv_2408_04964.listSearchPath`: fixed-slot causal polygonal search path.
* `Papers.arxiv_2408_04964.canonicalNetList`: canonical finite `r / (2 * c)`-net list of
  `B(p, r)`.
* `Papers.arxiv_2408_04964.oneStepPath` and `Papers.arxiv_2408_04964.oneStepSucceeded`:
  the single-step net-search path and success predicate.
* `Papers.arxiv_2408_04964.snakeList` and `Papers.arxiv_2408_04964.gridPoint`: snake-order
  grid traversal of `[-r, r]^d`.

## Main results

* `Papers.arxiv_2408_04964.oneStepPath_causal`: online prefix causality of `oneStepPath`.
* `Papers.arxiv_2408_04964.oneStep_search`: Lemma `lem:onestep` (`main.tex:800-813` in v2; cf.
  `825-845` in v1).
* `Papers.arxiv_2408_04964.dyadicConcat_causal`: prefix causality for dyadic-concatenated
  stateful search strategies.
-/

public section

namespace Papers.arxiv_2408_04964

open scoped ENNReal unitInterval Topology
open Filter Set

/-! ### Generic causal list-search step -/

/-- Least index `i < L.length` where `f L[i] ≤ τ`, or `none` if no such index exists. -/
noncomputable def firstHit {d : ℕ} (L : List (EuclideanSpace ℝ (Fin d)))
    (τ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Option ℕ := by
  classical
  exact if h : ∃ i, ∃ _ : i < L.length, f L[i] ≤ τ then some (Nat.find h) else none

/-- Characterization of `firstHit L τ f = some i₀`. -/
theorem firstHit_eq_some_iff {d : ℕ} {L : List (EuclideanSpace ℝ (Fin d))}
    {τ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {i₀ : ℕ} :
    firstHit L τ f = some i₀ ↔
      ∃ hi : i₀ < L.length, f L[i₀] ≤ τ ∧ ∀ j (hj : j < i₀), τ < f L[j] := by
  classical
  unfold firstHit
  split_ifs with h
  · constructor
    · intro heq
      have hi₀ : Nat.find h = i₀ := Option.some.inj heq
      have hspec := Nat.find_spec h
      rw [hi₀] at hspec
      obtain ⟨hi, hle⟩ := hspec
      refine ⟨hi, hle, fun j hj => ?_⟩
      have hmin := Nat.find_min h (hi₀.symm ▸ hj)
      push Not at hmin
      exact hmin (hj.trans hi)
    · rintro ⟨hi, hle, hlt⟩
      congr 1
      refine le_antisymm ?_ ?_
      · exact Nat.find_min' h ⟨hi, hle⟩
      · by_contra hlt'
        push Not at hlt'
        obtain ⟨hfi, hfle⟩ := Nat.find_spec h
        linarith [hlt (Nat.find h) hlt']
  · constructor
    · intro h1; cases h1
    · rintro ⟨hi, hle, _⟩
      exact (h ⟨i₀, hi, hle⟩).elim

/-- Characterization of `firstHit L τ f = none`. -/
theorem firstHit_eq_none_iff {d : ℕ} {L : List (EuclideanSpace ℝ (Fin d))}
    {τ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    firstHit L τ f = none ↔ ∀ i (hi : i < L.length), τ < f L[i] := by
  classical
  unfold firstHit
  split_ifs with h
  · constructor
    · intro h1; cases h1
    · intro hall
      obtain ⟨i, hi, hle⟩ := h
      linarith [hall i hi]
  · constructor
    · intro _ i hi
      by_contra hle
      push Not at hle
      exact h ⟨i, hi, hle⟩
    · intro _; rfl

/-- Vertices of the fixed-slot causal list-search path starting at `p` through `L`, stopping at
the first `q ∈ L` with `f q ≤ τ` (and holding constant for the remaining slots) or returning
to `p` on the final slot if no hit occurs. -/
noncomputable def listSearchVertices {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) (L : List (EuclideanSpace ℝ (Fin d)))
    (τ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Fin (L.length + 2) → EuclideanSpace ℝ (Fin d) := fun k =>
  if k.val = 0 then p
  else
    match firstHit L τ f with
    | some i₀ =>
      if hi : i₀ < L.length then
        if i₀ + 1 ≤ k.val then L[i₀]
        else if hk : k.val - 1 < L.length then L[k.val - 1]
        else p
      else p
    | none =>
      if hk : k.val - 1 < L.length then L[k.val - 1]
      else p

/-- Fixed-slot causal continuous path searching `L` from `p` with threshold `τ`. -/
noncomputable def listSearchPath {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) (L : List (EuclideanSpace ℝ (Fin d)))
    (τ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    C(I, EuclideanSpace ℝ (Fin d)) :=
  polygonalPath (Nat.succ_pos L.length) (listSearchVertices p L τ f)

/-- `listSearchPath` starts at `p`. -/
@[simp]
theorem listSearchPath_zero {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) (L : List (EuclideanSpace ℝ (Fin d)))
    (τ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    listSearchPath p L τ f 0 = p := by
  simp [listSearchPath, listSearchVertices]

/-- Grid value of `listSearchPath` at slot `i + 1` before any earlier hit. -/
theorem listSearchPath_at_before {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) (L : List (EuclideanSpace ℝ (Fin d)))
    (τ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {i : ℕ} (hi : i < L.length) (hno : ∀ j (hj : j < i), τ < f L[j]) :
    listSearchPath p L τ f
      ⟨((i + 1 : ℕ) : ℝ) / (L.length + 1 : ℕ), by
        refine ⟨by positivity, (div_le_one (Nat.cast_pos.mpr (Nat.succ_pos L.length))).mpr ?_⟩
        exact_mod_cast (by omega : i + 1 ≤ L.length + 1)⟩ = L[i] := by
  unfold listSearchPath
  have hgrid := polygonalPath_at_grid (Nat.succ_pos L.length) (listSearchVertices p L τ f)
    ⟨i + 1, by omega⟩
  refine hgrid.trans ?_
  unfold listSearchVertices
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  cases hfh : firstHit L τ f with
  | none =>
    simp only [Nat.add_sub_cancel, hi, ↓reduceDIte]
  | some i₀ =>
    obtain ⟨hi₀, hle, _⟩ := firstHit_eq_some_iff.mp hfh
    have hge : i ≤ i₀ := by
      by_contra hlt
      push Not at hlt
      linarith [hno i₀ hlt]
    simp only [hi₀, ↓reduceDIte]
    rcases hge.eq_or_lt with rfl | hlt
    · simp only [le_refl, ↓reduceIte]
    · have hnot : ¬ i₀ + 1 ≤ i + 1 := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel, hi, ↓reduceDIte]

/-- Endpoint of `listSearchPath` when a hit occurs at `i₀`. -/
theorem listSearchPath_one_of_hit {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) (L : List (EuclideanSpace ℝ (Fin d)))
    (τ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {i₀ : ℕ} (hfh : firstHit L τ f = some i₀) :
    ∃ hi : i₀ < L.length, listSearchPath p L τ f 1 = L[i₀] ∧ f L[i₀] ≤ τ := by
  obtain ⟨hi₀, hle, _⟩ := firstHit_eq_some_iff.mp hfh
  refine ⟨hi₀, ?_, hle⟩
  unfold listSearchPath
  rw [polygonalPath_one]
  unfold listSearchVertices
  have hne : L.length + 1 ≠ 0 := Nat.succ_ne_zero L.length
  have hle' : i₀ + 1 ≤ L.length + 1 := by omega
  simp only [hne, ↓reduceIte, hfh, hi₀, ↓reduceDIte, hle']

/-- Endpoint of `listSearchPath` when no hit occurs: the path returns to `p`. -/
theorem listSearchPath_one_of_none {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) (L : List (EuclideanSpace ℝ (Fin d)))
    (τ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hfh : firstHit L τ f = none) :
    listSearchPath p L τ f 1 = p := by
  unfold listSearchPath
  rw [polygonalPath_one]
  unfold listSearchVertices
  have hne : L.length + 1 ≠ 0 := Nat.succ_ne_zero L.length
  have hnot : ¬ (L.length + 1) - 1 < L.length := by omega
  simp only [hne, ↓reduceIte, hfh, hnot, ↓reduceDIte]

private theorem listSearchVertices_mem {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) (L : List (EuclideanSpace ℝ (Fin d)))
    (τ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin (L.length + 2)) :
    listSearchVertices p L τ f k = p ∨ listSearchVertices p L τ f k ∈ L := by
  unfold listSearchVertices
  by_cases hk0 : k.val = 0
  · simp only [hk0, ↓reduceIte]; exact Or.inl trivial
  · simp only [hk0, ↓reduceIte]
    cases firstHit L τ f with
    | none =>
      by_cases hk : k.val - 1 < L.length
      · simp only [hk, ↓reduceDIte]; exact Or.inr (List.getElem_mem hk)
      · simp only [hk, ↓reduceDIte]; exact Or.inl trivial
    | some i₀ =>
      by_cases hi : i₀ < L.length
      · simp only [hi, ↓reduceDIte]
        by_cases hle : i₀ + 1 ≤ k.val
        · simp only [hle, ↓reduceIte]; exact Or.inr (List.getElem_mem hi)
        · simp only [hle, ↓reduceIte]
          by_cases hk : k.val - 1 < L.length
          · simp only [hk, ↓reduceDIte]; exact Or.inr (List.getElem_mem hk)
          · simp only [hk, ↓reduceDIte]; exact Or.inl trivial
      · simp only [hi, ↓reduceDIte]; exact Or.inl trivial

/-- Convex containment for `listSearchPath`. -/
theorem listSearchPath_mem_convex {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) (L : List (EuclideanSpace ℝ (Fin d)))
    (τ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : Convex ℝ C)
    (hp : p ∈ C) (hL : ∀ q ∈ L, q ∈ C) (t : I) :
    listSearchPath p L τ f t ∈ C := by
  refine polygonalPath_mem_convex (Nat.succ_pos L.length) _ hC (fun k => ?_) t
  rcases listSearchVertices_mem p L τ f k with h1 | h2
  · rw [h1]; exact hp
  · exact hL _ h2

/-- Online prefix causality of `listSearchPath`: agreement on `[0, s]` for `s < 1` forces
trajectory agreement on `[0, s + δ]` for some `δ > 0`. -/
theorem listSearchPath_causal {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) (L : List (EuclideanSpace ℝ (Fin d)))
    (τ : ℝ) {f g : EuclideanSpace ℝ (Fin d) → ℝ} (s : I) (hs : (s : ℝ) < 1)
    (hfg : ∀ u ≤ s, f (listSearchPath p L τ f u) = g (listSearchPath p L τ f u)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : I, (u : ℝ) ≤ (s : ℝ) + δ →
      listSearchPath p L τ f u = listSearchPath p L τ g u := by
  let m : ℕ := L.length + 1
  have hm : 0 < m := Nat.succ_pos L.length
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsm_lt : (s : ℝ) * (m : ℝ) < m := by nlinarith
  have hfl_lt : ⌊(s : ℝ) * (m : ℝ)⌋₊ < m :=
    (Nat.floor_lt (mul_nonneg s.2.1 hm_pos.le)).mpr hsm_lt
  let J : ℕ := ⌊(s : ℝ) * (m : ℝ)⌋₊ + 1
  have hJm : J ≤ m := hfl_lt
  have hsJ_lt : (s : ℝ) < (J : ℝ) / m := by
    rw [lt_div_iff₀ hm_pos]
    dsimp [J]
    push_cast
    exact Nat.lt_floor_add_one ((s : ℝ) * (m : ℝ))
  have hgrid_le (i : ℕ) (hi : i + 1 ≤ J - 1) :
      ((i + 1 : ℕ) : ℝ) / m ≤ (s : ℝ) := by
    rw [div_le_iff₀ hm_pos]
    have h1 : i + 1 ≤ ⌊(s : ℝ) * (m : ℝ)⌋₊ := by
      dsimp [J] at hi
      omega
    exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (by have := s.2.1; positivity))
  have hfg_idx (i : ℕ) (hiL : i < L.length) (hiJ : i + 1 ≤ J - 1)
      (hno : ∀ j (hj : j < i), τ < f L[j]) :
      f L[i] = g L[i] := by
    let tTime : I := ⟨((i + 1 : ℕ) : ℝ) / m, by
      refine ⟨by positivity, (div_le_one hm_pos).mpr ?_⟩
      exact_mod_cast (by omega : i + 1 ≤ m)⟩
    have ht_le : tTime ≤ s := hgrid_le i hiJ
    have hval : listSearchPath p L τ f tTime = L[i] :=
      listSearchPath_at_before p L τ f hiL hno
    have h := hfg tTime ht_le
    rwa [hval] at h
  have hv_before (h : EuclideanSpace ℝ (Fin d) → ℝ) {i : ℕ} (hi : i < L.length)
      (hno : ∀ j (hj : j < i), τ < h L[j]) :
      listSearchVertices p L τ h ⟨i + 1, by omega⟩ = L[i] := by
    have h1 := listSearchPath_at_before p L τ h hi hno
    unfold listSearchPath at h1
    rwa [polygonalPath_at_grid (Nat.succ_pos L.length) _ ⟨i + 1, by omega⟩] at h1
  have hv_eq : ∀ k : Fin (m + 1), k.val ≤ J →
      listSearchVertices p L τ f k = listSearchVertices p L τ g k := by
    intro k hkJ
    rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
    · simp only [listSearchVertices, hk0, ↓reduceIte]
    · by_cases hk1 : k.val = 1
      · have hval1 (h : EuclideanSpace ℝ (Fin d) → ℝ) :
            listSearchVertices p L τ h k = if hL : 0 < L.length then L[0] else p := by
          by_cases hL : 0 < L.length
          · simp only [hL, ↓reduceDIte]
            have h1 := hv_before h hL (fun j hj => (Nat.not_lt_zero j hj).elim)
            convert h1 using 2
            ext; exact hk1
          · simp only [hL, ↓reduceDIte]
            unfold listSearchVertices
            simp only [hk1, one_ne_zero, ↓reduceIte]
            cases firstHit L τ h with
            | none => simp only [Nat.sub_self, hL, ↓reduceDIte]
            | some i₀ =>
              have hni : ¬ i₀ < L.length := by omega
              simp only [hni, ↓reduceDIte]
        rw [hval1 f, hval1 g]
      · have hk2 : 2 ≤ k.val := by omega
        by_cases hhit : ∃ i, ∃ _ : i < L.length, i + 1 < k.val ∧ f L[i] ≤ τ
        · classical
          let i₀ := Nat.find hhit
          have ⟨hi₀L, hi₀k, hfi₀⟩ := Nat.find_spec hhit
          have hno_f : ∀ j (hj : j < i₀), τ < f L[j] := by
            intro j hj
            have hmin := Nat.find_min hhit hj
            push Not at hmin
            exact hmin (hj.trans hi₀L) (by omega)
          have hfh_f : firstHit L τ f = some i₀ :=
            firstHit_eq_some_iff.mpr ⟨hi₀L, hfi₀, hno_f⟩
          have hno_g : ∀ j (hj : j < i₀), τ < g L[j] := by
            intro j hj
            have heq := hfg_idx j (hj.trans hi₀L) (by omega)
              (fun j' hj' => hno_f j' (hj'.trans hj))
            rw [← heq]
            exact hno_f j hj
          have hgi₀ : g L[i₀] ≤ τ := by
            rw [← hfg_idx i₀ hi₀L (by omega) hno_f]
            exact hfi₀
          have hfh_g : firstHit L τ g = some i₀ :=
            firstHit_eq_some_iff.mpr ⟨hi₀L, hgi₀, hno_g⟩
          unfold listSearchVertices
          have hk_ne : k.val ≠ 0 := by omega
          simp only [hk_ne, ↓reduceIte, hfh_f, hfh_g]
        · push Not at hhit
          have hno_f : ∀ j (hjL : j < L.length), j + 1 < k.val → τ < f L[j] := hhit
          have hno_g : ∀ j (hjL : j < L.length), j + 1 < k.val → τ < g L[j] := by
            intro j hjL hjk
            have heq := hfg_idx j hjL (by omega)
              (fun j' hj' => hno_f j' (hj'.trans hjL) (by omega))
            rw [← heq]
            exact hno_f j hjL hjk
          by_cases hkL : k.val - 1 < L.length
          · have hkf : listSearchVertices p L τ f k = L[k.val - 1] := by
              have h := hv_before f hkL (fun j hj => hno_f j (hj.trans hkL) (by omega))
              convert h using 2
              ext; dsimp; omega
            have hkg : listSearchVertices p L τ g k = L[k.val - 1] := by
              have h := hv_before g hkL (fun j hj => hno_g j (hj.trans hkL) (by omega))
              convert h using 2
              ext; dsimp; omega
            rw [hkf, hkg]
          · have hfh_f : firstHit L τ f = none :=
              firstHit_eq_none_iff.mpr (fun j hjL => hno_f j hjL (by omega))
            have hfh_g : firstHit L τ g = none :=
              firstHit_eq_none_iff.mpr (fun j hjL => hno_g j hjL (by omega))
            unfold listSearchVertices
            have hk_ne : k.val ≠ 0 := by omega
            simp only [hk_ne, ↓reduceIte, hfh_f, hfh_g, hkL, ↓reduceDIte]
  refine ⟨(J : ℝ) / m - (s : ℝ), sub_pos.mpr hsJ_lt, fun u hu => ?_⟩
  exact polygonalPath_eq_of_eq_le hm hJm hv_eq (by linarith)

/-- Ball length bound for `listSearchPath`: when every candidate lies in `B(p, r)`, the total
length is at most `2 * L.length * r`. -/
theorem pathLength_listSearchPath_ball_le {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) (L : List (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 0 ≤ r) (hL : ∀ q ∈ L, q ∈ Metric.closedBall p r)
    (τ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    pathLength (listSearchPath p L τ f) ≤ ENNReal.ofReal (2 * (L.length : ℝ) * r) := by
  unfold listSearchPath
  refine (pathLength_polygonalPath_le (Nat.succ_pos L.length) _).trans ?_
  rcases Nat.eq_zero_or_pos L.length with hL0 | hLpos
  · have hconst : ∀ k : Fin (L.length + 2), listSearchVertices p L τ f k = p := fun k => by
      rcases listSearchVertices_mem p L τ f k with h1 | h2
      · exact h1
      · exfalso
        have hmem := h2
        revert hmem
        generalize listSearchVertices p L τ f k = x
        rw [List.eq_nil_of_length_eq_zero hL0]
        simp
    simp [hconst]
  · have hdist_p (q : EuclideanSpace ℝ (Fin d)) (hq : q ∈ L) : dist p q ≤ r := by
      rw [dist_comm]
      exact Metric.mem_closedBall.mp (hL q hq)
    have hdist_two (q₁ q₂ : EuclideanSpace ℝ (Fin d)) (hq₁ : q₁ ∈ L) (hq₂ : q₂ ∈ L) :
        dist q₁ q₂ ≤ 2 * r := by
      linarith [dist_triangle q₁ p q₂, hdist_p q₁ hq₁, hdist_p q₂ hq₂, dist_comm p q₁]
    have hterm_le (k : Fin (L.length + 1)) :
        edist (listSearchVertices p L τ f k.castSucc) (listSearchVertices p L τ f k.succ) ≤
          ENNReal.ofReal (if k.val = 0 ∨ k.val = L.length then r else 2 * r) := by
      rw [edist_dist]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hk0 : k.val = 0
      · simp only [hk0, true_or, ↓reduceIte]
        have h0 : listSearchVertices p L τ f k.castSucc = p := by
          simp [listSearchVertices, hk0]
        rw [h0]
        rcases listSearchVertices_mem p L τ f k.succ with heq | hq
        · rw [heq, dist_self]; exact hr
        · exact hdist_p _ hq
      · by_cases hkL : k.val = L.length
        · simp only [hkL, or_true, ↓reduceIte]
          cases hfh : firstHit L τ f with
          | none =>
            have h1 : listSearchVertices p L τ f k.succ = p := by
              unfold listSearchVertices
              have hne : k.succ.val ≠ 0 := by simp [hkL]
              have hnot : ¬ k.succ.val - 1 < L.length := by simp [hkL]
              simp only [hne, ↓reduceIte, hfh, hnot, ↓reduceDIte]
            rw [h1, dist_comm]
            rcases listSearchVertices_mem p L τ f k.castSucc with heq | hq
            · rw [heq, dist_self]; exact hr
            · exact hdist_p _ hq
          | some i₀ =>
            obtain ⟨hi₀, _, _⟩ := firstHit_eq_some_iff.mp hfh
            have hsame :
                listSearchVertices p L τ f k.castSucc = listSearchVertices p L τ f k.succ := by
              unfold listSearchVertices
              have hne1 : k.castSucc.val ≠ 0 := by simp [hk0]
              have hne2 : k.succ.val ≠ 0 := by simp [hkL]
              have hle1 : i₀ + 1 ≤ k.castSucc.val := by simp [hkL]; omega
              have hle2 : i₀ + 1 ≤ k.succ.val := by simp [hkL]; omega
              simp only [hne1, hne2, ↓reduceIte, hfh, hi₀, ↓reduceDIte, hle1, hle2]
            rw [hsame, dist_self]
            exact hr
        · simp only [hk0, hkL, or_self, ↓reduceIte]
          rcases listSearchVertices_mem p L τ f k.castSucc with h1 | h1 <;>
            rcases listSearchVertices_mem p L τ f k.succ with h2 | h2
          · rw [h1, h2, dist_self]; positivity
          · rw [h1]; linarith [hdist_p _ h2]
          · rw [h2, dist_comm]; linarith [hdist_p _ h1]
          · exact hdist_two _ _ h1 h2
    calc ∑ k : Fin (L.length + 1),
          edist (listSearchVertices p L τ f k.castSucc) (listSearchVertices p L τ f k.succ)
        ≤ ∑ k : Fin (L.length + 1),
            ENNReal.ofReal (if k.val = 0 ∨ k.val = L.length then r else 2 * r) :=
          Finset.sum_le_sum fun k _ => hterm_le k
      _ = ENNReal.ofReal (∑ k : Fin (L.length + 1),
            (if k.val = 0 ∨ k.val = L.length then r else 2 * r)) := by
          symm
          refine ENNReal.ofReal_sum_of_nonneg fun k _ => by split_ifs <;> positivity
      _ = ENNReal.ofReal (2 * (L.length : ℝ) * r) := by
          congr 1
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, true_or, ↓reduceIte, Fin.val_succ,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or]
          have hfin : ∑ i : Fin L.length,
                (if i.val + 1 = L.length then r else 2 * r) =
                ((L.length - 1 : ℕ) : ℝ) * (2 * r) + r := by
            let i₀ : Fin L.length := ⟨L.length - 1, by omega⟩
            have hpred : ∀ i : Fin L.length, (i.val + 1 = L.length) ↔ i = i₀ := fun i => by
              constructor
              · intro h; ext; dsimp [i₀]; omega
              · intro h; rw [h]; dsimp [i₀]; omega
            have hcongr : ∑ i : Fin L.length, (if i.val + 1 = L.length then r else 2 * r) =
                ∑ i : Fin L.length, (if i = i₀ then r else 2 * r) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases h : i = i₀
              · have h1 : i.val + 1 = L.length := (hpred i).mpr h
                simp only [h1, ↓reduceIte]
                simp only [h, ↓reduceIte]
              · have h1 : i.val + 1 ≠ L.length := mt (hpred i).mp h
                simp only [h1, ↓reduceIte]
                simp only [h, ↓reduceIte]
            rw [hcongr, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
              nsmul_eq_mul]
            have hcard1 : (Finset.univ.filter (fun i : Fin L.length => i = i₀)).card = 1 := by
              rw [Finset.filter_eq']
              simp
            have hcard2 :
                (Finset.univ.filter (fun i : Fin L.length => ¬ i = i₀)).card = L.length - 1 := by
              have hdisj : Disjoint
                  (Finset.univ.filter (fun i : Fin L.length => i = i₀))
                  (Finset.univ.filter (fun i : Fin L.length => ¬ i = i₀)) :=
                Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
              have hunion :
                  Finset.univ.filter (fun i : Fin L.length => i = i₀) ∪
                    Finset.univ.filter (fun i : Fin L.length => ¬ i = i₀) = Finset.univ :=
                Finset.filter_union_filter_not_eq _ _
              have htot := Finset.card_union_of_disjoint hdisj
              rw [hunion, Finset.card_univ, Fintype.card_fin, hcard1] at htot
              omega
            rw [hcard1, hcard2]
            push_cast
            ring
          have hlen_sub : ((L.length - 1 : ℕ) : ℝ) = (L.length : ℝ) - 1 := by
            rw [Nat.cast_sub hLpos, Nat.cast_one]
          rw [hfin, hlen_sub]
          ring

/-! ### Canonical `ε`-net list and Lemma `lem:onestep` (`main.tex:825-845`) -/

/-- Canonical finite list enumerating a tight `r / (2 * c)`-net of `B(p, r)` (for `r > 0, c ≥ 1`),
or the empty list if `r ≤ 0`. Depends only on `(p, r, c)`. -/
noncomputable def canonicalNetList {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) (r c : ℝ) : List (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if h : 0 < r ∧ 1 ≤ c then
    (exists_epsNet_closedBall_tight p (r := r) (ε := r / (2 * c))
      (div_pos h.1 (by linarith : (0 : ℝ) < 2 * c))
      (by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * c)]
        nlinarith [h.1, h.2])).choose.toList
  else []

/-- Empty canonical net when `r = 0`. -/
theorem canonicalNetList_zero {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
    canonicalNetList p 0 c = [] := by
  unfold canonicalNetList
  simp

/-- Covering, containment, and cardinality properties of `canonicalNetList`. -/
theorem canonicalNetList_spec {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) {r c : ℝ} (hr : 0 < r) (hc : 1 ≤ c) :
    let L := canonicalNetList p r c
    (∀ q ∈ L, q ∈ Metric.closedBall p r) ∧
    (∀ x ∈ Metric.closedBall p r, ∃ q ∈ L, dist x q ≤ r / (2 * c)) ∧
    ((L.length : ℝ) ≤ (1 + 4 * c) ^ d) ∧
    ((L.length : ℝ) ≤ (5 * c) ^ d) := by
  classical
  have hcond : 0 < r ∧ 1 ≤ c := ⟨hr, hc⟩
  have hε : 0 < r / (2 * c) := div_pos hr (by linarith)
  have hεr : r / (2 * c) ≤ r := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * c)]
    nlinarith
  set N := (exists_epsNet_closedBall_tight p (r := r) (ε := r / (2 * c)) hε hεr).choose
  have hspec := (exists_epsNet_closedBall_tight p (r := r) (ε := r / (2 * c)) hε hεr).choose_spec
  have hLeq : canonicalNetList p r c = N.toList := by
    unfold canonicalNetList
    exact dite_eq_left_of_eq_true (eq_true hcond)
  rw [hLeq]
  have hcard : (N.toList.length : ℝ) = (N.card : ℝ) := by
    rw [Finset.length_toList]
  have h14 : 1 + 2 * r / (r / (2 * c)) = 1 + 4 * c := by
    field_simp [hr.ne', (show (0 : ℝ) < c by linarith).ne']
    ring
  have htight : (N.toList.length : ℝ) ≤ (1 + 4 * c) ^ d := by
    rw [hcard, ← h14]
    exact hspec.2.2
  have hloose : (N.toList.length : ℝ) ≤ (5 * c) ^ d :=
    htight.trans (pow_le_pow_left₀ (by positivity) (by linarith) d)
  refine ⟨fun q hq => hspec.1.mem_closedBall (Finset.mem_toList.mp hq),
    fun x hx => ?_, htight, hloose⟩
  obtain ⟨q, hq, hxq⟩ := hspec.1.exists_dist_le hx
  exact ⟨q, Finset.mem_toList.mpr hq, hxq⟩

/-- Single-step search path from `p` with guess `c ≥ 1` (`main.tex:825-888`). -/
noncomputable def oneStepPath {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    C(I, EuclideanSpace ℝ (Fin d)) :=
  listSearchPath p (canonicalNetList p (f p) c) (f p / 2) f

/-- `oneStepPath` starts at `p`. -/
@[simp]
theorem oneStepPath_zero {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    oneStepPath p c f 0 = p :=
  listSearchPath_zero _ _ _ _

/-- Whether the single-step search from `p` with guess `c` found a halving point (Outcome 1). -/
noncomputable def oneStepSucceeded {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  f p ≤ 0 ∨ (firstHit (canonicalNetList p (f p) c) (f p / 2) f).isSome

/-- Characterization of `oneStepSucceeded`. -/
theorem oneStepSucceeded_iff {d : ℕ}
    {p : EuclideanSpace ℝ (Fin d)} {c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    oneStepSucceeded p c f ↔
      f p ≤ 0 ∨ (firstHit (canonicalNetList p (f p) c) (f p / 2) f).isSome :=
  Iff.rfl

/-- Express `oneStepPath` as `listSearchPath`. -/
theorem oneStepPath_eq {d : ℕ}
    (p : EuclideanSpace ℝ (Fin d)) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    oneStepPath p c f = listSearchPath p (canonicalNetList p (f p) c) (f p / 2) f := by
  rfl

/-- Online prefix causality of `oneStepPath`: if two prediction functions `f` and `g` agree at
every point visited along `oneStepPath p c f` up to time `s < 1`, then `oneStepPath p c f` and
`oneStepPath p c g` agree identically on `[0, s + δ]` for some `δ > 0`. -/
theorem oneStepPath_causal {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (s : I) (hs : (s : ℝ) < 1)
    (hfg : ∀ u ≤ s, f (oneStepPath p c f u) = g (oneStepPath p c f u)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : I, (u : ℝ) ≤ (s : ℝ) + δ →
      oneStepPath p c f u = oneStepPath p c g u := by
  have hp : f p = g p := by
    have h0 := hfg 0 (Set.Icc.coe_nonneg s)
    rwa [oneStepPath_zero] at h0
  rw [oneStepPath_eq, oneStepPath_eq, ← hp]
  exact listSearchPath_causal p (canonicalNetList p (f p) c) (f p / 2) s hs
    (by simpa only [oneStepPath_eq] using hfg)

/-- **Lemma `lem:onestep`** (`main.tex:800-813` in v2; cf. `825-845` in v1): from `p` under a
`c*`-prediction `f` for target `t` with guessed factor `c ≥ 1`, the causal online path
`oneStepPath p c f` starts at `p`, has length at most `2 * (5 * c)^d * f(p)`, stays in
`B(t, 2 * f(p))`, and satisfies either `f(oneStepPath p c f 1) ≤ f(p) / 2` or
`oneStepPath p c f 1 = p ∧ c < c*`. -/
theorem oneStep_search {d : ℕ} {cStar c : ℝ} (hc : 1 ≤ c)
    {t p : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsCPrediction cStar t f) :
    oneStepPath p c f 0 = p ∧
    pathLength (oneStepPath p c f) ≤ ENNReal.ofReal (2 * (5 * c) ^ d * f p) ∧
    (f (oneStepPath p c f 1) ≤ f p / 2 ∨ (oneStepPath p c f 1 = p ∧ c < cStar)) ∧
    (∀ s : I, dist (oneStepPath p c f s) t ≤ 2 * f p) := by
  refine ⟨oneStepPath_zero p c f, ?_, ?_, ?_⟩
  · have hfp_nn : 0 ≤ f p := hf.nonneg p
    unfold oneStepPath
    rcases hfp_nn.eq_or_lt with hfp0 | hfp_pos
    · have hL0 : canonicalNetList p (f p) c = [] := by
        rw [← hfp0]; exact canonicalNetList_zero p c
      have hlen := pathLength_listSearchPath_ball_le p (canonicalNetList p (f p) c)
        hfp_nn (by simp [hL0]) (f p / 2) f
      simpa [hL0, ← hfp0] using hlen
    · obtain ⟨hsub, _, _, h5⟩ := canonicalNetList_spec p hfp_pos hc
      refine (pathLength_listSearchPath_ball_le p _ hfp_nn hsub _ f).trans ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hmul := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 2 by norm_num)
      exact mul_le_mul_of_nonneg_right hmul hfp_nn
  · have hfp_nn : 0 ≤ f p := hf.nonneg p
    unfold oneStepPath
    rcases hfp_nn.eq_or_lt with hfp0 | hfp_pos
    · left
      have hL0 : canonicalNetList p (f p) c = [] := by
        rw [← hfp0]; exact canonicalNetList_zero p c
      have hnone : firstHit (canonicalNetList p (f p) c) (f p / 2) f = none := by
        rw [hL0, firstHit_eq_none_iff]; intro i hi; simp at hi
      have h1 := listSearchPath_one_of_none p (canonicalNetList p (f p) c) (f p / 2) f hnone
      rw [h1, ← hfp0]
      norm_num
    · cases hfh : firstHit (canonicalNetList p (f p) c) (f p / 2) f with
      | some i₀ =>
        left
        obtain ⟨_, h1, hle⟩ := listSearchPath_one_of_hit p _ _ f hfh
        rw [h1]
        exact hle
      | none =>
        right
        refine ⟨listSearchPath_one_of_none p _ _ f hfh, ?_⟩
        obtain ⟨_, hcov, _, _⟩ := canonicalNetList_spec p hfp_pos hc
        have ht_in : t ∈ Metric.closedBall p (f p) := by
          rw [Metric.mem_closedBall, dist_comm]
          exact hf.dist_le p
        obtain ⟨q, hqL, hqt⟩ := hcov t ht_in
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqL
        have hgt : f p / 2 < f (canonicalNetList p (f p) c)[i] :=
          (firstHit_eq_none_iff.mp hfh) i hi
        have hle_cstar : f (canonicalNetList p (f p) c)[i] ≤ cStar * (f p / (2 * c)) := by
          have hcstar_nn : 0 ≤ cStar := by
            by_contra hneg
            push Not at hneg
            have h1 := hf.dist_le (canonicalNetList p (f p) c)[i]
            have h2 := hf.le_mul_dist (canonicalNetList p (f p) c)[i]
            have h3 : 0 < dist (canonicalNetList p (f p) c)[i] t := by
              by_contra h0
              have h0' : dist (canonicalNetList p (f p) c)[i] t = 0 :=
                le_antisymm (le_of_not_gt h0) dist_nonneg
              have heq : (canonicalNetList p (f p) c)[i] = t := dist_eq_zero.mp h0'
              rw [heq, hf.apply_target] at hgt
              linarith
            nlinarith
          have hdist : dist (canonicalNetList p (f p) c)[i] t ≤ f p / (2 * c) := by
            rwa [dist_comm]
          exact (hf.le_mul_dist _).trans (mul_le_mul_of_nonneg_left hdist hcstar_nn)
        by_contra hle_c
        push Not at hle_c
        have hcpos : 0 < c := by linarith
        have hbound : cStar * (f p / (2 * c)) ≤ f p / 2 := by
          have h1 : cStar * (f p / (2 * c)) = (cStar / c) * (f p / 2) := by
            field_simp [hcpos.ne']
          rw [h1]
          have hdiv : cStar / c ≤ 1 := (div_le_one hcpos).mpr hle_c
          nlinarith
        linarith
  · intro s
    have hfp_nn : 0 ≤ f p := hf.nonneg p
    unfold oneStepPath
    have hsub : ∀ q ∈ canonicalNetList p (f p) c, q ∈ Metric.closedBall p (f p) := by
      rcases hfp_nn.eq_or_lt with hfp0 | hfp_pos
      · intro q hq
        have hL0 : canonicalNetList p (f p) c = [] := by
          rw [← hfp0]; exact canonicalNetList_zero p c
        rw [hL0] at hq
        simp at hq
      · exact (canonicalNetList_spec p hfp_pos hc).1
    have hmem := listSearchPath_mem_convex p (canonicalNetList p (f p) c) (f p / 2) f
      (convex_closedBall p (f p)) (Metric.mem_closedBall_self hfp_nn) hsub s
    rw [Metric.mem_closedBall] at hmem
    linarith [dist_triangle (listSearchPath p (canonicalNetList p (f p) c) (f p / 2) f s) p t,
      hf.dist_le p]

/-! ### Generic dyadic-state causality lemma -/

/-- Online prefix causality for stateful dyadic-concatenated strategies: agreement up to any
time `s < 1` forces trajectory agreement on `[0, s + δ]` for some `δ > 0`. -/
theorem dyadicConcat_causal {d : ℕ} {State : Type*}
    (initState : State)
    (stepState : State → (EuclideanSpace ℝ (Fin d) → ℝ) → State)
    (stagePath : State → (EuclideanSpace ℝ (Fin d) → ℝ) → C(I, EuclideanSpace ℝ (Fin d)))
    (hcausal_stage : ∀ st f g (r : I), (r : ℝ) < 1 →
      (∀ u ≤ r, f (stagePath st f u) = g (stagePath st f u)) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ u : I, (u : ℝ) ≤ (r : ℝ) + δ → stagePath st f u = stagePath st g u)
    (hcausal_step : ∀ st f g,
      (∀ u : I, f (stagePath st f u) = g (stagePath st f u)) →
      stepState st f = stepState st g)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {tLimF tLimG : EuclideanSpace ℝ (Fin d)}
    (stateSeq : (EuclideanSpace ℝ (Fin d) → ℝ) → ℕ → State)
    (hseq0 : ∀ h, stateSeq h 0 = initState)
    (hseqS : ∀ h n, stateSeq h (n + 1) = stepState (stateSeq h n) h)
    (hmatchF : ∀ n, stagePath (stateSeq f n) f 1 = stagePath (stateSeq f (n + 1)) f 0)
    (hlimF : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ s : I, dist (stagePath (stateSeq f n) f s) tLimF ≤ ε)
    (hmatchG : ∀ n, stagePath (stateSeq g n) g 1 = stagePath (stateSeq g (n + 1)) g 0)
    (hlimG : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ s : I, dist (stagePath (stateSeq g n) g s) tLimG ≤ ε)
    (s : I) (hs : (s : ℝ) < 1)
    (hfg : ∀ u ≤ s,
      f (dyadicConcat (fun n => stagePath (stateSeq f n) f) hmatchF tLimF hlimF u) =
      g (dyadicConcat (fun n => stagePath (stateSeq f n) f) hmatchF tLimF hlimF u)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : I, (u : ℝ) ≤ (s : ℝ) + δ →
      dyadicConcat (fun n => stagePath (stateSeq f n) f) hmatchF tLimF hlimF u =
      dyadicConcat (fun n => stagePath (stateSeq g n) g) hmatchG tLimG hlimG u := by
  let πF := dyadicConcat (fun n => stagePath (stateSeq f n) f) hmatchF tLimF hlimF
  let πG := dyadicConcat (fun n => stagePath (stateSeq g n) g) hmatchG tLimG hlimG
  have hslot_time (n : ℕ) (v : I) :
      dyadicPt n ≤ dyadicPt n + (v : ℝ) * (1 / 2 : ℝ) ^ (n + 1) ∧
      dyadicPt n + (v : ℝ) * (1 / 2 : ℝ) ^ (n + 1) ≤ dyadicPt (n + 1) := by
    have hsub := dyadicPt_succ_sub n
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
    exact ⟨by nlinarith [v.2.1], by nlinarith [v.2.2]⟩
  have hslot_val (h : EuclideanSpace ℝ (Fin d) → ℝ)
      (hmatch : ∀ n, stagePath (stateSeq h n) h 1 = stagePath (stateSeq h (n + 1)) h 0)
      (tL : EuclideanSpace ℝ (Fin d))
      (hlim : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ r : I, dist (stagePath (stateSeq h n) h r) tL ≤ ε)
      (n : ℕ) (v : I) :
      dyadicConcat (fun k => stagePath (stateSeq h k) h) hmatch tL hlim
        ⟨dyadicPt n + (v : ℝ) * (1 / 2 : ℝ) ^ (n + 1),
          ⟨(dyadicPt_mem n).1.trans (hslot_time n v).1,
           (hslot_time n v).2.trans (dyadicPt_mem (n + 1)).2.le⟩⟩ =
        stagePath (stateSeq h n) h v := by
    rw [dyadicConcat_eq_on_slot _ hmatch tL hlim n (hslot_time n v).1 (hslot_time n v).2]
    congr 1
    ext
    dsimp
    have hmul : (1 / 2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
    calc (dyadicPt n + (v : ℝ) * (1 / 2 : ℝ) ^ (n + 1) - dyadicPt n) * 2 ^ (n + 1)
        = (v : ℝ) * ((1 / 2 : ℝ) ^ (n + 1) * 2 ^ (n + 1)) := by ring
      _ = (v : ℝ) := by rw [hmul, mul_one]
  have hstate_eq : ∀ n : ℕ, dyadicPt n ≤ (s : ℝ) → stateSeq f n = stateSeq g n := by
    intro n
    induction n with
    | zero => intro _; rw [hseq0 f, hseq0 g]
    | succ n ih =>
      intro hn
      have hprev : stateSeq f n = stateSeq g n :=
        ih ((dyadicPt_strictMono (Nat.lt_succ_self n)).le.trans hn)
      rw [hseqS f n, hseqS g n, ← hprev]
      refine hcausal_step (stateSeq f n) f g fun v => ?_
      let tV : I := ⟨dyadicPt n + (v : ℝ) * (1 / 2 : ℝ) ^ (n + 1),
        ⟨(dyadicPt_mem n).1.trans (hslot_time n v).1,
         (hslot_time n v).2.trans (dyadicPt_mem (n + 1)).2.le⟩⟩
      have htV_le : tV ≤ s := (hslot_time n v).2.trans hn
      have h := hfg tV htV_le
      rwa [hslot_val f hmatchF tLimF hlimF n v] at h
  have hle_s : ∀ u : I, u ≤ s → πF u = πG u := by
    intro u hus
    have hu1 : (u : ℝ) < 1 := (show (u : ℝ) ≤ (s : ℝ) from hus).trans_lt hs
    obtain ⟨n, hn1, hn2⟩ := exists_dyadic_slot u.2.1 hu1
    have hst : stateSeq f n = stateSeq g n := hstate_eq n (hn1.trans hus)
    let r : I := ⟨((u : ℝ) - dyadicPt n) * 2 ^ (n + 1), dyadicRescale_mem hn1 hn2.le⟩
    have hr_lt1 : (r : ℝ) < 1 := by
      change ((u : ℝ) - dyadicPt n) * 2 ^ (n + 1) < 1
      have hsub := dyadicPt_succ_sub n
      have hpow : (0 : ℝ) < 2 ^ (n + 1) := by positivity
      have hmul : (1 / 2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
      calc ((u : ℝ) - dyadicPt n) * 2 ^ (n + 1)
          < (dyadicPt (n + 1) - dyadicPt n) * 2 ^ (n + 1) := by nlinarith
        _ = 1 := by rw [hsub, hmul]
    have hr_agree : ∀ v ≤ r,
        f (stagePath (stateSeq f n) f v) = g (stagePath (stateSeq f n) f v) := by
      intro v hv
      let tV : I := ⟨dyadicPt n + (v : ℝ) * (1 / 2 : ℝ) ^ (n + 1),
        ⟨(dyadicPt_mem n).1.trans (hslot_time n v).1,
         (hslot_time n v).2.trans (dyadicPt_mem (n + 1)).2.le⟩⟩
      have htV_le : tV ≤ s := by
        have hvr : (v : ℝ) ≤ ((u : ℝ) - dyadicPt n) * 2 ^ (n + 1) := hv
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
        have hmul : 2 ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
        have h1 : (v : ℝ) * (1 / 2 : ℝ) ^ (n + 1) ≤ (u : ℝ) - dyadicPt n := by
          calc (v : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
              ≤ ((u : ℝ) - dyadicPt n) * 2 ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) :=
                mul_le_mul_of_nonneg_right hvr hpos
            _ = ((u : ℝ) - dyadicPt n) * (2 ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1)) := by ring
            _ = (u : ℝ) - dyadicPt n := by rw [hmul, mul_one]
        change dyadicPt n + (v : ℝ) * (1 / 2 : ℝ) ^ (n + 1) ≤ (s : ℝ)
        have hus' : (u : ℝ) ≤ (s : ℝ) := hus
        linarith
      have h := hfg tV htV_le
      rwa [hslot_val f hmatchF tLimF hlimF n v] at h
    obtain ⟨δ₀, hδ₀, hstage⟩ := hcausal_stage (stateSeq f n) f g r hr_lt1 hr_agree
    change dyadicConcat _ hmatchF tLimF hlimF u = dyadicConcat _ hmatchG tLimG hlimG u
    rw [dyadicConcat_eq_on_slot _ hmatchF tLimF hlimF n hn1 hn2.le,
      dyadicConcat_eq_on_slot _ hmatchG tLimG hlimG n hn1 hn2.le, ← hst]
    exact hstage r (by linarith)
  obtain ⟨n, hn1, hn2⟩ := exists_dyadic_slot s.2.1 hs
  have hst : stateSeq f n = stateSeq g n := hstate_eq n hn1
  let r : I := ⟨((s : ℝ) - dyadicPt n) * 2 ^ (n + 1), dyadicRescale_mem hn1 hn2.le⟩
  have hr_lt1 : (r : ℝ) < 1 := by
    change ((s : ℝ) - dyadicPt n) * 2 ^ (n + 1) < 1
    have hsub := dyadicPt_succ_sub n
    have hpow : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have hmul : (1 / 2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
    calc ((s : ℝ) - dyadicPt n) * 2 ^ (n + 1)
        < (dyadicPt (n + 1) - dyadicPt n) * 2 ^ (n + 1) := by nlinarith
      _ = 1 := by rw [hsub, hmul]
  have hr_agree : ∀ v ≤ r,
      f (stagePath (stateSeq f n) f v) = g (stagePath (stateSeq f n) f v) := by
    intro v hv
    let tV : I := ⟨dyadicPt n + (v : ℝ) * (1 / 2 : ℝ) ^ (n + 1),
      ⟨(dyadicPt_mem n).1.trans (hslot_time n v).1,
       (hslot_time n v).2.trans (dyadicPt_mem (n + 1)).2.le⟩⟩
    have htV_le : tV ≤ s := by
      have hvr : (v : ℝ) ≤ ((s : ℝ) - dyadicPt n) * 2 ^ (n + 1) := hv
      have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
      have hmul : 2 ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
      have h1 : (v : ℝ) * (1 / 2 : ℝ) ^ (n + 1) ≤ (s : ℝ) - dyadicPt n := by
        calc (v : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
            ≤ ((s : ℝ) - dyadicPt n) * 2 ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) :=
              mul_le_mul_of_nonneg_right hvr hpos
          _ = ((s : ℝ) - dyadicPt n) * (2 ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1)) := by ring
          _ = (s : ℝ) - dyadicPt n := by rw [hmul, mul_one]
      change dyadicPt n + (v : ℝ) * (1 / 2 : ℝ) ^ (n + 1) ≤ (s : ℝ)
      linarith
    have h := hfg tV htV_le
    rwa [hslot_val f hmatchF tLimF hlimF n v] at h
  obtain ⟨δ₀, hδ₀, hstage⟩ := hcausal_stage (stateSeq f n) f g r hr_lt1 hr_agree
  let δ : ℝ := min (dyadicPt (n + 1) - (s : ℝ)) (δ₀ * (1 / 2 : ℝ) ^ (n + 1))
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hn2) (by positivity)
  refine ⟨δ, hδ_pos, fun u hu => ?_⟩
  by_cases hus : (u : ℝ) ≤ (s : ℝ)
  · exact hle_s u hus
  · have hu_lo : dyadicPt n ≤ (u : ℝ) := hn1.trans (le_of_not_ge hus)
    have hu_hi : (u : ℝ) ≤ dyadicPt (n + 1) := by
      have h1 : δ ≤ dyadicPt (n + 1) - (s : ℝ) := min_le_left _ _
      linarith
    let v : I := ⟨((u : ℝ) - dyadicPt n) * 2 ^ (n + 1), dyadicRescale_mem hu_lo hu_hi⟩
    have hv_le : (v : ℝ) ≤ (r : ℝ) + δ₀ := by
      change ((u : ℝ) - dyadicPt n) * 2 ^ (n + 1) ≤
        ((s : ℝ) - dyadicPt n) * 2 ^ (n + 1) + δ₀
      have h1 : δ ≤ δ₀ * (1 / 2 : ℝ) ^ (n + 1) := min_le_right _ _
      have hmul : (1 / 2 : ℝ) ^ (n + 1) * 2 ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
      have hpow : (0 : ℝ) ≤ 2 ^ (n + 1) := by positivity
      calc ((u : ℝ) - dyadicPt n) * 2 ^ (n + 1)
          = ((s : ℝ) - dyadicPt n) * 2 ^ (n + 1) + ((u : ℝ) - (s : ℝ)) * 2 ^ (n + 1) := by ring
        _ ≤ ((s : ℝ) - dyadicPt n) * 2 ^ (n + 1) + δ * 2 ^ (n + 1) := by
            gcongr; linarith
        _ ≤ ((s : ℝ) - dyadicPt n) * 2 ^ (n + 1) +
            (δ₀ * (1 / 2 : ℝ) ^ (n + 1)) * 2 ^ (n + 1) := by gcongr
        _ = ((s : ℝ) - dyadicPt n) * 2 ^ (n + 1) + δ₀ := by
            rw [mul_assoc, hmul, mul_one]
    change dyadicConcat _ hmatchF tLimF hlimF u = dyadicConcat _ hmatchG tLimG hlimG u
    rw [dyadicConcat_eq_on_slot _ hmatchF tLimF hlimF n hu_lo hu_hi,
      dyadicConcat_eq_on_slot _ hmatchG tLimG hlimG n hu_lo hu_hi, ← hst]
    exact hstage v hv_le

/-! ### Snake-order grid for low dimensions (`d = 1, 2, 3`) -/

/-- Recursive snake (boustrophedon) enumeration of `Fin d → Fin k` (`k ≥ 1`) in which consecutive
grid tuples differ in at most one coordinate by at most `1`. -/
def snakeList (k : ℕ) : (d : ℕ) → List (Fin d → Fin k)
  | 0 => [Fin.elim0]
  | d + 1 =>
    let prev := snakeList k d
    (List.finRange k).flatMap fun i =>
      (if i.val % 2 = 0 then prev else prev.reverse).map (Fin.cons i)

/-- Length of `snakeList k d` is `k ^ d`. -/
theorem snakeList_length (k : ℕ) : ∀ d : ℕ, (snakeList k d).length = k ^ d
  | 0 => rfl
  | d + 1 => by
    simp only [snakeList, List.length_flatMap, List.length_map]
    have hlen (i : Fin k) :
        (if i.val % 2 = 0 then snakeList k d else (snakeList k d).reverse).length = k ^ d := by
      split_ifs <;> simp [snakeList_length k d]
    have hmap : ((List.finRange k).map fun i =>
        (if i.val % 2 = 0 then snakeList k d else (snakeList k d).reverse).length) =
        List.replicate k (k ^ d) := by
      simp only [hlen, List.map_const', List.length_finRange]
    rw [hmap, List.sum_replicate, smul_eq_mul, pow_succ']

/-- Every tuple `u : Fin d → Fin k` occurs in `snakeList k d`. -/
theorem mem_snakeList (k : ℕ) : ∀ {d : ℕ} (u : Fin d → Fin k), u ∈ snakeList k d
  | 0, u => by
    simp only [snakeList, List.mem_singleton]
    ext i
    exact Fin.elim0 i
  | d + 1, u => by
    simp only [snakeList, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    refine ⟨u 0, Fin.tail u, ?_, Fin.cons_self_tail u⟩
    split_ifs
    · exact mem_snakeList k (Fin.tail u)
    · exact List.mem_reverse.mpr (mem_snakeList k (Fin.tail u))

/-- Two grid tuples in `(Fin k)^d` are adjacent if they differ in at most one coordinate, and by
at most `1` there. -/
private def GridAdj {k d : ℕ} (u v : Fin d → Fin k) : Prop :=
  ∃ j₀ : Fin d, (∀ j, j ≠ j₀ → u j = v j) ∧
    |(u j₀ : ℝ) - (v j₀ : ℝ)| ≤ 1

private theorem gridAdj_symm {k d : ℕ} {u v : Fin d → Fin k} (h : GridAdj u v) :
    GridAdj v u := by
  obtain ⟨j₀, hrest, hstep⟩ := h
  refine ⟨j₀, fun j hj => (hrest j hj).symm, ?_⟩
  rw [abs_sub_comm]
  exact hstep

private theorem gridAdj_cons_same {k d : ℕ} (i : Fin k) {u v : Fin d → Fin k}
    (h : GridAdj u v) : GridAdj (Fin.cons i u) (Fin.cons i v) := by
  obtain ⟨j₀, hrest, hstep⟩ := h
  refine ⟨j₀.succ, fun j => ?_, by simpa using hstep⟩
  refine Fin.cases (fun _ => by simp) (fun j' hj => ?_) j
  simp only [Fin.cons_succ]
  exact hrest j' (fun heq => hj (congrArg Fin.succ heq))

private theorem gridAdj_cons_step {k d : ℕ} {i₁ i₂ : Fin k}
    (hi : |(i₁.val : ℝ) - (i₂.val : ℝ)| ≤ 1)
    (u : Fin d → Fin k) : GridAdj (Fin.cons i₁ u) (Fin.cons i₂ u) := by
  refine ⟨0, fun j => ?_, by simpa using hi⟩
  refine Fin.cases (fun hj => (hj rfl).elim) (fun j' _ => by simp) j

private theorem isChain_snakeList (k : ℕ) (hk : 0 < k) :
    ∀ {d : ℕ}, 0 < d →
      (snakeList k d).IsChain GridAdj := by
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd'
    · have hlist : snakeList k 1 =
          (List.finRange k).map (fun (i : Fin k) => (Fin.cons i Fin.elim0 : Fin 1 → Fin k)) := by
        have hstep : ∀ l : List (Fin k),
            l.flatMap (fun (i : Fin k) =>
              (if i.val % 2 = 0 then snakeList k 0 else (snakeList k 0).reverse).map
                (Fin.cons i)) =
            l.map (fun (i : Fin k) => (Fin.cons i Fin.elim0 : Fin 1 → Fin k)) := by
          intro l
          induction l with
          | nil => rfl
          | cons a t iht =>
            rw [List.flatMap_cons, List.map_cons, iht]
            simp [snakeList]
        exact hstep (List.finRange k)
      rw [hlist, List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_map, List.length_finRange] at hi
      simp only [List.getElem_map, List.getElem_finRange]
      refine gridAdj_cons_step ?_ Fin.elim0
      simp only [Fin.val_cast]
      push_cast
      rw [show (i : ℝ) - ((i : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
    · have hprev_chain : (snakeList k d).IsChain GridAdj := ih hd'
      have hrev_chain : (snakeList k d).reverse.IsChain GridAdj :=
        List.isChain_reverse.mpr (hprev_chain.imp (fun _ _ h => gridAdj_symm h))
      have hprev_ne : snakeList k d ≠ [] := by
        intro hnil
        have hlen := snakeList_length k d
        rw [hnil, List.length_nil] at hlen
        have : 0 < k ^ d := pow_pos hk d
        omega
      let blk : Fin k → List (Fin (d + 1) → Fin k) := fun i =>
        (if i.val % 2 = 0 then snakeList k d else (snakeList k d).reverse).map (Fin.cons i)
      have hblk_ne (i : Fin k) : blk i ≠ [] := by
        dsimp only [blk]
        split_ifs <;> simp [hprev_ne]
      have hmap_chain (i : Fin k) {l : List (Fin d → Fin k)} (hl : l.IsChain GridAdj) :
          (l.map (Fin.cons i)).IsChain GridAdj := by
        rw [List.isChain_iff_getElem] at hl ⊢
        intro m hm
        simp only [List.length_map] at hm
        simp only [List.getElem_map]
        exact gridAdj_cons_same i (hl m hm)
      have hblk_chain (i : Fin k) : (blk i).IsChain GridAdj := by
        dsimp only [blk]
        split_ifs
        · exact hmap_chain i hprev_chain
        · exact hmap_chain i hrev_chain
      have hjoin (m : ℕ) (hm : m + 1 < k) :
          GridAdj ((blk ⟨m, by omega⟩).getLast (hblk_ne _))
            ((blk ⟨m + 1, hm⟩).head (hblk_ne _)) := by
        dsimp only [blk]
        by_cases hev : m % 2 = 0
        · have hodd : (m + 1) % 2 ≠ 0 := by omega
          simp only [hev, hodd, ↓reduceIte, List.getLast_map, List.head_map, List.head_reverse]
          refine gridAdj_cons_step ?_ _
          push_cast
          rw [show (m : ℝ) - ((m : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
        · have hev' : (m + 1) % 2 = 0 := by omega
          simp only [hev, hev', ↓reduceIte, List.getLast_map, List.head_map, List.getLast_reverse]
          refine gridAdj_cons_step ?_ _
          push_cast
          rw [show (m : ℝ) - ((m : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
      have hflat : ∀ n (hn : n ≤ k),
          ((List.finRange k).take n |>.flatMap blk).IsChain GridAdj ∧
          (∀ hne : 0 < n,
            ((List.finRange k).take n |>.flatMap blk).getLast? =
              some ((blk ⟨n - 1, by omega⟩).getLast (hblk_ne _))) := by
        intro n
        induction n with
        | zero =>
          intro _
          exact ⟨by simp, fun h => (Nat.lt_irrefl 0 h).elim⟩
        | succ n ihN =>
          intro hn
          obtain ⟨hch, hlast⟩ := ihN (by omega)
          have htake : (List.finRange k).take (n + 1) =
              (List.finRange k).take n ++ [⟨n, by omega⟩] := by
            rw [List.take_succ_eq_append_getElem (by simp; omega)]
            simp
          rw [htake, List.flatMap_append, List.flatMap_singleton]
          refine ⟨?_, ?_⟩
          · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
            · simpa using hblk_chain ⟨0, by omega⟩
            · rw [List.isChain_append]
              refine ⟨hch, hblk_chain ⟨n, by omega⟩, fun a ha b hb => ?_⟩
              rw [hlast hn_pos] at ha
              have ha_eq : a = (blk ⟨n - 1, by omega⟩).getLast (hblk_ne _) :=
                Option.some.inj ha.symm
              have hb_eq : b = (blk ⟨n, by omega⟩).head (hblk_ne _) := by
                rw [List.head?_eq_some_head (hblk_ne _)] at hb
                exact Option.some.inj hb.symm
              rw [ha_eq, hb_eq]
              have hblk_eq : (⟨n - 1 + 1, by omega⟩ : Fin k) = ⟨n, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hhead_eq : ∀ {x y : Fin k}, x = y →
                  (blk x).head (hblk_ne x) = (blk y).head (hblk_ne y) := by
                rintro x _ rfl; rfl
              rw [← hhead_eq hblk_eq]
              exact hjoin (n - 1) (by omega)
          · intro _
            rw [List.getLast?_append_of_ne_nil _ (hblk_ne _),
              List.getLast?_eq_some_getLast (hblk_ne _)]
            simp
      have hres := (hflat k le_rfl).1
      rw [show (List.finRange k).take k = List.finRange k by
        rw [List.take_of_length_le (by simp)]] at hres
      exact hres

/-- Map a grid tuple `u : Fin d → Fin k` to the corresponding cell center inside `[-r, r]^d`
shifted by `p`. -/
noncomputable def gridPoint {d k : ℕ} (p : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (u : Fin d → Fin k) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d => p.ofLp j - r + (2 * ((u j).val : ℝ) + 1) * (r / (k : ℝ)))

/-- Every grid center lies within distance `√d * r` of `p`. -/
theorem dist_gridPoint_self_le {d k : ℕ} (hk : 0 < k)
    (p : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) (u : Fin d → Fin k) :
    dist (gridPoint p r u) p ≤ Real.sqrt (d : ℝ) * r := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [dist_eq_norm]
  have hsq : ‖gridPoint p r u - p‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * r) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    have hcoord (j : Fin d) : ‖(gridPoint p r u - p).ofLp j‖ ^ 2 ≤ r ^ 2 := by
      simp only [gridPoint, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have hrew :
          p.ofLp j - r + (2 * ((u j).val : ℝ) + 1) * (r / (k : ℝ)) - p.ofLp j =
            ((2 * ((u j).val : ℝ) + 1) / (k : ℝ) - 1) * r := by
        field_simp [hk_pos.ne']
        ring
      rw [hrew, mul_pow]
      have hu1 : (0 : ℝ) ≤ (u j).val := Nat.cast_nonneg _
      have hu2 : ((u j).val : ℝ) + 1 ≤ k := by exact_mod_cast (u j).isLt
      have hfrac1 : 0 ≤ (2 * ((u j).val : ℝ) + 1) / (k : ℝ) := by positivity
      have hfrac2 : (2 * ((u j).val : ℝ) + 1) / (k : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hk_pos]
        linarith
      have hsq1 : ((2 * ((u j).val : ℝ) + 1) / (k : ℝ) - 1) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg r]
    calc ∑ j : Fin d, ‖(gridPoint p r u - p).ofLp j‖ ^ 2
        ≤ ∑ _j : Fin d, r ^ 2 := Finset.sum_le_sum fun j _ => hcoord j
      _ = (d : ℝ) * r ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_sq_le_sq hsq (by positivity)

private theorem dist_gridPoint_of_adj {d k : ℕ} (hk : 0 < k)
    (p : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r)
    {u v : Fin d → Fin k} (hadj : GridAdj u v) :
    dist (gridPoint p r u) (gridPoint p r v) ≤ 2 * r / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  obtain ⟨j₀, hrest, hstep⟩ := hadj
  rw [dist_eq_norm]
  have hsq : ‖gridPoint p r u - gridPoint p r v‖ ^ 2 ≤ (2 * r / (k : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hzero : ∀ j ∈ Finset.univ, j ≠ j₀ →
        ‖(gridPoint p r u - gridPoint p r v).ofLp j‖ ^ 2 = 0 := by
      intro j _ hj
      simp [gridPoint, hrest j hj]
    rw [Finset.sum_eq_single j₀ hzero (by simp)]
    simp only [gridPoint, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hdiff :
        p.ofLp j₀ - r + (2 * ((u j₀).val : ℝ) + 1) * (r / (k : ℝ)) -
          (p.ofLp j₀ - r + (2 * ((v j₀).val : ℝ) + 1) * (r / (k : ℝ))) =
          (((u j₀).val : ℝ) - ((v j₀).val : ℝ)) * (2 * r / (k : ℝ)) := by
      field_simp [hk_pos.ne']
      ring
    rw [hdiff, mul_pow]
    have hstep_sq : (((u j₀).val : ℝ) - ((v j₀).val : ℝ)) ^ 2 ≤ 1 := by
      have : |((u j₀).val : ℝ) - ((v j₀).val : ℝ)| ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hstep 2
      simpa [sq_abs] using this
    nlinarith [sq_nonneg (2 * r / (k : ℝ))]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Every point of `B(p, r)` is within distance `√d * (r / k)` of some grid center. -/
theorem exists_gridPoint_near {d k : ℕ} (hk : 0 < k)
    (p : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.closedBall p r) :
    ∃ u : Fin d → Fin k, dist x (gridPoint p r u) ≤ Real.sqrt (d : ℝ) * (r / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hcoord : ∀ j : Fin d, ∃ m : Fin k,
      |x.ofLp j - (p.ofLp j - r + (2 * (m.val : ℝ) + 1) * (r / (k : ℝ)))| ≤ r / (k : ℝ) := by
    intro j
    have hxj : |x.ofLp j - p.ofLp j| ≤ r := by
      have h1 : ‖(x - p).ofLp j‖ ≤ ‖x - p‖ := PiLp.norm_apply_le (x - p) j
      have h2 : ‖x - p‖ ≤ r := by rwa [← dist_eq_norm, ← Metric.mem_closedBall]
      simpa [Real.norm_eq_abs] using h1.trans h2
    have hlo : -r ≤ x.ofLp j - p.ofLp j := (abs_le.mp hxj).1
    have hhi : x.ofLp j - p.ofLp j ≤ r := (abs_le.mp hxj).2
    let y : ℝ := (x.ofLp j - (p.ofLp j - r)) / (2 * r / (k : ℝ))
    have hstep_pos : 0 < 2 * r / (k : ℝ) := by positivity
    have hy0 : 0 ≤ y := div_nonneg (by linarith) hstep_pos.le
    have hyk : y ≤ k := by
      dsimp [y]
      rw [div_le_iff₀ hstep_pos]
      have hEq : (k : ℝ) * (2 * r / (k : ℝ)) = 2 * r := by field_simp [hk_pos.ne']
      linarith
    let mNat : ℕ := min ⌊y⌋₊ (k - 1)
    have hm_lt : mNat < k := by omega
    refine ⟨⟨mNat, hm_lt⟩, ?_⟩
    have hmy1 : (mNat : ℝ) ≤ y := (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (Nat.floor_le hy0)
    have hmy2 : y ≤ (mNat : ℝ) + 1 := by
      rcases le_or_gt ⌊y⌋₊ (k - 1) with hle | hgt
      · have heq : mNat = ⌊y⌋₊ := Nat.min_eq_left hle
        rw [heq]
        exact (Nat.lt_floor_add_one y).le
      · have heq : mNat = k - 1 := Nat.min_eq_right hgt.le
        rw [heq]
        have hsub : ((k - 1 : ℕ) : ℝ) + 1 = k := by
          exact_mod_cast Nat.sub_add_cancel hk
        linarith
    have hdiff_eq :
        x.ofLp j - (p.ofLp j - r + (2 * (mNat : ℝ) + 1) * (r / (k : ℝ))) =
          (y - ((mNat : ℝ) + 1 / 2)) * (2 * r / (k : ℝ)) := by
      dsimp [y]
      field_simp [hr.ne', hk_pos.ne']
      ring
    rw [hdiff_eq, abs_mul, abs_of_pos hstep_pos]
    have habs : |y - ((mNat : ℝ) + 1 / 2)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |y - ((mNat : ℝ) + 1 / 2)| * (2 * r / (k : ℝ))
        ≤ (1 / 2) * (2 * r / (k : ℝ)) := mul_le_mul_of_nonneg_right habs hstep_pos.le
      _ = r / (k : ℝ) := by ring
  choose u hu using hcoord
  refine ⟨u, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖x - gridPoint p r u‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * (r / (k : ℝ))) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ j : Fin d, ‖(x - gridPoint p r u).ofLp j‖ ^ 2
        ≤ ∑ _j : Fin d, (r / (k : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          simp only [gridPoint, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          have hle := hu j
          have := pow_le_pow_left₀ (abs_nonneg _) hle 2
          simpa [sq_abs] using this
      _ = (d : ℝ) * (r / (k : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Length bound for `listSearchPath` along a snake grid when a hit is guaranteed. -/
theorem pathLength_listSearchPath_snake_le {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (p : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r)
    (τ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hhit : ∃ i, ∃ _ : i < ((snakeList k d).map (gridPoint p r)).length,
      f ((snakeList k d).map (gridPoint p r))[i] ≤ τ) :
    pathLength (listSearchPath p ((snakeList k d).map (gridPoint p r)) τ f) ≤
      ENNReal.ofReal ((Real.sqrt (d : ℝ) + 2 * (k : ℝ) ^ (d - 1)) * r) := by
  let L := (snakeList k d).map (gridPoint p r)
  have hLlen : L.length = k ^ d := by simp [L, snakeList_length]
  have hLpos : 0 < L.length := by rw [hLlen]; exact pow_pos hk d
  have hchain_idx : ∀ i (hi : i + 1 < L.length), dist L[i] L[i + 1] ≤ 2 * r / (k : ℝ) := by
    have hs := List.isChain_iff_getElem.mp (isChain_snakeList k hk hd)
    intro i hi
    have hi' : i + 1 < (snakeList k d).length := by simpa [L] using hi
    simpa [L] using dist_gridPoint_of_adj hk p hr (hs i hi')
  obtain ⟨i₀, hi₀, hfi₀⟩ := hhit
  have hfh_isSome : ∃ j₀, firstHit L τ f = some j₀ := by
    cases hfh : firstHit L τ f with
    | some j₀ => exact ⟨j₀, rfl⟩
    | none =>
      exfalso
      linarith [(firstHit_eq_none_iff.mp hfh) i₀ hi₀]
  obtain ⟨j₀, hfh⟩ := hfh_isSome
  obtain ⟨hj₀, _, _⟩ := firstHit_eq_some_iff.mp hfh
  unfold listSearchPath
  refine (pathLength_polygonalPath_le (Nat.succ_pos L.length) _).trans ?_
  have hterm (j : Fin (L.length + 1)) :
      edist (listSearchVertices p L τ f j.castSucc) (listSearchVertices p L τ f j.succ) ≤
        ENNReal.ofReal (if j.val = 0 then Real.sqrt (d : ℝ) * r
          else if j.val < L.length then 2 * r / (k : ℝ) else 0) := by
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hj0 : j.val = 0
    · simp only [hj0, ↓reduceIte]
      have h0 : listSearchVertices p L τ f j.castSucc = p := by
        simp [listSearchVertices, hj0]
      have h1 : listSearchVertices p L τ f j.succ = L[0] := by
        unfold listSearchVertices
        simp only [Fin.val_succ, hj0, zero_add, one_ne_zero, ↓reduceIte, hfh, hj₀, ↓reduceDIte,
          Nat.sub_self, hLpos]
        split_ifs with hle
        · have hj00 : j₀ = 0 := by omega
          subst hj00; rfl
        · rfl
      rw [h0, h1, dist_comm]
      have hmem : L[0] ∈ L := List.getElem_mem hLpos
      obtain ⟨u, _, hu⟩ := List.mem_map.mp hmem
      rw [← hu]
      exact dist_gridPoint_self_le hk p hr u
    · simp only [hj0, ↓reduceIte]
      by_cases hjL : j.val < L.length
      · simp only [hjL, ↓reduceIte]
        by_cases hjle : j₀ + 1 ≤ j.val
        · have hsame :
              listSearchVertices p L τ f j.castSucc = listSearchVertices p L τ f j.succ := by
            unfold listSearchVertices
            simp only [Fin.val_castSucc, Fin.val_succ, hj0, show j.val + 1 ≠ 0 by omega,
              ↓reduceIte, hfh, hj₀, ↓reduceDIte, hjle, show j₀ + 1 ≤ j.val + 1 by omega]
          rw [hsame, dist_self]
          positivity
        · have h1 : listSearchVertices p L τ f j.castSucc = L[j.val - 1] := by
            unfold listSearchVertices
            simp only [Fin.val_castSucc, hj0, ↓reduceIte, hfh, hj₀, ↓reduceDIte, hjle,
              show j.val - 1 < L.length by omega]
          have h2 : listSearchVertices p L τ f j.succ = L[j.val] := by
            unfold listSearchVertices
            simp only [Fin.val_succ, show j.val + 1 ≠ 0 by omega, ↓reduceIte, hfh, hj₀,
              ↓reduceDIte, Nat.add_sub_cancel, hjL]
            split_ifs with hle2
            · have heq : j₀ = j.val := by omega
              subst heq; rfl
            · rfl
          rw [h1, h2]
          have hstep := hchain_idx (j.val - 1) (by omega)
          have hsub : j.val - 1 + 1 = j.val := by omega
          simpa only [hsub] using hstep
      · simp only [hjL, ↓reduceIte]
        have hjeq : j.val = L.length := by omega
        have hsame :
            listSearchVertices p L τ f j.castSucc = listSearchVertices p L τ f j.succ := by
          unfold listSearchVertices
          simp only [Fin.val_castSucc, Fin.val_succ, hj0, show j.val + 1 ≠ 0 by omega, ↓reduceIte,
            hfh, hj₀, ↓reduceDIte, show j₀ + 1 ≤ j.val by omega, show j₀ + 1 ≤ j.val + 1 by omega]
        rw [hsame, dist_self]
  calc ∑ j : Fin (L.length + 1),
        edist (listSearchVertices p L τ f j.castSucc) (listSearchVertices p L τ f j.succ)
      ≤ ∑ j : Fin (L.length + 1),
          ENNReal.ofReal (if j.val = 0 then Real.sqrt (d : ℝ) * r
            else if j.val < L.length then 2 * r / (k : ℝ) else 0) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = ENNReal.ofReal (∑ j : Fin (L.length + 1),
          (if j.val = 0 then Real.sqrt (d : ℝ) * r
            else if j.val < L.length then 2 * r / (k : ℝ) else 0)) := by
        symm
        refine ENNReal.ofReal_sum_of_nonneg fun j _ => by split_ifs <;> positivity
    _ ≤ ENNReal.ofReal ((Real.sqrt (d : ℝ) + 2 * (k : ℝ) ^ (d - 1)) * r) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
          and_false]
        have htail :
            ∑ i : Fin L.length, (if i.val + 1 < L.length then 2 * r / (k : ℝ) else 0) ≤
              (L.length : ℝ) * (2 * r / (k : ℝ)) := by
          calc ∑ i : Fin L.length, (if i.val + 1 < L.length then 2 * r / (k : ℝ) else 0)
              ≤ ∑ _i : Fin L.length, (2 * r / (k : ℝ)) := by
                refine Finset.sum_le_sum fun i _ => ?_
                split_ifs
                · exact le_rfl
                · positivity
            _ = (L.length : ℝ) * (2 * r / (k : ℝ)) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hmul_eq : (L.length : ℝ) * (2 * r / (k : ℝ)) = 2 * (k : ℝ) ^ (d - 1) * r := by
          rw [hLlen, Nat.cast_pow]
          have hpow : (k : ℝ) ^ d = (k : ℝ) ^ (d - 1) * (k : ℝ) := by
            rw [← pow_succ, Nat.sub_add_cancel hd]
          rw [hpow]
          have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
          field_simp [hk_ne]
        linarith

end Papers.arxiv_2408_04964
