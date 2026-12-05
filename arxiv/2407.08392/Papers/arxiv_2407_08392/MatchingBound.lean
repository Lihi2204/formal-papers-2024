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

public import CslibFrontier.Algorithms.Lean.Euler.Circuit
public import Papers.arxiv_2407_08392.RootedMSF
public import Papers.arxiv_2407_08392.BlossomAlgo
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.Linarith

/-!
# Odd-Degree Vertices, the `c(M) ≤ c(OPT)/2` Matching Lemma, and the `2.5 · c(OPT)` Bound
(`arXiv:2407.08392`, Section 3.2)

Formalizes Steps 2(c)–2(e) of Algorithm 1:
* Handshaking parity (`even_length_oddDegreeVerts`) and linear-time odd-degree vertex extraction
  (`computeOddDegreeVerts`).
* Connectivity, even-degree, and bad-edge structure of `G' = C ++ F` and `H = C ++ F ++ M`.
* The Matching Lemma (`cost_minPerfectMatching_le_half_opt`): `c(M) ≤ c(OPT) / 2` both in the
  non-metric case (`O ⊆ V^g ∪ R`) and in the metric case (`V^b = ∅`).
* The `2.5 · c(OPT)` multigraph cost bound (`cost_multigraph_H_le`).

## Main definitions

* `Papers.arxiv_2407_08392.oddDegreeVerts`: the list of odd-degree vertices of a multigraph.
* `Papers.arxiv_2407_08392.computeOddDegreeVerts`: `O(n + |G|)` timed computation of
  `oddDegreeVerts G`.

## Main results

* `even_length_oddDegreeVerts`: every multigraph has an even number of odd-degree vertices.
* `oddDegreeVerts_subset_good_union_roots`: in `G' = C ++ F`, every odd-degree vertex lies in
  `V^g ∪ R`, and every bad odd-degree vertex has at least one incident `F`-edge to a good vertex.
* `cost_minPerfectMatching_le_half_opt`: Matching Lemma (`arXiv:2407.08392`, Section 3.2),
  `edgeListCost c M ≤ tourCost c opt / 2`.
* `cost_multigraph_H_le`: `edgeListCost c (C ++ F ++ M) ≤ (5 / 2 : ℝ) * tourCost c opt`.
-/

public section

namespace Papers.arxiv_2407_08392

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Euler Cslib.Algorithms.Lean.VertexCover

/-! ### Degree parity, odd-degree vertices, and cycle degrees -/

/-- The duplicate-free list of vertices of odd degree in multigraph `G`. -/
@[expose] def oddDegreeVerts {n : ℕ} (G : List (Fin n × Fin n)) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (degree G v % 2 = 1)

theorem nodup_oddDegreeVerts {n : ℕ} (G : List (Fin n × Fin n)) : (oddDegreeVerts G).Nodup :=
  (List.nodup_finRange n).filter _

theorem mem_oddDegreeVerts_iff {n : ℕ} (G : List (Fin n × Fin n)) (v : Fin n) :
    v ∈ oddDegreeVerts G ↔ degree G v % 2 = 1 := by
  simp [oddDegreeVerts]

theorem length_oddDegreeVerts_le {n : ℕ} (G : List (Fin n × Fin n)) :
    (oddDegreeVerts G).length ≤ n :=
  (List.length_filter_le _ _).trans (by simp)

/-- Handshaking lemma: the sum of degrees over `Fin n` equals `2 * G.length`. -/
theorem sum_degree_eq_two_mul_length {n : ℕ} (G : List (Fin n × Fin n)) :
    ((List.finRange n).map (degree G)).sum = 2 * G.length := by
  induction G with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero]
    exact List.sum_eq_zero (fun x hx => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl)
  | cons e rest ih =>
    have hmap : (List.finRange n).map (degree (e :: rest)) =
        List.zipWith (· + ·) ((List.finRange n).map (ends · e))
          ((List.finRange n).map (degree rest)) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp [degree_cons]
    have hzip : ∀ (A B : List ℕ), A.length = B.length →
        (List.zipWith (· + ·) A B).sum = A.sum + B.sum := by
      intro A; induction A with
      | nil => intro B hB; cases B with | nil => simp | cons _ _ => simp at hB
      | cons a r₁ ihr =>
        intro B hB; cases B with
        | nil => simp at hB
        | cons b r₂ =>
          simp only [List.zipWith_cons_cons, List.sum_cons]
          have := ihr r₂ (by simp at hB; omega)
          omega
    have hends_sum : ((List.finRange n).map (fun v => ends v e)).sum = 2 := by
      have h1 : ∀ x : Fin n,
          ((List.finRange n).map fun v => if v = x then (1 : ℕ) else 0).sum = 1 := by
        intro x
        have hgen : ∀ L : List (Fin n), L.Nodup →
            (L.map fun v => if v = x then (1 : ℕ) else 0).sum = if x ∈ L then 1 else 0 := by
          intro L hnd; induction L with
          | nil => simp
          | cons a tl ihl =>
            rw [List.nodup_cons] at hnd
            simp only [List.map_cons, List.sum_cons, List.mem_cons, ihl hnd.2]
            by_cases hax : a = x
            · subst hax; simp [hnd.1]
            · have hxa : x ≠ a := Ne.symm hax
              simp [hax, hxa]
        simpa [List.mem_finRange] using hgen (List.finRange n) (List.nodup_finRange n)
      have hsplit : ((List.finRange n).map (fun v => ends v e)).sum =
          ((List.finRange n).map fun v => if v = e.1 then 1 else 0).sum +
          ((List.finRange n).map fun v => if v = e.2 then 1 else 0).sum := by
        rw [← hzip _ _ (by simp)]
        congr 1
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp [ends]
      rw [hsplit, h1 e.1, h1 e.2]
    rw [hmap, hzip _ _ (by simp), hends_sum, ih, List.length_cons]
    omega

/-- Handshaking parity: every multigraph has an even number of odd-degree vertices. -/
theorem even_length_oddDegreeVerts {n : ℕ} (G : List (Fin n × Fin n)) :
    Even (oddDegreeVerts G).length := by
  have hmod : ∀ L : List (Fin n),
      ((L.filter fun v => decide (degree G v % 2 = 1)).length) % 2 =
      (L.map (degree G)).sum % 2 := by
    intro L; induction L with
    | nil => simp
    | cons a rest ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      by_cases hodd : degree G a % 2 = 1
      · simp only [hodd, decide_true, ↓reduceIte, List.length_cons]; omega
      · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  have h1 := hmod (List.finRange n)
  rw [sum_degree_eq_two_mul_length G] at h1
  unfold oddDegreeVerts
  refine ⟨((List.finRange n).filter fun v => decide (degree G v % 2 = 1)).length / 2, ?_⟩
  omega

/-- Accumulate vertex degrees of an edge list into a table in `G.length` ticks. -/
private def accumDegrees {n : ℕ} : List (Fin n × Fin n) → (Fin n → ℕ) → TimeM ℕ (Fin n → ℕ)
  | [], f => pure f
  | e :: rest, f => do
      let _ ← TimeM.tick 1
      accumDegrees rest (fun v => f v + ends v e)

private theorem accumDegrees_time {n : ℕ} (G : List (Fin n × Fin n)) (f : Fin n → ℕ) :
    (accumDegrees G f).time = G.length := by
  induction G generalizing f with
  | nil => simp [accumDegrees]
  | cons e rest ih =>
    simp only [accumDegrees, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    omega

private theorem accumDegrees_apply {n : ℕ} (G : List (Fin n × Fin n)) (f : Fin n → ℕ) (v : Fin n) :
    (accumDegrees G f).ret v = f v + degree G v := by
  induction G generalizing f with
  | nil => simp [accumDegrees]
  | cons e rest ih =>
    simp only [accumDegrees, TimeM.ret_bind, ih, degree_cons]
    omega

/-- Compute `oddDegreeVerts G` in `G.length + n` ticks. -/
def computeOddDegreeVerts {n : ℕ} (G : List (Fin n × Fin n)) : TimeM ℕ (List (Fin n)) := do
  let deg ← accumDegrees G (fun _ => 0)
  let _ ← TimeM.tick n
  pure ((List.finRange n).filter fun v => decide (deg v % 2 = 1))

theorem computeOddDegreeVerts_ret {n : ℕ} (G : List (Fin n × Fin n)) :
    (computeOddDegreeVerts G).ret = oddDegreeVerts G := by
  simp only [computeOddDegreeVerts, TimeM.ret_bind, TimeM.ret_pure, oddDegreeVerts]
  apply List.filter_congr
  intro v _
  rw [accumDegrees_apply, Nat.zero_add]

theorem computeOddDegreeVerts_time {n : ℕ} (G : List (Fin n × Fin n)) :
    (computeOddDegreeVerts G).time = G.length + n := by
  simp [computeOddDegreeVerts, accumDegrees_time]

/-- In a matching `M` whose endpoints form a permutation of a nodup list `O`, every vertex in `O`
has degree `1` and every vertex outside `O` has degree `0`. -/
theorem degree_matching_eq {n : ℕ} {M : List (Fin n × Fin n)} {O : List (Fin n)}
    (hnd : O.Nodup) (hM : (endpoints M).Perm O) (v : Fin n) :
    degree M v = if v ∈ O then 1 else 0 := by
  have hcount : ∀ L : List (Fin n × Fin n), degree L v = (endpoints L).count v := by
    intro L; induction L with
    | nil => simp [endpoints]
    | cons e rest ih =>
      simp only [degree_cons, ends, endpoints, List.count_cons, ih, beq_iff_eq]
      by_cases h1 : v = e.1 <;> by_cases h2 : v = e.2 <;> simp [h1, h2, eq_comm] <;> omega
  rw [hcount M, hM.count_eq]
  by_cases hv : v ∈ O
  · simp [hv, List.Nodup.count hnd]
  · simp [hv, List.count_eq_zero.mpr hv]

/-- Adding a perfect matching `M` on `oddDegreeVerts G'` makes every vertex degree even. -/
theorem even_degree_append_matching {n : ℕ} {G' M : List (Fin n × Fin n)}
    (hM : (endpoints M).Perm (oddDegreeVerts G')) (v : Fin n) :
    Even (degree (G' ++ M) v) := by
  rw [degree_append, degree_matching_eq (nodup_oddDegreeVerts G') hM v]
  by_cases hv : v ∈ oddDegreeVerts G'
  · rw [mem_oddDegreeVerts_iff] at hv
    simp only [mem_oddDegreeVerts_iff, hv, ↓reduceIte]
    refine ⟨(degree G' v + 1) / 2, ?_⟩; omega
  · rw [mem_oddDegreeVerts_iff] at hv
    simp only [mem_oddDegreeVerts_iff, hv, ↓reduceIte, add_zero]
    refine ⟨degree G' v / 2, ?_⟩; omega

/-! ### Properties of `G' = C ++ F` -/

/-- `G' = C ++ F` is connected on all of `Fin n`. -/
theorem connected_badCycle_append_forest {n : ℕ} {c : Fin n → Fin n → ℝ}
    {Q : List (List (Fin n))} {F : List (Fin n × Fin n)}
    (hQflat : Q.flatten.Perm (badVertices c).toList)
    (hR_sub : (chainRoots Q).toFinset ⊆ badVertices c)
    (hF : IsRootedSpanningForest (goodVertices c ∪ (chainRoots Q).toFinset)
      (chainRoots Q).toFinset F)
    (u v : Fin n) :
    Relation.EqvGen (fun a b => (a, b) ∈ badCycleEdges Q ++ F) u v := by
  have hmonoC : ∀ a b, Relation.EqvGen (fun x y => (x, y) ∈ badCycleEdges Q) a b →
      Relation.EqvGen (fun x y => (x, y) ∈ badCycleEdges Q ++ F) a b := by
    intro a b hab
    induction hab with
    | rel x y hxy => exact .rel _ _ (List.mem_append.mpr (Or.inl hxy))
    | refl x => exact .refl x
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  have hmonoF : ∀ a b, Relation.EqvGen (fun x y => (x, y) ∈ F) a b →
      Relation.EqvGen (fun x y => (x, y) ∈ badCycleEdges Q ++ F) a b := by
    intro a b hab
    induction hab with
    | rel x y hxy => exact .rel _ _ (List.mem_append.mpr (Or.inr hxy))
    | refl x => exact .refl x
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  -- Connect every vertex to some vertex in badVertices c
  have htoBad : ∀ x : Fin n, ∃ b ∈ Q.flatten,
      Relation.EqvGen (fun a b => (a, b) ∈ badCycleEdges Q ++ F) x b := by
    intro x
    by_cases hxb : x ∈ badVertices c
    · exact ⟨x, hQflat.symm.subset (Finset.mem_toList.mpr hxb), .refl x⟩
    · have hxg : x ∈ goodVertices c := (mem_goodVertices_iff c x).mpr hxb
      obtain ⟨r, hr, hxr⟩ := hF.reaches_root x (Finset.mem_union_left _ hxg)
      have hrb : r ∈ Q.flatten := hQflat.symm.subset (Finset.mem_toList.mpr (hR_sub hr))
      exact ⟨r, hrb, hmonoF _ _ hxr⟩
  obtain ⟨bu, hbu, hub⟩ := htoBad u
  obtain ⟨bv, hbv, hvb⟩ := htoBad v
  exact .trans _ _ _ hub
    (.trans _ _ _ (hmonoC _ _ (eqvGen_cycleEdges hbu hbv)) (.symm _ _ hvb))

/-- Every edge of a rooted spanning forest `F` on `V^g ∪ R` has at least one endpoint
in `V^g` (zero bad-bad edges). -/
theorem forest_has_good_endpoint {n : ℕ} {c : Fin n → Fin n → ℝ}
    {R : Finset (Fin n)} {F : List (Fin n × Fin n)}
    (hF : IsRootedSpanningForest (goodVertices c ∪ R) R F)
    {e : Fin n × Fin n} (he : e ∈ F) :
    e.1 ∈ goodVertices c ∨ e.2 ∈ goodVertices c := by
  have h1 := (hF.edges_in e he).1
  have h2 := (hF.edges_in e he).2.1
  rcases Finset.mem_union.mp h1 with hg1 | hr1
  · exact Or.inl hg1
  · rcases Finset.mem_union.mp h2 with hg2 | hr2
    · exact Or.inr hg2
    · exact absurd ⟨hr1, hr2⟩ (hF.not_both_roots (Finset.subset_union_right) he)

/-- In `G' = C ++ F`, every odd-degree vertex lies in `V^g ∪ R`, and every bad odd-degree vertex
`r ∈ O ∩ V^b` has at least one incident `F`-edge to a good vertex. -/
theorem oddDegreeVerts_subset_good_union_roots {n : ℕ} {c : Fin n → Fin n → ℝ}
    {Q : List (List (Fin n))} {F : List (Fin n × Fin n)}
    (hQflat : Q.flatten.Perm (badVertices c).toList)
    (hF : IsRootedSpanningForest (goodVertices c ∪ (chainRoots Q).toFinset)
      (chainRoots Q).toFinset F) :
    (∀ v ∈ oddDegreeVerts (badCycleEdges Q ++ F),
      v ∈ goodVertices c ∨ v ∈ (chainRoots Q).toFinset) ∧
    (∀ r ∈ oddDegreeVerts (badCycleEdges Q ++ F), r ∈ badVertices c →
      ∃ e ∈ F, (e.1 = r ∧ e.2 ∈ goodVertices c) ∨ (e.2 = r ∧ e.1 ∈ goodVertices c)) := by
  have hndQ : Q.flatten.Nodup := hQflat.nodup_iff.mpr (Finset.nodup_toList _)
  have hdegC : ∀ v : Fin n, degree (badCycleEdges Q) v = if v ∈ Q.flatten then 2 else 0 :=
    degree_cycleEdges_of_nodup hndQ
  have hF_zero_of_not_mem : ∀ v, v ∉ goodVertices c ∪ (chainRoots Q).toFinset → degree F v = 0 := by
    intro v hv
    unfold degree
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have h1 : v ≠ e.1 := fun hEq => hv (hEq ▸ (hF.edges_in e he).1)
    have h2 : v ≠ e.2 := fun hEq => hv (hEq ▸ (hF.edges_in e he).2.1)
    simp [ends, h1, h2]
  constructor
  · intro v hv
    rw [mem_oddDegreeVerts_iff, degree_append, hdegC] at hv
    by_contra hnot
    push Not at hnot
    have hnotU : v ∉ goodVertices c ∪ (chainRoots Q).toFinset := by
      simp [hnot.1, hnot.2]
    rw [hF_zero_of_not_mem v hnotU] at hv
    split_ifs at hv
  · intro r hr hrb
    rw [mem_oddDegreeVerts_iff, degree_append, hdegC] at hr
    have hdegF_pos : 0 < degree F r := by split_ifs at hr <;> omega
    have hex_e : ∃ e ∈ F, 0 < ends r e := by
      by_contra hnone
      push Not at hnone
      have h0 : degree F r = 0 := by
        unfold degree
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        have := hnone e he; omega
      omega
    obtain ⟨e, he, hend⟩ := hex_e
    have hgood := forest_has_good_endpoint hF he
    have hr_not_g : r ∉ goodVertices c := fun hg => ((mem_goodVertices_iff c r).mp hg) hrb
    unfold ends at hend
    by_cases h1 : r = e.1
    · subst h1
      rcases hgood with hg1 | hg2
      · exact absurd hg1 hr_not_g
      · exact ⟨e, he, Or.inl ⟨rfl, hg2⟩⟩
    · have h2 : r = e.2 := by
        by_contra hne2; simp [h1, hne2] at hend
      subst h2
      rcases hgood with hg1 | hg2
      · exact ⟨e, he, Or.inr ⟨rfl, hg1⟩⟩
      · exact absurd hg2 hr_not_g

/-! ### Shortcutting a tour onto `O` and the Matching Lemma (`c(M) ≤ c(OPT) / 2`) -/

/-- Pairing adjacent elements `(a₀, a₁), (a₂, a₃), ...` of an even-length list into a matching. -/
private def evenPairs {α : Type*} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: evenPairs rest
  | _ => []

private theorem endpoints_evenPairs {α : Type*} :
    ∀ L : List α, Even L.length → endpoints (evenPairs L) = L
  | [], _ => rfl
  | [_], hEv => by obtain ⟨m, hm⟩ := hEv; simp at hm; omega
  | a :: b :: rest, hEv => by
    have hEv' : Even rest.length := by
      obtain ⟨m, hm⟩ := hEv; simp only [List.length_cons] at hm; exact ⟨m - 1, by omega⟩
    simp only [evenPairs, endpoints, endpoints_evenPairs rest hEv']

private theorem edgeListCost_evenPairs_add_shifted {n : ℕ} (c : Fin n → Fin n → ℝ) :
    ∀ (rest : List (Fin n)) (_ : Even rest.length) (a b hd : Fin n),
      edgeListCost c (evenPairs (a :: b :: rest)) +
      edgeListCost c (evenPairs (b :: (rest ++ [hd]))) =
      walkCostR c a (b :: rest) hd
  | [], _, a, b, hd => by simp [evenPairs]
  | [_], hEv, _, _, _ => by obtain ⟨m, hm⟩ := hEv; simp at hm; omega
  | x :: y :: r, hEv, a, b, hd => by
    have hEv' : Even r.length := by
      obtain ⟨m, hm⟩ := hEv; simp only [List.length_cons] at hm; exact ⟨m - 1, by omega⟩
    have ih := edgeListCost_evenPairs_add_shifted c r hEv' x y hd
    simp only [evenPairs, List.cons_append, edgeListCost_cons, walkCostR_cons] at ih ⊢
    linarith

private theorem split_cycle_two_matchings {n : ℕ} (c : Fin n → Fin n → ℝ)
    {L : List (Fin n)} (hEv : Even L.length) :
    ∃ M₁ M₂ : List (Fin n × Fin n),
      (endpoints M₁).Perm L ∧ (endpoints M₂).Perm L ∧
      edgeListCost c M₁ + edgeListCost c M₂ = tourCost c L := by
  cases L with
  | nil => exact ⟨[], [], List.Perm.refl _, List.Perm.refl _, by simp⟩
  | cons a tl =>
    cases tl with
    | nil => obtain ⟨m, hm⟩ := hEv; simp at hm; omega
    | cons b rest =>
      have hEv' : Even rest.length := by
        obtain ⟨m, hm⟩ := hEv; simp only [List.length_cons] at hm; exact ⟨m - 1, by omega⟩
      refine ⟨evenPairs (a :: b :: rest), evenPairs (b :: (rest ++ [a])), ?_, ?_, ?_⟩
      · rw [endpoints_evenPairs (a :: b :: rest) hEv]
      · have hEv2 : Even (b :: (rest ++ [a])).length := by
          obtain ⟨m, hm⟩ := hEv'
          simp only [List.length_cons, List.length_append, List.length_nil]
          exact ⟨m + 1, by omega⟩
        rw [endpoints_evenPairs _ hEv2]
        have hrot : (a :: b :: rest).rotate 1 = b :: (rest ++ [a]) := by
          simp [List.rotate_cons_succ]
        rw [← hrot]
        exact List.rotate_perm _ 1
      · rw [tourCost_cons_eq_walkCostR]
        exact edgeListCost_evenPairs_add_shifted c rest hEv' a b a

/-- Shortcutting lemma on a walk `a :: L ++ [hd]`: if every consecutive edge `(x, y)` starting at
a bad vertex in `O` goes to a good vertex, then filtering `L` to `O`-vertices does not increase
`walkCostR`. -/
private theorem walkCostR_filter_le_of_good_after_bad {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0) (P : Fin n → Bool) :
    ∀ (k : ℕ) (L : List (Fin n)) (a hd : Fin n),
      L.length ≤ k → P a = true → P hd = true →
      (∀ e ∈ (a :: (L ++ [hd])).consecutivePairs,
        P e.1 = true → e.1 ∈ badVertices c → e.2 ∈ goodVertices c) →
      walkCostR c a (L.filter P) hd ≤ walkCostR c a L hd := by
  intro k
  induction k with
  | zero =>
    intro L a hd hlen _ _ _
    have hL0 : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hL0; simp
  | succ m ih =>
    intro L a hd hlen hPa hPhd hsep
    by_cases hnone : ∀ x ∈ L, P x = false
    · have hfilt : L.filter P = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; simp [hnone x hx]
      rw [hfilt, walkCostR_nil]
      by_cases ha_g : a ∈ goodVertices c
      · exact walkCostR_le_of_good_start hnonneg hdiag ha_g L
      · by_cases hhd_g : hd ∈ goodVertices c
        · exact walkCostR_le_of_good_end hnonneg hdiag hhd_g L
        · have ha_b : a ∈ badVertices c := by
            by_contra hnb; exact ha_g ((mem_goodVertices_iff c a).mpr hnb)
          cases L with
          | nil =>
            have h1 := hsep (a, hd) (by simp) hPa ha_b
            exact absurd h1 hhd_g
          | cons g rest =>
            have hg_g : g ∈ goodVertices c := hsep (a, g) (by simp) hPa ha_b
            exact walkCostR_le_of_mem_good hnonneg hdiag ⟨g, List.mem_cons_self, hg_g⟩
    · have hex : ∃ x ∈ L, P x = true := by
        by_contra hall
        push Not at hall
        exact hnone (fun x hx => Bool.eq_false_iff.mpr (hall x hx))
      have hsplit : ∀ M : List (Fin n), (∃ x ∈ M, P x = true) →
          ∃ pre b suf, M = pre ++ b :: suf ∧ P b = true ∧ ∀ x ∈ pre, P x = false := by
        intro M hM; induction M with
        | nil => obtain ⟨_, hx, _⟩ := hM; simp at hx
        | cons y ys ihy =>
          cases hPy : P y with
          | true => exact ⟨[], y, ys, rfl, hPy, by simp⟩
          | false =>
            have hex' : ∃ x ∈ ys, P x = true := by
              obtain ⟨x, hx, hPx⟩ := hM
              rcases List.mem_cons.mp hx with rfl | hxy
              · rw [hPy] at hPx; cases hPx
              · exact ⟨x, hxy, hPx⟩
            obtain ⟨pre, b, suf, rfl, hPb, hpre⟩ := ihy hex'
            exact ⟨y :: pre, b, suf, rfl, hPb, fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hPy
              · exact hpre x hx'⟩
      obtain ⟨pre, b, suf, rfl, hPb, hpre⟩ := hsplit L hex
      have hfilt_pre : pre.filter P = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; simp [hpre x hx]
      rw [List.filter_append, List.filter_cons, hfilt_pre, List.nil_append]
      simp only [hPb, ↓reduceIte, walkCostR_cons, walkCostR_append_cons]
      have hcost_seg : c a b ≤ walkCostR c a pre b := by
        by_cases ha_g : a ∈ goodVertices c
        · exact walkCostR_le_of_good_start hnonneg hdiag ha_g pre
        · by_cases hb_g : b ∈ goodVertices c
          · exact walkCostR_le_of_good_end hnonneg hdiag hb_g pre
          · have ha_b : a ∈ badVertices c := by
              by_contra hnb; exact ha_g ((mem_goodVertices_iff c a).mpr hnb)
            cases pre with
            | nil =>
              have h1 := hsep (a, b) (by simp) hPa ha_b
              exact absurd h1 hb_g
            | cons g rest =>
              have hg_g : g ∈ goodVertices c := hsep (a, g) (by simp) hPa ha_b
              exact walkCostR_le_of_mem_good hnonneg hdiag ⟨g, List.mem_cons_self, hg_g⟩
      have hsep_suf : ∀ e ∈ (b :: (suf ++ [hd])).consecutivePairs,
          P e.1 = true → e.1 ∈ badVertices c → e.2 ∈ goodVertices c := by
        intro e he
        apply hsep e
        have hcat : a :: ((pre ++ b :: suf) ++ [hd]) = (a :: pre) ++ b :: (suf ++ [hd]) := by simp
        rw [hcat, consecutivePairs_append_cons, List.mem_append]
        exact Or.inr he
      have hsuf_len : suf.length ≤ m := by
        simp only [List.length_append, List.length_cons] at hlen; omega
      have hcost_suf := ih suf b hd hsuf_len hPb hPhd hsep_suf
      linarith

private theorem cycleEdges_rotate_perm {α : Type*} (L : List α) (r : ℕ) :
    (cycleEdges (L.rotate r)).Perm (cycleEdges L) := by
  have h1 : ∀ M : List α, (cycleEdges (M.rotate 1)).Perm (cycleEdges M) := by
    intro M
    cases M with
    | nil => simp
    | cons a rest =>
      cases rest with
      | nil => simp
      | cons b tl =>
        have hrot : (a :: b :: tl).rotate 1 = b :: (tl ++ [a]) := by simp [List.rotate_cons_succ]
        rw [hrot]
        have hL : cycleEdges (a :: b :: tl) = (a, b) :: (b :: (tl ++ [a])).consecutivePairs :=
          cycleEdges_cons_cons a b tl
        have hR : cycleEdges (b :: (tl ++ [a])) =
            (b :: (tl ++ [a])).consecutivePairs ++ [(a, b)] := by
          have hcat : (b :: (tl ++ [a])) ++ [b] = (b :: tl) ++ a :: [b] := by simp
          have hcat2 : b :: (tl ++ [a]) = (b :: tl) ++ [a] := by simp
          rw [cycleEdges_cons, hcat, consecutivePairs_append_cons, ← hcat2]
          simp
        rw [hL, hR]
        exact List.perm_append_singleton (a, b) _
  induction r with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate]
    exact (h1 (L.rotate k)).trans ih

private theorem tourCost_rotate_eq {n : ℕ} (c : Fin n → Fin n → ℝ) (L : List (Fin n)) (r : ℕ) :
    tourCost c (L.rotate r) = tourCost c L := by
  rw [← edgeListCost_cycleEdges, ← edgeListCost_cycleEdges]
  exact edgeListCost_perm c (cycleEdges_rotate_perm L r)

/-- General Matching Lemma: if every cyclic edge `(x, y)` of `opt` starting at a bad vertex in `O`
goes to a good vertex, then any minimum-weight perfect matching `M` on `O` has cost at most
`tourCost c opt / 2`. -/
theorem cost_minPerfectMatching_le_half_opt_of_sep {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0)
    {opt O : List (Fin n)} (hopt : IsTour n opt) (hOnd : O.Nodup) (hOev : Even O.length)
    (hsep : ∀ e ∈ cycleEdges opt, e.1 ∈ O → e.1 ∈ badVertices c → e.2 ∈ goodVertices c)
    {M : List (Fin n × Fin n)}
    (hM_min : ∀ M' : List (Fin n × Fin n), (endpoints M').Perm O →
      edgeListCost c M ≤ edgeListCost c M') :
    edgeListCost c M ≤ tourCost c opt / 2 := by
  cases O with
  | nil =>
    have hM0 := hM_min [] (by simp [endpoints])
    simp only [edgeListCost_nil] at hM0
    have hopt_nn : 0 ≤ tourCost c opt := by
      rw [← edgeListCost_cycleEdges]; exact edgeListCost_nonneg hnonneg _
    linarith
  | cons o0 restO =>
    have ho0_mem : o0 ∈ opt := hopt.symm.subset (List.mem_finRange o0)
    obtain ⟨idx, hidx, hopt_idx⟩ := List.mem_iff_getElem.mp ho0_mem
    set opt' := opt.rotate idx with hopt'_def
    have hopt'_len : opt'.length = opt.length := List.length_rotate opt idx
    have hopt'_pos : 0 < opt'.length := by omega
    have hopt'_hd : opt'[0]'hopt'_pos = o0 := by
      have h1 := List.getElem_rotate opt idx 0 hopt'_pos
      simp only [Nat.zero_add, Nat.mod_eq_of_lt hidx, hopt_idx] at h1
      exact h1
    have hopt'_ne : opt' ≠ [] := List.ne_nil_of_length_pos hopt'_pos
    obtain ⟨hd, tl, hopt'_eq⟩ := List.exists_cons_of_ne_nil hopt'_ne
    have hhd_eq : hd = o0 := by simpa only [hopt'_eq, List.getElem_cons_zero] using hopt'_hd
    rw [hhd_eq] at hopt'_eq
    have hopt'_perm : opt'.Perm (List.finRange n) := (List.rotate_perm opt idx).trans hopt
    have hopt'_nodup : opt'.Nodup := hopt'_perm.nodup_iff.mpr (List.nodup_finRange n)
    set P : Fin n → Bool := fun v => decide (v ∈ o0 :: restO) with hP_def
    have hPo0 : P o0 = true := by simp [hP_def]
    set O_ord := opt'.filter P with hO_ord_def
    have hO_ord_eq : O_ord = o0 :: tl.filter P := by
      rw [hO_ord_def, hopt'_eq, List.filter_cons, hPo0]; simp
    have hO_ord_perm : O_ord.Perm (o0 :: restO) := by
      rw [List.perm_ext_iff_of_nodup (hopt'_nodup.filter P) hOnd]
      intro v
      simp only [List.mem_filter, hP_def, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun hv => ⟨hopt'_perm.symm.subset (List.mem_finRange v), hv⟩⟩
    have hO_ord_ev : Even O_ord.length := by rw [hO_ord_perm.length_eq]; exact hOev
    have hcyc_eq : cycleEdges opt' = (o0 :: (tl ++ [o0])).consecutivePairs := by
      rw [hopt'_eq, cycleEdges_cons]; rfl
    have hsep' : ∀ e ∈ (o0 :: (tl ++ [o0])).consecutivePairs,
        P e.1 = true → e.1 ∈ badVertices c → e.2 ∈ goodVertices c := by
      intro e he hPe1 hb1
      have he_opt : e ∈ cycleEdges opt :=
        (cycleEdges_rotate_perm opt idx).subset (hcyc_eq ▸ he)
      exact hsep e he_opt (by simpa [hP_def] using hPe1) hb1
    have hshortcut : tourCost c O_ord ≤ tourCost c opt := by
      rw [hO_ord_eq, tourCost_cons_eq_walkCostR, ← tourCost_rotate_eq c opt idx, ← hopt'_def,
        hopt'_eq, tourCost_cons_eq_walkCostR]
      exact walkCostR_filter_le_of_good_after_bad hnonneg hdiag P tl.length tl o0 o0 (le_refl _)
        hPo0 hPo0 hsep'
    obtain ⟨M₁, M₂, hM1, hM2, hsum⟩ := split_cycle_two_matchings c hO_ord_ev
    have h1 := hM_min M₁ (hM1.trans hO_ord_perm)
    have h2 := hM_min M₂ (hM2.trans hO_ord_perm)
    linarith

/-- In a `TourDecomp c opt`, every cyclic edge of `opt` starting at a chain root `r ∈ R` goes to
a good vertex. -/
theorem tourDecomp_good_after_root {n : ℕ} {c : Fin n → Fin n → ℝ} {opt : List (Fin n)}
    (D : TourDecomp c opt) (hopt : IsTour n opt)
    {e : Fin n × Fin n} (he : e ∈ cycleEdges opt) (hr : e.1 ∈ chainRoots D.badChains) :
    e.2 ∈ goodVertices c := by
  obtain ⟨r, hr_rot⟩ := D.exists_rotate
  have he' : e ∈ cycleEdges (D.blocks.flatMap fun p => p.1 ++ p.2) := by
    rw [hr_rot]
    exact (cycleEdges_rotate_perm opt r).symm.subset he
  have hnd : (D.blocks.flatMap fun p => p.1 ++ p.2).Nodup := D.flatMap_nodup hopt
  -- Every block `p ∈ D.blocks` has `p.1.getLast` followed by `p.2.head ∈ goodVertices c`
  have hgen : ∀ (L : List (List (Fin n) × List (Fin n))) (hd : Fin n),
      (∀ p ∈ L, p.1 ≠ [] ∧ p.2 ≠ [] ∧ (∀ v ∈ p.1, v ∈ badVertices c) ∧
        (∀ v ∈ p.2, v ∈ goodVertices c)) →
      (L.flatMap fun p => p.1 ++ p.2).Nodup →
      ∀ f ∈ ((L.flatMap fun p => p.1 ++ p.2) ++ [hd]).consecutivePairs,
        f.1 ∈ badVertices c → f.1 ∈ chainRoots (L.map Prod.fst) → f.2 ∈ goodVertices c := by
    intro L hd hL hndL
    induction L with
    | nil => intro f hf _ hcr; simp at hcr
    | cons p rest ih =>
      obtain ⟨hp1, hp2, hpb, hpg⟩ := hL p List.mem_cons_self
      have hLrest : ∀ q ∈ rest, q.1 ≠ [] ∧ q.2 ≠ [] ∧ (∀ v ∈ q.1, v ∈ badVertices c) ∧
          (∀ v ∈ q.2, v ∈ goodVertices c) := fun q hq => hL q (List.mem_cons_of_mem _ hq)
      simp only [List.flatMap_cons, List.nodup_append] at hndL
      obtain ⟨g0, gs, hgs⟩ := List.exists_cons_of_ne_nil hp2
      have hlast : p.1.getLast? = some (p.1.getLast hp1) := List.getLast?_eq_some_getLast hp1
      obtain ⟨p1_init, hp1_eq⟩ := List.getLast?_eq_some_iff.mp hlast
      set r0 := p.1.getLast hp1
      intro f hf hfb hcr
      have hcat : ((p.1 ++ p.2) ++ rest.flatMap fun q => q.1 ++ q.2) ++ [hd] =
          p1_init ++ r0 :: (g0 :: (gs ++ ((rest.flatMap fun q => q.1 ++ q.2) ++ [hd]))) := by
        rw [hp1_eq, hgs]; simp [List.append_assoc]
      rw [List.flatMap_cons, hcat, consecutivePairs_append_cons, List.consecutivePairs_cons_cons,
        List.mem_append, List.mem_cons] at hf
      rcases hf with hpre | rfl | hsuf
      · -- f ∈ (p1_init ++ [r0]).consecutivePairs = p.1.consecutivePairs: f.1 ∈ p1_init
        have hf1_init : f.1 ∈ p1_init := by
          clear ih hcat hndL hcr hfb
          generalize p1_init = A at hpre
          induction A with
          | nil => simp at hpre
          | cons x xs iha =>
            cases xs with
            | nil =>
              simp only [List.cons_append, List.nil_append, List.consecutivePairs_cons_cons,
                List.consecutivePairs_singleton, List.mem_singleton] at hpre
              subst hpre; exact List.mem_cons_self
            | cons y ys =>
              simp only [List.cons_append, List.consecutivePairs_cons_cons, List.mem_cons] at hpre
              rcases hpre with rfl | hpr
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (iha hpr)
        -- f.1 cannot be r0 (since p.1 = p1_init ++ [r0] is Nodup) and cannot be in rest
        have hnd_p1 : (p1_init ++ [r0]).Nodup := by
          rw [← hp1_eq]; exact hndL.1.1
        rw [List.nodup_append] at hnd_p1
        have hne_r0 : f.1 ≠ r0 := fun hEq => hnd_p1.2.2 f.1 hf1_init r0 List.mem_cons_self hEq
        have hnot_rest : f.1 ∉ chainRoots (rest.map Prod.fst) := by
          intro hm
          have hmem_rest : f.1 ∈ rest.flatMap fun q => q.1 ++ q.2 := by
            have := mem_flatten_of_mem_chainRoots hm
            rw [List.mem_flatten] at this
            obtain ⟨q1, hq1, hfq1⟩ := this
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq1
            exact List.mem_flatMap.mpr ⟨q, hq, List.mem_append.mpr (Or.inl hfq1)⟩
          have hmem_p : f.1 ∈ p.1 ++ p.2 := List.mem_append.mpr
            (Or.inl (by rw [hp1_eq]; exact List.mem_append.mpr (Or.inl hf1_init)))
          exact hndL.2.2 f.1 hmem_p f.1 hmem_rest rfl
        rw [List.map_cons, chainRoots_cons_of_getLast?_eq_some hlast, List.mem_cons] at hcr
        rcases hcr with hEq | hcr'
        · exact absurd hEq hne_r0
        · exact absurd hcr' hnot_rest
      · -- f = (r0, g0): g0 ∈ p.2 ⊆ goodVertices c!
        exact hpg g0 (by rw [hgs]; exact List.mem_cons_self)
      · -- f ∈ (g0 :: (gs ++ (rest.flatMap ... ++ [hd]))).consecutivePairs
        have hsplit2 : g0 :: (gs ++ ((rest.flatMap fun q => q.1 ++ q.2) ++ [hd])) =
            (g0 :: gs) ++ ((rest.flatMap fun q => q.1 ++ q.2) ++ [hd]) := rfl
        cases hrf : (rest.flatMap fun q => q.1 ++ q.2) ++ [hd] with
        | nil => simp at hrf
        | cons next tail_r =>
          rw [hsplit2, hrf, consecutivePairs_append_cons, List.mem_append] at hsuf
          rcases hsuf with hg_seg | hrest_seg
          · -- f ∈ ((g0 :: gs) ++ [next]).consecutivePairs → f.1 ∈ g0 :: gs = p.2 ⊆ goodVertices c!
            have hf1_g : f.1 ∈ p.2 := by
              rw [hgs]
              clear ih hcat hndL hcr hfb hrf hsplit2
              generalize (g0 :: gs) = A at hg_seg
              induction A with
              | nil => simp at hg_seg
              | cons x xs iha =>
                cases xs with
                | nil =>
                  simp only [List.cons_append, List.nil_append, List.consecutivePairs_cons_cons,
                    List.consecutivePairs_singleton, List.mem_singleton] at hg_seg
                  subst hg_seg; exact List.mem_cons_self
                | cons y ys =>
                  simp only [List.cons_append, List.consecutivePairs_cons_cons, List.mem_cons]
                    at hg_seg
                  rcases hg_seg with rfl | hpr
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (iha hpr)
            exact absurd hfb ((mem_goodVertices_iff c f.1).mp (hpg f.1 hf1_g))
          · -- f ∈ ((rest.flatMap ...) ++ [hd]).consecutivePairs
            rw [← hrf] at hrest_seg
            have hf1_not_r0 : f.1 ≠ r0 := by
              intro hEq
              have hmem_f1 : f.1 ∈ (rest.flatMap fun q => q.1 ++ q.2) := by
                clear ih hcat hndL hcr hfb hrf hsplit2 hEq
                generalize (rest.flatMap fun q => q.1 ++ q.2) = A at hrest_seg
                induction A with
                | nil => simp at hrest_seg
                | cons x xs iha =>
                  cases xs with
                  | nil =>
                    simp only [List.cons_append, List.nil_append, List.consecutivePairs_cons_cons,
                      List.consecutivePairs_singleton, List.mem_singleton] at hrest_seg
                    subst hrest_seg; exact List.mem_cons_self
                  | cons y ys =>
                    simp only [List.cons_append, List.consecutivePairs_cons_cons, List.mem_cons]
                      at hrest_seg
                    rcases hrest_seg with rfl | hpr
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (iha hpr)
              have hr0_p : r0 ∈ p.1 ++ p.2 := List.mem_append.mpr (Or.inl (List.getLast_mem hp1))
              exact hndL.2.2 r0 hr0_p f.1 hmem_f1 hEq.symm
            rw [List.map_cons, chainRoots_cons_of_getLast?_eq_some hlast, List.mem_cons] at hcr
            exact ih hLrest hndL.2.1 f hrest_seg hfb (hcr.resolve_left hf1_not_r0)
  have hflat_ne : (D.blocks.flatMap fun p => p.1 ++ p.2) ≠ [] := by
    cases hb : D.blocks with
    | nil => exact absurd hb D.blocks_nonempty
    | cons p rest =>
      simp only [List.flatMap_cons]
      intro h0
      exact D.bad_nonempty p (hb ▸ List.mem_cons_self)
        (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h0).1).1
  obtain ⟨hd, tl, hflat_eq⟩ := List.exists_cons_of_ne_nil hflat_ne
  have hcyc_eq : cycleEdges (D.blocks.flatMap fun p => p.1 ++ p.2) =
      ((D.blocks.flatMap fun p => p.1 ++ p.2) ++ [hd]).consecutivePairs := by
    rw [hflat_eq, cycleEdges_cons]
  rw [hcyc_eq] at he'
  have he1_bad : e.1 ∈ badVertices c := by
    have hmem := mem_flatten_of_mem_chainRoots hr
    exact Finset.mem_toList.mp ((D.badChains_flatten_perm hopt).subset hmem)
  exact hgen D.blocks hd
    (fun p hp => ⟨D.bad_nonempty p hp, D.good_nonempty p hp, D.bad_mem p hp, D.good_mem p hp⟩)
    hnd e he' he1_bad hr

/-- **Matching Lemma** (`arXiv:2407.08392`, Section 3.2): in the matching iteration corresponding to
`D : TourDecomp c opt`, the minimum-weight perfect matching `M` on the odd-degree vertices `O` of
`G' = C ++ F` has cost `c(M) ≤ c(OPT) / 2`. -/
theorem cost_minPerfectMatching_le_half_opt {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0)
    {opt : List (Fin n)} (hopt : IsTour n opt) (D : TourDecomp c opt)
    {F : List (Fin n × Fin n)}
    (hF : IsRootedSpanningForest (goodVertices c ∪ (chainRoots D.badChains).toFinset)
      (chainRoots D.badChains).toFinset F)
    {M : List (Fin n × Fin n)}
    (hM_min : ∀ M' : List (Fin n × Fin n),
      (endpoints M').Perm (oddDegreeVerts (badCycleEdges D.badChains ++ F)) →
      edgeListCost c M ≤ edgeListCost c M') :
    edgeListCost c M ≤ tourCost c opt / 2 := by
  have hQflat : D.badChains.flatten.Perm (badVertices c).toList := D.badChains_flatten_perm hopt
  have hO_sub := (oddDegreeVerts_subset_good_union_roots hQflat hF).1
  apply cost_minPerfectMatching_le_half_opt_of_sep hnonneg hdiag hopt
    (nodup_oddDegreeVerts _) (even_length_oddDegreeVerts _) _ hM_min
  intro e he heO heb
  rcases hO_sub e.1 heO with hg | hr
  · exact absurd heb ((mem_goodVertices_iff c e.1).mp hg)
  · exact tourDecomp_good_after_root D hopt he (List.mem_toFinset.mp hr)

/-- Total cost bound for the Eulerian multigraph `H = C ++ F ++ M` after Step 2(e)
(`arXiv:2407.08392`, Section 3.2): `c(H) ≤ 2.5 · c(OPT)`. -/
theorem cost_multigraph_H_le {n : ℕ} {c : Fin n → Fin n → ℝ}
    (hnonneg : ∀ u v, 0 ≤ c u v) (hdiag : ∀ v, c v v = 0)
    {opt : List (Fin n)} (hopt : IsTour n opt) (D : TourDecomp c opt)
    {F : List (Fin n × Fin n)}
    (hF : IsMinRootedSpanningForest c (goodVertices c ∪ (chainRoots D.badChains).toFinset)
      (chainRoots D.badChains).toFinset F)
    {M : List (Fin n × Fin n)}
    (hM_min : ∀ M' : List (Fin n × Fin n),
      (endpoints M').Perm (oddDegreeVerts (badCycleEdges D.badChains ++ F)) →
      edgeListCost c M ≤ edgeListCost c M') :
    edgeListCost c (badCycleEdges D.badChains ++ F ++ M) ≤ (5 / 2 : ℝ) * tourCost c opt := by
  have hC := edgeListCost_badCycleEdges_le_opt hnonneg hdiag D
  have hFc := cost_rootedMSF_le_opt hnonneg hopt D hF
  have hMc := cost_minPerfectMatching_le_half_opt hnonneg hdiag hopt D hF.1 hM_min
  rw [edgeListCost_append, edgeListCost_append]
  linarith

end Papers.arxiv_2407_08392
