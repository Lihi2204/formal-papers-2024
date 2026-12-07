module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, Pranshu Gupta,
   Domenico Mergoni Cecchelli, Olaf Parczyk, Amedeo Sgueglia, "Dirac's theorem for graphs of
   bounded bandwidth", arXiv:2407.05889v1, https://arxiv.org/abs/2407.05889v1, DOI:
   https://doi.org/10.37236/13474. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Bandwidth.Basic
public import PaperLib.Combinatorics.SimpleGraph.Bandwidth.SpanningSubdivision

/-!
# Sharpness Constructions and Witness Graphs for Bandwidth and Effective Minimum Degree

This module formalizes the sharpness constructions and finite comparison witnesses accompanying
*Dirac's theorem for graphs of bounded bandwidth* (`main.tex`):

1. **Extremal construction (`Papers.arxiv_2407_05889.extremalConstructionGraph`)**: the union of
   $k$-th powers of two overlapping subpaths `[0, k + ℓ)` and `[k + 1, n)` on `Fin n`, proving
   bandwidth at most `k`, exact vertex degrees, effective minimum degree and bandwidth effective
   minimum degree equal to `k + ℓ - 1`, Menger obstruction to rooted `K_{2, ℓ}` spanning
   subdivisions at `0` and `n - 1`, non-containment of Hamiltonian paths (`ℓ = 1`) and Hamiltonian
   cycles (`ℓ = 2`), and an explicit spanning `K_{2, 3}` subdivision witness rooted at `{4, 5}` for
   `(n, k, ℓ) = (10, 3, 3)`.
2. **Degree-sequence sharpness (`Papers.arxiv_2407_05889.degSeqSharpnessGraph`)**: sharpness of the
   degree-sequence threshold at every index `i₀ < k - ℓ`, dropping only vertex `i₀` by `1` while
   preserving all other degree bounds and obstructing rooted `K_{2, ℓ}` subdivisions via an
   `(ℓ - 1)`-vertex separator.
3. **Strict proper subgraph and incomparability witnesses**:
   - `Papers.arxiv_2407_05889.properPathPowerSubgraphTenThree`: strict proper subgraph of
     `(pathGraph 10)^3` with `effectiveMinDegree = 5` satisfying the degree-sequence hypotheses
     for `(k, ℓ) = (3, 2)`.
   - `Papers.arxiv_2407_05889.pathPowerSevenFourSubgraph`: spanning subgraph of `(pathGraph 7)^4`
     satisfying the half-degree condition while failing `HasBandwidthEffectiveMinDegree 4 6`.
   - `Papers.arxiv_2407_05889.degSeqNotConjMainGraph`: spanning subgraph of `(pathGraph 8)^4`
     satisfying the degree-sequence hypotheses for `(k, ℓ) = (4, 2)` while failing the half-degree
     hypothesis under every vertex relabelling.
   - `Papers.arxiv_2407_05889.conjMainNotDegSeqGraph`: spanning subgraph of `(pathGraph 12)^5`
     satisfying the half-degree condition while failing the `(k, ℓ) = (5, 2)` degree-sequence
     condition under every vertex relabelling.

## Main declarations

* `Papers.arxiv_2407_05889.extremalConstructionGraph`,
  `Papers.arxiv_2407_05889.extremalConstructionGraph_le_graphPower`,
  `Papers.arxiv_2407_05889.extremalConstructionGraph_ncard_neighborSet`,
  `Papers.arxiv_2407_05889.extremalConstructionGraph_effectiveMinDegree_eq`,
  `Papers.arxiv_2407_05889.extremalConstructionGraph_bandwidthEffectiveMinDegree_eq`,
  `Papers.arxiv_2407_05889.exists_nonEndpoint_degree_eq_extremalConstructionGraph_one`,
  `Papers.arxiv_2407_05889.ncard_neighborSet_extremalConstructionGraph_eq_iff`,
  `Papers.arxiv_2407_05889.not_isRootedKTwoLSpanningSubdivision_extremalConstructionGraph`,
  `Papers.arxiv_2407_05889.not_hasHamiltonianPath_extremalConstructionGraph_one`,
  `Papers.arxiv_2407_05889.not_isSpanningTopologicalMinor_extremalConstructionGraph_one`,
  `Papers.arxiv_2407_05889.not_isHamiltonian_extremalConstructionGraph_two`,
  `Papers.arxiv_2407_05889.not_isSpanningTopologicalMinor_extremalConstructionGraph_two`,
  `isRootedKTwoLSpanningSubdivision_extremalConstructionGraph_three_three_ten`.
* `Papers.arxiv_2407_05889.degSeqSharpnessGraph`,
  `Papers.arxiv_2407_05889.degSeqSharpnessGraph_le_graphPower`,
  `Papers.arxiv_2407_05889.ncard_neighborSet_degSeqSharpnessGraph_at`,
  `Papers.arxiv_2407_05889.le_ncard_neighborSet_degSeqSharpnessGraph_of_ne`,
  `Papers.arxiv_2407_05889.not_isRootedKTwoLSpanningSubdivision_degSeqSharpnessGraph`.
* `Papers.arxiv_2407_05889.properPathPowerSubgraphTenThree`,
  `Papers.arxiv_2407_05889.pathPowerSevenFourSubgraph`,
  `Papers.arxiv_2407_05889.degSeqNotConjMainGraph`,
  `Papers.arxiv_2407_05889.conjMainNotDegSeqGraph`, and their comparison and witness properties.

## Source correspondence

* Example 4 (`main.tex:93-103`): `Papers.arxiv_2407_05889.extremalConstructionGraph` and
  companion theorems.
* `main.tex:117` (sharpness of Theorem 5 for `i ∈ [k - ℓ]`):
  `Papers.arxiv_2407_05889.degSeqSharpnessGraph` and companion theorems.
* `main.tex:245-246` (comparison of Theorem 2, Theorem 5, and Conjecture 6): finite witness graphs
  and incomparability results.

## Formalization notes

* **Example 4 (`main.tex:100`)**: For `ℓ = 1` (`k ≥ 1`, `n ≥ 2 * k + 2`), all `k + 2` vertices
  `v_1, ..., v_{k + 1}` and `v_n` have degree `k`
  (`Papers.arxiv_2407_05889.exists_nonEndpoint_degree_eq_extremalConstructionGraph_one`), whereas
  uniqueness of the two degree-`k` endpoints holds for `ℓ ≥ 2`
  (`Papers.arxiv_2407_05889.ncard_neighborSet_extremalConstructionGraph_eq_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2407_05889

open SimpleGraph

/-! ### Private Shared Helpers -/

private lemma ncard_neighborSet_comap {V W : Type*} (e : W ≃ V) (G : SimpleGraph V) (w : W) :
    ((G.comap e).neighborSet w).ncard = (G.neighborSet (e w)).ncard := by
  let hiso : G.comap e ≃g G := Iso.comap e G
  rw [← Set.ncard_image_of_injective _ hiso.injective, hiso.image_neighborSet]
  rfl

private lemma ncard_neighborSet_of_adj_iff_interval {n k lo hi : ℕ} (G : SimpleGraph (Fin n))
    (v : Fin n) (hlov : lo ≤ v.val) (hvhi : v.val < hi) (hhin : hi ≤ n)
    (hadj : ∀ w : Fin n, G.Adj v w ↔
      w ≠ v ∧ Int.natAbs ((v.val : ℤ) - (w.val : ℤ)) ≤ k ∧ lo ≤ w.val ∧ w.val < hi) :
    (G.neighborSet v).ncard = min (v.val - lo) k + min (hi - 1 - v.val) k := by
  classical
  let s := G.neighborFinset v
  have hcard : (G.neighborSet v).ncard = s.card := by
    rw [ncard_neighborSet, card_neighborFinset_eq_degree]
  rw [hcard]
  have heq : s.card = Fintype.card (Fin (min (v.val - lo) k) ⊕ Fin (min (hi - 1 - v.val) k)) := by
    refine Finset.card_bij
      (fun w hw ↦ if hlt : w.val < v.val then
          Sum.inl ⟨v.val - w.val - 1, by
            rw [mem_neighborFinset, hadj] at hw; omega⟩
        else
          Sum.inr ⟨w.val - v.val - 1, by
            rw [mem_neighborFinset, hadj] at hw; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun w₁ hw₁ w₂ hw₂ h ↦ ?_)
      (fun x _ ↦ ?_)
    · rw [mem_neighborFinset, hadj] at hw₁ hw₂
      have hv1 : v.val ≠ w₁.val := Fin.val_injective.ne hw₁.1.symm
      have hv2 : v.val ≠ w₂.val := Fin.val_injective.ne hw₂.1.symm
      split_ifs at h with h₁ h₂ <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at h
      · exact Fin.ext (by omega)
      · exact Fin.ext (by omega)
    · rcases x with i | i
      · refine ⟨⟨v.val - (i.val + 1), by omega⟩, ?_, ?_⟩
        · rw [mem_neighborFinset, hadj]
          exact ⟨Fin.ext_iff.ne.mpr (by dsimp; omega), by dsimp; omega, by dsimp; omega,
            by dsimp; omega⟩
        · have hi' : v.val - (i.val + 1) < v.val := by omega
          simp [hi', Fin.ext_iff]; omega
      · refine ⟨⟨v.val + (i.val + 1), by omega⟩, ?_, ?_⟩
        · rw [mem_neighborFinset, hadj]
          exact ⟨Fin.ext_iff.ne.mpr (by dsimp; omega), by dsimp; omega, by dsimp; omega,
            by dsimp; omega⟩
        · have hi' : ¬ (v.val + (i.val + 1) < v.val) := by omega
          simp [hi']
  simpa using heq

private def splitPathPowerGraph (n k ℓ s : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ k ∧
      ((u.val < s + ℓ ∧ v.val < s + ℓ) ∨ (s + 1 ≤ u.val ∧ s + 1 ≤ v.val))
  symm.symm _ _ h := ⟨h.1.symm, by omega, h.2.2.imp And.symm And.symm⟩
  loopless.irrefl _ h := h.1 rfl

private lemma splitPathPowerGraph_le_graphPower (n k ℓ s : ℕ) :
    splitPathPowerGraph n k ℓ s ≤ (pathGraph n).graphPower k := by
  intro u v huv
  rw [graphPower_pathGraph_adj]
  exact ⟨huv.1, huv.2.1⟩

private lemma ncard_neighborSet_splitPathPower {n k ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hsn : s + ℓ ≤ n)
    (v : Fin n) :
    ((splitPathPowerGraph n k ℓ s).neighborSet v).ncard =
      if v.val < s + 1 then min v.val k + min (s + ℓ - 1 - v.val) k
      else if v.val < s + ℓ then min v.val k + min (n - 1 - v.val) k
      else min (v.val - (s + 1)) k + min (n - 1 - v.val) k := by
  split_ifs with hv1 hv2
  · refine ncard_neighborSet_of_adj_iff_interval (splitPathPowerGraph n k ℓ s) v
      (Nat.zero_le _) (by omega) hsn fun w ↦ ?_
    change (_ ∧ _ ∧ ((v.val < s + ℓ ∧ w.val < s + ℓ) ∨ (s + 1 ≤ v.val ∧ s + 1 ≤ w.val))) ↔ _
    omega
  · have hsame : (splitPathPowerGraph n k ℓ s).neighborSet v =
        ((pathGraph n).graphPower k).neighborSet v := by
      ext w
      rw [mem_neighborSet, mem_neighborSet, graphPower_pathGraph_adj]
      change (_ ∧ _ ∧ ((v.val < s + ℓ ∧ w.val < s + ℓ) ∨ (s + 1 ≤ v.val ∧ s + 1 ≤ w.val))) ↔ _
      constructor
      · intro h; exact ⟨h.1, by omega⟩
      · intro h; exact ⟨h.1, by omega, by omega⟩
    rw [hsame, ncard_neighborSet_graphPower_pathGraph]
  · refine ncard_neighborSet_of_adj_iff_interval (splitPathPowerGraph n k ℓ s) v
      (by omega) v.isLt le_rfl fun w ↦ ?_
    change (_ ∧ _ ∧ ((v.val < s + ℓ ∧ w.val < s + ℓ) ∨ (s + 1 ≤ v.val ∧ s + 1 ≤ w.val))) ↔ _
    omega

private lemma splitPathPower_sep_not_reachable {n k ℓ s : ℕ} (hℓ : 1 ≤ ℓ) (hsn : s + ℓ < n) :
    let X : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ s + 1 ≤ i.val ∧ i.val < s + ℓ
    ∃ (h0 : (⟨0, by omega⟩ : Fin n) ∉ X) (hn1 : (⟨n - 1, by omega⟩ : Fin n) ∉ X),
      X.card = ℓ - 1 ∧
      ¬ ((splitPathPowerGraph n k ℓ s).induce (X : Set (Fin n))ᶜ).Reachable
          ⟨⟨0, by omega⟩, h0⟩ ⟨⟨n - 1, by omega⟩, hn1⟩ := by
  intro X
  have h0 : (⟨0, by omega⟩ : Fin n) ∉ X := by simp [X]
  have hn1 : (⟨n - 1, by omega⟩ : Fin n) ∉ X := by
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  refine ⟨h0, hn1, ?_, ?_⟩
  · have hcard : X.card = (Finset.univ : Finset (Fin (ℓ - 1))).card := by
      symm
      refine Finset.card_bij (fun i _ ↦ ⟨s + 1 + i.val, by omega⟩)
        (fun i _ ↦ by
          simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
          omega)
        (fun i _ j _ hij ↦ Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega))
        (fun y hy ↦ by
          simp only [X, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact ⟨⟨y.val - (s + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    simpa using hcard
  · rintro ⟨w⟩
    let f : ↥(X : Set (Fin n))ᶜ → Bool := fun x ↦ decide (x.1.val < s + 1)
    have hf : ∀ {a b : ↥(X : Set (Fin n))ᶜ},
        ((splitPathPowerGraph n k ℓ s).induce (X : Set (Fin n))ᶜ).Adj a b → f a = f b := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      simp only [X, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] at ha hb
      rw [induce_adj] at hab
      change _ ∧ _ ∧ ((a.val < s + ℓ ∧ b.val < s + ℓ) ∨ (s + 1 ≤ a.val ∧ s + 1 ≤ b.val)) at hab
      simp only [f]
      by_cases ha1 : a.val < s + 1 <;> by_cases hb1 : b.val < s + 1
      · simp [ha1, hb1]
      · exfalso; omega
      · exfalso; omega
      · simp [ha1, hb1]
    have hconst : ∀ {a b : ↥(X : Set (Fin n))ᶜ}
        (p : ((splitPathPowerGraph n k ℓ s).induce (X : Set (Fin n))ᶜ).Walk a b),
        f a = f b := fun p ↦ by
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hf hadj).trans ih
    have heq := hconst w
    simp [f] at heq
    omega

private lemma reachable_induce_of_mem_support {V : Type*} {G : SimpleGraph V} {S : Set V}
    {u v : V} (p : G.Walk u v) (hp : ∀ y ∈ p.support, y ∈ S) {z : V} (hz : z ∈ p.support) :
    (G.induce S).Reachable ⟨u, hp u p.start_mem_support⟩ ⟨z, hp z hz⟩ := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; exact .refl _
  | @cons a b c hadj q ih =>
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · exact .refl _
    · have hpq : ∀ y ∈ q.support, y ∈ S := fun y hy ↦ hp y (Walk.support_subset_support_cons _ _ hy)
      have hadj' : (G.induce S).Adj ⟨a, hp a (Walk.start_mem_support _)⟩
          ⟨b, hpq b q.start_mem_support⟩ := hadj
      exact hadj'.reachable.trans (ih hpq hzq)

private lemma reachable_induce_compl_singleton_of_isHamiltonian {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hH : G.IsHamiltonian) (hn : 3 ≤ Fintype.card V)
    (x : V) {u v : V} (hu : u ≠ x) (hv : v ≠ x) :
    (G.induce ({x} : Set V)ᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  have hnontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c, hc⟩ := hH.exists_isHamiltonianCycle x
  have hlen_c : c.length = Fintype.card V := hc.length_eq
  have hnot_nil : ¬ c.tail.Nil := by
    rw [Walk.not_nil_iff_lt_length, Walk.length_tail, hlen_c]
    omega
  let q := c.tail.dropLast
  have hx_not_mem : x ∉ q.support := fun hmem ↦ by
    have hnd := hc.isCycle.isPath_tail.support_nodup
    rw [← c.tail.support_dropLast_concat hnot_nil, List.nodup_append'] at hnd
    exact hnd.2.2 hmem (List.mem_singleton_self x)
  have hq_sub : ∀ y ∈ q.support, y ∈ ({x} : Set V)ᶜ := fun y hy heq ↦
    hx_not_mem (heq ▸ hy)
  have hmem_q : ∀ z : V, z ≠ x → z ∈ q.support := fun z hz ↦ by
    have hzc : z ∈ c.support := hc.mem_support z
    rw [← c.cons_tail_eq hc.not_nil, Walk.support_cons, List.mem_cons] at hzc
    have hztail : z ∈ c.tail.support := hzc.resolve_left hz
    rw [← c.tail.support_dropLast_concat hnot_nil, List.mem_append, List.mem_singleton] at hztail
    exact hztail.resolve_right hz
  have hru := reachable_induce_of_mem_support q hq_sub (hmem_q u hu)
  have hrv := reachable_induce_of_mem_support q hq_sub (hmem_q v hv)
  exact hru.symm.trans hrv

/-! ### Extremal Construction (Example 4) -/

/-- Extremal construction on `Fin n` formed as the union of the `k`-th distance powers of the
prefix subpath `[0, k + ℓ)` and suffix subpath `[k + 1, n)`. -/
def extremalConstructionGraph (n k ℓ : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ k ∧
      ((u.val < k + ℓ ∧ v.val < k + ℓ) ∨ (k + 1 ≤ u.val ∧ k + 1 ≤ v.val))
  symm.symm _ _ h := ⟨h.1.symm, by omega, h.2.2.imp And.symm And.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `extremalConstructionGraph`. -/
lemma extremalConstructionGraph_def (n k ℓ : ℕ) :
    extremalConstructionGraph n k ℓ =
      { Adj := fun u v ↦
          u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ k ∧
            ((u.val < k + ℓ ∧ v.val < k + ℓ) ∨ (k + 1 ≤ u.val ∧ k + 1 ≤ v.val))
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, by omega, h.2.2.imp And.symm And.symm⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } := rfl

/-- Adjacency characterization of `extremalConstructionGraph`. -/
@[simp, grind =]
lemma extremalConstructionGraph_adj {n k ℓ : ℕ} {u v : Fin n} :
    (extremalConstructionGraph n k ℓ).Adj u v ↔
      u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ k ∧
        ((u.val < k + ℓ ∧ v.val < k + ℓ) ∨ (k + 1 ≤ u.val ∧ k + 1 ≤ v.val)) := Iff.rfl

/-- Decidable adjacency instance for `extremalConstructionGraph`. -/
instance instDecidableRelExtremalConstructionGraph (n k ℓ : ℕ) :
    DecidableRel (extremalConstructionGraph n k ℓ).Adj := fun u v ↦
  inferInstanceAs (Decidable
    (u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ k ∧
      ((u.val < k + ℓ ∧ v.val < k + ℓ) ∨ (k + 1 ≤ u.val ∧ k + 1 ≤ v.val))))

private lemma extremalConstructionGraph_eq_split (n k ℓ : ℕ) :
    extremalConstructionGraph n k ℓ = splitPathPowerGraph n k ℓ k := by
  ext u v; rfl

/-- `extremalConstructionGraph n k ℓ` is a spanning subgraph of `(pathGraph n).graphPower k`. -/
theorem extremalConstructionGraph_le_graphPower (n k ℓ : ℕ) :
    extremalConstructionGraph n k ℓ ≤ (pathGraph n).graphPower k := by
  rw [extremalConstructionGraph_eq_split]
  exact splitPathPowerGraph_le_graphPower n k ℓ k

/-- `extremalConstructionGraph n k ℓ` has bandwidth at most `k`. -/
theorem extremalConstructionGraph_hasBandwidthLe (n k ℓ : ℕ) :
    (extremalConstructionGraph n k ℓ).HasBandwidthLe k :=
  hasBandwidthLe_iff_exists_comap_le_graphPower.mpr
    ⟨n, Equiv.refl (Fin n), by simpa using extremalConstructionGraph_le_graphPower n k ℓ⟩

/-- Exact vertex degree formula in `extremalConstructionGraph n k ℓ` when `1 ≤ ℓ` and
`2 * k + ℓ ≤ n`. -/
theorem extremalConstructionGraph_ncard_neighborSet {n k ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hn : 2 * k + ℓ ≤ n) (v : Fin n) :
    ((extremalConstructionGraph n k ℓ).neighborSet v).ncard =
      if v.val < k + 1 then v.val + min (k + ℓ - 1 - v.val) k
      else if v.val < k + ℓ then 2 * k
      else min (v.val - (k + 1)) k + min (n - 1 - v.val) k := by
  rw [extremalConstructionGraph_eq_split, ncard_neighborSet_splitPathPower hℓ (by omega) v]
  split_ifs with hv1 hv2
  · rw [min_eq_left (by omega)]
  · rw [min_eq_right (by omega), min_eq_right (by omega), two_mul]
  · rfl

/-- `extremalConstructionGraph n k ℓ` has effective minimum degree at least `k + ℓ - 1` relative
to `(pathGraph n).graphPower k`. -/
theorem extremalConstructionGraph_hasEffectiveMinDegree {n k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hn : 2 * k + ℓ + 1 ≤ n) :
    (extremalConstructionGraph n k ℓ).HasEffectiveMinDegree ((pathGraph n).graphPower k)
      (k + ℓ - 1) := by
  refine ⟨extremalConstructionGraph_le_graphPower n k ℓ, fun v ↦ ?_⟩
  rw [ncard_neighborSet_graphPower_pathGraph,
    extremalConstructionGraph_ncard_neighborSet hℓ (by omega)]
  have hvlt : v.val < n := v.isLt
  split_ifs with hv1 hv2 <;> omega

/-- `extremalConstructionGraph n k ℓ` fails effective minimum degree `k + ℓ` relative to
`(pathGraph n).graphPower k` (witnessed at vertex `k`). -/
theorem extremalConstructionGraph_not_hasEffectiveMinDegree {n k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hn : 2 * k + ℓ + 1 ≤ n) :
    ¬ (extremalConstructionGraph n k ℓ).HasEffectiveMinDegree ((pathGraph n).graphPower k)
      (k + ℓ) := by
  rintro ⟨_, hdeg⟩
  have hk := hdeg ⟨k, by omega⟩
  rw [ncard_neighborSet_graphPower_pathGraph,
    extremalConstructionGraph_ncard_neighborSet hℓ (by omega)] at hk
  dsimp at hk
  rw [min_self, min_eq_right (by omega : k ≤ n - 1 - k)] at hk
  split_ifs at hk <;> omega

/-- Exact effective minimum degree of `extremalConstructionGraph n k ℓ` relative to
`(pathGraph n).graphPower k`: `effectiveMinDegree = k + ℓ - 1`. -/
theorem extremalConstructionGraph_effectiveMinDegree_eq {n k ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hn : 2 * k + ℓ + 1 ≤ n) :
    (extremalConstructionGraph n k ℓ).effectiveMinDegree ((pathGraph n).graphPower k) =
      ↑(k + ℓ - 1) := by
  refine le_antisymm ?_
    ((coe_le_effectiveMinDegree_iff (extremalConstructionGraph_le_graphPower n k ℓ)
      (k + ℓ - 1)).mpr (extremalConstructionGraph_hasEffectiveMinDegree hℓ hℓk hn))
  rw [effectiveMinDegree_def]
  refine sSup_le ?_
  rintro _ ⟨m, rfl, hm⟩
  rcases le_or_gt m (k + ℓ - 1) with hle | hlt
  · exact Nat.cast_le.mpr hle
  · exact absurd (hm.anti_deg (by omega))
      (extremalConstructionGraph_not_hasEffectiveMinDegree hℓ hℓk hn)

/-- Under every vertex bijection `w : Fin m ≃ Fin n`, `extremalConstructionGraph n k ℓ` fails
bandwidth-`k` effective minimum degree `k + ℓ` (since it has at least `2 * ℓ + 2` vertices of degree
below `k + ℓ`, versus at most `2 * ℓ` in `(pathGraph n).graphPower k`). -/
theorem extremalConstructionGraph_not_hasBandwidthEffectiveMinDegree {n k ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓk : ℓ ≤ k) (hn : 2 * k + ℓ + 1 ≤ n) :
    ¬ (extremalConstructionGraph n k ℓ).HasBandwidthEffectiveMinDegree k (k + ℓ) := by
  rintro h
  rw [hasBandwidthEffectiveMinDegree_iff] at h
  obtain ⟨m, w, _, hdeg⟩ := h
  have hmn : m = n := by simpa using Fintype.card_congr w
  subst hmn
  let S : Finset (Fin m) := Finset.univ.filter fun v : Fin m ↦
    ((extremalConstructionGraph m k ℓ).neighborSet v).ncard < k + ℓ
  let T : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦
    (((pathGraph m).graphPower k).neighborSet i).ncard < k + ℓ
  let L : Finset (Fin m) := Finset.univ.filter fun v : Fin m ↦
    v.val < ℓ ∨ v.val = k ∨ v.val = k + ℓ ∨ m - ℓ ≤ v.val
  have hLS : L ⊆ S := fun v hv ↦ by
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [extremalConstructionGraph_ncard_neighborSet hℓ (by omega)]
    have hvlt : v.val < m := v.isLt
    split_ifs with hv1 hv2 <;> omega
  have hL_card : L.card = 2 * ℓ + 2 := by
    let L₁ : Finset (Fin m) := Finset.univ.filter fun v : Fin m ↦ v.val < ℓ
    let L₂ : Finset (Fin m) := {⟨k, by omega⟩}
    let L₃ : Finset (Fin m) := {⟨k + ℓ, by omega⟩}
    let L₄ : Finset (Fin m) := Finset.univ.filter fun v : Fin m ↦ m - ℓ ≤ v.val
    have hL1 : L₁.card = ℓ := by
      have hcard : L₁.card = (Finset.univ : Finset (Fin ℓ)).card := by
        symm
        refine Finset.card_bij (fun i _ ↦ ⟨i.val, by omega⟩)
          (fun i _ ↦ by simp only [L₁, Finset.mem_filter, Finset.mem_univ, true_and]; exact i.isLt)
          (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
          (fun v hv ↦ by
            simp only [L₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact ⟨⟨v.val, hv⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simpa using hcard
    have hL4 : L₄.card = ℓ := by
      have hcard : L₄.card = (Finset.univ : Finset (Fin ℓ)).card := by
        symm
        refine Finset.card_bij (fun i _ ↦ ⟨m - ℓ + i.val, by omega⟩)
          (fun i _ ↦ by
            simp only [L₄, Finset.mem_filter, Finset.mem_univ, true_and]
            omega)
          (fun i₁ _ i₂ _ h ↦ Fin.ext (by simp only [Fin.ext_iff] at h; omega))
          (fun v hv ↦ by
            simp only [L₄, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            have hvlt := v.isLt
            exact ⟨⟨v.val - (m - ℓ), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      simpa using hcard
    have hdisj34 : Disjoint L₃ L₄ := Finset.disjoint_left.mpr fun v h3 h4 ↦ by
      simp only [L₃, L₄, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff] at h3 h4; omega
    have hdisj234 : Disjoint L₂ (L₃ ∪ L₄) := Finset.disjoint_left.mpr fun v h2 h34 ↦ by
      simp only [L₂, L₃, L₄, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff] at h2 h34; omega
    have hdisj1234 : Disjoint L₁ (L₂ ∪ (L₃ ∪ L₄)) := Finset.disjoint_left.mpr fun v h1 h234 ↦ by
      simp only [L₁, L₂, L₃, L₄, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.ext_iff] at h1 h234; omega
    have hLeq : L = L₁ ∪ (L₂ ∪ (L₃ ∪ L₄)) := by
      ext v
      simp only [L, L₁, L₂, L₃, L₄, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        Finset.mem_univ, true_and, Fin.ext_iff]
    rw [hLeq, Finset.card_union_of_disjoint hdisj1234, Finset.card_union_of_disjoint hdisj234,
      Finset.card_union_of_disjoint hdisj34, hL1, hL4, Finset.card_singleton, Finset.card_singleton]
    omega
  have himg_sub : S.image w.symm ⊆ T := fun i hi ↦ by
    obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp hi
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvS
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdi := hdeg (w.symm v)
    rw [ncard_neighborSet_comap, w.apply_symm_apply] at hdi
    omega
  have hT_sub : T ⊆ Finset.univ.filter fun i : Fin m ↦ i.val < ℓ ∨ m - ℓ ≤ i.val := by
    intro i hi
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [ncard_neighborSet_graphPower_pathGraph] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hilt : i.val < m := i.isLt
    omega
  have hT_card : T.card ≤ 2 * ℓ := by
    let B := Finset.univ.filter fun i : Fin m ↦ i.val < ℓ ∨ m - ℓ ≤ i.val
    have hB_card : B.card ≤ Fintype.card (Fin ℓ ⊕ Fin ℓ) := by
      refine Finset.card_le_card_of_injOn (fun i ↦ if hlt : i.val < ℓ then Sum.inl ⟨i.val, hlt⟩
          else Sum.inr ⟨i.val - (m - ℓ), by have := i.isLt; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun a ha b hb h ↦ ?_)
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      dsimp only at h
      split_ifs at h with ha1 hb1 <;> simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at h
      · exact Fin.ext h
      · exact Fin.ext (by omega)
    simp only [Fintype.card_sum, Fintype.card_fin] at hB_card
    exact (Finset.card_le_card hT_sub).trans (hB_card.trans (by omega))
  have hSL : S.card ≤ T.card := by
    rw [← Finset.card_image_of_injective S w.symm.injective]
    exact Finset.card_le_card himg_sub
  have hLS_card := Finset.card_le_card hLS
  omega

/-- Exact bandwidth-`k` effective minimum degree of `extremalConstructionGraph n k ℓ`:
`bandwidthEffectiveMinDegree k = k + ℓ - 1`. -/
theorem extremalConstructionGraph_bandwidthEffectiveMinDegree_eq {n k ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hℓk : ℓ ≤ k) (hn : 2 * k + ℓ + 1 ≤ n) :
    (extremalConstructionGraph n k ℓ).bandwidthEffectiveMinDegree k = ↑(k + ℓ - 1) := by
  have hmem : (extremalConstructionGraph n k ℓ).HasBandwidthEffectiveMinDegree k (k + ℓ - 1) :=
    ⟨n, Equiv.refl (Fin n), by
      simpa using extremalConstructionGraph_hasEffectiveMinDegree hℓ hℓk hn⟩
  refine le_antisymm ?_
    ((coe_le_bandwidthEffectiveMinDegree_iff (extremalConstructionGraph_hasBandwidthLe n k ℓ)
      (k + ℓ - 1)).mpr hmem)
  rw [bandwidthEffectiveMinDegree_def]
  refine sSup_le ?_
  rintro _ ⟨m, rfl, hm⟩
  rcases le_or_gt m (k + ℓ - 1) with hle | hlt
  · exact Nat.cast_le.mpr hle
  · exact absurd (hm.anti_ell (by omega))
      (extremalConstructionGraph_not_hasBandwidthEffectiveMinDegree hℓ hℓk hn)

/-- **Boundary witness (`ℓ = 1`)**: when `ℓ = 1`, `1 ≤ k`, and `2 * k + 2 ≤ n`, vertex `1`
(distinct from `0` and `n - 1`) also has degree `k` in `extremalConstructionGraph n k 1`,
showing that the endpoint-uniqueness remark in Example 4 (`main.tex:100`) requires `ℓ ≥ 2`. -/
theorem exists_nonEndpoint_degree_eq_extremalConstructionGraph_one {n k : ℕ} (hk : 1 ≤ k)
    (hn : 2 * k + 2 ≤ n) :
    ∃ v : Fin n, v.val ≠ 0 ∧ v.val ≠ n - 1 ∧
      ((extremalConstructionGraph n k 1).neighborSet v).ncard = k := by
  refine ⟨⟨1, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
  rw [extremalConstructionGraph_ncard_neighborSet le_rfl (by omega)]
  dsimp
  split_ifs <;> omega

/-- **Uniqueness characterization (`ℓ ≥ 2`)**: when `2 ≤ ℓ`, `ℓ ≤ k`, and `2 * k + ℓ + 1 ≤ n`, the
vertices of degree `k` in `extremalConstructionGraph n k ℓ` are precisely `0` and `n - 1`. -/
theorem ncard_neighborSet_extremalConstructionGraph_eq_iff {n k ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓk : ℓ ≤ k)
    (hn : 2 * k + ℓ + 1 ≤ n) (v : Fin n) :
    ((extremalConstructionGraph n k ℓ).neighborSet v).ncard = k ↔ v.val = 0 ∨ v.val = n - 1 := by
  rw [extremalConstructionGraph_ncard_neighborSet (by omega) (by omega)]
  have hvlt : v.val < n := v.isLt
  split_ifs with hv1 hv2 <;> omega

/-- Menger separator obstruction for `extremalConstructionGraph n k ℓ`: when `1 ≤ ℓ` and
`k + ℓ < n`, the `(ℓ - 1)`-element overlap `{k + 1, ..., k + ℓ - 1}` separates `0` from `n - 1`,
precluding a spanning subdivision of `K_{2, ℓ}` rooted at `0` and `n - 1`. -/
theorem not_isRootedKTwoLSpanningSubdivision_extremalConstructionGraph {n k ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hn : k + ℓ < n) :
    ¬ (extremalConstructionGraph n k ℓ).IsRootedKTwoLSpanningSubdivision ℓ
      ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [extremalConstructionGraph_eq_split]
  obtain ⟨h0, hn1, hcard, hnot⟩ :=
    splitPathPower_sep_not_reachable (k := k) hℓ hn
  exact not_isRootedKTwoLSpanningSubdivision_of_separator (by omega : _ < ℓ) h0 hn1 hnot

/-- When `ℓ = 1` and `k + 1 < n`, `extremalConstructionGraph n k 1` is disconnected and admits no
Hamiltonian path. -/
theorem not_hasHamiltonianPath_extremalConstructionGraph_one {n k : ℕ} (hn : k + 1 < n) :
    ¬ (extremalConstructionGraph n k 1).HasHamiltonianPath := by
  rintro ⟨u, v, p, hp⟩
  have hreach : (extremalConstructionGraph n k 1).Reachable ⟨0, by omega⟩ ⟨n - 1, by omega⟩ :=
    hp.connected.preconnected ⟨0, by omega⟩ ⟨n - 1, by omega⟩
  rw [extremalConstructionGraph_eq_split] at hreach
  obtain ⟨h0, hn1, _, hnot⟩ :=
    splitPathPower_sep_not_reachable (k := k) (ℓ := 1) le_rfl hn
  let X : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ k + 1 ≤ i.val ∧ i.val < k + 1
  have hXempty : (X : Set (Fin n))ᶜ = Set.univ := by
    ext z
    simp only [X, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_univ, iff_true]
    omega
  apply hnot
  obtain ⟨w⟩ := hreach
  let φ : splitPathPowerGraph n k 1 k →g (splitPathPowerGraph n k 1 k).induce (X : Set (Fin n))ᶜ :=
    ⟨fun z ↦ ⟨z, hXempty ▸ Set.mem_univ z⟩, fun h ↦ h⟩
  exact ⟨w.map φ⟩

/-- When `ℓ = 1` and `k + 1 < n`, `extremalConstructionGraph n k 1` contains no spanning topological
minor of `K_{2, 1}` at all (regardless of root placement). -/
theorem not_isSpanningTopologicalMinor_extremalConstructionGraph_one {n k : ℕ}
    (hn : k + 1 < n) :
    ¬ IsSpanningTopologicalMinor (completeBipartiteGraph (Fin 2) (Fin 1))
      (extremalConstructionGraph n k 1) := by
  rintro ⟨f, hf⟩
  have hsub : (extremalConstructionGraph n k 1).IsRootedKTwoLSpanningSubdivision 1
      (f (Sum.inl 0)) (f (Sum.inl 1)) := ⟨f, hf, rfl, rfl⟩
  exact not_hasHamiltonianPath_extremalConstructionGraph_one hn hsub.hasHamiltonianPath

/-- When `ℓ = 2` and `k + 2 < n`, `extremalConstructionGraph n k 2` has cut vertex `k + 1`
separating `0` from `n - 1`, so it is not Hamiltonian. -/
theorem not_isHamiltonian_extremalConstructionGraph_two {n k : ℕ} (hn : k + 2 < n) :
    ¬ (extremalConstructionGraph n k 2).IsHamiltonian := by
  intro hH
  have h0ne : (⟨0, by omega⟩ : Fin n) ≠ ⟨k + 1, by omega⟩ := by simp [Fin.ext_iff]
  have hn1ne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨k + 1, by omega⟩ := by
    simp only [ne_eq, Fin.ext_iff]
    omega
  have hreach := reachable_induce_compl_singleton_of_isHamiltonian hH
    (by rw [Fintype.card_fin]; omega) ⟨k + 1, by omega⟩ h0ne hn1ne
  rw [extremalConstructionGraph_eq_split] at hreach
  obtain ⟨h0, hn1, _, hnot⟩ :=
    splitPathPower_sep_not_reachable (k := k) (ℓ := 2) (by omega) hn
  let X : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ k + 1 ≤ i.val ∧ i.val < k + 2
  have hXeq : (X : Set (Fin n)) = ({(⟨k + 1, by omega⟩ : Fin n)} : Set (Fin n)) := by
    ext z
    simp only [X, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_singleton_iff, Fin.ext_iff]
    omega
  apply hnot
  rcases hreach with ⟨w⟩
  let φ : (splitPathPowerGraph n k 2 k).induce ({(⟨k + 1, by omega⟩ : Fin n)} : Set (Fin n))ᶜ →g
      (splitPathPowerGraph n k 2 k).induce (X : Set (Fin n))ᶜ :=
    ⟨fun z ↦ ⟨z.1, by rw [hXeq]; exact z.2⟩, fun h ↦ h⟩
  exact ⟨w.map φ⟩

/-- When `ℓ = 2` and `k + 2 < n`, `extremalConstructionGraph n k 2` contains no spanning topological
minor of `K_{2, 2}` at all (regardless of root placement). -/
theorem not_isSpanningTopologicalMinor_extremalConstructionGraph_two {n k : ℕ}
    (hn : k + 2 < n) :
    ¬ IsSpanningTopologicalMinor (completeBipartiteGraph (Fin 2) (Fin 2))
      (extremalConstructionGraph n k 2) := by
  rintro ⟨f, hf⟩
  have hsub : (extremalConstructionGraph n k 2).IsRootedKTwoLSpanningSubdivision 2
      (f (Sum.inl 0)) (f (Sum.inl 1)) := ⟨f, hf, rfl, rfl⟩
  exact not_isHamiltonian_extremalConstructionGraph_two hn hsub.isHamiltonian

/-- Positive witness for `ℓ = 3`: `extremalConstructionGraph 10 3 3` contains a spanning
subdivision of `K_{2, 3}` rooted at `{4, 5}`, witnessed by the disjoint paths `[1, 0, 3]`, `[2]`,
and `[7, 9, 8, 6]`. -/
theorem isRootedKTwoLSpanningSubdivision_extremalConstructionGraph_three_three_ten :
    (extremalConstructionGraph 10 3 3).IsRootedKTwoLSpanningSubdivision 3 4 5 := by
  let G := extremalConstructionGraph 10 3 3
  let s : Fin 3 → Fin 10 := fun j ↦ match j with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 7
  let t : Fin 3 → Fin 10 := fun j ↦ match j with
    | ⟨0, _⟩ => 3
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 6
  let P : ∀ j : Fin 3, G.Walk (s j) (t j) := fun j ↦ match j with
    | ⟨0, _⟩ => Walk.cons (by decide : G.Adj 1 0) (Walk.cons (by decide : G.Adj 0 3) Walk.nil)
    | ⟨1, _⟩ => Walk.nil
    | ⟨2, _⟩ => Walk.cons (by decide : G.Adj 7 9)
        (Walk.cons (by decide : G.Adj 9 8) (Walk.cons (by decide : G.Adj 8 6) Walk.nil))
  refine IsRootedKTwoLSpanningSubdivision.of_paths (by decide : (4 : Fin 10) ≠ 5)
    (s := s) (t := t) P ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j; fin_cases j <;> simp [P, s, Walk.isPath_def]
  · intro j₁ j₂ hjne
    fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd rfl hjne | simp [P, s]
  · intro z; fin_cases z <;> decide
  · intro j; fin_cases j <;> decide
  · intro j; fin_cases j <;> decide
  · intro j hj; fin_cases j <;> simp [P, s] at hj
  · intro j hj; fin_cases j <;> simp [P, s] at hj
  · intro j; fin_cases j
    · exact ⟨1, by simp [P, s], by decide⟩
    · exact ⟨2, by simp [P, s], by decide⟩
    · exact ⟨7, by simp [P, s], by decide⟩

/-! ### Degree-Sequence Sharpness Construction (`main.tex:117`) -/

/-- Degree-sequence sharpness graph on `Fin n` with split parameter `i₀`: the union of the
`k`-th distance powers of `[0, i₀ + ℓ)` and `[i₀ + 1, n)`. For `1 ≤ ℓ`, `i₀ < k - ℓ`, and
`k + ℓ + i₀ + 2 ≤ n`, every vertex except `i₀` meets the degree-sequence threshold while `i₀` falls
short by `1` and `{i₀ + 1, ..., i₀ + ℓ - 1}` separates `0` from `n - 1`. -/
def degSeqSharpnessGraph (n k ℓ i₀ : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ k ∧
      ((u.val < i₀ + ℓ ∧ v.val < i₀ + ℓ) ∨ (i₀ + 1 ≤ u.val ∧ i₀ + 1 ≤ v.val))
  symm.symm _ _ h := ⟨h.1.symm, by omega, h.2.2.imp And.symm And.symm⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `degSeqSharpnessGraph`. -/
lemma degSeqSharpnessGraph_def (n k ℓ i₀ : ℕ) :
    degSeqSharpnessGraph n k ℓ i₀ =
      { Adj := fun u v ↦
          u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ k ∧
            ((u.val < i₀ + ℓ ∧ v.val < i₀ + ℓ) ∨ (i₀ + 1 ≤ u.val ∧ i₀ + 1 ≤ v.val))
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, by omega, h.2.2.imp And.symm And.symm⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } := rfl

/-- Adjacency characterization of `degSeqSharpnessGraph`. -/
@[simp, grind =]
lemma degSeqSharpnessGraph_adj {n k ℓ i₀ : ℕ} {u v : Fin n} :
    (degSeqSharpnessGraph n k ℓ i₀).Adj u v ↔
      u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ k ∧
        ((u.val < i₀ + ℓ ∧ v.val < i₀ + ℓ) ∨ (i₀ + 1 ≤ u.val ∧ i₀ + 1 ≤ v.val)) := Iff.rfl

/-- Decidable adjacency instance for `degSeqSharpnessGraph`. -/
instance instDecidableRelDegSeqSharpnessGraph (n k ℓ i₀ : ℕ) :
    DecidableRel (degSeqSharpnessGraph n k ℓ i₀).Adj := fun u v ↦
  inferInstanceAs (Decidable
    (u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ k ∧
      ((u.val < i₀ + ℓ ∧ v.val < i₀ + ℓ) ∨ (i₀ + 1 ≤ u.val ∧ i₀ + 1 ≤ v.val))))

private lemma degSeqSharpnessGraph_eq_split (n k ℓ i₀ : ℕ) :
    degSeqSharpnessGraph n k ℓ i₀ = splitPathPowerGraph n k ℓ i₀ := by
  ext u v; rfl

/-- `degSeqSharpnessGraph n k ℓ i₀` is a spanning subgraph of `(pathGraph n).graphPower k`. -/
theorem degSeqSharpnessGraph_le_graphPower (n k ℓ i₀ : ℕ) :
    degSeqSharpnessGraph n k ℓ i₀ ≤ (pathGraph n).graphPower k := by
  rw [degSeqSharpnessGraph_eq_split]
  exact splitPathPowerGraph_le_graphPower n k ℓ i₀

/-- `degSeqSharpnessGraph n k ℓ i₀` has bandwidth at most `k`. -/
theorem degSeqSharpnessGraph_hasBandwidthLe (n k ℓ i₀ : ℕ) :
    (degSeqSharpnessGraph n k ℓ i₀).HasBandwidthLe k :=
  hasBandwidthLe_iff_exists_comap_le_graphPower.mpr
    ⟨n, Equiv.refl (Fin n), by simpa using degSeqSharpnessGraph_le_graphPower n k ℓ i₀⟩

/-- At the critical vertex `i₀` (`i₀ < k - ℓ`), the degree in `degSeqSharpnessGraph n k ℓ i₀` is
`i₀ + ℓ - 1`, one below `min (ℓ + i₀) (min (k + ℓ) (k + (n - 1 - i₀)))`. -/
theorem ncard_neighborSet_degSeqSharpnessGraph_at {n k ℓ i₀ : ℕ} (hℓ : 1 ≤ ℓ)
    (hi₀ : i₀ < k - ℓ) (hn : k + ℓ + i₀ + 2 ≤ n) :
    ((degSeqSharpnessGraph n k ℓ i₀).neighborSet ⟨i₀, by omega⟩).ncard = i₀ + ℓ - 1 := by
  rw [degSeqSharpnessGraph_eq_split, ncard_neighborSet_splitPathPower hℓ (by omega)]
  dsimp
  split_ifs with h1 <;> omega

/-- Every vertex `j ≠ ⟨i₀, _⟩` in `degSeqSharpnessGraph n k ℓ i₀` satisfies the full
degree-sequence lower bound `min (ℓ + j.val) (min (k + ℓ) (k + (n - 1 - j.val)))`. -/
theorem le_ncard_neighborSet_degSeqSharpnessGraph_of_ne {n k ℓ i₀ : ℕ} (hℓ : 1 ≤ ℓ)
    (hi₀ : i₀ < k - ℓ) (hn : k + ℓ + i₀ + 2 ≤ n) {j : Fin n} (hj : j ≠ ⟨i₀, by omega⟩) :
    min (ℓ + j.val) (min (k + ℓ) (k + (n - 1 - j.val))) ≤
      ((degSeqSharpnessGraph n k ℓ i₀).neighborSet j).ncard := by
  rw [degSeqSharpnessGraph_eq_split, ncard_neighborSet_splitPathPower hℓ (by omega)]
  have hjne : j.val ≠ i₀ := Fin.val_injective.ne hj
  have hjlt : j.val < n := j.isLt
  split_ifs with h1 h2 <;> omega

/-- The `(ℓ - 1)`-vertex separator `{i₀ + 1, ..., i₀ + ℓ - 1}` disconnects `0` from `n - 1` in
`degSeqSharpnessGraph n k ℓ i₀` whenever `1 ≤ ℓ` and `i₀ + ℓ < n`, obstructing any spanning
`K_{2, ℓ}` subdivision rooted at `0` and `n - 1`. -/
theorem not_isRootedKTwoLSpanningSubdivision_degSeqSharpnessGraph {n k ℓ i₀ : ℕ} (hℓ : 1 ≤ ℓ)
    (hn : i₀ + ℓ < n) :
    ¬ (degSeqSharpnessGraph n k ℓ i₀).IsRootedKTwoLSpanningSubdivision ℓ
      ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [degSeqSharpnessGraph_eq_split]
  obtain ⟨h0, hn1, hcard, hnot⟩ :=
    splitPathPower_sep_not_reachable (k := k) hℓ hn
  exact not_isRootedKTwoLSpanningSubdivision_of_separator (by omega : _ < ℓ) h0 hn1 hnot

/-! ### Strict Proper Subgraph & Incomparability Witnesses -/

/-- `(pathGraph 10).graphPower 3` with the single edge `s(3, 6)` removed. -/
def properPathPowerSubgraphTenThree : SimpleGraph (Fin 10) where
  Adj u v := u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 3 ∧ s(u, v) ≠ s(3, 6)
  symm.symm _ _ h := ⟨h.1.symm, by omega, by rw [Sym2.eq_swap]; exact h.2.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `properPathPowerSubgraphTenThree`. -/
lemma properPathPowerSubgraphTenThree_def :
    properPathPowerSubgraphTenThree =
      { Adj := fun u v ↦ u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 3 ∧ s(u, v) ≠ s(3, 6)
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, by omega, by rw [Sym2.eq_swap]; exact h.2.2⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } := rfl

/-- Adjacency characterization of `properPathPowerSubgraphTenThree`. -/
@[simp, grind =]
lemma properPathPowerSubgraphTenThree_adj {u v : Fin 10} :
    properPathPowerSubgraphTenThree.Adj u v ↔
      u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 3 ∧ s(u, v) ≠ s(3, 6) := Iff.rfl

/-- Decidable adjacency instance for `properPathPowerSubgraphTenThree`. -/
instance instDecidableRelProperPathPowerSubgraphTenThree :
    DecidableRel properPathPowerSubgraphTenThree.Adj := fun u v ↦
  inferInstanceAs (Decidable
    (u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 3 ∧ s(u, v) ≠ s(3, 6)))

/-- `properPathPowerSubgraphTenThree` is a strict proper subgraph of `(pathGraph 10)^3`. -/
theorem properPathPowerSubgraphTenThree_lt_graphPower :
    properPathPowerSubgraphTenThree < (pathGraph 10).graphPower 3 := by
  refine lt_of_le_not_ge (fun u v huv ↦ ?_) (fun hge ↦ ?_)
  · rw [graphPower_pathGraph_adj]
    exact ⟨huv.1, huv.2.1⟩
  · have hadj : ((pathGraph 10).graphPower 3).Adj 3 6 := by
      rw [graphPower_pathGraph_adj]; decide
    have hsub := hge hadj
    rw [properPathPowerSubgraphTenThree_adj] at hsub
    exact hsub.2.2 rfl

/-- `properPathPowerSubgraphTenThree` has effective minimum degree at least `5` relative to
`(pathGraph 10).graphPower 3`. -/
theorem hasEffectiveMinDegree_properPathPowerSubgraphTenThree :
    properPathPowerSubgraphTenThree.HasEffectiveMinDegree ((pathGraph 10).graphPower 3) 5 := by
  refine ⟨properPathPowerSubgraphTenThree_lt_graphPower.le, fun v ↦ ?_⟩
  rw [ncard_neighborSet_graphPower_pathGraph, ncard_neighborSet]
  fin_cases v <;> decide

/-- `properPathPowerSubgraphTenThree` has effective minimum degree equal to `5` relative to
`(pathGraph 10).graphPower 3`. -/
theorem effectiveMinDegree_properPathPowerSubgraphTenThree :
    properPathPowerSubgraphTenThree.effectiveMinDegree ((pathGraph 10).graphPower 3) = 5 := by
  have hnot : ¬ properPathPowerSubgraphTenThree.HasEffectiveMinDegree
      ((pathGraph 10).graphPower 3) 6 := by
    rintro ⟨_, hdeg⟩
    have h3 := hdeg 3
    rw [ncard_neighborSet_graphPower_pathGraph, ncard_neighborSet] at h3
    revert h3; decide
  refine le_antisymm ?_
    ((coe_le_effectiveMinDegree_iff properPathPowerSubgraphTenThree_lt_graphPower.le 5).mpr
      hasEffectiveMinDegree_properPathPowerSubgraphTenThree)
  rw [effectiveMinDegree_def]
  refine sSup_le ?_
  rintro _ ⟨m, rfl, hm⟩
  rcases le_or_gt m 5 with hle | hlt
  · exact Nat.cast_le.mpr hle
  · exact absurd (hm.anti_deg (by omega)) hnot

/-- `properPathPowerSubgraphTenThree` has bandwidth-`3` effective minimum degree at least `5`. -/
theorem hasBandwidthEffectiveMinDegree_properPathPowerSubgraphTenThree :
    properPathPowerSubgraphTenThree.HasBandwidthEffectiveMinDegree 3 5 :=
  ⟨10, Equiv.refl (Fin 10), by simpa using hasEffectiveMinDegree_properPathPowerSubgraphTenThree⟩

/-- `properPathPowerSubgraphTenThree` satisfies the `(k, ℓ) = (3, 2)` degree-sequence condition
at every vertex. -/
theorem degSeq_hyp_properPathPowerSubgraphTenThree (i : Fin 10) :
    min (2 + i.val) (min (3 + 2) (3 + (10 - 1 - i.val))) ≤
      (properPathPowerSubgraphTenThree.neighborSet i).ncard := by
  rw [ncard_neighborSet]
  fin_cases i <;> decide

/-- `(pathGraph 7).graphPower 4` with edge `s(2, 3)` removed. -/
def pathPowerSevenFourSubgraph : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 4 ∧ s(u, v) ≠ s(2, 3)
  symm.symm _ _ h := ⟨h.1.symm, by omega, by rw [Sym2.eq_swap]; exact h.2.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `pathPowerSevenFourSubgraph`. -/
lemma pathPowerSevenFourSubgraph_def :
    pathPowerSevenFourSubgraph =
      { Adj := fun u v ↦ u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 4 ∧ s(u, v) ≠ s(2, 3)
        symm.symm := fun _ _ h ↦ ⟨h.1.symm, by omega, by rw [Sym2.eq_swap]; exact h.2.2⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } := rfl

/-- Adjacency characterization of `pathPowerSevenFourSubgraph`. -/
@[simp, grind =]
lemma pathPowerSevenFourSubgraph_adj {u v : Fin 7} :
    pathPowerSevenFourSubgraph.Adj u v ↔
      u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 4 ∧ s(u, v) ≠ s(2, 3) := Iff.rfl

/-- Decidable adjacency instance for `pathPowerSevenFourSubgraph`. -/
instance instDecidableRelPathPowerSevenFourSubgraph :
    DecidableRel pathPowerSevenFourSubgraph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    (u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 4 ∧ s(u, v) ≠ s(2, 3)))

/-- `pathPowerSevenFourSubgraph` is a spanning subgraph of `(pathGraph 7).graphPower 4`. -/
theorem pathPowerSevenFourSubgraph_le_graphPower :
    pathPowerSevenFourSubgraph ≤ (pathGraph 7).graphPower 4 := by
  intro u v huv
  rw [graphPower_pathGraph_adj]
  exact ⟨huv.1, huv.2.1⟩

/-- `pathPowerSevenFourSubgraph` satisfies the half-degree condition `deg_P + 4 ≤ 2 * deg_G`. -/
theorem halfDegree_pathPowerSevenFourSubgraph (v : Fin 7) :
    (((pathGraph 7).graphPower 4).neighborSet v).ncard + 4 ≤
      2 * (pathPowerSevenFourSubgraph.neighborSet v).ncard := by
  rw [ncard_neighborSet_graphPower_pathGraph, ncard_neighborSet]
  fin_cases v <;> decide

/-- `pathPowerSevenFourSubgraph` fails `HasBandwidthEffectiveMinDegree 4 6` under every vertex
relabelling (only `1` vertex has degree `≥ 6` versus `3` of degree `6` in `(pathGraph 7)^4`). -/
theorem not_hasBandwidthEffectiveMinDegree_pathPowerSevenFourSubgraph :
    ¬ pathPowerSevenFourSubgraph.HasBandwidthEffectiveMinDegree 4 6 := by
  rw [hasBandwidthEffectiveMinDegree_iff]
  rintro ⟨m, w, _, hdeg⟩
  have hmn : m = 7 := by simpa using Fintype.card_congr w
  subst hmn
  let A : Finset (Fin 7) := Finset.univ.filter fun i : Fin 7 ↦
    6 ≤ (((pathGraph 7).graphPower 4).neighborSet i).ncard
  let B : Finset (Fin 7) := Finset.univ.filter fun v : Fin 7 ↦
    6 ≤ (pathPowerSevenFourSubgraph.neighborSet v).ncard
  have himg : A.image w ⊆ B := fun v hv ↦ by
    obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hv
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hiA
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdi := hdeg i
    rw [ncard_neighborSet_comap] at hdi
    omega
  have hA : A.card = 3 := by
    have hAe : A = Finset.univ.filter fun i : Fin 7 ↦
        6 ≤ min i.val 4 + min (7 - 1 - i.val) 4 := by
      ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and,
        ncard_neighborSet_graphPower_pathGraph]
    rw [hAe]; decide
  have hB : B.card = 1 := by
    have hBe : B = Finset.univ.filter fun v : Fin 7 ↦ 6 ≤ pathPowerSevenFourSubgraph.degree v := by
      ext v; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, ncard_neighborSet]
    rw [hBe]; decide
  have hle := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ w.injective, hA, hB] at hle
  omega

/-- `(pathGraph 8).graphPower 4` with edges `s(0, 3)` and `s(0, 4)` removed. -/
def degSeqNotConjMainGraph : SimpleGraph (Fin 8) where
  Adj u v :=
    u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 4 ∧
      s(u, v) ≠ s(0, 3) ∧ s(u, v) ≠ s(0, 4)
  symm.symm _ _ h :=
    ⟨h.1.symm, by omega, by rw [Sym2.eq_swap]; exact h.2.2.1, by rw [Sym2.eq_swap]; exact h.2.2.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `degSeqNotConjMainGraph`. -/
lemma degSeqNotConjMainGraph_def :
    degSeqNotConjMainGraph =
      { Adj := fun u v ↦
          u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 4 ∧
            s(u, v) ≠ s(0, 3) ∧ s(u, v) ≠ s(0, 4)
        symm.symm := fun _ _ h ↦
          ⟨h.1.symm, by omega, by rw [Sym2.eq_swap]; exact h.2.2.1,
            by rw [Sym2.eq_swap]; exact h.2.2.2⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } := rfl

/-- Adjacency characterization of `degSeqNotConjMainGraph`. -/
@[simp, grind =]
lemma degSeqNotConjMainGraph_adj {u v : Fin 8} :
    degSeqNotConjMainGraph.Adj u v ↔
      u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 4 ∧
        s(u, v) ≠ s(0, 3) ∧ s(u, v) ≠ s(0, 4) := Iff.rfl

/-- Decidable adjacency instance for `degSeqNotConjMainGraph`. -/
instance instDecidableRelDegSeqNotConjMainGraph :
    DecidableRel degSeqNotConjMainGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    (u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 4 ∧
      s(u, v) ≠ s(0, 3) ∧ s(u, v) ≠ s(0, 4)))

/-- `degSeqNotConjMainGraph` is a spanning subgraph of `(pathGraph 8).graphPower 4`. -/
theorem degSeqNotConjMainGraph_le_graphPower :
    degSeqNotConjMainGraph ≤ (pathGraph 8).graphPower 4 := by
  intro u v huv
  rw [graphPower_pathGraph_adj]
  exact ⟨huv.1, huv.2.1⟩

/-- `degSeqNotConjMainGraph` satisfies the `(k, ℓ) = (4, 2)` degree-sequence condition at every
vertex. -/
theorem degSeq_hyp_degSeqNotConjMainGraph (i : Fin 8) :
    min (2 + i.val) (min (4 + 2) (4 + (8 - 1 - i.val))) ≤
      (degSeqNotConjMainGraph.neighborSet i).ncard := by
  rw [ncard_neighborSet]
  fin_cases i <;> decide

/-- Under every vertex bijection `w : Fin 8 ≃ Fin 8`, `degSeqNotConjMainGraph.comap w` violates
the half-degree condition relative to `(pathGraph 8).graphPower 4` (since vertex `0` has degree
`2`, giving `2 * 2 < 4 + 4`). -/
theorem not_halfDegree_comap_degSeqNotConjMainGraph (w : Fin 8 ≃ Fin 8) :
    ∃ v : Fin 8,
      2 * ((degSeqNotConjMainGraph.comap w).neighborSet v).ncard <
        (((pathGraph 8).graphPower 4).neighborSet v).ncard + 4 := by
  refine ⟨w.symm 0, ?_⟩
  rw [ncard_neighborSet_comap, w.apply_symm_apply, ncard_neighborSet,
    ncard_neighborSet_graphPower_pathGraph]
  have hdeg0 : degSeqNotConjMainGraph.degree 0 = 2 := by decide
  have hvlt : (w.symm 0).val < 8 := (w.symm 0).isLt
  omega

/-- `(pathGraph 12).graphPower 5` minus `{s(1,5), s(2,6), s(5,9), s(6,10), s(3,5), s(6,8),
s(3,7), s(4,8), s(4,7)}`. -/
def conjMainNotDegSeqGraph : SimpleGraph (Fin 12) where
  Adj u v :=
    u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 5 ∧
      s(u, v) ∉ ({s(1, 5), s(2, 6), s(5, 9), s(6, 10), s(3, 5),
        s(6, 8), s(3, 7), s(4, 8), s(4, 7)} : Finset (Sym2 (Fin 12)))
  symm.symm u v h :=
    ⟨h.1.symm, by omega, by rw [Sym2.eq_swap (a := v) (b := u)]; exact h.2.2⟩
  loopless.irrefl _ h := h.1 rfl

/-- Definitional expansion of `conjMainNotDegSeqGraph`. -/
lemma conjMainNotDegSeqGraph_def :
    conjMainNotDegSeqGraph =
      { Adj := fun u v ↦
          u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 5 ∧
            s(u, v) ∉ ({s(1, 5), s(2, 6), s(5, 9), s(6, 10), s(3, 5),
              s(6, 8), s(3, 7), s(4, 8), s(4, 7)} : Finset (Sym2 (Fin 12)))
        symm.symm := fun u v h ↦
          ⟨h.1.symm, by omega, by rw [Sym2.eq_swap (a := v) (b := u)]; exact h.2.2⟩
        loopless.irrefl := fun _ h ↦ h.1 rfl } := rfl

/-- Adjacency characterization of `conjMainNotDegSeqGraph`. -/
@[simp, grind =]
lemma conjMainNotDegSeqGraph_adj {u v : Fin 12} :
    conjMainNotDegSeqGraph.Adj u v ↔
      u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 5 ∧
        s(u, v) ∉ ({s(1, 5), s(2, 6), s(5, 9), s(6, 10), s(3, 5),
          s(6, 8), s(3, 7), s(4, 8), s(4, 7)} : Finset (Sym2 (Fin 12))) := Iff.rfl

/-- Decidable adjacency instance for `conjMainNotDegSeqGraph`. -/
instance instDecidableRelConjMainNotDegSeqGraph :
    DecidableRel conjMainNotDegSeqGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    (u ≠ v ∧ Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ 5 ∧
      s(u, v) ∉ ({s(1, 5), s(2, 6), s(5, 9), s(6, 10), s(3, 5),
        s(6, 8), s(3, 7), s(4, 8), s(4, 7)} : Finset (Sym2 (Fin 12)))))

/-- `conjMainNotDegSeqGraph` is a spanning subgraph of `(pathGraph 12).graphPower 5`. -/
theorem conjMainNotDegSeqGraph_le_graphPower :
    conjMainNotDegSeqGraph ≤ (pathGraph 12).graphPower 5 := by
  intro u v huv
  rw [graphPower_pathGraph_adj]
  exact ⟨huv.1, huv.2.1⟩

/-- `conjMainNotDegSeqGraph` satisfies the half-degree condition `deg_P + 4 ≤ 2 * deg_G` at every
vertex. -/
theorem halfDegree_conjMainNotDegSeqGraph (v : Fin 12) :
    (((pathGraph 12).graphPower 5).neighborSet v).ncard + 4 ≤
      2 * (conjMainNotDegSeqGraph.neighborSet v).ncard := by
  rw [ncard_neighborSet_graphPower_pathGraph, ncard_neighborSet]
  fin_cases v <;> decide

/-- Under every vertex bijection `w : Fin 12 ≃ Fin 12`, `conjMainNotDegSeqGraph.comap w` violates
the `(k, ℓ) = (5, 2)` degree-sequence condition (since only `4` vertices have degree `≥ 7`,
whereas `5` indices require degree `≥ 7`). -/
theorem not_degSeq_comap_conjMainNotDegSeqGraph (w : Fin 12 ≃ Fin 12) :
    ∃ i : Fin 12,
      ((conjMainNotDegSeqGraph.comap w).neighborSet i).ncard <
        min (2 + i.val) (min (5 + 2) (5 + (12 - 1 - i.val))) := by
  by_contra hnot
  push Not at hnot
  let A : Finset (Fin 12) := Finset.univ.filter fun i : Fin 12 ↦
    7 ≤ min (2 + i.val) (min (5 + 2) (5 + (12 - 1 - i.val)))
  let B : Finset (Fin 12) := Finset.univ.filter fun v : Fin 12 ↦
    7 ≤ (conjMainNotDegSeqGraph.neighborSet v).ncard
  have himg : A.image w ⊆ B := fun v hv ↦ by
    obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hv
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hiA
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    have hdi := hnot i
    rw [ncard_neighborSet_comap] at hdi
    omega
  have hA : A.card = 5 := by decide
  have hB : B.card = 4 := by
    have hBe : B = Finset.univ.filter fun v : Fin 12 ↦ 7 ≤ conjMainNotDegSeqGraph.degree v := by
      ext v; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, ncard_neighborSet]
    rw [hBe]; decide
  have hle := Finset.card_le_card himg
  rw [Finset.card_image_of_injective _ w.injective, hA, hB] at hle
  omega

end Papers.arxiv_2407_05889
