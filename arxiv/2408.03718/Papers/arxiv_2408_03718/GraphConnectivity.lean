module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hsin-Lun Li, "A straightforward proof of
   the critical value in the Hegselmann-Krause model: up to one-half", arXiv:2408.03718v1,
   https://arxiv.org/abs/2408.03718. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03718.Model
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Opinion Graph Connectivity, Finite-Time Convergence, and Edge Preservation

Formalizes the graph-theoretic and dynamical lemmas of Section 3 (`\section{The model}`) of
`arXiv:2408.03718`:

- Adjacent-order-statistic characterization of connectedness
  (`Lemma \ref{equivalent relation for connectedness}`).
- Persistence of disconnectedness (`Lemma \ref{disconnected-preserving}`) and impossibility of
  consensus from a disconnected initial graph (`main.tex:143`).
- Geometric diameter contraction along connected trajectories and equivalence between consensus
  and persistent connectedness (`Lemma \ref{equvalence relation for consensus}`).
- Sufficient neighborhood-overlap condition for edge preservation
  (`Lemma \ref{condition to keep edge}`).

## Main declarations

- `Papers.arxiv_2408_03718.sortedOpinion`: sorted opinion vector `x ∘ Tuple.sort x`.
- `Papers.arxiv_2408_03718.opinionGraph_connected_iff_sorted_adj`:
  Lemma `\ref{equivalent relation for connectedness}`.
- `Papers.arxiv_2408_03718.not_connected_hkStep_of_not_connected`,
  `Papers.arxiv_2408_03718.not_connected_hkOrbit_of_not_connected`:
  Lemma `\ref{disconnected-preserving}`.
- `Papers.arxiv_2408_03718.not_achievesConsensus_of_not_connected_zero`:
  unlabelled Lemma (`main.tex:143`).
- `Papers.arxiv_2408_03718.achievesConsensus_iff_forall_connected`:
  Lemma `\ref{equvalence relation for consensus}`.
- `Papers.arxiv_2408_03718.adj_hkStep_of_overlap_bound`:
  Lemma `\ref{condition to keep edge}`.

## Source correspondence

- `main.tex`: Lemma `\ref{disconnected-preserving}`, unlabelled
  Lemma (`main.tex:143`), Lemma `\ref{equvalence relation for consensus}`, Lemma
  `\ref{equivalent relation for connectedness}`, and Lemma `\ref{condition to keep edge}`
  (`arXiv:2408.03718`).
-/

public section

namespace Papers.arxiv_2408_03718

section SortedOpinions

/-- The sorted opinion profile `k ↦ x (Tuple.sort x k)` on `Fin n`. -/
noncomputable def sortedOpinion {n : ℕ} (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  x (Tuple.sort x k)

/-- Unfolding formula for `sortedOpinion`. -/
theorem sortedOpinion_def {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    sortedOpinion x k = x (Tuple.sort x k) := by
  unfold sortedOpinion
  rfl

/-- `sortedOpinion x` is monotone in the rank index `k : Fin n`. -/
theorem sortedOpinion_monotone {n : ℕ} (x : Fin n → ℝ) : Monotone (sortedOpinion x) := by
  intro a b hab
  rw [sortedOpinion_def, sortedOpinion_def]
  exact Tuple.monotone_sort x hab

/-- Updating opinions by `hkStep ε` preserves the sorted opinion values at each rank. -/
theorem sortedOpinion_hkStep {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (x : Fin n → ℝ) :
    sortedOpinion (hkStep ε x) = hkStep ε x ∘ Tuple.sort x := by
  have hmono : Monotone (hkStep ε x ∘ Tuple.sort x) := by
    intro a b hab
    exact hkStep_le_of_le hε (sortedOpinion_monotone x hab)
  have hcomp :=
    (Tuple.comp_sort_eq_comp_iff_monotone (f := hkStep ε x) (σ := Tuple.sort x)).mpr hmono
  ext k
  rw [sortedOpinion_def]
  exact congrFun hcomp.symm k

/-- **Lemma (`\ref{equivalent relation for connectedness}`)**: For `1 ≤ n`, the opinion graph
`opinionGraph ε x` is connected if and only if every pair of adjacent sorted opinions differs
by at most `ε`. -/
theorem opinionGraph_connected_iff_sorted_adj {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (x : Fin n → ℝ) :
    (opinionGraph ε x).Connected ↔
      ∀ i : Fin (n - 1),
        sortedOpinion x ⟨i.1 + 1, by omega⟩ - sortedOpinion x ⟨i.1, by omega⟩ ≤ ε := by
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  constructor
  · intro hconn i
    by_contra hgt
    push Not at hgt
    let S : Set (Fin n) := {u | ((Tuple.sort x).symm u).1 ≤ i.1}
    let u₀ : Fin n := Tuple.sort x ⟨0, by omega⟩
    let v₀ : Fin n := Tuple.sort x ⟨i.1 + 1, by omega⟩
    have hu₀ : u₀ ∈ S := by simp [S, u₀]
    have hv₀ : v₀ ∉ S := by simp [S, v₀]
    obtain ⟨w⟩ := hconn.preconnected u₀ v₀
    have hwalk : ∀ {a b : Fin n} (p : (opinionGraph ε x).Walk a b),
        a ∈ S → b ∉ S → ∃ u v : Fin n, (opinionGraph ε x).Adj u v ∧ u ∈ S ∧ v ∉ S := by
      intro a b p
      induction p with
      | nil => intro ha hb; exact absurd ha hb
      | @cons u v z hadj _ ih =>
        intro hu hz
        by_cases hv : v ∈ S
        · exact ih hv hz
        · exact ⟨u, v, hadj, hu, hv⟩
    obtain ⟨a, b, hadj, ha, hb⟩ := hwalk w hu₀ hv₀
    have ha_idx : ((Tuple.sort x).symm a).1 ≤ i.1 := ha
    have hb_idx : i.1 + 1 ≤ ((Tuple.sort x).symm b).1 := by
      have : ¬ ((Tuple.sort x).symm b).1 ≤ i.1 := hb
      omega
    have hxa : x a ≤ sortedOpinion x ⟨i.1, by omega⟩ := by
      have h1 := sortedOpinion_monotone x (a := (Tuple.sort x).symm a) (b := ⟨i.1, by omega⟩)
        (Fin.mk_le_mk.mpr ha_idx)
      simpa [sortedOpinion_def] using h1
    have hxb : sortedOpinion x ⟨i.1 + 1, by omega⟩ ≤ x b := by
      have h1 := sortedOpinion_monotone x (a := ⟨i.1 + 1, by omega⟩) (b := (Tuple.sort x).symm b)
        (Fin.mk_le_mk.mpr hb_idx)
      simpa [sortedOpinion_def] using h1
    have hab : |x a - x b| ≤ ε := (opinionGraph_adj.mp hadj).2
    have hdiff : x b - x a ≤ ε := by
      rw [abs_sub_comm, abs_le] at hab
      exact hab.2
    linarith
  · intro hadj
    refine SimpleGraph.Connected.mk ?_
    have hfrom0 : ∀ (k : ℕ) (hk : k < n),
        (opinionGraph ε x).Reachable (Tuple.sort x ⟨0, by omega⟩) (Tuple.sort x ⟨k, hk⟩) := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.rfl
      | succ k ih =>
        intro hk
        have hk' : k < n := by omega
        have hstep : (opinionGraph ε x).Adj (Tuple.sort x ⟨k, hk'⟩) (Tuple.sort x ⟨k + 1, hk⟩) := by
          rw [opinionGraph_adj]
          refine ⟨?_, ?_⟩
          · intro heq
            have hfin := (Tuple.sort x).injective heq
            simp at hfin
          · have hmono : sortedOpinion x ⟨k, hk'⟩ ≤ sortedOpinion x ⟨k + 1, hk⟩ :=
              sortedOpinion_monotone x (Fin.mk_le_mk.mpr (Nat.le_succ k))
            have hbound := hadj ⟨k, by omega⟩
            rw [sortedOpinion_def, sortedOpinion_def] at hmono hbound
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono)]
            exact hbound
        exact (ih hk').trans hstep.reachable
    intro u v
    have hu : (opinionGraph ε x).Reachable (Tuple.sort x ⟨0, by omega⟩) u := by
      simpa using hfrom0 ((Tuple.sort x).symm u).1 ((Tuple.sort x).symm u).2
    have hv : (opinionGraph ε x).Reachable (Tuple.sort x ⟨0, by omega⟩) v := by
      simpa using hfrom0 ((Tuple.sort x).symm v).1 ((Tuple.sort x).symm v).2
    exact hu.symm.trans hv

end SortedOpinions

section DisconnectedPreserving

/-- **Lemma (`\ref{disconnected-preserving}`)**: If the opinion graph `opinionGraph ε x` is
disconnected and `0 ≤ ε`, then `opinionGraph ε (hkStep ε x)` remains disconnected. -/
theorem not_connected_hkStep_of_not_connected {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {x : Fin n → ℝ}
    (hdisc : ¬ (opinionGraph ε x).Connected) :
    ¬ (opinionGraph ε (hkStep ε x)).Connected := by
  by_cases hn : n = 0
  · subst hn
    intro hconn
    exact IsEmpty.false hconn.nonempty.some
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [opinionGraph_connected_iff_sorted_adj hn1 ε] at hdisc ⊢
    push Not at hdisc ⊢
    obtain ⟨i, hi⟩ := hdisc
    have hi_lt : i.1 < n - 1 := i.2
    refine ⟨i, ?_⟩
    let u : Fin n := Tuple.sort x ⟨i.1, by omega⟩
    let v : Fin n := Tuple.sort x ⟨i.1 + 1, by omega⟩
    have hu_bound : hkStep ε x u ≤ x u := by
      have hcard_pos : (0 : ℝ) < (neighborSet ε x u).card :=
        Nat.cast_pos.mpr (card_neighborSet_pos hε x u)
      rw [hkStep_def, div_le_iff₀ hcard_pos]
      calc
        ∑ k ∈ neighborSet ε x u, x k ≤ ∑ _k ∈ neighborSet ε x u, x u := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [mem_neighborSet, abs_le] at hk
          have hk_lt_v : x k < sortedOpinion x ⟨i.1 + 1, by omega⟩ := by
            have hxu : x u = sortedOpinion x ⟨i.1, by omega⟩ := (sortedOpinion_def x _).symm
            linarith [hk.1]
          have hk_idx : ((Tuple.sort x).symm k).1 ≤ i.1 := by
            rcases Nat.lt_or_ge i.1 ((Tuple.sort x).symm k).1 with hgt | hle
            · have hle_idx : (⟨i.1 + 1, by omega⟩ : Fin n) ≤ (Tuple.sort x).symm k :=
                Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt)
              have h1 : sortedOpinion x ⟨i.1 + 1, by omega⟩ ≤ x k := by
                have h2 := sortedOpinion_monotone x hle_idx
                simpa [sortedOpinion_def] using h2
              linarith
            · exact hle
          have h1 := sortedOpinion_monotone x (a := (Tuple.sort x).symm k) (b := ⟨i.1, by omega⟩)
            (Fin.mk_le_mk.mpr hk_idx)
          simpa [sortedOpinion_def, u] using h1
        _ = x u * (neighborSet ε x u).card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hv_bound : x v ≤ hkStep ε x v := by
      have hcard_pos : (0 : ℝ) < (neighborSet ε x v).card :=
        Nat.cast_pos.mpr (card_neighborSet_pos hε x v)
      rw [hkStep_def, le_div_iff₀ hcard_pos]
      calc
        x v * (neighborSet ε x v).card = ∑ _k ∈ neighborSet ε x v, x v := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ k ∈ neighborSet ε x v, x k := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [mem_neighborSet, abs_le] at hk
          have hu_lt_k : sortedOpinion x ⟨i.1, by omega⟩ < x k := by
            have hxv : x v = sortedOpinion x ⟨i.1 + 1, by omega⟩ := (sortedOpinion_def x _).symm
            linarith [hk.2]
          have hk_idx : i.1 + 1 ≤ ((Tuple.sort x).symm k).1 := by
            rcases Nat.lt_or_ge ((Tuple.sort x).symm k).1 (i.1 + 1) with hlt | hge
            · have hle_idx : (Tuple.sort x).symm k ≤ (⟨i.1, by omega⟩ : Fin n) :=
                Fin.mk_le_mk.mpr (Nat.le_of_lt_succ hlt)
              have h1 : x k ≤ sortedOpinion x ⟨i.1, by omega⟩ := by
                have h2 := sortedOpinion_monotone x hle_idx
                simpa [sortedOpinion_def] using h2
              linarith
            · exact hge
          have h1 := sortedOpinion_monotone x (a := ⟨i.1 + 1, by omega⟩)
            (b := (Tuple.sort x).symm k) (Fin.mk_le_mk.mpr hk_idx)
          simpa [sortedOpinion_def, v] using h1
    have hsort_step : sortedOpinion (hkStep ε x) = hkStep ε x ∘ Tuple.sort x :=
      sortedOpinion_hkStep hε x
    have hs1 : sortedOpinion (hkStep ε x) ⟨i.1, by omega⟩ = hkStep ε x u := by
      rw [hsort_step]; rfl
    have hs2 : sortedOpinion (hkStep ε x) ⟨i.1 + 1, by omega⟩ = hkStep ε x v := by
      rw [hsort_step]; rfl
    rw [hs1, hs2]
    have hxu : x u = sortedOpinion x ⟨i.1, by omega⟩ := (sortedOpinion_def x _).symm
    have hxv : x v = sortedOpinion x ⟨i.1 + 1, by omega⟩ := (sortedOpinion_def x _).symm
    linarith

/-- Iterated disconnectedness preservation: if `opinionGraph ε x₀` is disconnected and `0 ≤ ε`,
then `opinionGraph ε (hkOrbit ε x₀ t)` is disconnected for every `t : ℕ`. -/
theorem not_connected_hkOrbit_of_not_connected {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {x₀ : Fin n → ℝ}
    (hdisc : ¬ (opinionGraph ε x₀).Connected) (t : ℕ) :
    ¬ (opinionGraph ε (hkOrbit ε x₀ t)).Connected := by
  induction t with
  | zero => simpa using hdisc
  | succ t ih =>
    rw [hkOrbit_succ]
    exact not_connected_hkStep_of_not_connected hε ih

/-- **Unlabelled Lemma (`main.tex:143`)**: For `1 ≤ n` and `0 ≤ ε`, a consensus cannot be
achieved if the initial opinion graph `opinionGraph ε x₀` is disconnected. -/
theorem not_achievesConsensus_of_not_connected_zero {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    {x₀ : Fin n → ℝ} (hdisc : ¬ (opinionGraph ε x₀).Connected) :
    ¬ AchievesConsensus ε x₀ := by
  rw [achievesConsensus_iff]
  rintro ⟨T, hcons⟩
  rw [isConsensus_iff] at hcons
  apply not_connected_hkOrbit_of_not_connected hε hdisc T
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.rfl
  · refine SimpleGraph.Adj.reachable ?_
    rw [opinionGraph_adj]
    refine ⟨huv, ?_⟩
    rw [hcons u v, sub_self, abs_zero]
    exact hε

end DisconnectedPreserving

section ConsensusEquivalence

/-- Quantitative spread contraction over `n` steps when the opinion graph remains connected:
if `2 ≤ n`, `0 ≤ ε`, and `opinionGraph ε (hkOrbit ε x₀ (t + k))` is connected for all `k ≤ n`,
then the opinion spread `max x - min x` contracts by at least `1 - (1 / n) ^ (n + 1)`. -/
private lemma spread_contraction_n_steps {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    {x₀ : Fin n → ℝ} (t : ℕ)
    (hconn : ∀ k ≤ n, (opinionGraph ε (hkOrbit ε x₀ (t + k))).Connected) :
    let u₀ : Fin n := Tuple.sort (hkOrbit ε x₀ t) ⟨0, by omega⟩
    let un : Fin n := Tuple.sort (hkOrbit ε x₀ t) ⟨n - 1, by omega⟩
    hkOrbit ε x₀ (t + n) un - hkOrbit ε x₀ (t + n) u₀ ≤
      (1 - (1 / (n : ℝ)) ^ (n + 1)) * (hkOrbit ε x₀ t un - hkOrbit ε x₀ t u₀) := by
  classical
  let xt := hkOrbit ε x₀ t
  let u₀ : Fin n := Tuple.sort xt ⟨0, by omega⟩
  let un : Fin n := Tuple.sort xt ⟨n - 1, by omega⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  have hbounds : ∀ j : Fin n, xt j ∈ Set.Icc (xt u₀) (xt un) := by
    intro j
    constructor
    · have h := sortedOpinion_monotone xt (a := ⟨0, by omega⟩) (b := (Tuple.sort xt).symm j)
        (Fin.mk_le_mk.mpr (Nat.zero_le _))
      simpa [sortedOpinion_def, u₀] using h
    · have h := sortedOpinion_monotone xt (a := (Tuple.sort xt).symm j) (b := ⟨n - 1, by omega⟩)
        (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt ((Tuple.sort xt).symm j).2))
      simpa [sortedOpinion_def, un] using h
  have hbounds_k : ∀ (k : ℕ) (j : Fin n),
      hkOrbit ε x₀ (t + k) j ∈ Set.Icc (xt u₀) (xt un) := by
    intro k
    induction k with
    | zero => simpa [xt] using hbounds
    | succ k ih =>
      intro j
      rw [← Nat.add_assoc, hkOrbit_succ]
      exact hkStep_mem_Icc hε ih j
  have h0_le_n : xt u₀ ≤ xt un := (hbounds un).1
  let g : ℝ := (xt un - xt u₀) / n
  have hg_nonneg : 0 ≤ g := div_nonneg (sub_nonneg.mpr h0_le_n) hn_pos.le
  by_cases hdiam0 : xt un - xt u₀ = 0
  · have h1 : hkOrbit ε x₀ (t + n) un ≤ xt un := (hbounds_k n un).2
    have h2 : xt u₀ ≤ hkOrbit ε x₀ (t + n) u₀ := (hbounds_k n u₀).1
    have h3 : hkOrbit ε x₀ (t + n) un - hkOrbit ε x₀ (t + n) u₀ ≤ 0 := by linarith
    simpa [u₀, un, xt, hdiam0] using h3
  · have hdiam_pos : 0 < xt un - xt u₀ :=
      lt_of_le_of_ne (sub_nonneg.mpr h0_le_n) (Ne.symm hdiam0)
    have hg_pos : 0 < g := div_pos hdiam_pos hn_pos
    have hstep_drop : ∀ (k : ℕ) (hk : k < n),
        (Finset.univ.filter fun j : Fin n ↦
          hkOrbit ε x₀ (t + (k + 1)) j < xt u₀ + (1 / (n : ℝ)) ^ (k + 1) * g).card ≤
          n - 1 - k := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hun_not : un ∉ Finset.univ.filter (fun j : Fin n ↦
            hkOrbit ε x₀ (t + 1) j < xt u₀ + (1 / (n : ℝ)) ^ 1 * g) := by
          rw [Finset.mem_filter, not_and, not_lt]
          intro _
          have hcard_pos : (0 : ℝ) < (neighborSet ε xt un).card :=
            Nat.cast_pos.mpr (card_neighborSet_pos hε xt un)
          have hcard_le : ((neighborSet ε xt un).card : ℝ) ≤ n := by
            exact_mod_cast (by simpa using (neighborSet ε xt un).card_le_univ :
              (neighborSet ε xt un).card ≤ n)
          have hun_mem : un ∈ neighborSet ε xt un := self_mem_neighborSet hε xt un
          have hsum_split : ∑ j ∈ neighborSet ε xt un, xt j =
              xt un + ∑ j ∈ (neighborSet ε xt un).erase un, xt j :=
            (Finset.add_sum_erase _ _ hun_mem).symm
          have herase_ge : (((neighborSet ε xt un).card : ℝ) - 1) * xt u₀ ≤
              ∑ j ∈ (neighborSet ε xt un).erase un, xt j := by
            have hce : (((neighborSet ε xt un).erase un).card : ℝ) =
                ((neighborSet ε xt un).card : ℝ) - 1 := by
              rw [Finset.card_erase_of_mem hun_mem, Nat.cast_sub (card_neighborSet_pos hε xt un)]
              simp
            calc
              (((neighborSet ε xt un).card : ℝ) - 1) * xt u₀ =
                  ∑ _j ∈ (neighborSet ε xt un).erase un, xt u₀ := by
                rw [Finset.sum_const, nsmul_eq_mul, hce]
              _ ≤ ∑ j ∈ (neighborSet ε xt un).erase un, xt j :=
                Finset.sum_le_sum fun j _ ↦ (hbounds j).1
          have hxt_un : xt un = xt u₀ + (n : ℝ) * g := by
            dsimp [g]; field_simp [hn_pos.ne']; ring
          have h1_le_n : (1 / (n : ℝ)) ^ 1 * g ≤ g := by
            rw [pow_one]
            have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
            have h1 : (1 / (n : ℝ)) * n = 1 := div_mul_cancel₀ 1 hn_pos.ne'
            nlinarith
          have hstep_un : hkOrbit ε x₀ (t + 1) un = hkStep ε xt un := by
            rw [hkOrbit_succ]
          rw [hstep_un, hkStep_def, le_div_iff₀ hcard_pos]
          nlinarith
        have hsub_erase : (Finset.univ.filter fun j : Fin n ↦
            hkOrbit ε x₀ (t + 1) j < xt u₀ + (1 / (n : ℝ)) ^ 1 * g) ⊆
            Finset.univ.erase un := by
          intro j hj
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
          rintro rfl
          exact hun_not hj
        calc
          (Finset.univ.filter fun j : Fin n ↦
              hkOrbit ε x₀ (t + 1) j < xt u₀ + (1 / (n : ℝ)) ^ 1 * g).card ≤
              (Finset.univ.erase un).card := Finset.card_le_card hsub_erase
          _ = n - 1 - 0 := by simp [Finset.card_erase_of_mem (Finset.mem_univ un)]
      | succ k ih =>
        intro hk
        let S_prev := Finset.univ.filter fun j : Fin n ↦
          hkOrbit ε x₀ (t + (k + 1)) j < xt u₀ + (1 / (n : ℝ)) ^ (k + 1) * g
        let S_next := Finset.univ.filter fun j : Fin n ↦
          hkOrbit ε x₀ (t + (k + 2)) j < xt u₀ + (1 / (n : ℝ)) ^ (k + 2) * g
        have hS_prev_card : S_prev.card ≤ n - 1 - k := ih (by omega)
        let y := hkOrbit ε x₀ (t + (k + 1))
        have hstep_lower_of_not_mem : ∀ w : Fin n, w ∉ S_prev →
            xt u₀ + (1 / (n : ℝ)) ^ (k + 2) * g ≤ hkStep ε y w := by
          intro w hw
          have hwy : xt u₀ + (1 / (n : ℝ)) ^ (k + 1) * g ≤ y w := by
            simpa [S_prev, y] using hw
          have hcard_pos : (0 : ℝ) < (neighborSet ε y w).card :=
            Nat.cast_pos.mpr (card_neighborSet_pos hε y w)
          have hcard_le : ((neighborSet ε y w).card : ℝ) ≤ n := by
            exact_mod_cast (by simpa using (neighborSet ε y w).card_le_univ :
              (neighborSet ε y w).card ≤ n)
          have hw_mem : w ∈ neighborSet ε y w := self_mem_neighborSet hε y w
          have hsum_split : ∑ j ∈ neighborSet ε y w, y j =
              y w + ∑ j ∈ (neighborSet ε y w).erase w, y j :=
            (Finset.add_sum_erase _ _ hw_mem).symm
          have herase_ge : (((neighborSet ε y w).card : ℝ) - 1) * xt u₀ ≤
              ∑ j ∈ (neighborSet ε y w).erase w, y j := by
            have hce : (((neighborSet ε y w).erase w).card : ℝ) =
                ((neighborSet ε y w).card : ℝ) - 1 := by
              rw [Finset.card_erase_of_mem hw_mem, Nat.cast_sub (card_neighborSet_pos hε y w)]
              simp
            calc
              (((neighborSet ε y w).card : ℝ) - 1) * xt u₀ =
                  ∑ _j ∈ (neighborSet ε y w).erase w, xt u₀ := by
                rw [Finset.sum_const, nsmul_eq_mul, hce]
              _ ≤ ∑ j ∈ (neighborSet ε y w).erase w, y j :=
                Finset.sum_le_sum fun j _ ↦ (hbounds_k (k + 1) j).1
          have hpow : (1 / (n : ℝ)) ^ (k + 2) * g * ((neighborSet ε y w).card : ℝ) ≤
              (1 / (n : ℝ)) ^ (k + 1) * g := by
            have h1 : (1 / (n : ℝ)) ^ (k + 2) * g * ((neighborSet ε y w).card : ℝ) ≤
                (1 / (n : ℝ)) ^ (k + 2) * g * n := by gcongr
            have h2 : (1 / (n : ℝ)) ^ (k + 2) * g * n = (1 / (n : ℝ)) ^ (k + 1) * g := by
              rw [pow_succ]; field_simp [hn_pos.ne']
            linarith
          rw [hkStep_def, le_div_iff₀ hcard_pos]
          nlinarith
        by_cases hS_empty : S_prev = ∅
        · have hS_next_empty : S_next = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            have hw_not : w ∉ S_prev := by simp [hS_empty]
            have hge := hstep_lower_of_not_mem w hw_not
            have hlt : hkStep ε y w < xt u₀ + (1 / (n : ℝ)) ^ (k + 2) * g := by
              have h1 := (Finset.mem_filter.mp hw).2
              have h2 : hkOrbit ε x₀ (t + (k + 2)) w = hkStep ε y w := by
                rw [show t + (k + 2) = (t + (k + 1)) + 1 by omega, hkOrbit_succ]
              linarith
            linarith
          have hcard0 : S_next.card = 0 := Finset.card_eq_zero.mpr hS_next_empty
          have hcard0' : (Finset.univ.filter fun j : Fin n ↦
              hkOrbit ε x₀ (t + (k + 1 + 1)) j <
                xt u₀ + (1 / (n : ℝ)) ^ (k + 1 + 1) * g).card = 0 :=
            hcard0
          omega
        · obtain ⟨u_ex, hu_ex⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
          have hcompl_ne : ∃ v_ex : Fin n, v_ex ∉ S_prev := by
            by_contra hall
            push Not at hall
            have huniv_eq : S_prev = Finset.univ :=
              Finset.eq_univ_iff_forall.mpr hall
            have hcard_n : S_prev.card = n := by simp [huniv_eq]
            omega
          obtain ⟨v_ex, hv_ex⟩ := hcompl_ne
          have hconn_k := hconn (k + 1) (by omega)
          obtain ⟨w_walk⟩ := hconn_k.preconnected u_ex v_ex
          have hex_edge : ∃ a b : Fin n, (opinionGraph ε y).Adj a b ∧ a ∈ S_prev ∧ b ∉ S_prev := by
            clear hconn_k
            induction w_walk with
            | nil => exact absurd hu_ex hv_ex
            | @cons p q r hadj _ ihw =>
              by_cases hq : q ∈ S_prev
              · exact ihw hq hv_ex
              · exact ⟨p, q, hadj, hu_ex, hq⟩
          obtain ⟨a, b, hadj, ha, hb⟩ := hex_edge
          have ha_not_next : a ∉ S_next := by
            rw [Finset.mem_filter, not_and, not_lt]
            intro _
            have hby : xt u₀ + (1 / (n : ℝ)) ^ (k + 1) * g ≤ y b := by
              simpa [S_prev, y] using hb
            have hb_mem : b ∈ neighborSet ε y a := mem_neighborSet.mpr (opinionGraph_adj.mp hadj).2
            have hcard_pos : (0 : ℝ) < (neighborSet ε y a).card :=
              Nat.cast_pos.mpr (card_neighborSet_pos hε y a)
            have hcard_le : ((neighborSet ε y a).card : ℝ) ≤ n := by
              exact_mod_cast (by simpa using (neighborSet ε y a).card_le_univ :
                (neighborSet ε y a).card ≤ n)
            have hsum_split : ∑ j ∈ neighborSet ε y a, y j =
                y b + ∑ j ∈ (neighborSet ε y a).erase b, y j :=
              (Finset.add_sum_erase _ _ hb_mem).symm
            have herase_ge : (((neighborSet ε y a).card : ℝ) - 1) * xt u₀ ≤
                ∑ j ∈ (neighborSet ε y a).erase b, y j := by
              have hce : (((neighborSet ε y a).erase b).card : ℝ) =
                  ((neighborSet ε y a).card : ℝ) - 1 := by
                rw [Finset.card_erase_of_mem hb_mem, Nat.cast_sub (card_neighborSet_pos hε y a)]
                simp
              calc
                (((neighborSet ε y a).card : ℝ) - 1) * xt u₀ =
                    ∑ _j ∈ (neighborSet ε y a).erase b, xt u₀ := by
                  rw [Finset.sum_const, nsmul_eq_mul, hce]
                _ ≤ ∑ j ∈ (neighborSet ε y a).erase b, y j :=
                  Finset.sum_le_sum fun j _ ↦ (hbounds_k (k + 1) j).1
            have hpow : (1 / (n : ℝ)) ^ (k + 2) * g * ((neighborSet ε y a).card : ℝ) ≤
                (1 / (n : ℝ)) ^ (k + 1) * g := by
              have h1 : (1 / (n : ℝ)) ^ (k + 2) * g * ((neighborSet ε y a).card : ℝ) ≤
                  (1 / (n : ℝ)) ^ (k + 2) * g * n := by gcongr
              have h2 : (1 / (n : ℝ)) ^ (k + 2) * g * n = (1 / (n : ℝ)) ^ (k + 1) * g := by
                rw [pow_succ]; field_simp [hn_pos.ne']
              linarith
            have hstep_a : hkOrbit ε x₀ (t + (k + 2)) a = hkStep ε y a := by
              rw [show t + (k + 2) = (t + (k + 1)) + 1 by omega, hkOrbit_succ]
            rw [hstep_a, hkStep_def, le_div_iff₀ hcard_pos]
            nlinarith
          have hsub : S_next ⊆ S_prev.erase a := by
            intro w hw
            refine Finset.mem_erase.mpr ⟨?_, ?_⟩
            · rintro rfl; exact ha_not_next hw
            · by_contra hw_not
              have hge := hstep_lower_of_not_mem w hw_not
              have hlt : hkStep ε y w < xt u₀ + (1 / (n : ℝ)) ^ (k + 2) * g := by
                have h1 := (Finset.mem_filter.mp hw).2
                have h2 : hkOrbit ε x₀ (t + (k + 2)) w = hkStep ε y w := by
                  rw [show t + (k + 2) = (t + (k + 1)) + 1 by omega, hkOrbit_succ]
                linarith
              linarith
          have hcard_erase : (S_prev.erase a).card = S_prev.card - 1 :=
            Finset.card_erase_of_mem ha
          have hle_final : S_next.card ≤ n - 1 - (k + 1) := by
            calc
              S_next.card ≤ (S_prev.erase a).card := Finset.card_le_card hsub
              _ = S_prev.card - 1 := hcard_erase
              _ ≤ n - 1 - k - 1 := Nat.sub_le_sub_right hS_prev_card 1
              _ = n - 1 - (k + 1) := by omega
          exact hle_final
    have hSn : (Finset.univ.filter fun j : Fin n ↦
        hkOrbit ε x₀ (t + n) j < xt u₀ + (1 / (n : ℝ)) ^ n * g).card = 0 := by
      have h := hstep_drop (n - 1) (by omega)
      have hsub1 : n - 1 + 1 = n := by omega
      rw [hsub1] at h
      omega
    have hu₀_ge : xt u₀ + (1 / (n : ℝ)) ^ n * g ≤ hkOrbit ε x₀ (t + n) u₀ := by
      by_contra hlt
      push Not at hlt
      have hmem : u₀ ∈ Finset.univ.filter fun j : Fin n ↦
          hkOrbit ε x₀ (t + n) j < xt u₀ + (1 / (n : ℝ)) ^ n * g :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hlt⟩
      have hpos : 0 < (Finset.univ.filter fun j : Fin n ↦
          hkOrbit ε x₀ (t + n) j < xt u₀ + (1 / (n : ℝ)) ^ n * g).card :=
        Finset.card_pos.mpr ⟨u₀, hmem⟩
      omega
    have hun_le : hkOrbit ε x₀ (t + n) un ≤ xt un := (hbounds_k n un).2
    have hpow_id : (1 / (n : ℝ)) ^ n * g = (1 / (n : ℝ)) ^ (n + 1) * (xt un - xt u₀) := by
      dsimp [g]
      rw [pow_succ]
      ring
    dsimp only [xt, u₀, un] at hu₀_ge hun_le hpow_id ⊢
    linarith

/-- **Lemma (`\ref{equvalence relation for consensus}`)**: For `1 ≤ n` and `0 ≤ ε`, a consensus
is achieved if and only if the opinion graph `opinionGraph ε (hkOrbit ε x₀ t)` remains
connected for all `t : ℕ`. -/
theorem achievesConsensus_iff_forall_connected {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε)
    (x₀ : Fin n → ℝ) :
    AchievesConsensus ε x₀ ↔ ∀ t : ℕ, (opinionGraph ε (hkOrbit ε x₀ t)).Connected := by
  constructor
  · intro hcons t
    by_contra hdisc
    rw [achievesConsensus_iff] at hcons
    obtain ⟨T, hT⟩ := hcons
    by_cases htT : t ≤ T
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le htT
      have hdisc_T : ¬ (opinionGraph ε (hkOrbit ε x₀ (t + k))).Connected := by
        rw [hkOrbit_add]
        exact not_connected_hkOrbit_of_not_connected hε hdisc k
      apply hdisc_T
      rw [isConsensus_iff] at hT
      have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      refine SimpleGraph.Connected.mk fun u v ↦ ?_
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.rfl
      · refine SimpleGraph.Adj.reachable ?_
        rw [opinionGraph_adj]
        refine ⟨huv, ?_⟩
        rw [hT u v, sub_self, abs_zero]
        exact hε
    · push Not at htT
      apply hdisc
      have hT_le : T ≤ t := htT.le
      have ht_cons := isConsensus_hkOrbit_of_le hε hT hT_le
      rw [isConsensus_iff] at ht_cons
      have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      refine SimpleGraph.Connected.mk fun u v ↦ ?_
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.rfl
      · refine SimpleGraph.Adj.reachable ?_
        rw [opinionGraph_adj]
        refine ⟨huv, ?_⟩
        rw [ht_cons u v, sub_self, abs_zero]
        exact hε
  · intro hconn
    rw [achievesConsensus_iff]
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨0, ?_⟩
      rw [isConsensus_iff]
      intro i j
      rw [Subsingleton.elim i j]
    · have hn2 : 2 ≤ n := by omega
      let u₀ : Fin n := Tuple.sort x₀ ⟨0, by omega⟩
      let un : Fin n := Tuple.sort x₀ ⟨n - 1, by omega⟩
      let r : ℝ := 1 - (1 / (n : ℝ)) ^ (n + 1)
      have hr0 : 0 ≤ r := by
        have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        have hp : (1 / (n : ℝ)) ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) (by
          rw [div_le_one (by positivity)]; linarith)
        linarith
      have hr1 : r < 1 := by
        have hp : 0 < (1 / (n : ℝ)) ^ (n + 1) := by positivity
        linarith
      let spread : ℕ → ℝ := fun k ↦
        sortedOpinion (hkOrbit ε x₀ k) ⟨n - 1, by omega⟩ -
          sortedOpinion (hkOrbit ε x₀ k) ⟨0, by omega⟩
      have hgeom : ∀ q : ℕ, spread (q * n) ≤ r ^ q * spread 0 := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          have hstep := spread_contraction_n_steps hn2 hε (q * n) (fun k _ ↦ hconn _)
          dsimp at hstep
          have hlow : hkOrbit ε x₀ (q * n + n) (Tuple.sort (hkOrbit ε x₀ (q * n)) ⟨0, by omega⟩) ≤
              sortedOpinion (hkOrbit ε x₀ (q * n + n)) ⟨0, by omega⟩ := by
            rw [sortedOpinion_def, hkOrbit_add]
            refine hkOrbit_le_of_le hε (x₀ := hkOrbit ε x₀ (q * n)) ?_ n
            have h := sortedOpinion_monotone (hkOrbit ε x₀ (q * n))
              (a := ⟨0, by omega⟩)
              (b := (Tuple.sort (hkOrbit ε x₀ (q * n))).symm
                (Tuple.sort (hkOrbit ε x₀ (q * n + n)) ⟨0, by omega⟩))
              (Fin.mk_le_mk.mpr (Nat.zero_le _))
            simpa [sortedOpinion_def, hkOrbit_add] using h
          have hhigh :
              sortedOpinion (hkOrbit ε x₀ (q * n + n)) ⟨n - 1, by omega⟩ ≤
              hkOrbit ε x₀ (q * n + n) (Tuple.sort (hkOrbit ε x₀ (q * n)) ⟨n - 1, by omega⟩) := by
            rw [sortedOpinion_def, hkOrbit_add]
            refine hkOrbit_le_of_le hε (x₀ := hkOrbit ε x₀ (q * n)) ?_ n
            have h := sortedOpinion_monotone (hkOrbit ε x₀ (q * n))
              (a := (Tuple.sort (hkOrbit ε x₀ (q * n))).symm
                (Tuple.sort (hkOrbit ε x₀ (q * n + n)) ⟨n - 1, by omega⟩))
              (b := ⟨n - 1, by omega⟩)
              (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt ((Tuple.sort _).symm _).2))
            simpa [sortedOpinion_def, hkOrbit_add] using h
          have h1 : spread ((q + 1) * n) = spread (q * n + n) := by
            rw [Nat.add_mul, Nat.one_mul]
          rw [h1]
          have h_c : spread (q * n + n) ≤ r * spread (q * n) := by
            have hsr : spread (q * n) =
                hkOrbit ε x₀ (q * n) (Tuple.sort (hkOrbit ε x₀ (q * n)) ⟨n - 1, by omega⟩) -
                hkOrbit ε x₀ (q * n) (Tuple.sort (hkOrbit ε x₀ (q * n)) ⟨0, by omega⟩) := by
              dsimp [spread]
              rw [sortedOpinion_def, sortedOpinion_def]
            rw [hsr]
            dsimp [spread, r] at hstep ⊢
            linarith
          calc
            spread (q * n + n) ≤ r * spread (q * n) := h_c
            _ ≤ r * (r ^ q * spread 0) := mul_le_mul_of_nonneg_left ih hr0
            _ = r ^ (q + 1) * spread 0 := by rw [pow_succ']; ring
      have hlim : Filter.Tendsto (fun q : ℕ ↦ r ^ q * spread 0) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const (spread 0)
      have hspread_nonneg : ∀ q : ℕ, 0 ≤ r ^ q * spread 0 := by
        intro q
        refine mul_nonneg (pow_nonneg hr0 q) ?_
        dsimp [spread]
        rw [hkOrbit_zero]
        exact sub_nonneg.mpr (sortedOpinion_monotone x₀ (Fin.mk_le_mk.mpr (Nat.zero_le _)))
      have hex_q : ∃ q : ℕ, spread (q * n) ≤ ε := by
        by_cases hε0 : ε = 0
        · subst hε0
          have hconn0 : (opinionGraph 0 x₀).Connected := by
            simpa [hkOrbit_zero] using hconn 0
          rw [opinionGraph_connected_iff_sorted_adj hn 0 x₀] at hconn0
          have heq_all : ∀ k : ℕ, (hk : k < n) →
              sortedOpinion x₀ ⟨0, by omega⟩ = sortedOpinion x₀ ⟨k, hk⟩ := by
            intro k
            induction k with
            | zero => intro _; rfl
            | succ k ih =>
              intro hk
              have hadj := hconn0 ⟨k, by omega⟩
              have hmono := sortedOpinion_monotone x₀ (a := ⟨k, by omega⟩) (b := ⟨k + 1, hk⟩)
                (Fin.mk_le_mk.mpr (Nat.le_succ k))
              have hstep_eq : sortedOpinion x₀ ⟨k, by omega⟩ = sortedOpinion x₀ ⟨k + 1, hk⟩ := by
                linarith
              exact (ih (by omega)).trans hstep_eq
          refine ⟨0, ?_⟩
          dsimp [spread]
          rw [Nat.zero_mul, hkOrbit_zero, ← heq_all (n - 1) (by omega), sub_self]
        · have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
          obtain ⟨q, hq⟩ := (Metric.tendsto_nhds.mp hlim ε hε_pos).exists
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hspread_nonneg q)] at hq
          exact ⟨q, (hgeom q).trans hq.le⟩
      obtain ⟨q, hq⟩ := hex_q
      refine ⟨q * n + 1, ?_⟩
      rw [isConsensus_iff]
      intro a b
      have hall_le_ε : ∀ i j : Fin n, |hkOrbit ε x₀ (q * n) i - hkOrbit ε x₀ (q * n) j| ≤ ε := by
        intro i j
        have hi0 : sortedOpinion (hkOrbit ε x₀ (q * n)) ⟨0, by omega⟩ ≤ hkOrbit ε x₀ (q * n) i := by
          have h := sortedOpinion_monotone (hkOrbit ε x₀ (q * n))
            (a := ⟨0, by omega⟩) (b := (Tuple.sort (hkOrbit ε x₀ (q * n))).symm i)
            (Fin.mk_le_mk.mpr (Nat.zero_le _))
          simpa [sortedOpinion_def] using h
        have hin : hkOrbit ε x₀ (q * n) i ≤
            sortedOpinion (hkOrbit ε x₀ (q * n)) ⟨n - 1, by omega⟩ := by
          have h := sortedOpinion_monotone (hkOrbit ε x₀ (q * n))
            (a := (Tuple.sort (hkOrbit ε x₀ (q * n))).symm i) (b := ⟨n - 1, by omega⟩)
            (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt ((Tuple.sort _).symm i).2))
          simpa [sortedOpinion_def] using h
        have hj0 : sortedOpinion (hkOrbit ε x₀ (q * n)) ⟨0, by omega⟩ ≤ hkOrbit ε x₀ (q * n) j := by
          have h := sortedOpinion_monotone (hkOrbit ε x₀ (q * n))
            (a := ⟨0, by omega⟩) (b := (Tuple.sort (hkOrbit ε x₀ (q * n))).symm j)
            (Fin.mk_le_mk.mpr (Nat.zero_le _))
          simpa [sortedOpinion_def] using h
        have hjn : hkOrbit ε x₀ (q * n) j ≤
            sortedOpinion (hkOrbit ε x₀ (q * n)) ⟨n - 1, by omega⟩ := by
          have h := sortedOpinion_monotone (hkOrbit ε x₀ (q * n))
            (a := (Tuple.sort (hkOrbit ε x₀ (q * n))).symm j) (b := ⟨n - 1, by omega⟩)
            (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt ((Tuple.sort _).symm j).2))
          simpa [sortedOpinion_def] using h
        dsimp [spread] at hq
        rw [abs_le]
        constructor <;> linarith
      have hNa : neighborSet ε (hkOrbit ε x₀ (q * n)) a = Finset.univ := by
        ext j; simp [hall_le_ε a j]
      have hNb : neighborSet ε (hkOrbit ε x₀ (q * n)) b = Finset.univ := by
        ext j; simp [hall_le_ε b j]
      rw [hkOrbit_succ, hkStep_def, hkStep_def, hNa, hNb]

end ConsensusEquivalence

section EdgePreservation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Auxiliary one-sided case of Lemma `\ref{condition to keep edge}` when
`(neighborSet ε x i \ neighborSet ε x j).card ≤ (neighborSet ε x j \ neighborSet ε x i).card`. -/
private lemma abs_hkStep_sub_le_of_le_sdiff {ε : ℝ} (hε : 0 ≤ ε) {x : ι → ℝ} {i j : ι}
    (hij : |x i - x j| ≤ ε)
    (hle : (neighborSet ε x i \ neighborSet ε x j).card ≤
      (neighborSet ε x j \ neighborSet ε x i).card)
    (hoverlap : 2 * (neighborSet ε x j \ neighborSet ε x i).card ≤
      (neighborSet ε x i ∩ neighborSet ε x j).card) :
    |hkStep ε x i - hkStep ε x j| ≤ ε := by
  let A := neighborSet ε x i \ neighborSet ε x j
  let B := neighborSet ε x i ∩ neighborSet ε x j
  let C := neighborSet ε x j \ neighborSet ε x i
  let n₁ : ℝ := A.card
  let n₂ : ℝ := B.card
  let n₃ : ℝ := C.card
  have hi_mem_B : i ∈ B := Finset.mem_inter.mpr
    ⟨self_mem_neighborSet hε x i, mem_neighborSet.mpr (by rwa [abs_sub_comm])⟩
  have hn₂_pos : 0 < n₂ := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hi_mem_B⟩)
  have hn₁_nonneg : 0 ≤ n₁ := Nat.cast_nonneg _
  have hn₃_nonneg : 0 ≤ n₃ := Nat.cast_nonneg _
  have hn₁_le_n₃ : n₁ ≤ n₃ := Nat.cast_le.mpr hle
  have h2n₃_le_n₂ : 2 * n₃ ≤ n₂ := by
    dsimp [n₂, n₃]
    exact_mod_cast hoverlap
  have hNi_split : neighborSet ε x i = A ∪ B := (Finset.sdiff_union_inter _ _).symm
  have hNj_split : neighborSet ε x j = B ∪ C := by
    dsimp [B, C]
    rw [Finset.inter_comm, Finset.union_comm]
    exact (Finset.sdiff_union_inter (neighborSet ε x j) (neighborSet ε x i)).symm
  have hAB_disj : Disjoint A B := Finset.disjoint_sdiff_inter _ _
  have hBC_disj : Disjoint B C := by
    dsimp [B, C]
    rw [Finset.inter_comm]
    exact (Finset.disjoint_sdiff_inter (neighborSet ε x j) (neighborSet ε x i)).symm
  have hNi_card : ((neighborSet ε x i).card : ℝ) = n₁ + n₂ := by
    rw [hNi_split, Finset.card_union_of_disjoint hAB_disj, Nat.cast_add]
  have hNj_card : ((neighborSet ε x j).card : ℝ) = n₂ + n₃ := by
    rw [hNj_split, Finset.card_union_of_disjoint hBC_disj, Nat.cast_add]
  have hNi_sum : ∑ k ∈ neighborSet ε x i, x k = (∑ a ∈ A, x a) + ∑ b ∈ B, x b := by
    rw [hNi_split, Finset.sum_union hAB_disj]
  have hNj_sum : ∑ k ∈ neighborSet ε x j, x k = (∑ b ∈ B, x b) + ∑ c ∈ C, x c := by
    rw [hNj_split, Finset.sum_union hBC_disj]
  have hden_pos : 0 < (n₁ + n₂) * (n₂ + n₃) := by positivity
  have hdiff_eq : hkStep ε x i - hkStep ε x j =
      ((n₂ + n₃) * ∑ a ∈ A, x a + (n₃ - n₁) * ∑ b ∈ B, x b - (n₁ + n₂) * ∑ c ∈ C, x c) /
        ((n₁ + n₂) * (n₂ + n₃)) := by
    rw [hkStep_def, hkStep_def, hNi_card, hNj_card, hNi_sum, hNj_sum, div_sub_div _ _
      (by positivity) (by positivity)]
    congr 1
    ring
  by_cases hn₃_zero : n₃ = 0
  · have hn₁_zero : n₁ = 0 := le_antisymm (hn₁_le_n₃.trans hn₃_zero.le) hn₁_nonneg
    have hnum_zero :
        (n₂ + n₃) * ∑ a ∈ A, x a + (n₃ - n₁) * ∑ b ∈ B, x b - (n₁ + n₂) * ∑ c ∈ C, x c = 0 := by
      have hA0 : A = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero (R := ℝ).mp hn₁_zero)
      have hC0 : C = ∅ := Finset.card_eq_zero.mp (Nat.cast_eq_zero (R := ℝ).mp hn₃_zero)
      simp [hA0, hC0, hn₁_zero, hn₃_zero]
    rw [hdiff_eq, hnum_zero, zero_div, abs_zero]
    exact hε
  · have hn₃_pos : 0 < n₃ := lt_of_le_of_ne hn₃_nonneg (Ne.symm hn₃_zero)
    have hnum_id :
        (n₂ + n₃) * ∑ a ∈ A, x a + (n₃ - n₁) * ∑ b ∈ B, x b - (n₁ + n₂) * ∑ c ∈ C, x c =
        ((n₂ + n₃) * ∑ a ∈ A, ∑ c ∈ C, (x a - x c) +
          (n₃ - n₁) * ∑ b ∈ B, ∑ c ∈ C, (x b - x c)) / n₃ := by
      have hAC : ∑ a ∈ A, ∑ c ∈ C, (x a - x c) =
          n₃ * ∑ a ∈ A, x a - n₁ * ∑ c ∈ C, x c := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
          n₁, n₃]
      have hBC : ∑ b ∈ B, ∑ c ∈ C, (x b - x c) =
          n₃ * ∑ b ∈ B, x b - n₂ * ∑ c ∈ C, x c := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
          n₂, n₃]
      rw [hAC, hBC, eq_div_iff hn₃_pos.ne']
      ring
    have hac_bound : ∀ a ∈ A, ∀ c ∈ C, |x a - x c| ≤ 3 * ε := by
      intro a ha c hc
      have hai : |x a - x i| ≤ ε := by
        rw [abs_sub_comm]
        exact mem_neighborSet.mp (Finset.mem_sdiff.mp ha).1
      have hjc : |x j - x c| ≤ ε := mem_neighborSet.mp (Finset.mem_sdiff.mp hc).1
      calc
        |x a - x c| = |(x a - x i) + (x i - x j) + (x j - x c)| := by ring_nf
        _ ≤ |x a - x i| + |x i - x j| + |x j - x c| := by
          linarith [abs_add_le ((x a - x i) + (x i - x j)) (x j - x c),
            abs_add_le (x a - x i) (x i - x j)]
        _ ≤ ε + ε + ε := by linarith
        _ = 3 * ε := by ring
    have hbc_bound : ∀ b ∈ B, ∀ c ∈ C, |x b - x c| ≤ 2 * ε := by
      intro b hb c hc
      have hbj : |x b - x j| ≤ ε := by
        rw [abs_sub_comm]
        exact mem_neighborSet.mp (Finset.mem_inter.mp hb).2
      have hjc : |x j - x c| ≤ ε := mem_neighborSet.mp (Finset.mem_sdiff.mp hc).1
      calc
        |x b - x c| = |(x b - x j) + (x j - x c)| := by ring_nf
        _ ≤ |x b - x j| + |x j - x c| := abs_add_le _ _
        _ ≤ ε + ε := by linarith
        _ = 2 * ε := by ring
    have hsum_AC_abs : |∑ a ∈ A, ∑ c ∈ C, (x a - x c)| ≤ n₁ * n₃ * (3 * ε) := by
      calc
        |∑ a ∈ A, ∑ c ∈ C, (x a - x c)| ≤ ∑ a ∈ A, |∑ c ∈ C, (x a - x c)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ A, ∑ c ∈ C, |x a - x c| :=
          Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ A, ∑ _c ∈ C, 3 * ε :=
          Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun c hc ↦ hac_bound a ha c hc
        _ = n₁ * n₃ * (3 * ε) := by
          simp only [Finset.sum_const, nsmul_eq_mul, n₁, n₃]
          ring
    have hsum_BC_abs : |∑ b ∈ B, ∑ c ∈ C, (x b - x c)| ≤ n₂ * n₃ * (2 * ε) := by
      calc
        |∑ b ∈ B, ∑ c ∈ C, (x b - x c)| ≤ ∑ b ∈ B, |∑ c ∈ C, (x b - x c)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ b ∈ B, ∑ c ∈ C, |x b - x c| :=
          Finset.sum_le_sum fun b _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b ∈ B, ∑ _c ∈ C, 2 * ε :=
          Finset.sum_le_sum fun b hb ↦ Finset.sum_le_sum fun c hc ↦ hbc_bound b hb c hc
        _ = n₂ * n₃ * (2 * ε) := by
          simp only [Finset.sum_const, nsmul_eq_mul, n₂, n₃]
          ring
    have hnum_abs :
        |(n₂ + n₃) * ∑ a ∈ A, x a + (n₃ - n₁) * ∑ b ∈ B, x b - (n₁ + n₂) * ∑ c ∈ C, x c| ≤
        ε * (n₁ * n₂ + 3 * n₁ * n₃ + 2 * n₂ * n₃) := by
      rw [hnum_id, abs_div, abs_of_pos hn₃_pos, div_le_iff₀ hn₃_pos]
      have h23_nonneg : 0 ≤ n₂ + n₃ := by positivity
      have h31_nonneg : 0 ≤ n₃ - n₁ := by linarith
      calc
        |(n₂ + n₃) * ∑ a ∈ A, ∑ c ∈ C, (x a - x c) +
            (n₃ - n₁) * ∑ b ∈ B, ∑ c ∈ C, (x b - x c)| ≤
            |(n₂ + n₃) * ∑ a ∈ A, ∑ c ∈ C, (x a - x c)| +
              |(n₃ - n₁) * ∑ b ∈ B, ∑ c ∈ C, (x b - x c)| := abs_add_le _ _
        _ = (n₂ + n₃) * |∑ a ∈ A, ∑ c ∈ C, (x a - x c)| +
              (n₃ - n₁) * |∑ b ∈ B, ∑ c ∈ C, (x b - x c)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h23_nonneg, abs_of_nonneg h31_nonneg]
        _ ≤ (n₂ + n₃) * (n₁ * n₃ * (3 * ε)) + (n₃ - n₁) * (n₂ * n₃ * (2 * ε)) := by
          gcongr
        _ = ε * (n₁ * n₂ + 3 * n₁ * n₃ + 2 * n₂ * n₃) * n₃ := by ring
    have hpoly : n₁ * n₂ + 3 * n₁ * n₃ + 2 * n₂ * n₃ ≤ (n₁ + n₂) * (n₂ + n₃) := by
      have h1 : 2 * n₁ ≤ n₂ := by linarith
      nlinarith
    rw [hdiff_eq, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    calc
      |(n₂ + n₃) * ∑ a ∈ A, x a + (n₃ - n₁) * ∑ b ∈ B, x b - (n₁ + n₂) * ∑ c ∈ C, x c| ≤
          ε * (n₁ * n₂ + 3 * n₁ * n₃ + 2 * n₂ * n₃) := hnum_abs
      _ ≤ ε * ((n₁ + n₂) * (n₂ + n₃)) := mul_le_mul_of_nonneg_left hpoly hε

/-- **Lemma (`\ref{condition to keep edge}`)**: For `0 ≤ ε`, if `|x i - x j| ≤ ε` and
`2 * max |N_i(x) \ N_j(x)| |N_j(x) \ N_i(x)| ≤ |N_i(x) ∩ N_j(x)|`, then
`|hkStep ε x i - hkStep ε x j| ≤ ε`. -/
theorem adj_hkStep_of_overlap_bound {ε : ℝ} (hε : 0 ≤ ε) {x : ι → ℝ} {i j : ι}
    (hij : |x i - x j| ≤ ε)
    (hoverlap : 2 * max (neighborSet ε x i \ neighborSet ε x j).card
      (neighborSet ε x j \ neighborSet ε x i).card ≤
      (neighborSet ε x i ∩ neighborSet ε x j).card) :
    |hkStep ε x i - hkStep ε x j| ≤ ε := by
  rcases le_total (neighborSet ε x i \ neighborSet ε x j).card
      (neighborSet ε x j \ neighborSet ε x i).card with hle | hge
  · have hoverlap' : 2 * (neighborSet ε x j \ neighborSet ε x i).card ≤
        (neighborSet ε x i ∩ neighborSet ε x j).card :=
      (Nat.mul_le_mul_left 2 (le_max_right _ _)).trans hoverlap
    exact abs_hkStep_sub_le_of_le_sdiff hε hij hle hoverlap'
  · rw [abs_sub_comm]
    have hji : |x j - x i| ≤ ε := by rwa [abs_sub_comm]
    have hoverlap' : 2 * (neighborSet ε x i \ neighborSet ε x j).card ≤
        (neighborSet ε x j ∩ neighborSet ε x i).card := by
      rw [Finset.inter_comm]
      have h1 : 2 * (neighborSet ε x i \ neighborSet ε x j).card ≤
          2 * max (neighborSet ε x i \ neighborSet ε x j).card
            (neighborSet ε x j \ neighborSet ε x i).card :=
        Nat.mul_le_mul_left 2 (le_max_left _ _)
      exact h1.trans hoverlap
    exact abs_hkStep_sub_le_of_le_sdiff hε hji hge hoverlap'

end EdgePreservation

end Papers.arxiv_2408_03718
