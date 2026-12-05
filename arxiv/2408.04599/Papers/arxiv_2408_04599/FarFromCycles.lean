module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahar Diskin and Michael Krivelevich, "Components, large and small, are as they should be II:
supercritical percolation on regular graphs of constant degree", arXiv:2408.04599,
https://arxiv.org/abs/2408.04599 (IMRN, 2025, https://doi.org/10.1093/imrn/rnaf167). Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_04599/README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Papers.arxiv_2408_04599.Defs
public import Papers.arxiv_2408_04599.ShortCycleSeparation

import PaperLib.Combinatorics.SimpleGraph.RootedTree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Vertices Far From Cycles Under Local Edge Sparsity

Formalization of Lemma `\label{l: far from cycles}` in Diskin--Krivelevich (`arXiv:2408.04599`):
in any `d`-regular graph (`d ≥ 3`) on `n` vertices satisfying local edge sparsity `(P2)` with a
sufficiently small constant `c > 0`, at least `(1 - 1 / (d - 1)^R) * n` vertices `v` have an
acyclic closed metric ball `G.induce (G.metricBall v R)` (for `R = ⌊1 / (16c)⌋`).

## Main declarations

- `Papers.arxiv_2408_04599.exists_large_set_acyclic_metricBall_of_radius`: radius-parameterized
  version giving a subset `X : Finset V` with `(1 - 1 / (d - 1)^R) * n ≤ X.card` whose balls of
  radius `R` are acyclic.
- `Papers.arxiv_2408_04599.exists_large_set_acyclic_metricBall`: paper formulation of Lemma
  `\label{l: far from cycles}` for `R = ⌊1 / (16c)⌋`.

## Source correspondence

- `arXiv:2408.04599`, Lemma `\label{l: far from cycles}` (lines 171--183):
  `exists_large_set_acyclic_metricBall_of_radius`, `exists_large_set_acyclic_metricBall`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_04599


open SimpleGraph

section RadialWalkCounting

private lemma two_mul_floor_eight_le_floor_four {c : ℝ} (hc0 : 0 < c) :
    2 * ⌊1 / (8 * c)⌋₊ ≤ ⌊1 / (4 * c)⌋₊ := by
  apply Nat.le_floor
  have hR₂ : (⌊1 / (8 * c)⌋₊ : ℝ) ≤ 1 / (8 * c) := Nat.floor_le (by positivity)
  have hcast : ((2 * ⌊1 / (8 * c)⌋₊ : ℕ) : ℝ) = 2 * (⌊1 / (8 * c)⌋₊ : ℝ) := by push_cast; ring
  linarith [show 2 * (1 / (8 * c)) = 1 / (4 * c) by ring]

private lemma four_mul_floor_sixteen_le_floor_four {c : ℝ} (hc0 : 0 < c) :
    4 * ⌊1 / (16 * c)⌋₊ ≤ ⌊1 / (4 * c)⌋₊ := by
  apply Nat.le_floor
  have hR₁ : (⌊1 / (16 * c)⌋₊ : ℝ) ≤ 1 / (16 * c) := Nat.floor_le (by positivity)
  have hcast : ((4 * ⌊1 / (16 * c)⌋₊ : ℕ) : ℝ) = 4 * (⌊1 / (16 * c)⌋₊ : ℝ) := by push_cast; ring
  linarith [show 4 * (1 / (16 * c)) = 1 / (4 * c) by ring]

private lemma not_start_mem_support_tail_of_isPath {V : Type*} {G : SimpleGraph V}
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) : a ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons _ _ => exact (List.nodup_cons.mp hp.support_nodup).1

private lemma walk_one_le_length_of_ne {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hne : u ≠ v) : 1 ≤ p.length := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons _ _ => simp

variable {V : Type*} [Fintype V]

/-- Finset of non-backtracking walk sequences of length `k` starting at a vertex of `edgeSetVerts E`
whose first edge (when `k ≥ 1`) does not lie in `E`. -/
private noncomputable def radialSeq (G : SimpleGraph V) [G.LocallyFinite]
    (E : Finset (Sym2 V)) : (k : ℕ) → Finset (Fin (k + 1) → V)
  | 0 => by
    classical
    exact (edgeSetVerts E).image fun v ↦ (fun _ : Fin 1 ↦ v)
  | 1 => by
    classical
    exact ((radialSeq G E 0).sigma fun w ↦
      (G.neighborFinset (w 0)).filter fun u ↦ s(w 0, u) ∉ E).image
        fun p ↦ (Fin.snoc p.1 p.2 : Fin 2 → V)
  | k + 2 => by
    classical
    exact ((radialSeq G E (k + 1)).sigma fun w ↦
      (G.neighborFinset (w (Fin.last (k + 1)))).erase
        (w ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩)).image
          fun p ↦ (Fin.snoc p.1 p.2 : Fin (k + 3) → V)

omit [Fintype V] in
private lemma snoc_sigma_injective {n : ℕ} :
    Function.Injective
      (fun p : Σ _ : Fin (n + 1) → V, V ↦ (Fin.snoc p.1 p.2 : Fin (n + 2) → V)) := by
  intro ⟨w₁, u₁⟩ ⟨w₂, u₂⟩ h
  have hw : w₁ = w₂ := funext fun i ↦ by
    simpa only [Fin.snoc_castSucc] using congrFun h i.castSucc
  have hu : u₁ = u₂ := by
    simpa only [Fin.snoc_last] using congrFun h (Fin.last (n + 1))
  subst hw; subst hu; rfl

private lemma radialSeq_spec {G : SimpleGraph V} [G.LocallyFinite] {E : Finset (Sym2 V)} :
    ∀ {k : ℕ} {w : Fin (k + 1) → V}, w ∈ radialSeq G E k →
      w 0 ∈ edgeSetVerts E ∧
      (∀ i : Fin k, G.Adj (w i.castSucc) (w i.succ)) ∧
      (∀ i : ℕ, (hi : i + 2 ≤ k) → w ⟨i, by omega⟩ ≠ w ⟨i + 2, by omega⟩) ∧
      (∀ hk : 1 ≤ k, s(w ⟨0, by omega⟩, w ⟨1, by omega⟩) ∉ E)
  | 0, w, hw => by
    classical
    rw [radialSeq, Finset.mem_image] at hw
    rcases hw with ⟨v, hv, rfl⟩
    exact ⟨hv, fun i ↦ Fin.elim0 i, fun i hi ↦ by omega, fun hk ↦ by omega⟩
  | 1, w, hw => by
    classical
    rw [radialSeq] at hw
    simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset] at hw
    rcases hw with ⟨⟨w₀, u⟩, ⟨hw₀, hadj, hnotE⟩, rfl⟩
    obtain ⟨hv₀, _, _, _⟩ := radialSeq_spec hw₀
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hv₀
    · intro i
      fin_cases i
      exact hadj
    · intro i hi; omega
    · intro _
      exact hnotE
  | k + 2, w, hw => by
    classical
    rw [radialSeq] at hw
    simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset] at hw
    rcases hw with ⟨⟨w', u⟩, ⟨hw', hne_prev, hadj⟩, rfl⟩
    obtain ⟨hv₀, hadj', hnb', hfirst'⟩ := radialSeq_spec hw'
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 : (0 : Fin (k + 3)) = (0 : Fin (k + 2)).castSucc := rfl
      rw [h0, Fin.snoc_castSucc]
      exact hv₀
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · have h1 : (Fin.last (k + 1)).castSucc = Fin.castSucc (Fin.last (k + 1)) := rfl
        have h2 : (Fin.last (k + 1)).succ = Fin.last (k + 2) := rfl
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last]
        exact hadj
      · intro j
        have hsucc : j.castSucc.succ = j.succ.castSucc := rfl
        rw [hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hadj' j
    · intro i hi
      by_cases hilast : i + 2 = k + 2
      · have hi_eq : i = k := by omega
        subst i
        have h0 : (⟨k, by omega⟩ : Fin (k + 3)) =
            (⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ : Fin (k + 2)).castSucc := rfl
        have h2 : (⟨k + 2, by omega⟩ : Fin (k + 3)) = Fin.last (k + 2) := rfl
        rw [h0, h2, Fin.snoc_castSucc, Fin.snoc_last]
        exact hne_prev.symm
      · have h0 : (⟨i, by omega⟩ : Fin (k + 3)) = (⟨i, by omega⟩ : Fin (k + 2)).castSucc := rfl
        have h2 : (⟨i + 2, by omega⟩ : Fin (k + 3)) =
            (⟨i + 2, by omega⟩ : Fin (k + 2)).castSucc := rfl
        rw [h0, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hnb' i (by omega)
    · intro _
      have h0 : (⟨0, by omega⟩ : Fin (k + 3)) = (⟨0, by omega⟩ : Fin (k + 2)).castSucc := rfl
      have h1 : (⟨1, by omega⟩ : Fin (k + 3)) = (⟨1, by omega⟩ : Fin (k + 2)).castSucc := rfl
      rw [h0, h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hfirst' (by omega)

private lemma mem_radialSeq_of_spec {G : SimpleGraph V} [G.LocallyFinite] {E : Finset (Sym2 V)} :
    ∀ {k : ℕ} {w : Fin (k + 1) → V},
      w 0 ∈ edgeSetVerts E →
      (∀ i : Fin k, G.Adj (w i.castSucc) (w i.succ)) →
      (∀ i : ℕ, (hi : i + 2 ≤ k) → w ⟨i, by omega⟩ ≠ w ⟨i + 2, by omega⟩) →
      (∀ hk : 1 ≤ k, s(w ⟨0, by omega⟩, w ⟨1, by omega⟩) ∉ E) →
      w ∈ radialSeq G E k
  | 0, w, hv₀, _, _, _ => by
    classical
    rw [radialSeq, Finset.mem_image]
    refine ⟨w 0, hv₀, funext fun i ↦ ?_⟩
    fin_cases i; rfl
  | 1, w, hv₀, hadj, _, hfirst => by
    classical
    rw [radialSeq]
    simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset]
    let w₀ : Fin 1 → V := fun i ↦ w i.castSucc
    have hw₀ : w₀ ∈ radialSeq G E 0 := mem_radialSeq_of_spec hv₀
      (fun i ↦ Fin.elim0 i) (fun i hi ↦ by omega) (fun hk ↦ by omega)
    refine ⟨⟨w₀, w (Fin.last 1)⟩, ⟨hw₀, hadj 0, hfirst (by omega)⟩, ?_⟩
    exact Fin.snoc_init_self w
  | k + 2, w, hv₀, hadj, hnb, hfirst => by
    classical
    rw [radialSeq]
    simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset]
    let w' : Fin (k + 2) → V := fun i ↦ w i.castSucc
    have hw' : w' ∈ radialSeq G E (k + 1) := mem_radialSeq_of_spec hv₀
      (fun i ↦ hadj i.castSucc)
      (fun i hi ↦ hnb i (by omega))
      (fun _ ↦ hfirst (by omega))
    have hne : w (Fin.last (k + 2)) ≠ w' ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ :=
      (hnb k (by omega)).symm
    have hadj_last : G.Adj (w' (Fin.last (k + 1))) (w (Fin.last (k + 2))) :=
      hadj (Fin.last (k + 1))
    refine ⟨⟨w', w (Fin.last (k + 2))⟩, ⟨hw', hne, hadj_last⟩, ?_⟩
    exact Fin.snoc_init_self w

private lemma card_radialSeq_zero {G : SimpleGraph V} [G.LocallyFinite] (E : Finset (Sym2 V)) :
    (radialSeq G E 0).card = (edgeSetVerts E).card := by
  classical
  simp only [radialSeq]
  exact Finset.card_image_of_injective _ fun v₁ v₂ h ↦ congrFun h 0

private lemma card_radialSeq_succ [DecidableEq (Sym2 V)] {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hd : G.IsRegularOfDegree d)
    {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (k : ℕ) :
    (radialSeq G c.edges.toFinset (k + 1)).card =
      (edgeSetVerts c.edges.toFinset).card * (d - 2) * (d - 1) ^ k := by
  classical
  induction k with
  | zero =>
    rw [radialSeq, pow_zero, mul_one,
      Finset.card_image_of_injective _ (snoc_sigma_injective (n := 0)), Finset.card_sigma]
    have hfib : ∀ w ∈ radialSeq G c.edges.toFinset 0,
        ((G.neighborFinset (w 0)).filter fun u ↦ s(w 0, u) ∉ c.edges.toFinset).card = d - 2 := by
      intro w hw
      have hv : w 0 ∈ edgeSetVerts
          (@List.toFinset (Sym2 V) (@Sym2.instDecidableEq V (Classical.decEq V)) c.edges) := by
        convert (radialSeq_spec hw).1
      have htot := Finset.card_filter_add_card_filter_not
        (fun u ↦ s(w 0, u) ∈ c.edges.toFinset) (s := G.neighborFinset (w 0))
      have h2 :
          ((G.neighborFinset (w 0)).filter fun u ↦ s(w 0, u) ∈ c.edges.toFinset).card = 2 := by
        convert @card_cycle_incident_nbrs_eq_two V _ (Classical.decEq V) G _ _ c hc (w 0) hv
      rw [h2, SimpleGraph.card_neighborFinset_eq_degree, hd (w 0)] at htot
      omega
    rw [Finset.sum_congr rfl (fun w hw ↦ by convert hfib w hw), Finset.sum_const, smul_eq_mul,
      mul_comm, card_radialSeq_zero]
    exact Nat.mul_comm _ _
  | succ k ih =>
    rw [radialSeq, Finset.card_image_of_injective _ (snoc_sigma_injective (n := k + 1)),
      Finset.card_sigma]
    have hfib : ∀ w ∈ radialSeq G c.edges.toFinset (k + 1),
        ((G.neighborFinset (w (Fin.last (k + 1)))).erase
          (w ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩)).card = d - 1 := by
      intro w hw
      have hadj := (radialSeq_spec hw).2.1 (Fin.last k)
      have hmem : w ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ ∈
          G.neighborFinset (w (Fin.last (k + 1))) :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.symm
      rw [Finset.card_erase_of_mem hmem, SimpleGraph.card_neighborFinset_eq_degree,
        hd (w (Fin.last (k + 1)))]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm, ih, pow_succ']
    ring

/-- Finset of all radial walk sequences of length at most `r` starting from `edgeSetVerts E`. -/
private noncomputable def radialWalkUpTo (G : SimpleGraph V) [G.LocallyFinite]
    (E : Finset (Sym2 V)) (r : ℕ) :
    Finset (Σ k : Fin (r + 1), Fin (k.1 + 1) → V) := by
  classical
  exact (Finset.univ : Finset (Fin (r + 1))).sigma fun k ↦ radialSeq G E k.1

private lemma geom_sum_nat_identity {d : ℕ} (hd : 2 ≤ d) (r : ℕ) :
    1 + (d - 2) * ∑ j ∈ Finset.range r, (d - 1) ^ j = (d - 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ← Nat.add_assoc, ih, pow_succ']
    have h1 : 1 + (d - 2) = d - 1 := by omega
    calc (d - 1) ^ r + (d - 2) * (d - 1) ^ r
        = (1 + (d - 2)) * (d - 1) ^ r := by ring
      _ = (d - 1) * (d - 1) ^ r := by rw [h1]

private lemma card_radialWalkUpTo [DecidableEq (Sym2 V)] {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hd : 3 ≤ d) (hreg : G.IsRegularOfDegree d)
    {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle) (r : ℕ) :
    (radialWalkUpTo G c.edges.toFinset r).card =
      (edgeSetVerts c.edges.toFinset).card * (d - 1) ^ r := by
  classical
  simp only [radialWalkUpTo, Finset.card_sigma]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (radialSeq G c.edges.toFinset k).card),
    Finset.sum_range_succ']
  simp_rw [card_radialSeq_succ hreg hc]
  rw [card_radialSeq_zero, ← Finset.mul_sum, Nat.add_comm,
    show (edgeSetVerts c.edges.toFinset).card +
      (edgeSetVerts c.edges.toFinset).card * (d - 2) * ∑ x ∈ Finset.range r, (d - 1) ^ x =
      (edgeSetVerts c.edges.toFinset).card *
        (1 + (d - 2) * ∑ x ∈ Finset.range r, (d - 1) ^ x) by ring]
  rw [geom_sum_nat_identity (by omega) r]

private def radialSeqToWalk {G : SimpleGraph V} :
    ∀ {k : ℕ} (w : Fin (k + 1) → V),
      (∀ i : Fin k, G.Adj (w i.castSucc) (w i.succ)) → G.Walk (w 0) (w (Fin.last k))
  | 0, _, _ => .nil
  | k + 1, w, hadj =>
    Walk.cons (hadj 0)
      (radialSeqToWalk (fun i ↦ w i.succ) fun i ↦ by
        simpa only [Fin.succ_castSucc] using hadj i.succ)

omit [Fintype V] in
private lemma radialSeqToWalk_length {G : SimpleGraph V} :
    ∀ {k : ℕ} (w : Fin (k + 1) → V)
      (hadj : ∀ i : Fin k, G.Adj (w i.castSucc) (w i.succ)),
      (radialSeqToWalk w hadj).length = k
  | 0, _, _ => rfl
  | k + 1, w, hadj => by
    change (Walk.cons (hadj 0) _).length = k + 1
    rw [Walk.length_cons, radialSeqToWalk_length]

omit [Fintype V] in
private lemma radialSeqToWalk_getVert {G : SimpleGraph V} :
    ∀ {k : ℕ} (w : Fin (k + 1) → V)
      (hadj : ∀ i : Fin k, G.Adj (w i.castSucc) (w i.succ))
      (i : ℕ) (hi : i ≤ k), (radialSeqToWalk w hadj).getVert i = w ⟨i, Nat.lt_succ_of_le hi⟩
  | 0, _, _, 0, _ => rfl
  | _ + 1, _, _, 0, _ => rfl
  | k + 1, w, hadj, i + 1, hi => by
    change (Walk.cons (hadj 0) _).getVert (i + 1) = w ⟨i + 1, Nat.lt_succ_of_le hi⟩
    rw [Walk.getVert_cons _ _ (Nat.succ_ne_zero i), Nat.succ_sub_one]
    exact radialSeqToWalk_getVert (fun j ↦ w j.succ) _ i (Nat.le_of_succ_le_succ hi)

omit [Fintype V] in
private lemma walk_isPath_of_no_backtrack_of_support_no_cycle_le [DecidableEq V]
    {G : SimpleGraph V} {r : ℕ}
    {u₀ v₀ : V} (p₀ : G.Walk u₀ v₀)
    (hgirth : ∀ (u : V) (c : G.Walk u u), c.IsCycle →
      c.support.toFinset ⊆ p₀.support.toFinset → r < c.length) :
    ∀ {u v : V} (p : G.Walk u v), p.length ≤ r →
      p.support.toFinset ⊆ p₀.support.toFinset →
      (∀ i, i + 2 ≤ p.length → p.getVert i ≠ p.getVert (i + 2)) → p.IsPath
  | _, _, .nil, _, _, _ => Walk.IsPath.nil
  | u, _, .cons (v := w) hadj q, hlen, hsupp, hnb => by
    have hq_supp : q.support.toFinset ⊆ p₀.support.toFinset := fun x hx ↦
      hsupp (by
        rw [List.mem_toFinset, Walk.support_cons]
        exact List.mem_cons_of_mem _ (List.mem_toFinset.mp hx))
    have hq_path : q.IsPath := walk_isPath_of_no_backtrack_of_support_no_cycle_le p₀ hgirth q
      (by simp only [Walk.length_cons] at hlen; omega) hq_supp
      (fun i hi ↦ by
        have h1 := hnb (i + 1) (by simp only [Walk.length_cons]; omega)
        rwa [Walk.getVert_cons _ _ (Nat.succ_ne_zero i),
          Walk.getVert_cons _ _ (Nat.succ_ne_zero (i + 2)),
          Nat.succ_sub_one, Nat.succ_sub_one] at h1)
    refine (Walk.cons_isPath_iff hadj q).mpr ⟨hq_path, fun huq ↦ ?_⟩
    let q' := q.takeUntil u huq
    have hq'_path : q'.IsPath := hq_path.takeUntil huq
    have hq'_len_le : q'.length ≤ q.length := q.length_takeUntil_le_length huq
    have hq'_ne_one : q'.length ≠ 1 := by
      intro h1
      have hget : q.getVert 1 = u := by
        calc q.getVert 1 = q'.getVert 1 :=
              (Walk.getVert_takeUntil huq (by omega : 1 ≤ q'.length)).symm
          _ = q'.getVert q'.length := by rw [h1]
          _ = u := Walk.getVert_length q'
      have hnb0 : (Walk.cons hadj q).getVert 0 ≠ (Walk.cons hadj q).getVert 2 :=
        hnb 0 (by simp only [Walk.length_cons]; omega)
      rw [Walk.getVert_zero, Walk.getVert_cons _ _ (by decide : (2 : ℕ) ≠ 0)] at hnb0
      exact hnb0 hget.symm
    have hnot_edge : s(u, w) ∉ q'.edges := fun he ↦
      hq'_ne_one (hq'_path.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he))
    have hcyc : (Walk.cons hadj q').IsCycle := Path.cons_isCycle ⟨q', hq'_path⟩ hadj hnot_edge
    have hcyc_supp : (Walk.cons hadj q').support.toFinset ⊆ p₀.support.toFinset := by
      intro x hx
      rw [List.mem_toFinset, Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hxq'
      · exact hsupp (by rw [List.mem_toFinset, Walk.support_cons]; exact List.mem_cons_self)
      · exact hq_supp (List.mem_toFinset.mpr
          (Walk.take_spec q huq ▸ (Walk.mem_support_append_iff _ _).mpr (Or.inl hxq')))
    have hgt := hgirth u (Walk.cons hadj q') hcyc hcyc_supp
    simp only [Walk.length_cons] at hlen hgt
    omega

private lemma radialSeq_notMem_and_isPath [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {c C : ℝ} (hc0 : 0 < c)
    (hsp : HasLocalEdgeSparsity G c C)
    (hlog : 3 / (4 * c) ≤ (Real.log (Fintype.card V)) ^ C)
    {v₀ : V} {cyc : G.Walk v₀ v₀} (hcyc : cyc.IsCycle)
    (hcyclen : cyc.length ≤ ⌊1 / (4 * c)⌋₊) :
    ∀ {k : ℕ}, k ≤ ⌊1 / (8 * c)⌋₊ → ∀ {w : Fin (k + 1) → V}
      (hw : w ∈ radialSeq G cyc.edges.toFinset k),
      (∀ i : ℕ, (hi : 1 ≤ i ∧ i ≤ k) → w ⟨i, by omega⟩ ∉ edgeSetVerts cyc.edges.toFinset) ∧
      (radialSeqToWalk w (radialSeq_spec hw).2.1).IsPath := by
  classical
  set L : ℕ := ⌊1 / (4 * c)⌋₊
  set R₂ : ℕ := ⌊1 / (8 * c)⌋₊
  set E : Finset (Sym2 V) := cyc.edges.toFinset
  have hE_mem : E ∈ shortCycleEdgeSets G L :=
    mem_shortCycleEdgeSets_iff.mpr ⟨v₀, cyc, hcyc, hcyclen, rfl⟩
  have h2R₂ : 2 * R₂ ≤ L := two_mul_floor_eight_le_floor_four hc0
  have hL_real : (L : ℝ) ≤ 1 / (4 * c) := Nat.floor_le (by positivity)
  have hR₂_real : (R₂ : ℝ) ≤ 1 / (8 * c) := Nat.floor_le (by positivity)
  have hno_other_cyc : ∀ {u : V} (γ : G.Walk u u), γ.IsCycle → γ.length ≤ R₂ →
      ∀ (a : V), a ∈ edgeSetVerts E → G.edist a u ≤ R₂ → γ.edges.toFinset = E := by
    intro u γ hγ hγlen a ha hdist
    by_contra hne
    have hγ_mem : γ.edges.toFinset ∈ shortCycleEdgeSets G L :=
      mem_shortCycleEdgeSets_iff.mpr ⟨u, γ, hγ, by omega, rfl⟩
    have hu_edge : u ∈ edgeSetVerts γ.edges.toFinset := by
      rw [edgeSetVerts_edges_toFinset_eq_support hγ]
      exact List.mem_toFinset.mpr γ.start_mem_support
    exact two_short_cycles_edist_gt hc0 hsp hlog hE_mem hγ_mem
      (Ne.symm hne) ha hu_edge (hdist.trans (Nat.cast_le.mpr (by omega)))
  intro k hk w hw
  obtain ⟨hw₀, hadj, hnb, hfirst⟩ := radialSeq_spec hw
  have hnoreturn : ∀ i : ℕ, (hi : 1 ≤ i ∧ i ≤ k) → w ⟨i, by omega⟩ ∉ edgeSetVerts E := by
    intro i hi hmem_i
    let S : Finset ℕ := (Finset.Icc 1 k).filter fun j ↦
      ∃ hj : j ≤ k, w ⟨j, by omega⟩ ∈ edgeSetVerts E
    have hS_ne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hi, hi.2, hmem_i⟩⟩
    let m := S.min' hS_ne
    have hm_mem := Finset.mem_filter.mp (S.min'_mem hS_ne)
    obtain ⟨hm1, hmk⟩ := Finset.mem_Icc.mp hm_mem.1
    obtain ⟨_, hwm_edge⟩ := hm_mem.2
    have hm_le_k : m ≤ k := hmk
    have hm_min : ∀ j : ℕ, 1 ≤ j → ∀ (hjm : j < m),
        w ⟨j, Nat.lt_succ_of_le (le_trans (le_of_lt hjm) hmk)⟩ ∉ edgeSetVerts E := by
      intro j hj1 hjm
      have hj_le_k : j ≤ k := le_trans (le_of_lt hjm) hmk
      intro hmem_j
      have hj_in : j ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hj1, hj_le_k⟩, hj_le_k, hmem_j⟩
      have := S.min'_le j hj_in
      dsimp only [m] at hjm
      omega
    let wm : Fin (m + 1) → V := fun j ↦ w ⟨j.1, by omega⟩
    have hwm_in : wm ∈ radialSeq G E m := mem_radialSeq_of_spec hw₀
      (fun j ↦ hadj ⟨j.1, by omega⟩)
      (fun j hj ↦ hnb j (by omega))
      (fun _ ↦ hfirst (by omega))
    obtain ⟨_, hadjm, hnbm, hfirstm⟩ := radialSeq_spec hwm_in
    let q := radialSeqToWalk wm hadjm
    have hq_len : q.length = m := radialSeqToWalk_length wm hadjm
    have hq_supp_E : ∀ x ∈ q.support.toFinset, x ∈ edgeSetVerts E →
        x = wm 0 ∨ x = wm (Fin.last m) := by
      intro x hx hxE
      rw [List.mem_toFinset] at hx
      obtain ⟨j, rfl, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      rw [hq_len] at hj_le
      rw [radialSeqToWalk_getVert wm hadjm j hj_le] at hxE ⊢
      by_cases hj0 : j = 0
      · subst hj0; exact Or.inl rfl
      · by_cases hjm : j = m
        · subst hjm; exact Or.inr rfl
        · exact absurd hxE (hm_min j (by omega) (by omega))
    have hq_path : q.IsPath := by
      refine walk_isPath_of_no_backtrack_of_support_no_cycle_le (r := R₂) q ?_ q (by omega)
        (Finset.Subset.refl _) ?_
      · intro u γ hγ hγsupp
        by_contra hle
        push Not at hle
        have hγ_ne_E : γ.edges.toFinset ≠ E := by
          intro heq
          have hcard3 : 3 ≤ (γ.support.toFinset ∩ edgeSetVerts E).card := by
            have hsub : γ.support.toFinset ⊆ γ.support.toFinset ∩ edgeSetVerts E := by
              intro x hx
              refine Finset.mem_inter.mpr ⟨hx, ?_⟩
              rw [← heq, edgeSetVerts_edges_toFinset_eq_support hγ]
              exact hx
            have hcardγ : γ.support.toFinset.card = γ.length := by
              rw [← edgeSetVerts_edges_toFinset_eq_support hγ]
              have h := card_edgeSetVerts_eq_card_of_isCycle hγ
              omega
            have := hγ.three_le_length
            calc 3 ≤ γ.support.toFinset.card := by omega
              _ ≤ (γ.support.toFinset ∩ edgeSetVerts E).card := Finset.card_le_card hsub
          have hsub2 : γ.support.toFinset ∩ edgeSetVerts E ⊆ {wm 0, wm (Fin.last m)} := by
            intro x hx
            obtain ⟨hxq, hxE⟩ := Finset.mem_inter.mp hx
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hq_supp_E x (hγsupp hxq) hxE
          have hcard_le2 : (γ.support.toFinset ∩ edgeSetVerts E).card ≤ 2 :=
            (Finset.card_le_card hsub2).trans (Finset.card_insert_le _ _)
          omega
        have hu_q : u ∈ q.support :=
          List.mem_toFinset.mp (hγsupp (List.mem_toFinset.mpr γ.start_mem_support))
        have hdist_u : G.edist (wm 0) u ≤ R₂ := by
          calc G.edist (wm 0) u
              ≤ ((q.takeUntil u hu_q).length : ℕ∞) := (q.takeUntil u hu_q).edist_le
            _ ≤ (q.length : ℕ∞) := Nat.cast_le.mpr (q.length_takeUntil_le_length hu_q)
            _ ≤ (R₂ : ℕ∞) := Nat.cast_le.mpr (by omega)
        exact hγ_ne_E (hno_other_cyc γ hγ (by omega) (wm 0) hw₀ hdist_u)
      · intro j hj
        rw [hq_len] at hj
        rw [radialSeqToWalk_getVert wm hadjm j (by omega),
          radialSeqToWalk_getVert wm hadjm (j + 2) (by omega)]
        exact hnbm j hj
    have hq_edges_disj : ∀ e ∈ q.edges, e ∉ E := by
      intro e he heE
      have he_mem : ∃ j : Fin m, s(wm j.castSucc, wm j.succ) = e := by
        have hex : ∀ {n : ℕ} (w' : Fin (n + 1) → V)
            (hadj' : ∀ j : Fin n, G.Adj (w' j.castSucc) (w' j.succ))
            (e' : Sym2 V), e' ∈ (radialSeqToWalk w' hadj').edges →
              ∃ j : Fin n, s(w' j.castSucc, w' j.succ) = e' := by
          intro n
          induction n with
          | zero => intro _ _ _ h; simp [radialSeqToWalk] at h
          | succ n ihn =>
            intro w' hadj' e' he'
            change e' ∈ (Walk.cons (hadj' 0)
              (radialSeqToWalk (fun i ↦ w' i.succ) _)).edges at he'
            rw [Walk.edges_cons, List.mem_cons] at he'
            rcases he' with rfl | htail
            · exact ⟨0, rfl⟩
            · obtain ⟨j, hj⟩ := ihn _ _ e' htail
              exact ⟨j.succ, hj⟩
        exact hex wm hadjm e he
      obtain ⟨j, rfl⟩ := he_mem
      by_cases hj0 : j.1 = 0
      · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        rw [hj_eq] at heE
        exact hfirstm hm1 heE
      · have hwm_j : wm j.castSucc ∈ edgeSetVerts E :=
          mem_edgeSetVerts_iff.mpr ⟨_, heE, Sym2.mem_mk_left _ _⟩
        exact hm_min j.1 (by omega) j.2 hwm_j
    by_cases hend_eq : wm (Fin.last m) = wm 0
    · let q_cyc : G.Walk (wm 0) (wm 0) := q.copy rfl hend_eq
      have hq_cyc_len : q_cyc.length = m := by simp [q_cyc, hq_len]
      have hq_cyc_path : q_cyc.IsPath := (Walk.isPath_copy _ _ _).mpr hq_path
      have hq_cyc : q_cyc.IsCycle := by
        cases hcyc_eq : q_cyc with
        | nil =>
          rw [hcyc_eq] at hq_cyc_len
          simp at hq_cyc_len; omega
        | @cons _ z _ hadj0 q' =>
          rw [hcyc_eq] at hq_cyc_path
          have hnodup := hq_cyc_path.edges_nodup
          rw [Walk.cons_isPath_iff] at hq_cyc_path
          rw [Walk.edges_cons, List.nodup_cons] at hnodup
          exact (Walk.cons_isCycle_iff _ _).mpr ⟨hq_cyc_path.1, hnodup.1⟩
      have hq_cyc_ne : q_cyc.edges.toFinset ≠ E := by
        intro heq
        cases hcyc_eq : q_cyc with
        | nil =>
          rw [hcyc_eq] at hq_cyc_len
          simp at hq_cyc_len; omega
        | @cons _ z _ hadj0 q' =>
          have hmem_e : s(wm 0, z) ∈ q_cyc.edges := by simp [hcyc_eq]
          have hmem_fin : s(wm 0, z) ∈ q_cyc.edges.toFinset := List.mem_toFinset.mpr hmem_e
          rw [heq] at hmem_fin
          dsimp only [q_cyc] at hmem_e
          rw [Walk.edges_copy] at hmem_e
          exact hq_edges_disj s(wm 0, z) hmem_e hmem_fin
      exact hq_cyc_ne (hno_other_cyc q_cyc hq_cyc (by simp [q_cyc, hq_len]; omega)
        (wm 0) hw₀ (by simp))
    · obtain ⟨r, hr_path, hr_edges, hr_supp⟩ :=
        exists_path_in_cycle_edges hcyc hwm_edge hw₀ hend_eq
      let γ := q.append r
      have hγ_cyc : γ.IsCycle := append_isCycle_of_isPath hq_path (by omega) hr_path
        (List.disjoint_left.mpr fun e heq her ↦ hq_edges_disj e heq (hr_edges e her))
        (fun x hxq hxr ↦ hq_supp_E x (List.mem_toFinset.mpr hxq) (hr_supp x hxr))
      have hγ_ne_E : γ.edges.toFinset ≠ E := by
        intro heq
        have hq_edges_ne : q.edges ≠ [] := by
          intro h
          have := congrArg List.length h
          simp [hq_len] at this; omega
        let e₀ := q.edges.head hq_edges_ne
        have he₀_q : e₀ ∈ q.edges := List.head_mem hq_edges_ne
        have he₀_γ : e₀ ∈ γ.edges.toFinset :=
          List.mem_toFinset.mpr (Walk.edges_append q r ▸ List.mem_append_left _ he₀_q)
        rw [heq] at he₀_γ
        exact hq_edges_disj e₀ he₀_q he₀_γ
      let U := cyc.support.toFinset ∪ q.support.toFinset
      have hwm₀_cyc : wm 0 ∈ cyc.support.toFinset := by
        rwa [← edgeSetVerts_edges_toFinset_eq_support hcyc]
      have hU_conn : (G.induce (U : Set V)).Connected :=
        connected_induce_union_walk (connected_induce_cycle cyc) hwm₀_cyc q
      have hγ_sub_U : γ.support.toFinset ⊆ U := by
        intro x hx
        rw [List.mem_toFinset, Walk.mem_support_append_iff] at hx
        rcases hx with hxq | hxr
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hxq)
        · have hxE := hr_supp x hxr
          rw [edgeSetVerts_edges_toFinset_eq_support hcyc] at hxE
          exact Finset.mem_union_left _ hxE
      have hexcess : (U.card : ℝ) + 1 ≤ (inducedEdgeCount G U : ℝ) := by
        exact_mod_cast card_add_one_le_inducedEdgeCount_of_two_cycles hU_conn hcyc hγ_cyc
          Finset.subset_union_left hγ_sub_U (Ne.symm hγ_ne_E)
      have hcard_cyc : cyc.support.toFinset.card = cyc.length := by
        rw [← edgeSetVerts_edges_toFinset_eq_support hcyc]
        have h := card_edgeSetVerts_eq_card_of_isCycle hcyc
        omega
      have hU_sub : U ⊆ cyc.support.toFinset ∪ (q.support.toFinset \ {wm 0}) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxc | hxq
        · exact Finset.mem_union_left _ hxc
        · by_cases hx0 : x = wm 0
          · subst hx0; exact Finset.mem_union_left _ hwm₀_cyc
          · exact Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨hxq, Finset.mem_singleton.not.mpr hx0⟩)
      have hU_card : U.card ≤ L + R₂ := by
        calc U.card
            ≤ (cyc.support.toFinset ∪ (q.support.toFinset \ {wm 0})).card :=
                Finset.card_le_card hU_sub
          _ ≤ cyc.support.toFinset.card + (q.support.toFinset \ {wm 0}).card :=
                Finset.card_union_le _ _
          _ ≤ cyc.length + q.length := by
                have := card_support_toFinset_sdiff_singleton_le q
                omega
          _ ≤ L + R₂ := by omega
      have hU_real : (U.card : ℝ) ≤ 3 / (4 * c) := by
        have h1 : (U.card : ℝ) ≤ (L : ℝ) + (R₂ : ℝ) := by exact_mod_cast hU_card
        have hinv_pos : (0 : ℝ) < 1 / c := one_div_pos.mpr hc0
        linarith [show 1 / (4 * c) = (1 / 4) * (1 / c) by ring,
          show 1 / (8 * c) = (1 / 8) * (1 / c) by ring,
          show 3 / (4 * c) = (3 / 4) * (1 / c) by ring]
      exact not_card_add_one_le_inducedEdgeCount_of_le_three_div hc0 hsp hlog hU_real hexcess
  refine ⟨hnoreturn, ?_⟩
  let p := radialSeqToWalk w hadj
  have hp_len : p.length = k := radialSeqToWalk_length w hadj
  refine walk_isPath_of_no_backtrack_of_support_no_cycle_le (r := R₂) p ?_ p (by omega)
    (Finset.Subset.refl _) ?_
  · intro u γ hγ hγsupp
    by_contra hle
    push Not at hle
    have hγ_ne_E : γ.edges.toFinset ≠ E := by
      intro heq
      have hcard3 : 3 ≤ (γ.support.toFinset ∩ edgeSetVerts E).card := by
        have hsub : γ.support.toFinset ⊆ γ.support.toFinset ∩ edgeSetVerts E := by
          intro x hx
          refine Finset.mem_inter.mpr ⟨hx, ?_⟩
          rw [← heq, edgeSetVerts_edges_toFinset_eq_support hγ]
          exact hx
        have hcardγ : γ.support.toFinset.card = γ.length := by
          rw [← edgeSetVerts_edges_toFinset_eq_support hγ]
          have h := card_edgeSetVerts_eq_card_of_isCycle hγ
          omega
        have := hγ.three_le_length
        calc 3 ≤ γ.support.toFinset.card := by omega
          _ ≤ (γ.support.toFinset ∩ edgeSetVerts E).card := Finset.card_le_card hsub
      have hsub1 : γ.support.toFinset ∩ edgeSetVerts E ⊆ {w 0} := by
        intro x hx
        obtain ⟨hxγ, hxE⟩ := Finset.mem_inter.mp hx
        have hxp : x ∈ p.support := List.mem_toFinset.mp (hγsupp hxγ)
        obtain ⟨j, rfl, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hxp
        rw [hp_len] at hj_le
        rw [radialSeqToWalk_getVert w hadj j hj_le] at hxE ⊢
        simp only [Finset.mem_singleton]
        by_cases hj0 : j = 0
        · subst hj0; rfl
        · exact absurd hxE (hnoreturn j ⟨by omega, hj_le⟩)
      have hcard_le1 : (γ.support.toFinset ∩ edgeSetVerts E).card ≤ 1 :=
        (Finset.card_le_card hsub1).trans (by simp)
      omega
    have hu_p : u ∈ p.support :=
      List.mem_toFinset.mp (hγsupp (List.mem_toFinset.mpr γ.start_mem_support))
    have hdist_u : G.edist (w 0) u ≤ R₂ := by
      calc G.edist (w 0) u ≤ ((p.takeUntil u hu_p).length : ℕ∞) := (p.takeUntil u hu_p).edist_le
        _ ≤ (p.length : ℕ∞) := Nat.cast_le.mpr (p.length_takeUntil_le_length hu_p)
        _ ≤ (R₂ : ℕ∞) := Nat.cast_le.mpr (by omega)
    exact hγ_ne_E (hno_other_cyc γ hγ (by omega) (w 0) hw₀ hdist_u)
  · intro j hj
    rw [hp_len] at hj
    rw [radialSeqToWalk_getVert w hadj j (by omega),
      radialSeqToWalk_getVert w hadj (j + 2) (by omega)]
    exact hnb j hj

private lemma radialWalkUpTo_end_injOn [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
    {c C : ℝ} (hc0 : 0 < c)
    (hsp : HasLocalEdgeSparsity G c C)
    (hlog : 3 / (4 * c) ≤ (Real.log (Fintype.card V)) ^ C)
    {v₀ : V} {cyc : G.Walk v₀ v₀} (hcyc : cyc.IsCycle)
    (hcyclen : cyc.length ≤ ⌊1 / (4 * c)⌋₊) :
    Set.InjOn (fun x : Σ k : Fin (⌊1 / (8 * c)⌋₊ + 1), Fin (k.1 + 1) → V ↦
      x.2 (Fin.last x.1.1)) (radialWalkUpTo G cyc.edges.toFinset ⌊1 / (8 * c)⌋₊) := by
  classical
  set L : ℕ := ⌊1 / (4 * c)⌋₊
  set R₂ : ℕ := ⌊1 / (8 * c)⌋₊
  set E : Finset (Sym2 V) := cyc.edges.toFinset
  have hE_mem : E ∈ shortCycleEdgeSets G L :=
    mem_shortCycleEdgeSets_iff.mpr ⟨v₀, cyc, hcyc, hcyclen, rfl⟩
  have h2R₂ : 2 * R₂ ≤ L := two_mul_floor_eight_le_floor_four hc0
  have hL_real : (L : ℝ) ≤ 1 / (4 * c) := Nat.floor_le (by positivity)
  have hR₂_real : (R₂ : ℝ) ≤ 1 / (8 * c) := Nat.floor_le (by positivity)
  intro ⟨k₁, w₁⟩ hx₁ ⟨k₂, w₂⟩ hx₂ hend
  simp only [Finset.mem_coe, radialWalkUpTo, Finset.mem_sigma, Finset.mem_univ, true_and] at hx₁ hx₂
  dsimp only at hend
  have hk₁ : k₁.1 ≤ R₂ := Nat.lt_succ_iff.mp k₁.2
  have hk₂ : k₂.1 ≤ R₂ := Nat.lt_succ_iff.mp k₂.2
  obtain ⟨hw₁₀, hadj₁, _, hfirst₁⟩ := radialSeq_spec hx₁
  obtain ⟨hw₂₀, hadj₂, _, hfirst₂⟩ := radialSeq_spec hx₂
  obtain ⟨hnoret₁, hpath₁⟩ := radialSeq_notMem_and_isPath hc0 hsp hlog hcyc hcyclen hk₁ hx₁
  obtain ⟨hnoret₂, hpath₂⟩ := radialSeq_notMem_and_isPath hc0 hsp hlog hcyc hcyclen hk₂ hx₂
  let p₁ : G.Walk (w₁ 0) (w₁ (Fin.last k₁.1)) := radialSeqToWalk w₁ hadj₁
  let p₂ : G.Walk (w₂ 0) (w₁ (Fin.last k₁.1)) :=
    (radialSeqToWalk w₂ hadj₂).copy rfl hend.symm
  have hp₁_len : p₁.length = k₁.1 := radialSeqToWalk_length w₁ hadj₁
  have hp₂_len : p₂.length = k₂.1 := by simp [p₂, radialSeqToWalk_length]
  have hp₂_path : p₂.IsPath := (Walk.isPath_copy _ _ _).mpr hpath₂
  have hp₂_noret : ∀ x ∈ p₂.support, x ∈ edgeSetVerts E → x = w₂ 0 := by
    intro x hx hxE
    dsimp only [p₂] at hx
    rw [Walk.support_copy] at hx
    obtain ⟨j, rfl, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    rw [radialSeqToWalk_length] at hj_le
    rw [radialSeqToWalk_getVert w₂ hadj₂ j hj_le] at hxE ⊢
    by_cases hj0 : j = 0
    · subst hj0; rfl
    · exact absurd hxE (hnoret₂ j ⟨by omega, hj_le⟩)
  have hp₁_noret : ∀ x ∈ p₁.support, x ∈ edgeSetVerts E → x = w₁ 0 := by
    intro x hx hxE
    obtain ⟨j, rfl, hj_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    rw [hp₁_len] at hj_le
    rw [radialSeqToWalk_getVert w₁ hadj₁ j hj_le] at hxE ⊢
    by_cases hj0 : j = 0
    · subst hj0; rfl
    · exact absurd hxE (hnoret₁ j ⟨by omega, hj_le⟩)
  have hwalk_inj : ∀ {k₁ k₂ : ℕ} {w₁ : Fin (k₁ + 1) → V} {w₂ : Fin (k₂ + 1) → V}
      {hadj₁ : ∀ i : Fin k₁, G.Adj (w₁ i.castSucc) (w₁ i.succ)}
      {hadj₂ : ∀ i : Fin k₂, G.Adj (w₂ i.castSucc) (w₂ i.succ)}
      (hs : w₁ 0 = w₂ 0) (he : w₁ (Fin.last k₁) = w₂ (Fin.last k₂)),
      (radialSeqToWalk w₁ hadj₁).copy hs he = radialSeqToWalk w₂ hadj₂ →
      (⟨k₁, w₁⟩ : Σ k : ℕ, Fin (k + 1) → V) = ⟨k₂, w₂⟩ := by
    intro k₁ k₂ w₁ w₂ hadj₁ hadj₂ hs he hwalk
    have hlen : k₁ = k₂ := by
      have h1 := congrArg Walk.length hwalk
      simpa only [Walk.length_copy, radialSeqToWalk_length] using h1
    subst hlen
    have hw_eq : w₁ = w₂ := by
      funext i
      have h1 := congrArg (fun p : G.Walk (w₂ 0) (w₂ (Fin.last k₁)) ↦ p.getVert i.1) hwalk
      rw [Walk.getVert_copy, radialSeqToWalk_getVert w₁ hadj₁ i.1 (Nat.lt_succ_iff.mp i.2),
        radialSeqToWalk_getVert w₂ hadj₂ i.1 (Nat.lt_succ_iff.mp i.2)] at h1
      exact h1
    subst hw_eq
    rfl
  have hwalk_edges_notE : ∀ {k : ℕ} {w : Fin (k + 1) → V}
      (hw : w ∈ radialSeq G E k)
      (hnoret : ∀ i : ℕ, (hi : 1 ≤ i ∧ i ≤ k) → w ⟨i, by omega⟩ ∉ edgeSetVerts E)
      (e : Sym2 V), e ∈ (radialSeqToWalk w (radialSeq_spec hw).2.1).edges → e ∉ E := by
    intro k w hw hnoret e he heE
    obtain ⟨_, hadj, _, hfirst⟩ := radialSeq_spec hw
    have hex : ∀ {n : ℕ} (w' : Fin (n + 1) → V)
        (hadj' : ∀ j : Fin n, G.Adj (w' j.castSucc) (w' j.succ))
        (e' : Sym2 V), e' ∈ (radialSeqToWalk w' hadj').edges →
          ∃ j : Fin n, s(w' j.castSucc, w' j.succ) = e' := by
      intro n
      induction n with
      | zero => intro _ _ _ h; simp [radialSeqToWalk] at h
      | succ n ihn =>
        intro w' hadj' e' he'
        change e' ∈ (Walk.cons (hadj' 0)
          (radialSeqToWalk (fun i ↦ w' i.succ) _)).edges at he'
        rw [Walk.edges_cons, List.mem_cons] at he'
        rcases he' with rfl | htail
        · exact ⟨0, rfl⟩
        · obtain ⟨j, hj⟩ := ihn _ _ e' htail
          exact ⟨j.succ, hj⟩
    obtain ⟨j, rfl⟩ := hex w hadj e he
    by_cases hj0 : j.1 = 0
    · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj_eq] at heE
      exact hfirst (by omega) heE
    · have hw_j : w j.castSucc ∈ edgeSetVerts E :=
        mem_edgeSetVerts_iff.mpr ⟨_, heE, Sym2.mem_mk_left _ _⟩
      exact hnoret j.1 ⟨by omega, by omega⟩ hw_j
  by_cases hstart : w₁ 0 = w₂ 0
  · let p₂' : G.Walk (w₁ 0) (w₁ (Fin.last k₁.1)) := p₂.copy hstart.symm rfl
    have hp₂'_path : p₂'.IsPath := (Walk.isPath_copy _ _ _).mpr hp₂_path
    have hp₂'_len : p₂'.length = k₂.1 := by simp [p₂', hp₂_len]
    have hp_eq : p₁ = p₂' := by
      by_contra hne
      have hex_diff : ∃ j : ℕ, j < p₁.length ∧ j < p₂'.length ∧
          p₁.getVert j = p₂'.getVert j ∧ p₁.getVert (j + 1) ≠ p₂'.getVert (j + 1) := by
        by_contra hno
        push Not at hno
        have hagree : ∀ m : ℕ, m ≤ p₁.length → m ≤ p₂'.length → p₁.getVert m = p₂'.getVert m := by
          intro m
          induction m with
          | zero => intro _ _; simp
          | succ m ihm =>
            intro hm1 hm2
            exact hno m (by omega) (by omega) (ihm (by omega) (by omega))
        have hlen_eq : p₁.length = p₂'.length := by
          rcases lt_trichotomy p₁.length p₂'.length with hlt | heq | hgt
          · have h1 := hagree p₁.length (le_refl _) (le_of_lt hlt)
            have h1' : p₂'.getVert p₁.length = p₂'.getVert p₂'.length :=
              h1.symm.trans ((Walk.getVert_length p₁).trans (Walk.getVert_length p₂').symm)
            have hinj := hp₂'_path.getVert_injOn
              (Set.mem_ofPred.mpr (le_of_lt hlt)) (Set.mem_ofPred.mpr (le_refl _)) h1'
            omega
          · exact heq
          · have h1 := hagree p₂'.length (le_of_lt hgt) (le_refl _)
            have h1' : p₁.getVert p₂'.length = p₁.getVert p₁.length :=
              h1.trans ((Walk.getVert_length p₂').trans (Walk.getVert_length p₁).symm)
            have hinj := hpath₁.getVert_injOn
              (Set.mem_ofPred.mpr (le_of_lt hgt)) (Set.mem_ofPred.mpr (le_refl _)) h1'
            exact absurd hinj (ne_of_lt hgt)
        apply hne
        exact Walk.ext_getVert_le_length hlen_eq fun i hi ↦ hagree i hi (hlen_eq ▸ hi)
      obtain ⟨a, ha1, ha2, hget_a, hget_a1⟩ := hex_diff
      let q₁ := p₁.drop a
      let q₂ := (p₂'.drop a).copy hget_a.symm rfl
      have hq₁_path : q₁.IsPath := hpath₁.drop a
      have hq₂_path : q₂.IsPath := (Walk.isPath_copy _ _ _).mpr (hp₂'_path.drop a)
      have hq₁_def : q₁.length = p₁.length - a := Walk.drop_length p₁ a
      have hq₁_len : q₁.length ≤ R₂ := by
        have h1 : q₁.length = p₁.length - a := hq₁_def
        have h2 : p₁.length ≤ R₂ := hp₁_len.le.trans hk₁
        omega
      have hq₂_len : q₂.length ≤ R₂ := by
        simp only [q₂, p₂', Walk.length_copy, Walk.drop_length, hp₂_len]; omega
      have hq₁_pos : 1 ≤ q₁.length := by
        dsimp only [q₁]
        rw [Walk.drop_length]
        omega
      have hq₁₂_1 : q₁.getVert 1 ≠ q₂.getVert 1 := by
        dsimp only [q₁, q₂]
        rw [Walk.getVert_copy, Walk.drop_getVert, Walk.drop_getVert]
        exact hget_a1
      let S : Finset ℕ := (Finset.Icc 1 q₁.length).filter fun b ↦ q₁.getVert b ∈ q₂.support
      have hS_ne : S.Nonempty := ⟨q₁.length, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hq₁_pos, le_refl _⟩, by
          rw [Walk.getVert_length]
          exact q₂.end_mem_support⟩⟩
      let b := S.min' hS_ne
      have hb_mem := Finset.mem_filter.mp (S.min'_mem hS_ne)
      obtain ⟨hb1, hbq₁⟩ := Finset.mem_Icc.mp hb_mem.1
      have hbq₁' : b ≤ q₁.length := hbq₁
      have hb_q₂ : q₁.getVert b ∈ q₂.support := hb_mem.2
      have hb_min : ∀ i : ℕ, 1 ≤ i → i < b → q₁.getVert i ∉ q₂.support := by
        intro i hi1 hib hi_q₂
        have hi_in : i ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hi1, by omega⟩, hi_q₂⟩
        have := S.min'_le i hi_in
        omega
      let x := p₁.getVert a
      let y := q₁.getVert b
      have hy_q₁ : y ∈ q₁.support := q₁.getVert_mem_support b
      have hxy : x ≠ y := by
        intro hxy
        have h0 : q₁.getVert 0 = q₁.getVert b := (Walk.getVert_zero q₁).trans hxy
        have hinj := hq₁_path.getVert_injOn
          (Set.mem_ofPred.mpr (Nat.zero_le _)) (Set.mem_ofPred.mpr hbq₁') h0
        omega
      let r₁ : G.Walk x y := q₁.takeUntil y hy_q₁
      let r₂ : G.Walk y x := (q₂.takeUntil y hb_q₂).reverse
      have hr₁_path : r₁.IsPath := hq₁_path.takeUntil hy_q₁
      have hr₂_path : r₂.IsPath := (hq₂_path.takeUntil hb_q₂).reverse
      have hr₁_len1 : 1 ≤ r₁.length := walk_one_le_length_of_ne r₁ hxy
      have hr₂_len1 : 1 ≤ r₂.length := walk_one_le_length_of_ne r₂ hxy.symm
      have hr₁_b : r₁.length = b := by
        have hle_b : r₁.length ≤ b := by
          by_contra hgt
          have hlt : b < r₁.length := by omega
          have heq_v : r₁.getVert b = r₁.getVert r₁.length :=
            (Walk.getVert_takeUntil hy_q₁ (le_of_lt hlt)).trans (Walk.getVert_length r₁).symm
          have hinj := hr₁_path.getVert_injOn
            (Set.mem_ofPred.mpr (le_of_lt hlt)) (Set.mem_ofPred.mpr (le_refl _)) heq_v
          omega
        have heq_v : q₁.getVert r₁.length = q₁.getVert b :=
          (Walk.getVert_takeUntil hy_q₁ (le_refl _)).symm.trans (Walk.getVert_length r₁)
        exact hq₁_path.getVert_injOn
          (Set.mem_ofPred.mpr (q₁.length_takeUntil_le_length hy_q₁))
          (Set.mem_ofPred.mpr hbq₁') heq_v
      have hr₁₂_inter : ∀ z, z ∈ r₁.support → z ∈ r₂.support → z = x ∨ z = y := by
        intro z hzr₁ hzr₂
        obtain ⟨i, rfl, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hzr₁
        have hi_q₁ : q₁.getVert i = r₁.getVert i :=
          (Walk.getVert_takeUntil hy_q₁ hi_le).symm
        rw [← hi_q₁] at hzr₂ ⊢
        by_cases hi0 : i = 0
        · subst hi0; exact Or.inl (Walk.getVert_zero q₁)
        · by_cases hib : i = b
          · subst hib; exact Or.inr rfl
          · exfalso
            rw [Walk.support_reverse, List.mem_reverse] at hzr₂
            have hzq₂ : q₁.getVert i ∈ q₂.support := by
              rw [← Walk.take_spec q₂ hb_q₂, Walk.mem_support_append_iff]
              exact Or.inl hzr₂
            exact hb_min i (by omega) (by omega) hzq₂
      have hr₁₂_edges : r₁.edges.Disjoint r₂.edges := by
        rw [List.disjoint_left]
        intro e her₁ her₂
        induction e using Sym2.ind with
        | _ u v =>
          have hu1 : u ∈ r₁.support := r₁.fst_mem_support_of_mem_edges her₁
          have hv1 : v ∈ r₁.support := r₁.snd_mem_support_of_mem_edges her₁
          have hu2 : u ∈ r₂.support := r₂.fst_mem_support_of_mem_edges her₂
          have hv2 : v ∈ r₂.support := r₂.snd_mem_support_of_mem_edges her₂
          have huv : u ≠ v := G.ne_of_adj (r₁.adj_of_mem_edges her₁)
          rcases hr₁₂_inter u hu1 hu2 with hux | huy <;>
            rcases hr₁₂_inter v hv1 hv2 with hvx | hvy
          · exact huv (hux.trans hvx.symm)
          · subst hux; subst hvy
            have hr₁_1 : r₁.length = 1 := hr₁_path.length_eq_one_of_mem_edges her₁
            have hr₂_1 : r₂.length = 1 :=
              hr₂_path.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ her₂)
            have hq₁_v : q₁.getVert 1 = y := by
              rw [← Walk.getVert_takeUntil hy_q₁ (by omega : 1 ≤ r₁.length)]
              have hget1 := Walk.getVert_length r₁
              rw [hr₁_1] at hget1
              exact hget1
            have hq₂_v : q₂.getVert 1 = y := by
              have htake_len : (q₂.takeUntil y hb_q₂).length = 1 := by
                have := Walk.length_reverse (q₂.takeUntil y hb_q₂)
                dsimp only [r₂] at hr₂_1
                omega
              rw [← Walk.getVert_takeUntil hb_q₂ (by omega : 1 ≤ (q₂.takeUntil y hb_q₂).length)]
              have hget1 := Walk.getVert_length (q₂.takeUntil y hb_q₂)
              rw [htake_len] at hget1
              exact hget1
            exact hq₁₂_1 (hq₁_v.trans hq₂_v.symm)
          · subst huy; subst hvx
            have hr₁_1 : r₁.length = 1 :=
              hr₁_path.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ her₁)
            have hr₂_1 : r₂.length = 1 := hr₂_path.length_eq_one_of_mem_edges her₂
            have hq₁_y : q₁.getVert 1 = y := by
              rw [← Walk.getVert_takeUntil hy_q₁ (by omega : 1 ≤ r₁.length)]
              have hget1 := Walk.getVert_length r₁
              rw [hr₁_1] at hget1
              exact hget1
            have hq₂_y : q₂.getVert 1 = y := by
              have htake_len : (q₂.takeUntil y hb_q₂).length = 1 := by
                have := Walk.length_reverse (q₂.takeUntil y hb_q₂)
                dsimp only [r₂] at hr₂_1
                omega
              rw [← Walk.getVert_takeUntil hb_q₂ (by omega : 1 ≤ (q₂.takeUntil y hb_q₂).length)]
              have hget1 := Walk.getVert_length (q₂.takeUntil y hb_q₂)
              rw [htake_len] at hget1
              exact hget1
            exact hq₁₂_1 (hq₁_y.trans hq₂_y.symm)
          · exact huv (huy.trans hvy.symm)
      let γ := r₁.append r₂
      have hγ_cyc : γ.IsCycle :=
        append_isCycle_of_isPath hr₁_path hr₁_len1 hr₂_path hr₁₂_edges hr₁₂_inter
      have hγ_len : γ.length ≤ L := by
        have hr₁_le : r₁.length ≤ q₁.length := q₁.length_takeUntil_le_length hy_q₁
        have hr₂_le : r₂.length ≤ q₂.length := by
          rw [Walk.length_reverse]
          exact q₂.length_takeUntil_le_length hb_q₂
        rw [Walk.length_append]
        omega
      have hγ_mem : γ.edges.toFinset ∈ shortCycleEdgeSets G L :=
        mem_shortCycleEdgeSets_iff.mpr ⟨x, γ, hγ_cyc, hγ_len, rfl⟩
      have hγ_ne_E : γ.edges.toFinset ≠ E := by
        intro heq
        have hcard3 : 3 ≤ (γ.support.toFinset ∩ edgeSetVerts E).card := by
          have hsub : γ.support.toFinset ⊆ γ.support.toFinset ∩ edgeSetVerts E := by
            intro z hz
            refine Finset.mem_inter.mpr ⟨hz, ?_⟩
            rw [← heq, edgeSetVerts_edges_toFinset_eq_support hγ_cyc]
            exact hz
          have hcardγ : γ.support.toFinset.card = γ.length := by
            rw [← edgeSetVerts_edges_toFinset_eq_support hγ_cyc]
            have h := card_edgeSetVerts_eq_card_of_isCycle hγ_cyc
            omega
          have := hγ_cyc.three_le_length
          calc 3 ≤ γ.support.toFinset.card := by omega
            _ ≤ (γ.support.toFinset ∩ edgeSetVerts E).card := Finset.card_le_card hsub
        have hsub1 : γ.support.toFinset ∩ edgeSetVerts E ⊆ {w₁ 0} := by
          intro z hz
          obtain ⟨hzγ, hzE⟩ := Finset.mem_inter.mp hz
          rw [List.mem_toFinset, Walk.mem_support_append_iff] at hzγ
          simp only [Finset.mem_singleton]
          rcases hzγ with hzr₁ | hzr₂
          · have hzq₁ : z ∈ q₁.support := by
              rw [← Walk.take_spec q₁ hy_q₁, Walk.mem_support_append_iff]
              exact Or.inl hzr₁
            obtain ⟨i, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp hzq₁
            dsimp only [q₁] at hzE ⊢
            rw [Walk.drop_getVert] at hzE ⊢
            exact hp₁_noret (p₁.getVert (a + i)) (p₁.getVert_mem_support _) hzE
          · rw [Walk.support_reverse, List.mem_reverse] at hzr₂
            have hzq₂ : z ∈ q₂.support := by
              rw [← Walk.take_spec q₂ hb_q₂, Walk.mem_support_append_iff]
              exact Or.inl hzr₂
            dsimp only [q₂] at hzq₂
            rw [Walk.support_copy] at hzq₂
            obtain ⟨i, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp hzq₂
            rw [Walk.drop_getVert] at hzE ⊢
            have hzp₂' : p₂'.getVert (a + i) ∈ p₂.support := by
              have hmem : p₂'.getVert (a + i) ∈ p₂'.support := p₂'.getVert_mem_support _
              dsimp only [p₂'] at hmem
              rwa [Walk.support_copy] at hmem
            exact (hp₂_noret _ hzp₂' hzE).trans hstart.symm
        have hcard_le1 : (γ.support.toFinset ∩ edgeSetVerts E).card ≤ 1 :=
          (Finset.card_le_card hsub1).trans (by simp)
        omega
      have hx_p₁ : x ∈ p₁.support := p₁.getVert_mem_support a
      have hx_edge : x ∈ edgeSetVerts γ.edges.toFinset := by
        rw [edgeSetVerts_edges_toFinset_eq_support hγ_cyc]
        exact List.mem_toFinset.mpr γ.start_mem_support
      have hdist_x : G.edist (w₁ 0) x ≤ L := by
        calc G.edist (w₁ 0) x
            ≤ ((p₁.takeUntil x hx_p₁).length : ℕ∞) := (p₁.takeUntil x hx_p₁).edist_le
          _ ≤ (p₁.length : ℕ∞) := Nat.cast_le.mpr (p₁.length_takeUntil_le_length hx_p₁)
          _ ≤ (L : ℕ∞) := Nat.cast_le.mpr (by omega)
      exact two_short_cycles_edist_gt hc0 hsp hlog hE_mem hγ_mem
        (Ne.symm hγ_ne_E) hw₁₀ hx_edge hdist_x
    have hsigma := hwalk_inj hstart hend (Walk.ext_getVert_le_length
      (by simpa [p₁, p₂', p₂] using congrArg Walk.length hp_eq)
      (fun i hi ↦ by
        have h1 := congrArg (fun q : G.Walk (w₁ 0) (w₁ (Fin.last k₁.1)) ↦ q.getVert i) hp_eq
        simpa [p₁, p₂', p₂] using h1))
    have hk_eq : k₁ = k₂ := Fin.ext (congrArg Sigma.fst hsigma)
    obtain ⟨k₁_val, hk₁_lt⟩ := k₁
    obtain ⟨k₂_val, hk₂_lt⟩ := k₂
    cases hk_eq
    cases hsigma
    rfl
  · let S : Finset ℕ := (Finset.range (k₁.1 + 1)).filter fun j ↦ p₁.getVert j ∈ p₂.support
    have hS_ne : S.Nonempty := ⟨k₁.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      have hend_eq : p₁.getVert k₁.1 = w₁ (Fin.last k₁.1) := by
        calc p₁.getVert k₁.1 = p₁.getVert p₁.length := by rw [hp₁_len]
          _ = w₁ (Fin.last k₁.1) := Walk.getVert_length p₁
      rw [hend_eq]
      exact p₂.end_mem_support⟩⟩
    let j := S.min' hS_ne
    have hj_mem := Finset.mem_filter.mp (S.min'_mem hS_ne)
    have hj_le : j ≤ k₁.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem.1)
    have hj_p₂ : p₁.getVert j ∈ p₂.support := hj_mem.2
    have hj_min : ∀ i : ℕ, i < j → p₁.getVert i ∉ p₂.support := by
      intro i hij hi_p₂
      have hi_in : i ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hi_p₂⟩
      have := S.min'_le i hi_in
      omega
    let y := p₁.getVert j
    have hy_p₁ : y ∈ p₁.support := p₁.getVert_mem_support j
    have hj_pos : 1 ≤ j := by
      by_contra hj0
      have hj_eq : j = 0 := by omega
      have hy0 : y = w₁ 0 := by
        dsimp only [y, p₁]
        rw [hj_eq, radialSeqToWalk_getVert _ _ 0 (Nat.zero_le _)]
        rfl
      have hmemE : w₁ 0 ∈ p₂.support := hy0 ▸ hj_p₂
      exact hstart (hp₂_noret (w₁ 0) hmemE hw₁₀)
    have hy_ne_w₂ : y ≠ w₂ 0 := by
      intro hy2
      have hyE : y ∈ edgeSetVerts E := hy2 ▸ hw₂₀
      exact hstart ((hp₁_noret y hy_p₁ hyE).symm.trans hy2)
    let q₁ : G.Walk (w₁ 0) y := p₁.takeUntil y hy_p₁
    let q₂ : G.Walk y (w₂ 0) := (p₂.takeUntil y hj_p₂).reverse
    have hq₁_path : q₁.IsPath := hpath₁.takeUntil hy_p₁
    have hq₂_path : q₂.IsPath := (hp₂_path.takeUntil hj_p₂).reverse
    have hq₁_len1 : 1 ≤ q₁.length := by
      refine walk_one_le_length_of_ne q₁ fun heq ↦ ?_
      exact hstart (heq.trans (hp₂_noret y hj_p₂ (heq ▸ hw₁₀)))
    have hq₁_len : q₁.length ≤ R₂ := (p₁.length_takeUntil_le_length hy_p₁).trans (by omega)
    have hq₂_len : q₂.length ≤ R₂ := by
      rw [Walk.length_reverse]
      exact (p₂.length_takeUntil_le_length hj_p₂).trans (by omega)
    have hq₁₂_disj : ∀ x, x ∈ q₁.support → x ∈ q₂.support → x = y := by
      intro x hxq₁ hxq₂
      obtain ⟨i, rfl, hi_le⟩ := Walk.mem_support_iff_exists_getVert.mp hxq₁
      have hi_q₁ : p₁.getVert i = q₁.getVert i :=
        (Walk.getVert_takeUntil hy_p₁ hi_le).symm
      rw [← hi_q₁] at hxq₂ ⊢
      have hi_lt_or_eq : i < j ∨ i = j := by
        have hq₁_j : q₁.length = j := by
          have hle_j : q₁.length ≤ j := by
            by_contra hgt
            have hlt : j < q₁.length := by omega
            have heq_v : q₁.getVert j = q₁.getVert q₁.length :=
              (Walk.getVert_takeUntil hy_p₁ (le_of_lt hlt)).trans (Walk.getVert_length q₁).symm
            have hj_inj := hq₁_path.getVert_injOn
              (Set.mem_ofPred.mpr (le_of_lt hlt)) (Set.mem_ofPred.mpr (le_refl _)) heq_v
            omega
          have heq_v : p₁.getVert q₁.length = p₁.getVert j :=
            (Walk.getVert_takeUntil hy_p₁ (le_refl _)).symm.trans (Walk.getVert_length q₁)
          have hj_p₁_len : j ≤ p₁.length := by
            rw [hp₁_len]
            exact hj_le
          exact hpath₁.getVert_injOn
            (Set.mem_ofPred.mpr (p₁.length_takeUntil_le_length hy_p₁))
            (Set.mem_ofPred.mpr hj_p₁_len) heq_v
        dsimp only [j] at hj_pos
        omega
      rcases hi_lt_or_eq with hilt | rfl
      · exfalso
        rw [Walk.support_reverse, List.mem_reverse] at hxq₂
        have hxp₂ : p₁.getVert i ∈ p₂.support := by
          rw [← Walk.take_spec p₂ hj_p₂, Walk.mem_support_append_iff]
          exact Or.inl hxq₂
        exact hj_min i hilt hxp₂
      · rfl
    let q := q₁.append q₂
    have hq_path : q.IsPath := by
      rw [Walk.isPath_append]
      refine ⟨hq₁_path, hq₂_path.tail, List.disjoint_left.mpr fun x hxq₁ hxq₂ ↦ ?_⟩
      have hxy : x = y := hq₁₂_disj x hxq₁ (List.mem_of_mem_tail hxq₂)
      rw [hxy] at hxq₂
      exact not_start_mem_support_tail_of_isPath hq₂_path hxq₂
    have hq_supp_E : ∀ x ∈ q.support.toFinset, x ∈ edgeSetVerts E → x = w₁ 0 ∨ x = w₂ 0 := by
      intro x hx hxE
      rw [List.mem_toFinset, Walk.mem_support_append_iff] at hx
      rcases hx with hxq₁ | hxq₂
      · have hxp₁ : x ∈ p₁.support := by
          rw [← Walk.take_spec p₁ hy_p₁, Walk.mem_support_append_iff]
          exact Or.inl hxq₁
        exact Or.inl (hp₁_noret x hxp₁ hxE)
      · rw [Walk.support_reverse, List.mem_reverse] at hxq₂
        have hxp₂ : x ∈ p₂.support := by
          rw [← Walk.take_spec p₂ hj_p₂, Walk.mem_support_append_iff]
          exact Or.inl hxq₂
        exact Or.inr (hp₂_noret x hxp₂ hxE)
    have hq_edges_disj : ∀ e ∈ q.edges, e ∉ E := by
      intro e he
      rw [Walk.edges_append, List.mem_append] at he
      rcases he with he1 | he2
      · have hep₁ : e ∈ p₁.edges := by
          rw [← Walk.take_spec p₁ hy_p₁, Walk.edges_append, List.mem_append]
          exact Or.inl he1
        exact hwalk_edges_notE hx₁ hnoret₁ e hep₁
      · rw [Walk.edges_reverse, List.mem_reverse] at he2
        have hep₂ : e ∈ (radialSeqToWalk w₂ hadj₂).edges := by
          have hmem : e ∈ p₂.edges := by
            rw [← Walk.take_spec p₂ hj_p₂, Walk.edges_append, List.mem_append]
            exact Or.inl he2
          dsimp only [p₂] at hmem
          rwa [Walk.edges_copy] at hmem
        exact hwalk_edges_notE hx₂ hnoret₂ e hep₂
    have hw₂₀' : w₂ 0 ∈ edgeSetVerts E := hw₂₀
    have hw₁₀' : w₁ 0 ∈ edgeSetVerts E := hw₁₀
    obtain ⟨r, hr_path, hr_edges, hr_supp⟩ :=
      exists_path_in_cycle_edges hcyc hw₂₀' hw₁₀' (Ne.symm hstart)
    let γ := q.append r
    have hγ_cyc : γ.IsCycle := append_isCycle_of_isPath hq_path
      (by simp [q, Walk.length_append]; omega) hr_path
      (List.disjoint_left.mpr fun e heq her ↦ hq_edges_disj e heq (hr_edges e her))
      (fun x hxq hxr ↦ hq_supp_E x (List.mem_toFinset.mpr hxq) (hr_supp x hxr))
    have hγ_ne_E : γ.edges.toFinset ≠ E := by
      intro heq
      have hq_edges_ne : q.edges ≠ [] := by
        intro h
        have hlen0 : q.length = 0 := by rw [← Walk.length_edges, h, List.length_nil]
        dsimp only [q] at hlen0
        rw [Walk.length_append] at hlen0
        omega
      let e₀ := q.edges.head hq_edges_ne
      have he₀_q : e₀ ∈ q.edges := List.head_mem hq_edges_ne
      have he₀_γ : e₀ ∈ γ.edges.toFinset :=
        List.mem_toFinset.mpr (Walk.edges_append q r ▸ List.mem_append_left _ he₀_q)
      rw [heq] at he₀_γ
      exact hq_edges_disj e₀ he₀_q he₀_γ
    let U := cyc.support.toFinset ∪ q.support.toFinset
    have hw₁₀_cyc : w₁ 0 ∈ cyc.support.toFinset := by
      rwa [← edgeSetVerts_edges_toFinset_eq_support hcyc]
    have hU_conn : (G.induce (U : Set V)).Connected :=
      connected_induce_union_walk (connected_induce_cycle cyc) hw₁₀_cyc q
    have hγ_sub_U : γ.support.toFinset ⊆ U := by
      intro x hx
      rw [List.mem_toFinset, Walk.mem_support_append_iff] at hx
      rcases hx with hxq | hxr
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hxq)
      · have hxE := hr_supp x hxr
        rw [edgeSetVerts_edges_toFinset_eq_support hcyc] at hxE
        exact Finset.mem_union_left _ hxE
    have hexcess : (U.card : ℝ) + 1 ≤ (inducedEdgeCount G U : ℝ) := by
      exact_mod_cast card_add_one_le_inducedEdgeCount_of_two_cycles hU_conn hcyc hγ_cyc
        Finset.subset_union_left hγ_sub_U (Ne.symm hγ_ne_E)
    have hcard_cyc : cyc.support.toFinset.card = cyc.length := by
      rw [← edgeSetVerts_edges_toFinset_eq_support hcyc]
      have h := card_edgeSetVerts_eq_card_of_isCycle hcyc
      omega
    have hU_sub : U ⊆ cyc.support.toFinset ∪ (q.support.toFinset \ {w₁ 0}) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxc | hxq
      · exact Finset.mem_union_left _ hxc
      · by_cases hx0 : x = w₁ 0
        · subst hx0; exact Finset.mem_union_left _ hw₁₀_cyc
        · exact Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨hxq, Finset.mem_singleton.not.mpr hx0⟩)
    have hU_card : U.card ≤ L + 2 * R₂ := by
      calc U.card
          ≤ (cyc.support.toFinset ∪ (q.support.toFinset \ {w₁ 0})).card :=
              Finset.card_le_card hU_sub
        _ ≤ cyc.support.toFinset.card + (q.support.toFinset \ {w₁ 0}).card :=
              Finset.card_union_le _ _
        _ ≤ cyc.length + q.length := by
              have := card_support_toFinset_sdiff_singleton_le q
              omega
        _ ≤ L + 2 * R₂ := by
              have hq_len_eq : q.length = q₁.length + q₂.length := Walk.length_append q₁ q₂
              omega
    have hU_real : (U.card : ℝ) ≤ 3 / (4 * c) := by
      have h1 : (U.card : ℝ) ≤ (L : ℝ) + 2 * (R₂ : ℝ) := by exact_mod_cast hU_card
      have hinv_pos : (0 : ℝ) < 1 / c := one_div_pos.mpr hc0
      linarith [show 1 / (4 * c) = (1 / 4) * (1 / c) by ring,
        show 1 / (8 * c) = (1 / 8) * (1 / c) by ring,
        show 3 / (4 * c) = (3 / 4) * (1 / c) by ring]
    exact (not_card_add_one_le_inducedEdgeCount_of_le_three_div hc0 hsp hlog hU_real hexcess).elim

private lemma radialWalkUpTo_end_surj {G : SimpleGraph V} [G.LocallyFinite]
    (E : Finset (Sym2 V)) (r : ℕ) {u : V} (hu : u ∈ cycleBall G E r) :
    ∃ x ∈ radialWalkUpTo G E r, x.2 (Fin.last x.1.1) = u := by
  classical
  obtain ⟨v₀, hv₀, hdist⟩ := mem_cycleBall_iff.mp hu
  obtain ⟨p₀, hp₀_len⟩ := mem_metricBall_iff_exists_walk.mp (mem_metricBall_iff.mpr hdist)
  let K : Finset ℕ := (Finset.range (r + 1)).filter fun k ↦
    ∃ v ∈ edgeSetVerts E, ∃ p : G.Walk v u, p.length = k
  have hK_ne : K.Nonempty := ⟨p₀.length, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), v₀, hv₀, p₀, rfl⟩⟩
  let k := K.min' hK_ne
  have hk_mem := Finset.mem_filter.mp (K.min'_mem hK_ne)
  have hk_le : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem.1)
  obtain ⟨v, hv, p, hp_len⟩ := hk_mem.2
  have hk_min : ∀ k' : ℕ, k' < k → ∀ v' ∈ edgeSetVerts E, ∀ p' : G.Walk v' u, p'.length ≠ k' := by
    intro k' hk' v' hv' p' hp'
    have hk'_in : k' ∈ K := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), v', hv', p', hp'⟩
    have := K.min'_le k' hk'_in
    omega
  let w : Fin (k + 1) → V := fun i ↦ p.getVert i.1
  have hw_mem : w ∈ radialSeq G E k := by
    refine mem_radialSeq_of_spec ?_ ?_ ?_ ?_
    · simpa [w] using hv
    · intro i
      have hi_p : i.1 < p.length := hp_len ▸ i.2
      exact p.adj_getVert_succ hi_p
    · intro i hi heq
      let p_short := (p.take i).append ((p.drop (i + 2)).copy heq.symm rfl)
      have hlen_take : (p.take i).length = i := by
        rw [Walk.take_length]; omega
      have hlen_drop : (p.drop (i + 2)).length = k - (i + 2) := by
        rw [Walk.drop_length]; omega
      have hshort_len : p_short.length = k - 2 := by
        simp only [p_short, Walk.length_append, Walk.length_copy, hlen_take, hlen_drop]
        omega
      exact hk_min (k - 2) (by omega) v hv p_short hshort_len
    · intro hk1 heE
      have hv1 : w ⟨1, by omega⟩ ∈ edgeSetVerts E :=
        mem_edgeSetVerts_iff.mpr ⟨_, heE, Sym2.mem_mk_right _ _⟩
      let p_tail := p.drop 1
      have htail_len : p_tail.length = k - 1 := by
        rw [Walk.drop_length]; omega
      exact hk_min (k - 1) (by omega) (w ⟨1, by omega⟩) hv1 p_tail htail_len
  refine ⟨⟨⟨k, Nat.lt_succ_of_le hk_le⟩, w⟩, ?_, ?_⟩
  · simp only [radialWalkUpTo, Finset.mem_sigma, Finset.mem_univ, true_and]
    exact hw_mem
  · dsimp only [w]
    simp only [Fin.val_last]
    calc p.getVert k = p.getVert p.length := by rw [hp_len]
      _ = u := Walk.getVert_length p

private lemma card_cycleBall_mul_pow_le {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} (hd : 3 ≤ d) (hreg : G.IsRegularOfDegree d)
    {c C : ℝ} (hc0 : 0 < c)
    (hsp : HasLocalEdgeSparsity G c C)
    (hlog : 3 / (4 * c) ≤ (Real.log (Fintype.card V)) ^ C)
    {E : Finset (Sym2 V)} (hE : E ∈ shortCycleEdgeSets G ⌊1 / (4 * c)⌋₊) :
    (cycleBall G E ⌊1 / (16 * c)⌋₊).card * (d - 1) ^ ⌊1 / (16 * c)⌋₊ ≤
      (cycleBall G E ⌊1 / (8 * c)⌋₊).card := by
  classical
  set R₁ : ℕ := ⌊1 / (16 * c)⌋₊
  set R₂ : ℕ := ⌊1 / (8 * c)⌋₊
  obtain ⟨v₀, cyc, hcyc, hcyclen, rfl⟩ := mem_shortCycleEdgeSets_iff.mp hE
  have h2R₁ : 2 * R₁ ≤ R₂ := by
    apply Nat.le_floor
    have hR₁ : (R₁ : ℝ) ≤ 1 / (16 * c) := Nat.floor_le (by positivity)
    have hcast : ((2 * R₁ : ℕ) : ℝ) = 2 * (R₁ : ℝ) := by push_cast; ring
    linarith [show 2 * (1 / (16 * c)) = 1 / (8 * c) by ring]
  have h1 : (cycleBall G cyc.edges.toFinset R₁).card ≤
      (edgeSetVerts cyc.edges.toFinset).card * (d - 1) ^ R₁ := by
    have hsub : cycleBall G cyc.edges.toFinset R₁ ⊆
        (radialWalkUpTo G cyc.edges.toFinset R₁).image fun x ↦ x.2 (Fin.last x.1.1) := by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := radialWalkUpTo_end_surj cyc.edges.toFinset R₁ hu
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    calc (cycleBall G cyc.edges.toFinset R₁).card
        ≤ ((radialWalkUpTo G cyc.edges.toFinset R₁).image fun x ↦ x.2 (Fin.last x.1.1)).card :=
            Finset.card_le_card hsub
      _ ≤ (radialWalkUpTo G cyc.edges.toFinset R₁).card := Finset.card_image_le
      _ = (edgeSetVerts cyc.edges.toFinset).card * (d - 1) ^ R₁ :=
            card_radialWalkUpTo hd hreg hcyc R₁
  have h2 : (edgeSetVerts cyc.edges.toFinset).card * (d - 1) ^ R₂ ≤
      (cycleBall G cyc.edges.toFinset R₂).card := by
    have himg_sub : (radialWalkUpTo G cyc.edges.toFinset R₂).image (fun x ↦ x.2 (Fin.last x.1.1)) ⊆
        cycleBall G cyc.edges.toFinset R₂ := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨k, w⟩, hx, rfl⟩
      simp only [radialWalkUpTo, Finset.mem_sigma, Finset.mem_univ, true_and] at hx
      obtain ⟨hw₀, hadj, _, _⟩ := radialSeq_spec hx
      rw [mem_cycleBall_iff]
      refine ⟨w 0, hw₀, ?_⟩
      calc G.edist (w 0) (w (Fin.last k.1)) ≤ ((radialSeqToWalk w hadj).length : ℕ∞) :=
            (radialSeqToWalk w hadj).edist_le
        _ = (k.1 : ℕ∞) := by rw [radialSeqToWalk_length]
        _ ≤ (R₂ : ℕ∞) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.2)
    have hinj := radialWalkUpTo_end_injOn hc0 hsp hlog hcyc hcyclen
    calc (edgeSetVerts cyc.edges.toFinset).card * (d - 1) ^ R₂
        = (radialWalkUpTo G cyc.edges.toFinset R₂).card :=
            (card_radialWalkUpTo hd hreg hcyc R₂).symm
      _ = ((radialWalkUpTo G cyc.edges.toFinset R₂).image fun x ↦ x.2 (Fin.last x.1.1)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ (cycleBall G cyc.edges.toFinset R₂).card := Finset.card_le_card himg_sub
  have hpow : (d - 1) ^ R₁ * (d - 1) ^ R₁ ≤ (d - 1) ^ R₂ := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  calc (cycleBall G cyc.edges.toFinset R₁).card * (d - 1) ^ R₁
      ≤ ((edgeSetVerts cyc.edges.toFinset).card * (d - 1) ^ R₁) * (d - 1) ^ R₁ :=
          Nat.mul_le_mul_right _ h1
    _ = (edgeSetVerts cyc.edges.toFinset).card * ((d - 1) ^ R₁ * (d - 1) ^ R₁) := by ring
    _ ≤ (edgeSetVerts cyc.edges.toFinset).card * (d - 1) ^ R₂ :=
          Nat.mul_le_mul_left _ hpow
    _ ≤ (cycleBall G cyc.edges.toFinset R₂).card := h2

end RadialWalkCounting

section MainTheorems

/-- Radius-parameterized form of Lemma `\label{l: far from cycles}` in `arXiv:2408.04599`:
if `G` is a `d`-regular graph (`3 ≤ d`) on `V` satisfying local edge sparsity `(P2)` with
parameters `0 < c ≤ 1 / 16` and `3 / (4 * c) ≤ (log |V|) ^ C`, then for
`R = ⌊1 / (16 * c)⌋₊` there exists `X : Finset V` of size at least
`(1 - 1 / (d - 1) ^ R) * |V|` such that `G.induce (G.metricBall v R)` is acyclic for every
`v ∈ X`. -/
theorem exists_large_set_acyclic_metricBall_of_radius {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ} (hd : 3 ≤ d)
    {c C : ℝ} (hc0 : 0 < c) (hc16 : c ≤ 1 / 16)
    (hreg : G.IsRegularOfDegree d) (hsp : HasLocalEdgeSparsity G c C)
    (hlog : 3 / (4 * c) ≤ (Real.log (Fintype.card V)) ^ C) :
    ∃ X : Finset V,
      (1 - 1 / ((d : ℝ) - 1) ^ ⌊1 / (16 * c)⌋₊) * (Fintype.card V : ℝ) ≤ (X.card : ℝ) ∧
      ∀ v ∈ X, (G.induce (G.metricBall v ⌊1 / (16 * c)⌋₊)).IsAcyclic := by
  classical
  set L : ℕ := ⌊1 / (4 * c)⌋₊
  set R₂ : ℕ := ⌊1 / (8 * c)⌋₊
  set R₁ : ℕ := ⌊1 / (16 * c)⌋₊
  have hR₁_pos : 1 ≤ R₁ := by
    apply Nat.le_floor
    have h16c : 16 * c ≤ 1 := by linarith
    have h1 : (1 : ℝ) ≤ 1 / (16 * c) := (one_le_div (by positivity)).mpr h16c
    exact_mod_cast h1
  have h2R₂ : 2 * R₂ ≤ L := two_mul_floor_eight_le_floor_four hc0
  have h2R₁_1 : 2 * R₁ + 1 ≤ L := by
    have h4R₁ : 4 * R₁ ≤ L := four_mul_floor_sixteen_le_floor_four hc0
    omega
  let S := shortCycleEdgeSets G L
  let Bad : Finset V := S.biUnion fun E ↦ cycleBall G E R₁
  let Big : Finset V := S.biUnion fun E ↦ cycleBall G E R₂
  have hBig_card : Big.card = ∑ E ∈ S, (cycleBall G E R₂).card := by
    refine Finset.card_biUnion fun E₁ hE₁ E₂ hE₂ hne ↦ ?_
    exact disjoint_cycleBall_of_ne hc0 hsp hlog h2R₂ hE₁ hE₂ hne
  have hBad_mul : Bad.card * (d - 1) ^ R₁ ≤ Fintype.card V := by
    calc Bad.card * (d - 1) ^ R₁
        ≤ (∑ E ∈ S, (cycleBall G E R₁).card) * (d - 1) ^ R₁ :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ E ∈ S, (cycleBall G E R₁).card * (d - 1) ^ R₁ := Finset.sum_mul _ _ _
      _ ≤ ∑ E ∈ S, (cycleBall G E R₂).card :=
            Finset.sum_le_sum fun E hE ↦ card_cycleBall_mul_pow_le hd hreg hc0 hsp hlog hE
      _ = Big.card := hBig_card.symm
      _ ≤ Fintype.card V := Finset.card_le_univ Big
  let X : Finset V := Finset.univ \ Bad
  refine ⟨X, ?_, ?_⟩
  · have hX_card : X.card + Bad.card = Fintype.card V := by
      rw [← Finset.card_univ]
      exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Bad)
    have hX_real : (X.card : ℝ) + (Bad.card : ℝ) = (Fintype.card V : ℝ) := by exact_mod_cast hX_card
    have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hbase_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
    have hpow_pos : (0 : ℝ) < ((d : ℝ) - 1) ^ R₁ := pow_pos hbase_pos R₁
    have hcast_sub : (((d - 1 : ℕ) : ℝ)) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hBad_real : (Bad.card : ℝ) * ((d : ℝ) - 1) ^ R₁ ≤ (Fintype.card V : ℝ) := by
      have h1 : ((Bad.card * (d - 1) ^ R₁ : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast hBad_mul
      push_cast at h1
      rwa [hcast_sub] at h1
    have hBad_div : (Bad.card : ℝ) ≤ (Fintype.card V : ℝ) / ((d : ℝ) - 1) ^ R₁ :=
      (le_div_iff₀ hpow_pos).mpr hBad_real
    have hrhs : (1 - 1 / ((d : ℝ) - 1) ^ R₁) * (Fintype.card V : ℝ) =
        (Fintype.card V : ℝ) - (Fintype.card V : ℝ) / ((d : ℝ) - 1) ^ R₁ := by ring
    linarith
  · intro v hv
    have hv_not_bad : v ∉ Bad := (Finset.mem_sdiff.mp hv).2
    by_contra hnot
    obtain ⟨w, cyc, hw_metric, hcyc, hcyclen⟩ :=
      exists_isCycle_length_le_of_not_isAcyclic_metricBall G v R₁ hnot
    have hE_mem : cyc.edges.toFinset ∈ S :=
      mem_shortCycleEdgeSets_iff.mpr ⟨w, cyc, hcyc, by omega, rfl⟩
    have hv_ball : v ∈ cycleBall G cyc.edges.toFinset R₁ := by
      rw [mem_cycleBall_iff]
      have hw_edge : w ∈ edgeSetVerts cyc.edges.toFinset := by
        rw [edgeSetVerts_edges_toFinset_eq_support hcyc]
        exact List.mem_toFinset.mpr cyc.start_mem_support
      refine ⟨w, hw_edge, ?_⟩
      rw [G.edist_comm]
      exact mem_metricBall_iff.mp hw_metric
    exact hv_not_bad (Finset.mem_biUnion.mpr ⟨cyc.edges.toFinset, hE_mem, hv_ball⟩)

/-- **Vertices far from short cycles (`\label{l: far from cycles}` in `arXiv:2408.04599`)**:
for any `d ≥ 3` and constants `0 < c ≤ 1 / 16` and `C > 0`, every `d`-regular graph `G` on
sufficiently many vertices `n` satisfying local edge sparsity `(P2)` contains a subset `X` of at
least `(1 - 1 / (d - 1) ^ ⌊1 / (16 * c)⌋₊) * n` vertices whose closed metric balls of radius
`⌊1 / (16 * c)⌋₊` are acyclic. -/
theorem exists_large_set_acyclic_metricBall {d : ℕ} (hd : 3 ≤ d)
    {c C : ℝ} (hc0 : 0 < c) (hc16 : c ≤ 1 / 16) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite],
      N₀ ≤ Fintype.card V → G.IsRegularOfDegree d → HasLocalEdgeSparsity G c C →
      ∃ X : Finset V,
        (1 - 1 / ((d : ℝ) - 1) ^ ⌊1 / (16 * c)⌋₊) * (Fintype.card V : ℝ) ≤ (X.card : ℝ) ∧
        ∀ v ∈ X, (G.induce (G.metricBall v ⌊1 / (16 * c)⌋₊)).IsAcyclic := by
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ C)
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hC).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp hlim (3 / (4 * c)))
  exact ⟨N₀, fun {V} _ G _ hn hreg hsp ↦
    exists_large_set_acyclic_metricBall_of_radius G hd hc0 hc16 hreg hsp
      (hN₀ (Fintype.card V) hn)⟩

end MainTheorems

end Papers.arxiv_2408_04599
