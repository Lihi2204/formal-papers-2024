module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Brezovnik, Matthias Dehmer, Niko
   Tratnik, Petra Žigert Pleteršek, "On the Wiener-like root-indices of graphs",
   arXiv:2411.05513v1, https://arxiv.org/abs/2411.05513v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2411_05513.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Polynomials for Complete, Cycle, and Star Graphs

Formalizes Section 3 (Propositions 1–4) of Brezovnik, Dehmer, Tratnik, and Žigert Pleteršek,
*On the Wiener-like root-indices of graphs* (`arXiv:2411.05513`), establishing explicit formulas
for the Hosoya, edge-Hosoya, Schultz, and Gutman polynomials of the complete graph $K_n$, the
cycle graph $C_n$, and the star graph $S_n$.

## Main declarations

* `hosoyaPoly_completeGraph`, `schultzPoly_completeGraph`, `gutmanPoly_completeGraph`:
  explicit polynomials $H(K_n, x)$, $Sc(K_n, x)$, $Gut(K_n, x)$ for $n \ge 1$.
* `diam_lineGraph_completeGraph`, `edgeHosoyaPoly_completeGraph`: diameter of $L(K_n)$ for
  $n \ge 4$ and explicit edge-Hosoya polynomial $H_e(K_n, x)$ for $n \ge 1$.
* `lineGraphCycleGraphIso`, `edgeHosoyaPoly_cycleGraph_eq`, `schultzPoly_cycleGraph_eq`,
  `gutmanPoly_cycleGraph_eq`, `hosoyaPoly_cycleGraph_even`, `hosoyaPoly_cycleGraph_odd`:
  line-graph self-isomorphism and explicit polynomials of $C_n$ for $n \ge 3$.
* `lineGraphStarGraphIso`, `hosoyaPoly_starGraph`, `schultzPoly_starGraph`,
  `gutmanPoly_starGraph`, `edgeHosoyaPoly_starGraph`: line-graph isomorphism $L(S_n) \cong K_n$
  and explicit polynomials of $S_n$ for $n \ge 1$.
-/

public section

namespace Papers.arxiv_2411_05513

open SimpleGraph Polynomial

/-! ### Shared arithmetic and polynomial cancellation helpers -/

private lemma poly_eq_of_two_mul_eq {P Q : Polynomial ℝ} (h : 2 * P = 2 * Q) : P = Q := by
  ext k
  have hk := congrArg (fun R : Polynomial ℝ ↦ R.coeff k) h
  rw [two_mul, two_mul, coeff_add, coeff_add] at hk
  linarith

private lemma two_mul_smul_poly (a : ℝ) (P : Polynomial ℝ) :
    (2 : Polynomial ℝ) * (a • P) = (2 * a) • P := by
  rw [two_mul, ← add_smul, ← two_mul]

private lemma cast_mul_pred_div_two {n : ℕ} (hn : 1 ≤ n) :
    ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hdvd : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]; ring
  rw [Nat.cast_div hdvd (by norm_num : (2 : ℝ) ≠ 0), Nat.cast_mul, Nat.cast_sub hn]
  simp

private lemma dist_eq_one_of_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (h : G.Adj u v) : G.dist u v = 1 :=
  G.dist_eq_one_iff_adj.mpr h

private lemma dist_eq_two_of_not_adj {V : Type*} {G : SimpleGraph V} {u v w : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (h1 : G.Adj u w) (h2 : G.Adj w v) :
    G.dist u v = 2 := by
  have hle : G.dist u v ≤ 2 := by
    have hp : (Walk.cons h1 (Walk.cons h2 Walk.nil)).length = 2 := rfl
    exact (G.dist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))).trans_eq hp
  have h0 : G.dist u v ≠ 0 := by
    intro h0
    have hr : G.Reachable u v := ⟨Walk.cons h1 (Walk.cons h2 Walk.nil)⟩
    exact hne (hr.dist_eq_zero_iff.mp h0)
  have h1' : G.dist u v ≠ 1 := by
    intro h1'
    exact hnadj (G.dist_eq_one_iff_adj.mp h1')
  omega

private lemma sum_off_diag_const {V : Type*} [Fintype V] [DecidableEq V] (c : Polynomial ℝ) :
    (∑ a : V, ∑ b : V, if a ≠ b then c else 0) =
      ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) • c := by
  have hrow : ∀ a : V, (∑ b : V, if a ≠ b then c else 0) = (Fintype.card V - 1) • c := by
    intro a
    rw [← Finset.sum_filter, Finset.sum_const]
    have hset : (Finset.univ.filter fun b : V ↦ a ≠ b) = Finset.univ.erase a := by
      ext b; simp [ne_comm]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
  rw [Finset.sum_congr rfl fun a _ ↦ hrow a, Finset.sum_const, Finset.card_univ, smul_smul,
    Nat.cast_smul_eq_nsmul]

/-! ### Complete graph $K_n$ (Propositions 1 and 2) -/

private lemma degree_completeGraph {n : ℕ} [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj]
    (a : Fin n) : (⊤ : SimpleGraph (Fin n)).degree a = n - 1 := by
  rw [SimpleGraph.degree]
  have hfin : (⊤ : SimpleGraph (Fin n)).neighborFinset a = Finset.univ.erase a := by
    ext b; simp [SimpleGraph.mem_neighborFinset, eq_comm]
  rw [hfin, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

/-- Explicit Hosoya polynomial of the complete graph $K_n$ for $n \ge 1$. -/
theorem hosoyaPoly_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    hosoyaPoly (⊤ : SimpleGraph (Fin n)) =
      ((n : ℝ) * ((n : ℝ) - 1) / 2) • Polynomial.X := by
  rw [hosoyaPoly_def]
  have hconst : ∀ p ∈ unorderedDistinctPairs (Fin n),
      (Polynomial.X : Polynomial ℝ) ^
        (Sym2.lift ⟨(⊤ : SimpleGraph (Fin n)).dist,
          fun _ _ ↦ (⊤ : SimpleGraph (Fin n)).dist_comm⟩ p) =
      Polynomial.X := by
    intro p hp
    rw [mem_unorderedDistinctPairs] at hp
    induction p using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hp
      simp [dist_eq_one_of_adj (show (⊤ : SimpleGraph (Fin n)).Adj a b from hp)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_unorderedDistinctPairs,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, cast_mul_pred_div_two hn]

/-- Explicit Schultz polynomial of the complete graph $K_n$ for $n \ge 1$. -/
theorem schultzPoly_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    schultzPoly (⊤ : SimpleGraph (Fin n)) =
      ((n : ℝ) * ((n : ℝ) - 1) ^ 2) • Polynomial.X := by
  rw [schultzPoly_def]
  dsimp only
  trans (∑ _ ∈ unorderedDistinctPairs (Fin n), (2 * ((n : ℝ) - 1)) • (Polynomial.X : Polynomial ℝ))
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [mem_unorderedDistinctPairs] at hp
    induction p using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hp
      simp only [Sym2.lift_mk,
        dist_eq_one_of_adj (show (⊤ : SimpleGraph (Fin n)).Adj a b from hp), pow_one]
      rw [@degree_completeGraph n (Classical.decRel _) a,
        @degree_completeGraph n (Classical.decRel _) b]
      congr 1
      rw [Nat.cast_add, Nat.cast_sub hn]
      simp; ring
  · rw [Finset.sum_const, card_unorderedDistinctPairs, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, cast_mul_pred_div_two hn]
    congr 1
    ring

/-- Explicit Gutman polynomial of the complete graph $K_n$ for $n \ge 1$. -/
theorem gutmanPoly_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    gutmanPoly (⊤ : SimpleGraph (Fin n)) =
      ((n : ℝ) * ((n : ℝ) - 1) ^ 3 / 2) • Polynomial.X := by
  rw [gutmanPoly_def]
  dsimp only
  trans (∑ _ ∈ unorderedDistinctPairs (Fin n), (((n : ℝ) - 1) ^ 2) • (Polynomial.X : Polynomial ℝ))
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [mem_unorderedDistinctPairs] at hp
    induction p using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hp
      simp only [Sym2.lift_mk,
        dist_eq_one_of_adj (show (⊤ : SimpleGraph (Fin n)).Adj a b from hp), pow_one]
      rw [@degree_completeGraph n (Classical.decRel _) a,
        @degree_completeGraph n (Classical.decRel _) b]
      congr 1
      rw [Nat.cast_mul, Nat.cast_sub hn]
      simp; ring
  · rw [Finset.sum_const, card_unorderedDistinctPairs, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, cast_mul_pred_div_two hn]
    congr 1
    ring

private lemma lineGraph_completeGraph_dist_eq_two {n : ℕ}
    {e₁ e₂ : (⊤ : SimpleGraph (Fin n)).edgeSet} (hne : e₁ ≠ e₂)
    (hnadj : ¬ (⊤ : SimpleGraph (Fin n)).lineGraph.Adj e₁ e₂) :
    (⊤ : SimpleGraph (Fin n)).lineGraph.dist e₁ e₂ = 2 := by
  rcases e₁ with ⟨p₁, hp₁⟩
  rcases e₂ with ⟨p₂, hp₂⟩
  induction p₁ using Sym2.ind with
  | _ a b =>
    induction p₂ using Sym2.ind with
    | _ u v =>
      have hdisj : ∀ w : Fin n, ¬ (w ∈ s(a, b) ∧ w ∈ s(u, v)) := by
        intro w ⟨h1, h2⟩
        exact hnadj (lineGraph_adj_iff_exists.mpr ⟨hne, w, h1, h2⟩)
      have hbu : b ≠ u := by
        intro h; subst h
        exact hdisj b ⟨Sym2.mem_mk_right a b, Sym2.mem_mk_left b v⟩
      let eMid : (⊤ : SimpleGraph (Fin n)).edgeSet := ⟨s(b, u), hbu⟩
      have hne1 : (⟨s(a, b), hp₁⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) ≠ eMid := by
        intro h
        have hu : u ∈ s(a, b) := by
          have h' : s(a, b) = s(b, u) := congrArg Subtype.val h
          rw [h']; exact Sym2.mem_mk_right b u
        exact hdisj u ⟨hu, Sym2.mem_mk_left u v⟩
      have hne2 : eMid ≠ (⟨s(u, v), hp₂⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) := by
        intro h
        have hb : b ∈ s(u, v) := by
          have h' : s(b, u) = s(u, v) := congrArg Subtype.val h
          rw [← h']; exact Sym2.mem_mk_left b u
        exact hdisj b ⟨Sym2.mem_mk_right a b, hb⟩
      have hadj1 : (⊤ : SimpleGraph (Fin n)).lineGraph.Adj ⟨s(a, b), hp₁⟩ eMid :=
        lineGraph_adj_iff_exists.mpr ⟨hne1, b, Sym2.mem_mk_right a b, Sym2.mem_mk_left b u⟩
      have hadj2 : (⊤ : SimpleGraph (Fin n)).lineGraph.Adj eMid ⟨s(u, v), hp₂⟩ :=
        lineGraph_adj_iff_exists.mpr ⟨hne2, u, Sym2.mem_mk_right b u, Sym2.mem_mk_left u v⟩
      exact dist_eq_two_of_not_adj hne hnadj hadj1 hadj2

private lemma card_edgeSet_completeGraph (n : ℕ)
    [Fintype (⊤ : SimpleGraph (Fin n)).edgeSet] :
    Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet = n * (n - 1) / 2 := by
  classical
  have heq : (⊤ : SimpleGraph (Fin n)).edgeSet ≃
      {p : Sym2 (Fin n) // p ∈ unorderedDistinctPairs (Fin n)} :=
    { toFun := fun e ↦ ⟨e.1, by
        rw [mem_unorderedDistinctPairs]
        rcases e with ⟨p, hp⟩
        induction p using Sym2.ind with
        | _ a b => simpa [Sym2.mk_isDiag_iff] using hp⟩
      invFun := fun p ↦ ⟨p.1, by
        have hp := p.2
        rw [mem_unorderedDistinctPairs] at hp
        rcases p with ⟨q, _⟩
        induction q using Sym2.ind with
        | _ a b => simpa [Sym2.mk_isDiag_iff] using hp⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_coe, card_unorderedDistinctPairs, Fintype.card_fin]

private lemma card_incident_edges_ne {n : ℕ}
    [Fintype (⊤ : SimpleGraph (Fin n)).edgeSet]
    {a b : Fin n} (hab : a ≠ b) :
    (Finset.univ.filter fun f : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
      a ∈ (f : Sym2 (Fin n)) ∧ f ≠ ⟨s(a, b), hab⟩).card = n - 2 := by
  let S : Finset (Fin n) := (Finset.univ.erase a).erase b
  have hS : S.card = n - 2 := by
    have hbmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [Finset.card_erase_of_mem hbmem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
    omega
  rw [← hS]
  symm
  refine Finset.card_bij
    (fun c (hc : c ∈ S) ↦
      (⟨s(a, c), (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1.symm⟩ :
        (⊤ : SimpleGraph (Fin n)).edgeSet)) ?_ ?_ ?_
  · intro c hc
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left a c, ?_⟩
    intro hEq
    have h' := congrArg Subtype.val hEq
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact hcb h1
    · exact hab h1
  · intro c₁ _ c₂ hc₂ hEq
    have hca₂ : c₂ ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc₂)).1
    have h' := congrArg Subtype.val hEq
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact h1
    · exact absurd h1.symm hca₂
  · rintro ⟨q, hq⟩ hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨haq, hne⟩
    induction q using Sym2.ind with
    | _ u v =>
      rw [Sym2.mem_iff] at haq
      rcases haq with rfl | rfl
      · have hvb : v ≠ b := fun h ↦ hne (by subst h; rfl)
        have hva : v ≠ a := Ne.symm hq
        exact ⟨v, Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, Finset.mem_univ v⟩⟩, rfl⟩
      · have hub : u ≠ b := fun h ↦ hne (by subst h; exact Subtype.ext Sym2.eq_swap)
        have hua : u ≠ a := hq
        exact ⟨u, Finset.mem_erase.mpr ⟨hub, Finset.mem_erase.mpr ⟨hua, Finset.mem_univ u⟩⟩,
          Subtype.ext Sym2.eq_swap⟩

private lemma lineGraph_completeGraph_degree {n : ℕ}
    [Fintype (⊤ : SimpleGraph (Fin n)).edgeSet]
    [DecidableRel (⊤ : SimpleGraph (Fin n)).lineGraph.Adj]
    (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    (⊤ : SimpleGraph (Fin n)).lineGraph.degree e = 2 * (n - 2) := by
  classical
  rcases e with ⟨p, hp⟩
  induction p using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := hp
    let e₀ : (⊤ : SimpleGraph (Fin n)).edgeSet := ⟨s(a, b), hp⟩
    let A := Finset.univ.filter fun f : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
      a ∈ (f : Sym2 (Fin n)) ∧ f ≠ e₀
    let B := Finset.univ.filter fun f : (⊤ : SimpleGraph (Fin n)).edgeSet ↦
      b ∈ (f : Sym2 (Fin n)) ∧ f ≠ e₀
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      rintro ⟨q, hq⟩ hA hB
      have ha : a ∈ q := (Finset.mem_filter.mp hA).2.1
      have hb : b ∈ q := (Finset.mem_filter.mp hB).2.1
      have hne : (⟨q, hq⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) ≠ e₀ :=
        (Finset.mem_filter.mp hA).2.2
      induction q using Sym2.ind with
      | _ u v =>
        rw [Sym2.mem_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hab rfl
        · exact hne rfl
        · exact hne (Subtype.ext Sym2.eq_swap)
        · exact hab rfl
    have hnb : (⊤ : SimpleGraph (Fin n)).lineGraph.neighborFinset e₀ = A ∪ B := by
      ext f
      simp only [SimpleGraph.mem_neighborFinset, lineGraph_adj_iff_exists, Finset.mem_union,
        A, B, Finset.mem_filter, Finset.mem_univ, true_and, e₀, Sym2.mem_iff]
      constructor
      · rintro ⟨hne, w, rfl | rfl, hwf⟩
        · exact Or.inl ⟨hwf, hne.symm⟩
        · exact Or.inr ⟨hwf, hne.symm⟩
      · rintro (⟨haf, hne⟩ | ⟨hbf, hne⟩)
        · exact ⟨hne.symm, a, Or.inl rfl, haf⟩
        · exact ⟨hne.symm, b, Or.inr rfl, hbf⟩
    have hA : A.card = n - 2 := card_incident_edges_ne hab
    have hB : B.card = n - 2 := by
      have heq : e₀ = ⟨s(b, a), hab.symm⟩ := Subtype.ext Sym2.eq_swap
      simpa only [B, heq] using card_incident_edges_ne hab.symm
    rw [SimpleGraph.degree, hnb, Finset.card_union_of_disjoint hdisj, hA, hB]
    omega

/-- For $n \ge 4$, the diameter of the line graph $L(K_n)$ equals $2$. -/
theorem diam_lineGraph_completeGraph {n : ℕ} (hn : 4 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).lineGraph.diam = 2 := by
  have hle : ∀ e₁ e₂ : (⊤ : SimpleGraph (Fin n)).edgeSet,
      (⊤ : SimpleGraph (Fin n)).lineGraph.dist e₁ e₂ ≤ 2 := by
    intro e₁ e₂
    by_cases hEq : e₁ = e₂
    · subst hEq; simp
    · by_cases hadj : (⊤ : SimpleGraph (Fin n)).lineGraph.Adj e₁ e₂
      · rw [dist_eq_one_of_adj hadj]; omega
      · rw [lineGraph_completeGraph_dist_eq_two hEq hadj]
  let e₀ : (⊤ : SimpleGraph (Fin n)).edgeSet :=
    ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
  let e₁ : (⊤ : SimpleGraph (Fin n)).edgeSet :=
    ⟨s(⟨2, by omega⟩, ⟨3, by omega⟩), by simp [Fin.ext_iff]⟩
  have hne : e₀ ≠ e₁ := by
    intro h
    have h' := congrArg Subtype.val h
    rw [Sym2.eq_iff] at h'
    rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [Fin.ext_iff] at h1
  have hnadj : ¬ (⊤ : SimpleGraph (Fin n)).lineGraph.Adj e₀ e₁ := by
    rw [lineGraph_adj_iff_exists]
    rintro ⟨_, w, hw0, hw1⟩
    simp only [e₀, e₁, Sym2.mem_iff] at hw0 hw1
    rcases hw0 with rfl | rfl <;> rcases hw1 with h | h <;> simp [Fin.ext_iff] at h
  have hd : (⊤ : SimpleGraph (Fin n)).lineGraph.dist e₀ e₁ = 2 :=
    lineGraph_completeGraph_dist_eq_two hne hnadj
  have hconn : (⊤ : SimpleGraph (Fin n)).lineGraph.Connected := by
    refine connected_lineGraph ?_ ⟨e₀.1, e₀.2⟩
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact SimpleGraph.connected_top
  refine le_antisymm ?_ ?_
  · rw [hconn.diam_eq_sSup_range_toNat_eccent]
    refine csSup_le ⟨_, Set.mem_range_self e₀⟩ ?_
    rintro d ⟨e, rfl⟩
    dsimp only
    rw [hconn.toNat_eccent_eq_sSup_range_dist]
    refine csSup_le ⟨_, Set.mem_range_self e⟩ ?_
    rintro k ⟨e', rfl⟩
    exact hle e e'
  · rw [← hd]
    exact SimpleGraph.dist_le_diam hconn.ediam_ne_top

/-- Explicit edge-Hosoya polynomial of the complete graph $K_n$ for $n \ge 1$. -/
theorem edgeHosoyaPoly_completeGraph {n : ℕ} (hn : 1 ≤ n) :
    edgeHosoyaPoly (⊤ : SimpleGraph (Fin n)) =
      (((n : ℝ) ^ 3 - 3 * (n : ℝ) ^ 2 + 2 * (n : ℝ)) / 2) • Polynomial.X +
        (((n : ℝ) ^ 4 - 6 * (n : ℝ) ^ 3 + 11 * (n : ℝ) ^ 2 - 6 * (n : ℝ)) / 8) •
          Polynomial.X ^ 2 := by
  classical
  let _ : Fintype (⊤ : SimpleGraph (Fin n)).edgeSet := Fintype.ofFinite _
  by_cases hn1 : n = 1
  · subst hn1
    have hempty : IsEmpty (⊤ : SimpleGraph (Fin 1)).edgeSet := by
      refine ⟨fun e ↦ ?_⟩
      rcases e with ⟨p, hp⟩
      induction p using Sym2.ind with
      | _ a b => exact hp (Subsingleton.elim a b)
    rw [edgeHosoyaPoly_eq_hosoyaPoly_lineGraph, hosoyaPoly_def]
    have h0 : unorderedDistinctPairs (⊤ : SimpleGraph (Fin 1)).edgeSet = ∅ := by
      ext p; exact (p.inductionOn fun a _ ↦ hempty.elim a)
    rw [h0, Finset.sum_empty]
    norm_num
  · have hn2 : 2 ≤ n := by omega
    let L := (⊤ : SimpleGraph (Fin n)).lineGraph
    let E := (⊤ : SimpleGraph (Fin n)).edgeSet
    apply poly_eq_of_two_mul_eq
    rw [edgeHosoyaPoly_eq_hosoyaPoly_lineGraph, two_mul_hosoyaPoly]
    dsimp only
    trans (∑ e₁ : E, ∑ e₂ : E,
        if e₁ ≠ e₂ then (Polynomial.X : Polynomial ℝ) ^ L.dist e₁ e₂ else 0)
    · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      split_ifs <;> rfl
    have hsplit : ∀ e₁ e₂ : E,
        (if e₁ ≠ e₂ then (Polynomial.X : Polynomial ℝ) ^ L.dist e₁ e₂ else 0) =
          (if L.Adj e₁ e₂ then (Polynomial.X : Polynomial ℝ) else 0) +
            (if e₁ ≠ e₂ ∧ ¬ L.Adj e₁ e₂ then (Polynomial.X : Polynomial ℝ) ^ 2 else 0) := by
      intro e₁ e₂
      by_cases hEq : e₁ = e₂
      · subst hEq; simp
      · by_cases hadj : L.Adj e₁ e₂
        · simp [hEq, hadj, dist_eq_one_of_adj hadj]
        · rw [lineGraph_completeGraph_dist_eq_two hEq hadj]
          simp [hEq, hadj]
    have hsum :
        (∑ e₁ : E, ∑ e₂ : E, if e₁ ≠ e₂ then (Polynomial.X : Polynomial ℝ) ^ L.dist e₁ e₂ else 0) =
          (∑ e₁ : E, ∑ e₂ : E, if L.Adj e₁ e₂ then (Polynomial.X : Polynomial ℝ) else 0) +
          (∑ e₁ : E, ∑ e₂ : E,
            if e₁ ≠ e₂ ∧ ¬ L.Adj e₁ e₂ then (Polynomial.X : Polynomial ℝ) ^ 2 else 0) := by
      simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hsum]
    have hEcard : (Fintype.card E : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [card_edgeSet_completeGraph n, cast_mul_pred_div_two hn]
    have hdeg : ∀ e₁ : E, (L.degree e₁ : ℝ) = 2 * ((n : ℝ) - 2) := by
      intro e₁
      rw [lineGraph_completeGraph_degree e₁, Nat.cast_mul, Nat.cast_sub hn2]
      norm_num
    have h1 :
        (∑ e₁ : E, ∑ e₂ : E, if L.Adj e₁ e₂ then (Polynomial.X : Polynomial ℝ) else 0) =
          ((Fintype.card E : ℝ) * (2 * ((n : ℝ) - 2))) • Polynomial.X := by
      have hrow : ∀ e₁ : E,
          (∑ e₂ : E, if L.Adj e₁ e₂ then (Polynomial.X : Polynomial ℝ) else 0) =
            (2 * ((n : ℝ) - 2)) • Polynomial.X := by
        intro e₁
        rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
        have hfilt : (Finset.univ.filter fun e₂ : E ↦ L.Adj e₁ e₂) = L.neighborFinset e₁ := by
          ext e₂; simp [SimpleGraph.mem_neighborFinset]
        rw [hfilt, ← SimpleGraph.degree, hdeg e₁]
      rw [Finset.sum_congr rfl fun e₁ _ ↦ hrow e₁, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have h2 :
        (∑ e₁ : E, ∑ e₂ : E,
          if e₁ ≠ e₂ ∧ ¬ L.Adj e₁ e₂ then (Polynomial.X : Polynomial ℝ) ^ 2 else 0) =
          ((Fintype.card E : ℝ) * ((Fintype.card E : ℝ) - 1 - 2 * ((n : ℝ) - 2))) •
            Polynomial.X ^ 2 := by
      have hrow : ∀ e₁ : E,
          (∑ e₂ : E, if e₁ ≠ e₂ ∧ ¬ L.Adj e₁ e₂ then (Polynomial.X : Polynomial ℝ) ^ 2 else 0) =
            ((Fintype.card E : ℝ) - 1 - 2 * ((n : ℝ) - 2)) • Polynomial.X ^ 2 := by
        intro e₁
        rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
        congr 1
        have hpart :
            ((Finset.univ.filter fun e₂ : E ↦ e₁ ≠ e₂ ∧ ¬ L.Adj e₁ e₂).card : ℝ) +
              (L.degree e₁ : ℝ) = (Fintype.card E : ℝ) - 1 := by
          have hdisj : Disjoint
              (Finset.univ.filter fun e₂ : E ↦ e₁ ≠ e₂ ∧ ¬ L.Adj e₁ e₂)
              (L.neighborFinset e₁) := by
            rw [Finset.disjoint_left]
            intro e₂ h1' h2'
            rw [SimpleGraph.mem_neighborFinset] at h2'
            exact (Finset.mem_filter.mp h1').2.2 h2'
          have hunion :
              (Finset.univ.filter fun e₂ : E ↦ e₁ ≠ e₂ ∧ ¬ L.Adj e₁ e₂) ∪ L.neighborFinset e₁ =
                Finset.univ.erase e₁ := by
            ext e₂
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
              SimpleGraph.mem_neighborFinset, Finset.mem_erase, ne_comm]
            constructor
            · rintro (⟨hne', _⟩ | hadj')
              · exact hne'
              · exact L.ne_of_adj hadj'
            · intro hne'
              by_cases hadj' : L.Adj e₁ e₂
              · exact Or.inr hadj'
              · exact Or.inl ⟨hne', hadj'⟩
          have hcard := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ e₁), Finset.card_univ] at hcard
          have hpos : 1 ≤ Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₁⟩
          have hcast : (((Finset.univ.filter fun e₂ : E ↦ e₁ ≠ e₂ ∧ ¬ L.Adj e₁ e₂).card +
              L.degree e₁ : ℕ) : ℝ) = ((Fintype.card E - 1 : ℕ) : ℝ) := by
            rw [SimpleGraph.degree, ← hcard]
          rw [Nat.cast_add, Nat.cast_sub hpos] at hcast
          simpa using hcast
        linarith [hdeg e₁]
      rw [Finset.sum_congr rfl fun e₁ _ ↦ hrow e₁, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [h1, h2, hEcard, mul_add, two_mul_smul_poly, two_mul_smul_poly]
    congr 1 <;> (congr 1; ring)

/-! ### Cycle graph $C_n$ (Proposition 3) -/

private lemma cycleGraph_adj_iff_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i j : Fin n) :
    (SimpleGraph.cycleGraph n).Adj i j ↔ j = i + 1 ∨ i = j + 1 := by
  have h1lt : 1 < n := by omega
  have hval1 : ∀ x : Fin n, x.val = 1 ↔ x = 1 := by
    intro x
    constructor
    · intro hx; ext; simp [hx, Nat.mod_eq_of_lt h1lt]
    · rintro rfl; simp [Nat.mod_eq_of_lt h1lt]
  rw [SimpleGraph.cycleGraph_adj', hval1, hval1]
  constructor
  · rintro (h | h)
    · exact Or.inr (eq_add_of_sub_eq' h)
    · exact Or.inl (eq_add_of_sub_eq' h)
  · rintro (rfl | rfl)
    · exact Or.inr (by abel)
    · exact Or.inl (by abel)

private lemma fin_add_two_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i + 1 + 1 ≠ i := by
  intro h
  have h11 : (1 : Fin n) + 1 = 0 :=
    add_left_cancel (show i + ((1 : Fin n) + 1) = i + 0 by simpa [add_assoc] using h)
  have hv := congrArg Fin.val h11
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.mod_eq_of_lt (by omega : 2 < n)] at hv

private lemma fin_add_one_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin n) = 0 :=
    add_left_cancel (show i + (1 : Fin n) = i + 0 by simpa using h)
  have hv := congrArg Fin.val h1
  simp [Nat.mod_eq_of_lt (by omega : 1 < n)] at hv

private noncomputable def cycleGraphToLineGraphIso {n : ℕ} (hn : 3 ≤ n) :
    SimpleGraph.cycleGraph n ≃g (SimpleGraph.cycleGraph n).lineGraph := by
  let _ : NeZero n := ⟨by omega⟩
  let f : Fin n → (SimpleGraph.cycleGraph n).edgeSet := fun i ↦
    ⟨s(i, i + 1), (cycleGraph_adj_iff_add_one hn i (i + 1)).mpr (Or.inl rfl)⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j h
      have h' := congrArg Subtype.val h
      rw [Sym2.eq_iff] at h'
      rcases h' with ⟨rfl, _⟩ | ⟨rfl, h2⟩
      · rfl
      · exact absurd h2 (fin_add_two_ne_self hn j)
    · rintro ⟨p, hp⟩
      induction p using Sym2.ind with
      | _ u v =>
        rcases (cycleGraph_adj_iff_add_one hn u v).mp hp with rfl | rfl
        · exact ⟨u, rfl⟩
        · exact ⟨v, Subtype.ext Sym2.eq_swap⟩
  refine { toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := ?_ }
  intro i j
  simp only [Equiv.ofBijective_apply, f, lineGraph_adj_iff_exists, ne_eq, Sym2.mem_iff,
    cycleGraph_adj_iff_add_one hn]
  constructor
  · rintro ⟨hne, w, rfl | rfl, h2 | h2⟩
    · exact absurd (Subtype.ext (by rw [h2])) hne
    · exact Or.inr h2
    · exact Or.inl h2.symm
    · have hij : i = j := add_right_cancel h2
      exact absurd (Subtype.ext (by rw [hij])) hne
  · rintro (rfl | rfl)
    · refine ⟨fun h ↦ ?_, i + 1, Or.inr rfl, Or.inl rfl⟩
      have h' := congrArg Subtype.val h
      rw [Sym2.eq_iff] at h'
      rcases h' with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact fin_add_one_ne_self hn i h1.symm
      · exact fin_add_two_ne_self hn i h2.symm
    · refine ⟨fun h ↦ ?_, j + 1, Or.inl rfl, Or.inr rfl⟩
      have h' := congrArg Subtype.val h
      rw [Sym2.eq_iff] at h'
      rcases h' with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact fin_add_one_ne_self hn j h1
      · exact fin_add_two_ne_self hn j h2

/-- Canonical graph isomorphism $L(C_n) \cong C_n$ for $n \ge 3$, mapping each edge
$\{i, i + 1\}$ to $i$. -/
noncomputable def lineGraphCycleGraphIso {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.cycleGraph n).lineGraph ≃g SimpleGraph.cycleGraph n :=
  (cycleGraphToLineGraphIso hn).symm

/-- The inverse of `lineGraphCycleGraphIso` sends `i` to the edge `{i, i + 1}`. -/
theorem lineGraphCycleGraphIso_symm_apply {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    ((lineGraphCycleGraphIso hn).symm i : Sym2 (Fin n)) = s(i, i + 1) := by
  rfl

/-- For the cycle graph $C_n$ ($n \ge 3$), $H_e(C_n, x) = H(C_n, x)$. -/
theorem edgeHosoyaPoly_cycleGraph_eq {n : ℕ} (hn : 3 ≤ n) :
    edgeHosoyaPoly (SimpleGraph.cycleGraph n) = hosoyaPoly (SimpleGraph.cycleGraph n) := by
  let _ : Fintype (SimpleGraph.cycleGraph n).edgeSet := Fintype.ofFinite _
  rw [edgeHosoyaPoly_eq_hosoyaPoly_lineGraph]
  exact Iso.hosoyaPoly_eq (lineGraphCycleGraphIso hn)

private lemma degree_cycleGraph {n : ℕ} (hn : 3 ≤ n)
    [DecidableRel (SimpleGraph.cycleGraph n).Adj] (i : Fin n) :
    (SimpleGraph.cycleGraph n).degree i = 2 := by
  let _ : NeZero n := ⟨by omega⟩
  rw [SimpleGraph.degree]
  have hnb : (SimpleGraph.cycleGraph n).neighborFinset i = {i + 1, i - 1} := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
      cycleGraph_adj_iff_add_one hn]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (by abel)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (by abel)
  rw [hnb, Finset.card_pair]
  intro h
  have h2 : i + 1 + 1 = i := by
    have := congrArg (· + 1) h
    simpa [sub_add_cancel] using this
  exact fin_add_two_ne_self hn i h2

/-- For the cycle graph $C_n$ ($n \ge 3$), $Sc(C_n, x) = 4 H(C_n, x)$. -/
theorem schultzPoly_cycleGraph_eq {n : ℕ} (hn : 3 ≤ n) :
    schultzPoly (SimpleGraph.cycleGraph n) = (4 : ℝ) • hosoyaPoly (SimpleGraph.cycleGraph n) := by
  rw [schultzPoly_def, hosoyaPoly_def, Finset.smul_sum]
  dsimp only
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  induction p using Sym2.ind with
  | _ a b =>
    simp only [Sym2.lift_mk]
    rw [@degree_cycleGraph n hn (Classical.decRel _) a,
      @degree_cycleGraph n hn (Classical.decRel _) b]
    norm_num

/-- For the cycle graph $C_n$ ($n \ge 3$), $Gut(C_n, x) = 4 H(C_n, x)$. -/
theorem gutmanPoly_cycleGraph_eq {n : ℕ} (hn : 3 ≤ n) :
    gutmanPoly (SimpleGraph.cycleGraph n) = (4 : ℝ) • hosoyaPoly (SimpleGraph.cycleGraph n) := by
  rw [gutmanPoly_def, hosoyaPoly_def, Finset.smul_sum]
  dsimp only
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  induction p using Sym2.ind with
  | _ a b =>
    simp only [Sym2.lift_mk]
    rw [@degree_cycleGraph n hn (Classical.decRel _) a,
      @degree_cycleGraph n hn (Classical.decRel _) b]
    norm_num

private lemma two_mul_hosoyaPoly_cycleGraph_eq_Ico {n : ℕ} (hn : 3 ≤ n) :
    2 * hosoyaPoly (SimpleGraph.cycleGraph n) =
      (n : ℝ) • ∑ k ∈ Finset.Ico 1 n, (Polynomial.X : Polynomial ℝ) ^ min k (n - k) := by
  classical
  let _ : NeZero n := ⟨by omega⟩
  rw [two_mul_hosoyaPoly]
  dsimp only
  trans (∑ a : Fin n, ∑ b : Fin n,
      if a ≠ b then (Polynomial.X : Polynomial ℝ) ^ (SimpleGraph.cycleGraph n).dist a b else 0)
  · refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    split_ifs <;> rfl
  have hrow : ∀ a : Fin n,
      (∑ b : Fin n, if a ≠ b then
          (Polynomial.X : Polynomial ℝ) ^ (SimpleGraph.cycleGraph n).dist a b else 0) =
        ∑ k ∈ Finset.Ico 1 n, (Polynomial.X : Polynomial ℝ) ^ min k (n - k) := by
    intro a
    have hshift :
        (∑ b : Fin n, if a ≠ b then
            (Polynomial.X : Polynomial ℝ) ^ (SimpleGraph.cycleGraph n).dist a b else 0) =
          ∑ d : Fin n, if d ≠ 0 then
            (Polynomial.X : Polynomial ℝ) ^ min d.val (-d).val else 0 := by
      refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun b ↦ ?_
      simp only [Equiv.subRight_apply, dist_cycleGraph, cycleDist_def, ne_eq, sub_eq_zero,
        eq_comm (a := a) (b := b), neg_sub]
    rw [hshift, ← Finset.sum_filter]
    refine Finset.sum_nbij (fun d : Fin n ↦ d.val) ?_ ?_ ?_ ?_
    · intro d hd
      have hne : d ≠ 0 := (Finset.mem_filter.mp hd).2
      have hpos : 0 < d.val := Nat.pos_of_ne_zero (fun h0 ↦ hne (Fin.ext h0))
      exact Finset.mem_Ico.mpr ⟨hpos, d.isLt⟩
    · intro d₁ _ d₂ _ h
      exact Fin.ext h
    · intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hk1, hkn⟩
      refine ⟨⟨k, hkn⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        Fin.ext_iff, Fin.val_zero]
      omega
    · intro d hd
      have hne : d ≠ 0 := (Finset.mem_filter.mp hd).2
      have hneg : (-d).val = n - d.val := by
        rw [Fin.val_neg]
        simp [hne]
      rw [hneg]
  rw [Finset.sum_congr rfl fun a _ ↦ hrow a, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]

private lemma sum_Icc_X_pow (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (Polynomial.X : Polynomial ℝ) ^ k =
      Polynomial.X * ∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℝ) ^ i := by
  rw [Finset.mul_sum]
  refine Finset.sum_nbij (fun k ↦ k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨h1, hm⟩
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ h
    have h1 := (Finset.mem_Icc.mp hk₁).1
    have h2 := (Finset.mem_Icc.mp hk₂).1
    dsimp only at h
    omega
  · intro i hi
    have him := Finset.mem_range.mp hi
    refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    dsimp only; omega
  · intro k hk
    have h1 := (Finset.mem_Icc.mp hk).1
    rw [← pow_succ']
    congr 1; omega

/-- Explicit Hosoya polynomial of the even cycle $C_n$ ($n \ge 3$, $n$ even). -/
theorem hosoyaPoly_cycleGraph_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    hosoyaPoly (SimpleGraph.cycleGraph n) =
      ((n : ℝ) • Polynomial.X) *
        ((∑ i ∈ Finset.range (n / 2 - 1), (Polynomial.X : Polynomial ℝ) ^ i) +
          (1 / 2 : ℝ) • Polynomial.X ^ (n / 2 - 1)) := by
  obtain ⟨m, rfl⟩ := heven
  have hm2 : 2 ≤ m := by omega
  have hhalf : (m + m) / 2 = m := by omega
  apply poly_eq_of_two_mul_eq
  rw [two_mul_hosoyaPoly_cycleGraph_eq_Ico hn, hhalf]
  have hIco : Finset.Ico 1 (m + m) =
      Finset.Icc 1 (m - 1) ∪ ({m} ∪ Finset.Icc (m + 1) (m + m - 1)) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]
    omega
  have hdisj1 : Disjoint (Finset.Icc 1 (m - 1)) ({m} ∪ Finset.Icc (m + 1) (m + m - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hk1 hk2
    omega
  have hdisj2 : Disjoint ({m} : Finset ℕ) (Finset.Icc (m + 1) (m + m - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_singleton, Finset.mem_Icc] at hk1 hk2
    omega
  rw [hIco, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
  have hmid : min m (m + m - m) = m := by omega
  rw [hmid]
  have hleft :
      ∑ k ∈ Finset.Icc 1 (m - 1), (Polynomial.X : Polynomial ℝ) ^ min k (m + m - k) =
        ∑ k ∈ Finset.Icc 1 (m - 1), (Polynomial.X : Polynomial ℝ) ^ k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    congr 1; omega
  have hright :
      ∑ k ∈ Finset.Icc (m + 1) (m + m - 1), (Polynomial.X : Polynomial ℝ) ^ min k (m + m - k) =
        ∑ k ∈ Finset.Icc 1 (m - 1), (Polynomial.X : Polynomial ℝ) ^ k := by
    refine Finset.sum_nbij (fun k ↦ m + m - k) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 := Finset.mem_Icc.mp hk₁
      have h2 := Finset.mem_Icc.mp hk₂
      dsimp only at h
      omega
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      refine ⟨m + m - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp only; omega
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      congr 1; omega
  rw [hleft, hright, sum_Icc_X_pow (m - 1), smul_mul_assoc, mul_smul_comm]
  congr 1
  have hpow : Polynomial.X * (Polynomial.X : Polynomial ℝ) ^ (m - 1) = Polynomial.X ^ m := by
    rw [← pow_succ']
    congr 1; omega
  rw [mul_add, mul_add, mul_smul_comm, hpow, two_mul_smul_poly]
  norm_num
  ring

/-- Explicit Hosoya polynomial of the odd cycle $C_n$ ($n \ge 3$, $n$ odd). -/
theorem hosoyaPoly_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    hosoyaPoly (SimpleGraph.cycleGraph n) =
      ((n : ℝ) • Polynomial.X) *
        (∑ i ∈ Finset.range (n / 2), (Polynomial.X : Polynomial ℝ) ^ i) := by
  obtain ⟨m, rfl⟩ := hodd
  have hm1 : 1 ≤ m := by omega
  have hhalf : (2 * m + 1) / 2 = m := by omega
  apply poly_eq_of_two_mul_eq
  rw [two_mul_hosoyaPoly_cycleGraph_eq_Ico hn, hhalf]
  have hIco : Finset.Ico 1 (2 * m + 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  rw [hIco, Finset.sum_union hdisj]
  have hleft :
      ∑ k ∈ Finset.Icc 1 m, (Polynomial.X : Polynomial ℝ) ^ min k (2 * m + 1 - k) =
        ∑ k ∈ Finset.Icc 1 m, (Polynomial.X : Polynomial ℝ) ^ k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    congr 1; omega
  have hright :
      ∑ k ∈ Finset.Icc (m + 1) (2 * m), (Polynomial.X : Polynomial ℝ) ^ min k (2 * m + 1 - k) =
        ∑ k ∈ Finset.Icc 1 m, (Polynomial.X : Polynomial ℝ) ^ k := by
    refine Finset.sum_nbij (fun k ↦ 2 * m + 1 - k) ?_ ?_ ?_ ?_
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 := Finset.mem_Icc.mp hk₁
      have h2 := Finset.mem_Icc.mp hk₂
      dsimp only at h
      omega
    · intro j hj
      have hj' := Finset.mem_Icc.mp hj
      refine ⟨2 * m + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp only; omega
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      congr 1; omega
  rw [hleft, hright, sum_Icc_X_pow m, smul_mul_assoc, mul_smul_comm]
  congr 1
  ring

/-- Explicit edge-Hosoya polynomial of the even cycle $C_n$ ($n \ge 3$, $n$ even). -/
theorem edgeHosoyaPoly_cycleGraph_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    edgeHosoyaPoly (SimpleGraph.cycleGraph n) =
      ((n : ℝ) • Polynomial.X) *
        ((∑ i ∈ Finset.range (n / 2 - 1), (Polynomial.X : Polynomial ℝ) ^ i) +
          (1 / 2 : ℝ) • Polynomial.X ^ (n / 2 - 1)) := by
  rw [edgeHosoyaPoly_cycleGraph_eq hn, hosoyaPoly_cycleGraph_even hn heven]

/-- Explicit edge-Hosoya polynomial of the odd cycle $C_n$ ($n \ge 3$, $n$ odd). -/
theorem edgeHosoyaPoly_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    edgeHosoyaPoly (SimpleGraph.cycleGraph n) =
      ((n : ℝ) • Polynomial.X) *
        (∑ i ∈ Finset.range (n / 2), (Polynomial.X : Polynomial ℝ) ^ i) := by
  rw [edgeHosoyaPoly_cycleGraph_eq hn, hosoyaPoly_cycleGraph_odd hn hodd]

/-- Explicit Schultz polynomial of the even cycle $C_n$ ($n \ge 3$, $n$ even). -/
theorem schultzPoly_cycleGraph_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    schultzPoly (SimpleGraph.cycleGraph n) =
      ((4 * (n : ℝ)) • Polynomial.X) *
        ((∑ i ∈ Finset.range (n / 2 - 1), (Polynomial.X : Polynomial ℝ) ^ i) +
          (1 / 2 : ℝ) • Polynomial.X ^ (n / 2 - 1)) := by
  rw [schultzPoly_cycleGraph_eq hn, hosoyaPoly_cycleGraph_even hn heven,
    ← smul_mul_assoc, smul_smul]

/-- Explicit Schultz polynomial of the odd cycle $C_n$ ($n \ge 3$, $n$ odd). -/
theorem schultzPoly_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    schultzPoly (SimpleGraph.cycleGraph n) =
      ((4 * (n : ℝ)) • Polynomial.X) *
        (∑ i ∈ Finset.range (n / 2), (Polynomial.X : Polynomial ℝ) ^ i) := by
  rw [schultzPoly_cycleGraph_eq hn, hosoyaPoly_cycleGraph_odd hn hodd,
    ← smul_mul_assoc, smul_smul]

/-- Explicit Gutman polynomial of the even cycle $C_n$ ($n \ge 3$, $n$ even). -/
theorem gutmanPoly_cycleGraph_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    gutmanPoly (SimpleGraph.cycleGraph n) =
      ((4 * (n : ℝ)) • Polynomial.X) *
        ((∑ i ∈ Finset.range (n / 2 - 1), (Polynomial.X : Polynomial ℝ) ^ i) +
          (1 / 2 : ℝ) • Polynomial.X ^ (n / 2 - 1)) := by
  rw [gutmanPoly_cycleGraph_eq hn, hosoyaPoly_cycleGraph_even hn heven,
    ← smul_mul_assoc, smul_smul]

/-- Explicit Gutman polynomial of the odd cycle $C_n$ ($n \ge 3$, $n$ odd). -/
theorem gutmanPoly_cycleGraph_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    gutmanPoly (SimpleGraph.cycleGraph n) =
      ((4 * (n : ℝ)) • Polynomial.X) *
        (∑ i ∈ Finset.range (n / 2), (Polynomial.X : Polynomial ℝ) ^ i) := by
  rw [gutmanPoly_cycleGraph_eq hn, hosoyaPoly_cycleGraph_odd hn hodd,
    ← smul_mul_assoc, smul_smul]

/-! ### Star graph $S_n$ (Proposition 4) -/

private noncomputable def completeToLineGraphStarIso (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)) ≃g
      (SimpleGraph.starGraph (none : Option (Fin n))).lineGraph := by
  let S := SimpleGraph.starGraph (none : Option (Fin n))
  let f : Fin n → S.edgeSet := fun i ↦
    ⟨s(none, some i), by simp [S, SimpleGraph.starGraph_adj]⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j h
      have h' := congrArg Subtype.val h
      rw [Sym2.eq_iff] at h'
      rcases h' with ⟨_, hEq⟩ | ⟨hEq, _⟩
      · exact Option.some.inj hEq
      · exact absurd hEq (by simp)
    · rintro ⟨p, hp⟩
      induction p using Sym2.ind with
      | _ x y =>
        rcases (SimpleGraph.starGraph_adj.mp hp) with ⟨hxy, rfl | rfl⟩
        · cases y with
          | none => exact absurd rfl hxy
          | some i => exact ⟨i, rfl⟩
        · cases x with
          | none => exact absurd rfl hxy
          | some i => exact ⟨i, Subtype.ext Sym2.eq_swap⟩
  refine { toEquiv := Equiv.ofBijective f hbij, map_rel_iff' := ?_ }
  intro i j
  simp only [Equiv.ofBijective_apply, f, lineGraph_adj_iff_exists, top_adj]
  constructor
  · rintro ⟨hne, _⟩ hEq
    subst hEq
    exact hne rfl
  · intro hij
    refine ⟨fun h ↦ hij (hbij.1 h), none, Sym2.mem_mk_left none (some i),
      Sym2.mem_mk_left none (some j)⟩

/-- Canonical graph isomorphism $L(S_n) \cong K_n$ between the line graph of the star graph on
$n + 1$ vertices and the complete graph on $n$ vertices. -/
noncomputable def lineGraphStarGraphIso (n : ℕ) :
    (SimpleGraph.starGraph (none : Option (Fin n))).lineGraph ≃g (⊤ : SimpleGraph (Fin n)) :=
  (completeToLineGraphStarIso n).symm

/-- The inverse of `lineGraphStarGraphIso` sends leaf index `i` to the spoke edge
`{none, some i}`. -/
@[simp] theorem lineGraphStarGraphIso_symm_apply (n : ℕ) (i : Fin n) :
    ((lineGraphStarGraphIso n).symm i : Sym2 (Option (Fin n))) = s(none, some i) := by
  rfl

private lemma dist_starGraph_none_some (n : ℕ) (i : Fin n) :
    (SimpleGraph.starGraph (none : Option (Fin n))).dist none (some i) = 1 :=
  dist_eq_one_of_adj (by simp [SimpleGraph.starGraph_adj])

private lemma dist_starGraph_some_none (n : ℕ) (i : Fin n) :
    (SimpleGraph.starGraph (none : Option (Fin n))).dist (some i) none = 1 :=
  dist_eq_one_of_adj (by simp [SimpleGraph.starGraph_adj])

private lemma dist_starGraph_some_some {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (SimpleGraph.starGraph (none : Option (Fin n))).dist (some i) (some j) = 2 :=
  dist_eq_two_of_not_adj (w := none) (fun h ↦ hij (Option.some.inj h))
    (by simp [SimpleGraph.starGraph_adj])
    (by simp [SimpleGraph.starGraph_adj])
    (by simp [SimpleGraph.starGraph_adj])

private lemma degree_starGraph_none (n : ℕ)
    [DecidableRel (SimpleGraph.starGraph (none : Option (Fin n))).Adj] :
    (SimpleGraph.starGraph (none : Option (Fin n))).degree none = n := by
  rw [SimpleGraph.degree]
  have hnb : (SimpleGraph.starGraph (none : Option (Fin n))).neighborFinset none =
      Finset.univ.image Option.some := by
    ext x
    cases x with
    | none => simp [SimpleGraph.mem_neighborFinset]
    | some i => simp [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj]
  rw [hnb, Finset.card_image_of_injective _ (Option.some_injective (Fin n)), Finset.card_univ,
    Fintype.card_fin]

private lemma degree_starGraph_some (n : ℕ)
    [DecidableRel (SimpleGraph.starGraph (none : Option (Fin n))).Adj] (i : Fin n) :
    (SimpleGraph.starGraph (none : Option (Fin n))).degree (some i) = 1 := by
  rw [SimpleGraph.degree]
  have hnb : (SimpleGraph.starGraph (none : Option (Fin n))).neighborFinset (some i) = {none} := by
    ext x
    cases x with
    | none => simp [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj]
    | some j => simp [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj]
  rw [hnb, Finset.card_singleton]

private lemma cast_fin_mul_pred {n : ℕ} (hn : 1 ≤ n) :
    ((Fintype.card (Fin n) * (Fintype.card (Fin n) - 1) : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) := by
  rw [Fintype.card_fin, Nat.cast_mul, Nat.cast_sub hn]
  simp

/-- Explicit Hosoya polynomial of the star graph $S_n$ on $n + 1$ vertices for $n \ge 1$. -/
theorem hosoyaPoly_starGraph {n : ℕ} (hn : 1 ≤ n) :
    hosoyaPoly (SimpleGraph.starGraph (none : Option (Fin n))) =
      (n : ℝ) • Polynomial.X + ((n : ℝ) * ((n : ℝ) - 1) / 2) • Polynomial.X ^ 2 := by
  classical
  apply poly_eq_of_two_mul_eq
  rw [two_mul_hosoyaPoly]
  dsimp only
  rw [Fintype.sum_option]
  simp only [Fintype.sum_option, ne_eq, not_true_eq_false, ↓reduceIte, zero_add,
    Option.some_ne_none, reduceCtorEq, not_false_eq_true, Option.some.injEq,
    dist_starGraph_none_some, dist_starGraph_some_none, pow_one]
  have h1 : (∑ _ : Fin n, (Polynomial.X : Polynomial ℝ)) = (n : ℝ) • Polynomial.X := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  have h2 :
      (∑ i : Fin n, ((Polynomial.X : Polynomial ℝ) +
        ∑ j : Fin n, if ¬ i = j then
          (Polynomial.X : Polynomial ℝ) ^
            (SimpleGraph.starGraph (none : Option (Fin n))).dist (some i) (some j) else 0)) =
        (n : ℝ) • Polynomial.X + ((n : ℝ) * ((n : ℝ) - 1)) • Polynomial.X ^ 2 := by
    rw [Finset.sum_add_distrib, h1]
    congr 1
    have hcongr :
        (∑ i : Fin n, ∑ j : Fin n, if ¬ i = j then
          (Polynomial.X : Polynomial ℝ) ^
            (SimpleGraph.starGraph (none : Option (Fin n))).dist (some i) (some j) else 0) =
          ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (Polynomial.X : Polynomial ℝ) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, dist_starGraph_some_some hij]
    rw [hcongr, sum_off_diag_const, cast_fin_mul_pred hn]
  rw [h1, h2, mul_add, two_mul_smul_poly, two_mul_smul_poly, ← add_assoc, ← add_smul]
  congr 1 <;> (congr 1; ring)

/-- Explicit Schultz polynomial of the star graph $S_n$ on $n + 1$ vertices for $n \ge 1$. -/
theorem schultzPoly_starGraph {n : ℕ} (hn : 1 ≤ n) :
    schultzPoly (SimpleGraph.starGraph (none : Option (Fin n))) =
      ((n : ℝ) * ((n : ℝ) + 1)) • Polynomial.X +
        ((n : ℝ) * ((n : ℝ) - 1)) • Polynomial.X ^ 2 := by
  classical
  apply poly_eq_of_two_mul_eq
  rw [two_mul_schultzPoly]
  dsimp only
  rw [Fintype.sum_option]
  simp only [Fintype.sum_option, ne_eq, not_true_eq_false, ↓reduceIte, zero_add,
    Option.some_ne_none, reduceCtorEq, not_false_eq_true, Option.some.injEq,
    dist_starGraph_none_some, dist_starGraph_some_none, degree_starGraph_none,
    degree_starGraph_some, pow_one]
  have h1 :
      (∑ _ : Fin n, ((n + 1 : ℕ) : ℝ) • (Polynomial.X : Polynomial ℝ)) =
        ((n : ℝ) * ((n : ℝ) + 1)) • Polynomial.X := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, Nat.cast_add, Nat.cast_one]
  have h1' :
      (∑ _ : Fin n, ((1 + n : ℕ) : ℝ) • (Polynomial.X : Polynomial ℝ)) =
        ((n : ℝ) * ((n : ℝ) + 1)) • Polynomial.X := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, Nat.cast_add, Nat.cast_one]
    congr 1; ring
  have h2 :
      (∑ i : Fin n, (((1 + n : ℕ) : ℝ) • (Polynomial.X : Polynomial ℝ) +
        ∑ j : Fin n, if ¬ i = j then
          ((1 + 1 : ℕ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^
            (SimpleGraph.starGraph (none : Option (Fin n))).dist (some i) (some j) else 0)) =
        ((n : ℝ) * ((n : ℝ) + 1)) • Polynomial.X +
          (2 * ((n : ℝ) * ((n : ℝ) - 1))) • Polynomial.X ^ 2 := by
    rw [Finset.sum_add_distrib, h1']
    congr 1
    have hcongr :
        (∑ i : Fin n, ∑ j : Fin n, if ¬ i = j then
          ((1 + 1 : ℕ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^
            (SimpleGraph.starGraph (none : Option (Fin n))).dist (some i) (some j) else 0) =
          ∑ i : Fin n, ∑ j : Fin n,
            if i ≠ j then (2 : ℝ) • (Polynomial.X : Polynomial ℝ) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, dist_starGraph_some_some hij]
    rw [hcongr, sum_off_diag_const, cast_fin_mul_pred hn, smul_smul]
    congr 1; ring
  rw [h1, h2, mul_add (2 : Polynomial ℝ), two_mul_smul_poly, two_mul_smul_poly, ← add_assoc,
    ← add_smul]
  congr 1
  congr 1; ring

/-- Explicit Gutman polynomial of the star graph $S_n$ on $n + 1$ vertices for $n \ge 1$. -/
theorem gutmanPoly_starGraph {n : ℕ} (hn : 1 ≤ n) :
    gutmanPoly (SimpleGraph.starGraph (none : Option (Fin n))) =
      ((n : ℝ) ^ 2) • Polynomial.X + ((n : ℝ) * ((n : ℝ) - 1) / 2) • Polynomial.X ^ 2 := by
  classical
  apply poly_eq_of_two_mul_eq
  rw [two_mul_gutmanPoly]
  dsimp only
  rw [Fintype.sum_option]
  simp only [Fintype.sum_option, ne_eq, not_true_eq_false, ↓reduceIte, zero_add,
    Option.some_ne_none, reduceCtorEq, not_false_eq_true, Option.some.injEq,
    dist_starGraph_none_some, dist_starGraph_some_none, degree_starGraph_none,
    degree_starGraph_some, mul_one, one_mul, pow_one]
  have h1 :
      (∑ _ : Fin n, (n : ℝ) • (Polynomial.X : Polynomial ℝ)) =
        ((n : ℝ) ^ 2) • Polynomial.X := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    congr 1; ring
  have h2 :
      (∑ i : Fin n, ((n : ℝ) • (Polynomial.X : Polynomial ℝ) +
        ∑ j : Fin n, if ¬ i = j then
          ((1 : ℕ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^
            (SimpleGraph.starGraph (none : Option (Fin n))).dist (some i) (some j) else 0)) =
        ((n : ℝ) ^ 2) • Polynomial.X + ((n : ℝ) * ((n : ℝ) - 1)) • Polynomial.X ^ 2 := by
    rw [Finset.sum_add_distrib, h1]
    congr 1
    have hcongr :
        (∑ i : Fin n, ∑ j : Fin n, if ¬ i = j then
          ((1 : ℕ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^
            (SimpleGraph.starGraph (none : Option (Fin n))).dist (some i) (some j) else 0) =
          ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (Polynomial.X : Polynomial ℝ) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, dist_starGraph_some_some hij]
    rw [hcongr, sum_off_diag_const, cast_fin_mul_pred hn]
  rw [h1, h2, mul_add, two_mul_smul_poly, two_mul_smul_poly, ← add_assoc, ← add_smul]
  congr 1 <;> (congr 1; ring)

/-- Explicit edge-Hosoya polynomial of the star graph $S_n$ on $n + 1$ vertices for $n \ge 1$. -/
theorem edgeHosoyaPoly_starGraph {n : ℕ} (hn : 1 ≤ n) :
    edgeHosoyaPoly (SimpleGraph.starGraph (none : Option (Fin n))) =
      ((n : ℝ) * ((n : ℝ) - 1) / 2) • Polynomial.X := by
  let _ : Fintype (SimpleGraph.starGraph (none : Option (Fin n))).edgeSet := Fintype.ofFinite _
  rw [edgeHosoyaPoly_eq_hosoyaPoly_lineGraph, Iso.hosoyaPoly_eq (lineGraphStarGraphIso n),
    hosoyaPoly_completeGraph hn]

end Papers.arxiv_2411_05513

end
