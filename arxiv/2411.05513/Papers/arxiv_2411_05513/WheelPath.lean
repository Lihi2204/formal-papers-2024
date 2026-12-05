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

public import Papers.arxiv_2411_05513.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Degree-Distance-Based Polynomials of Wheel and Path Graphs

Formalizes the closed-form Hosoya, Schultz, Gutman, and edge-Hosoya polynomials for wheel
graphs $W_n$ and path graphs $P_n$ from Brezovnik, Dehmer, Tratnik, and Žigert Pleteršek,
*On the Wiener-like root-indices of graphs* (`arXiv:2411.05513`), under standard Lean axioms.

For the wheel graph `SimpleGraph.wheelGraph n` ($n + 1$ vertices), the Hosoya, Schultz, and
Gutman formulas hold for all $n \ge 3$, while the edge-Hosoya formula with cubic term
$\frac{n(n-5)}{2} x^3$ holds sharply for $n \ge 5$; the small wheels $W_3$ and $W_4$ have
line-graph diameter $2$ and are proved separately together with explicit counterexamples to
the unguarded $n \ge 3$ edge-Hosoya formula.

## Main declarations

* `hosoyaPoly_wheelGraph`, `schultzPoly_wheelGraph`, `gutmanPoly_wheelGraph`: exact
  polynomials of `SimpleGraph.wheelGraph n` for `3 ≤ n`.
* `edgeHosoyaPoly_wheelGraph`, `edgeHosoyaPoly_wheelGraph_three`,
  `edgeHosoyaPoly_wheelGraph_four`: exact edge-Hosoya polynomials of `SimpleGraph.wheelGraph n`
  for `5 ≤ n`, `n = 3`, and `n = 4`.
* `prop5_edgeHosoya_wheelGraph_three_counterexample`,
  `prop5_edgeHosoya_wheelGraph_four_counterexample`: counterexamples showing the cubic
  edge-Hosoya formula fails at `n = 3` and `n = 4`.
* `lineGraphPathGraphIso`: explicit graph isomorphism between `(SimpleGraph.pathGraph n).lineGraph`
  and `SimpleGraph.pathGraph (n - 1)` for `2 ≤ n`.
* `hosoyaPoly_pathGraph`, `schultzPoly_pathGraph`, `gutmanPoly_pathGraph`,
  `edgeHosoyaPoly_pathGraph`: exact polynomials of `SimpleGraph.pathGraph n` for `3 ≤ n`.
-/

public section

namespace Papers.arxiv_2411_05513

open SimpleGraph Polynomial

/-! ### Decidable-instance wrappers and `Fin n` arithmetic helpers -/

private lemma two_mul_hosoyaPoly_dec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    2 * hosoyaPoly G =
      ∑ a : V, ∑ b : V, if a ≠ b then (Polynomial.X : Polynomial ℝ) ^ G.dist a b else 0 := by
  rw [two_mul_hosoyaPoly]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> rfl

private lemma two_mul_schultzPoly_dec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * schultzPoly G =
      ∑ a : V, ∑ b : V,
        if a ≠ b then
          ((G.degree a + G.degree b : ℕ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^ G.dist a b
        else 0 := by
  rw [two_mul_schultzPoly]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> rfl

private lemma two_mul_gutmanPoly_dec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * gutmanPoly G =
      ∑ a : V, ∑ b : V,
        if a ≠ b then
          ((G.degree a * G.degree b : ℕ) : ℝ) • (Polynomial.X : Polynomial ℝ) ^ G.dist a b
        else 0 := by
  rw [two_mul_gutmanPoly]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs <;> rfl

private lemma schultzCoeff_dec {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    schultzCoeff G k = ∑ p ∈ distPairSet G k,
      Sym2.lift ⟨fun a b ↦ G.degree a + G.degree b, fun _ _ ↦ add_comm _ _⟩ p := by
  rw [schultzCoeff_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  induction p using Sym2.ind with
  | _ a b =>
    simp only [Sym2.lift_mk]
    congr 1 <;> convert rfl

private lemma gutmanCoeff_dec {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    gutmanCoeff G k = ∑ p ∈ distPairSet G k,
      Sym2.lift ⟨fun a b ↦ G.degree a * G.degree b, fun _ _ ↦ mul_comm _ _⟩ p := by
  rw [gutmanCoeff_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  induction p using Sym2.ind with
  | _ a b =>
    simp only [Sym2.lift_mk]
    congr 1 <;> convert rfl

private lemma poly_eq_of_two_mul {P Q : Polynomial ℝ} (h : 2 * P = 2 * Q) : P = Q :=
  mul_left_cancel₀ (by norm_num : (2 : Polynomial ℝ) ≠ 0) h

private lemma two_mul_eq_two_smul (P : Polynomial ℝ) : (2 : Polynomial ℝ) * P = (2 : ℝ) • P := by
  rw [smul_eq_C_mul, map_ofNat]

private lemma fin_ofNat_ne_zero {n : ℕ} [NeZero n] (k : ℕ) (hk0 : 0 < k) (hkn : k < n) :
    Fin.ofNat n k ≠ 0 := by
  intro h
  have hv := congr_arg Fin.val h
  simp [Nat.mod_eq_of_lt hkn] at hv
  omega

private lemma fin_ne_of_sub_eq {n : ℕ} [NeZero n] {x y c : Fin n} (hc : c ≠ 0)
    (h : x - y = c) : x ≠ y := by
  rintro rfl
  rw [sub_self] at h
  exact hc h.symm

private lemma fin_one_ne_zero {n : ℕ} (hn : 2 ≤ n) [NeZero n] : (1 : Fin n) ≠ 0 :=
  fin_ofNat_ne_zero 1 (by omega) (by omega)

private lemma fin_two_ne_zero {n : ℕ} (hn : 3 ≤ n) [NeZero n] : (2 : Fin n) ≠ 0 :=
  fin_ofNat_ne_zero 2 (by omega) (by omega)

private lemma fin_three_ne_zero {n : ℕ} (hn : 4 ≤ n) [NeZero n] : (3 : Fin n) ≠ 0 :=
  fin_ofNat_ne_zero 3 (by omega) (by omega)

private lemma fin_four_ne_zero {n : ℕ} (hn : 5 ≤ n) [NeZero n] : (4 : Fin n) ≠ 0 :=
  fin_ofNat_ne_zero 4 (by omega) (by omega)

private lemma fin_one_add_one {n : ℕ} [NeZero n] : (1 : Fin n) + 1 = 2 := by
  ext; change (1 % n + 1 % n) % n = 2 % n; rw [← Nat.add_mod]

private lemma fin_one_add_two {n : ℕ} [NeZero n] : (1 : Fin n) + 2 = 3 := by
  ext; change (1 % n + 2 % n) % n = 3 % n; rw [← Nat.add_mod]

private lemma fin_two_add_two {n : ℕ} [NeZero n] : (2 : Fin n) + 2 = 4 := by
  ext; change (2 % n + 2 % n) % n = 4 % n; rw [← Nat.add_mod]

private lemma fin_add_one_ne_self {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i : Fin n) : i + 1 ≠ i :=
  fin_ne_of_sub_eq (fin_one_ne_zero (by omega)) (by abel)

private lemma fin_sub_one_ne_self {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i : Fin n) : i - 1 ≠ i :=
  (fin_ne_of_sub_eq (fin_one_ne_zero (by omega)) (by abel)).symm

private lemma fin_add_one_ne_sub_one {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i : Fin n) :
    i + 1 ≠ i - 1 :=
  fin_ne_of_sub_eq (fin_two_ne_zero hn) (by rw [← fin_one_add_one]; abel)

/-! ### Sum splitting identities on `Fin n` -/

private lemma sum_fin_const_poly {n : ℕ} (c : Polynomial ℝ) :
    (∑ _ : Fin n, c) = (n : ℝ) • c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]

private lemma sum_fin_one_split {n : ℕ} (i : Fin n) (c0 c1 : Polynomial ℝ) :
    (∑ j : Fin n, if j = i then c0 else c1) = c0 + ((n : ℝ) - 1) • c1 := by
  have hpt : ∀ j : Fin n,
      (if j = i then c0 else c1) = c1 + (if j = i then c0 - c1 else 0) := by
    intro j; split_ifs <;> abel
  simp_rw [hpt, Finset.sum_add_distrib, sum_fin_const_poly, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [sub_smul, one_smul]
  abel

private lemma sum_fin_two_split {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i : Fin n)
    (c1 c2 : Polynomial ℝ) :
    (∑ j : Fin n, if j = i ∨ j = i - 1 then c1 else c2) =
      (2 : ℝ) • c1 + ((n : ℝ) - 2) • c2 := by
  have hne : i ≠ i - 1 := (fin_sub_one_ne_self hn i).symm
  have hpt : ∀ j : Fin n,
      (if j = i ∨ j = i - 1 then c1 else c2) =
        c2 + (if j = i then c1 - c2 else 0) + (if j = i - 1 then c1 - c2 else 0) := by
    intro j
    by_cases h1 : j = i
    · subst h1; simp [hne]
    · by_cases h2 : j = i - 1
      · subst h2; simp [h1]
      · simp [h1, h2]
  simp_rw [hpt, Finset.sum_add_distrib, sum_fin_const_poly, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [sub_smul, show (2 : ℝ) = 1 + 1 by norm_num]
  simp only [add_smul, one_smul]
  abel

private lemma sum_fin_three_split {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i : Fin n)
    (c0 c1 c2 : Polynomial ℝ) :
    (∑ j : Fin n, if j = i then c0 else if j = i + 1 ∨ j = i - 1 then c1 else c2) =
      c0 + (2 : ℝ) • c1 + ((n : ℝ) - 3) • c2 := by
  have h1 : i + 1 ≠ i := fin_add_one_ne_self hn i
  have h2 : i - 1 ≠ i := fin_sub_one_ne_self hn i
  have h3 : i + 1 ≠ i - 1 := fin_add_one_ne_sub_one hn i
  have hpt : ∀ j : Fin n,
      (if j = i then c0 else if j = i + 1 ∨ j = i - 1 then c1 else c2) =
        c2 + (if j = i then c0 - c2 else 0) + (if j = i + 1 then c1 - c2 else 0) +
          (if j = i - 1 then c1 - c2 else 0) := by
    intro j
    by_cases hj0 : j = i
    · subst hj0; simp [h1.symm, h2.symm]
    · by_cases hj1 : j = i + 1
      · subst hj1; simp [hj0, h3]
      · by_cases hj2 : j = i - 1
        · subst hj2; simp [hj0, hj1]
        · simp [hj0, hj1, hj2]
  simp_rw [hpt, Finset.sum_add_distrib, sum_fin_const_poly, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [sub_smul, show (2 : ℝ) = 1 + 1 by norm_num, show (3 : ℝ) = 1 + 1 + 1 by norm_num]
  simp only [add_smul, one_smul]
  abel

private lemma sum_fin_five_split {n : ℕ} (hn : 5 ≤ n) [NeZero n] (i : Fin n)
    (c0 c1 c2 c3 : Polynomial ℝ) :
    (∑ j : Fin n,
        if j = i then c0
        else if j = i + 1 ∨ j = i - 1 then c1
        else if j = i + 2 ∨ j = i - 2 then c2
        else c3) =
      c0 + (2 : ℝ) • c1 + (2 : ℝ) • c2 + ((n : ℝ) - 5) • c3 := by
  have hn3 : 3 ≤ n := by omega
  have h01 : i + 1 ≠ i := fin_add_one_ne_self hn3 i
  have h0m1 : i - 1 ≠ i := fin_sub_one_ne_self hn3 i
  have h02 : i + 2 ≠ i := fin_ne_of_sub_eq (fin_two_ne_zero hn3) (by abel)
  have h0m2 : i - 2 ≠ i := (fin_ne_of_sub_eq (fin_two_ne_zero hn3) (by abel)).symm
  have h1m1 : i + 1 ≠ i - 1 := fin_add_one_ne_sub_one hn3 i
  have h21 : i + 2 ≠ i + 1 :=
    fin_ne_of_sub_eq (fin_one_ne_zero (by omega)) (by rw [← fin_one_add_one]; abel)
  have h2m1 : i + 2 ≠ i - 1 :=
    fin_ne_of_sub_eq (fin_three_ne_zero (by omega)) (by rw [← fin_one_add_two]; abel)
  have hm21 : i - 2 ≠ i + 1 :=
    (fin_ne_of_sub_eq (fin_three_ne_zero (by omega)) (by rw [← fin_one_add_two]; abel)).symm
  have hm2m1 : i - 2 ≠ i - 1 :=
    (fin_ne_of_sub_eq (fin_one_ne_zero (by omega)) (by rw [← fin_one_add_one]; abel)).symm
  have h2m2 : i + 2 ≠ i - 2 :=
    fin_ne_of_sub_eq (fin_four_ne_zero hn) (by rw [← fin_two_add_two]; abel)
  have hpt : ∀ j : Fin n,
      (if j = i then c0
       else if j = i + 1 ∨ j = i - 1 then c1
       else if j = i + 2 ∨ j = i - 2 then c2
       else c3) =
        c3 + (if j = i then c0 - c3 else 0) + (if j = i + 1 then c1 - c3 else 0) +
          (if j = i - 1 then c1 - c3 else 0) + (if j = i + 2 then c2 - c3 else 0) +
          (if j = i - 2 then c2 - c3 else 0) := by
    intro j
    by_cases hj0 : j = i
    · subst hj0; simp [h01.symm, h0m1.symm, h02.symm, h0m2.symm]
    · by_cases hj1 : j = i + 1
      · subst hj1; simp [hj0, h1m1, h21.symm, hm21.symm]
      · by_cases hjm1 : j = i - 1
        · subst hjm1; simp [hj0, hj1, h2m1.symm, hm2m1.symm]
        · by_cases hj2 : j = i + 2
          · subst hj2; simp [hj0, hj1, hjm1, h2m2]
          · by_cases hjm2 : j = i - 2
            · subst hjm2; simp [hj0, hj1, hjm1, hj2]
            · simp [hj0, hj1, hjm1, hj2, hjm2]
  simp_rw [hpt, Finset.sum_add_distrib, sum_fin_const_poly, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [sub_smul, show (2 : ℝ) = 1 + 1 by norm_num,
    show (5 : ℝ) = 1 + 1 + 1 + 1 + 1 by norm_num]
  simp only [add_smul, one_smul]
  abel

/-! ### Wheel graph degrees, distances, and Hosoya/Schultz/Gutman polynomials -/

private lemma cycleGraph_adj_iff_add_sub_one {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i j : Fin n) :
    (cycleGraph n).Adj i j ↔ j = i + 1 ∨ j = i - 1 := by
  constructor
  · intro h
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (eq_sub_of_add_eq h2.symm)
  · rintro (rfl | rfl)
    · exact TauCeti.cycleGraph_adj_add_one hn i
    · have h := TauCeti.cycleGraph_adj_add_one hn (i - 1)
      rw [sub_add_cancel] at h
      exact h.symm

private lemma wheelGraph_degree_none (n : ℕ) : (wheelGraph n).degree none = n := by
  have hset : (wheelGraph n).neighborFinset none = Finset.univ.image some := by
    ext v; cases v <;> simp
  rw [← card_neighborFinset_eq_degree, hset,
    Finset.card_image_of_injective _ (Option.some_injective (Fin n)), Finset.card_univ,
    Fintype.card_fin]

private lemma wheelGraph_degree_some {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i : Fin n) :
    (wheelGraph n).degree (some i) = 3 := by
  have hset : (wheelGraph n).neighborFinset (some i) =
      {none, some (i + 1), some (i - 1)} := by
    ext v
    cases v with
    | none => simp
    | some j => simp [cycleGraph_adj_iff_add_sub_one hn]
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem (by simp),
    Finset.card_pair (by simp [fin_add_one_ne_sub_one hn i])]

private lemma wheelGraph_dist_none_some (n : ℕ) (i : Fin n) :
    (wheelGraph n).dist none (some i) = 1 :=
  (dist_eq_one_iff_adj (G := wheelGraph n)).mpr trivial

private lemma wheelGraph_dist_some_none (n : ℕ) (i : Fin n) :
    (wheelGraph n).dist (some i) none = 1 :=
  (dist_eq_one_iff_adj (G := wheelGraph n)).mpr trivial

private lemma wheelGraph_dist_some_some {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i j : Fin n) :
    (wheelGraph n).dist (some i) (some j) =
      if i = j then 0 else if j = i + 1 ∨ j = i - 1 then 1 else 2 := by
  split_ifs with h0 h1
  · subst h0; simp
  · exact (dist_eq_one_iff_adj (G := wheelGraph n)).mpr
      (wheelGraph_adj.mpr ((cycleGraph_adj_iff_add_sub_one hn i j).mpr h1))
  · have hle : (wheelGraph n).dist (some i) (some j) ≤ 2 := by
      have ha : (wheelGraph n).Adj (some i) none := trivial
      have hb : (wheelGraph n).Adj none (some j) := trivial
      exact SimpleGraph.dist_le (Walk.cons ha (Walk.cons hb Walk.nil))
    have hne0 : (wheelGraph n).dist (some i) (some j) ≠ 0 := fun hz ↦
      h0 (Option.some.inj ((connected_wheelGraph n).dist_eq_zero_iff.mp hz))
    have hne1 : (wheelGraph n).dist (some i) (some j) ≠ 1 := fun ho ↦
      h1 ((cycleGraph_adj_iff_add_sub_one hn i j).mp
        (wheelGraph_adj.mp ((dist_eq_one_iff_adj (G := wheelGraph n)).mp ho)))
    omega

private lemma wheelGraph_double_sum {n : ℕ} (hn : 3 ≤ n) [NeZero n]
    (wHub wAdj wNon : Polynomial ℝ)
    (f : Option (Fin n) → Option (Fin n) → Polynomial ℝ)
    (hns : ∀ i : Fin n, f none (some i) = wHub)
    (hsn : ∀ i : Fin n, f (some i) none = wHub)
    (hss : ∀ i j : Fin n, i ≠ j →
      f (some i) (some j) = if j = i + 1 ∨ j = i - 1 then wAdj else wNon) :
    (∑ a : Option (Fin n), ∑ b : Option (Fin n), if a ≠ b then f a b else 0) =
      (2 * (n : ℝ)) • wHub + (2 * (n : ℝ)) • wAdj +
        ((n : ℝ) * ((n : ℝ) - 3)) • wNon := by
  simp only [Fintype.sum_option, ne_self_iff_false, ite_false, zero_add]
  have h1 : (∑ b : Fin n, if (none : Option (Fin n)) ≠ some b then f none (some b) else 0) =
      (n : ℝ) • wHub := by
    have ht : ∀ b : Fin n,
        (if (none : Option (Fin n)) ≠ some b then f none (some b) else 0) = wHub := by
      intro b; simp [hns]
    simp_rw [ht, sum_fin_const_poly]
  have h2 : ∀ i : Fin n,
      (if (some i : Option (Fin n)) ≠ none then f (some i) none else 0) +
      (∑ j : Fin n, if (some i : Option (Fin n)) ≠ some j then f (some i) (some j) else 0) =
      wHub + (2 : ℝ) • wAdj + ((n : ℝ) - 3) • wNon := by
    intro i
    have hf : (if (some i : Option (Fin n)) ≠ none then f (some i) none else 0) = wHub := by
      simp [hsn]
    have hr :
        (∑ j : Fin n, if (some i : Option (Fin n)) ≠ some j then f (some i) (some j) else 0) =
        ∑ j : Fin n, if j = i then (0 : Polynomial ℝ)
          else if j = i + 1 ∨ j = i - 1 then wAdj else wNon := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp
      · have hij : i ≠ j := Ne.symm hji
        simp only [ne_eq, Option.some.injEq, hij, not_false_eq_true, ite_true, hji, ite_false]
        exact hss i j hij
    rw [hf, hr, sum_fin_three_split hn i 0 wAdj wNon, zero_add, add_assoc]
  rw [h1]
  simp_rw [h2, sum_fin_const_poly, smul_add, smul_smul]
  calc
    (n : ℝ) • wHub + ((n : ℝ) • wHub + ((n : ℝ) * 2) • wAdj + ((n : ℝ) * ((n : ℝ) - 3)) • wNon)
      = ((n : ℝ) • wHub + (n : ℝ) • wHub) + ((n : ℝ) * 2) • wAdj +
          ((n : ℝ) * ((n : ℝ) - 3)) • wNon := by abel
    _ = ((n : ℝ) + (n : ℝ)) • wHub + ((n : ℝ) * 2) • wAdj +
          ((n : ℝ) * ((n : ℝ) - 3)) • wNon := by rw [← add_smul]
    _ = (2 * (n : ℝ)) • wHub + (2 * (n : ℝ)) • wAdj +
          ((n : ℝ) * ((n : ℝ) - 3)) • wNon := by
      congr 1; congr 1 <;> congr 1 <;> ring

/-- Exact Hosoya polynomial of the wheel graph $W_n$ for $n \ge 3$:
$H(W_n, x) = 2nx + \frac{n(n - 3)}{2} x^2$. -/
theorem hosoyaPoly_wheelGraph {n : ℕ} (hn : 3 ≤ n) :
    hosoyaPoly (SimpleGraph.wheelGraph n) =
      (2 * (n : ℝ)) • Polynomial.X + ((n : ℝ) * ((n : ℝ) - 3) / 2) • Polynomial.X ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  apply poly_eq_of_two_mul
  rw [two_mul_hosoyaPoly_dec,
    wheelGraph_double_sum hn Polynomial.X Polynomial.X (Polynomial.X ^ 2)
      (fun a b ↦ (Polynomial.X : Polynomial ℝ) ^ (wheelGraph n).dist a b)
      (fun i ↦ by simp [wheelGraph_dist_none_some])
      (fun i ↦ by simp [wheelGraph_dist_some_none])
      (fun i j hij ↦ by
        rw [wheelGraph_dist_some_some hn i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        split_ifs <;> simp)]
  rw [two_mul_eq_two_smul, smul_add, smul_smul, smul_smul, ← add_smul]
  congr 1 <;> congr 1 <;> ring

/-- Exact Schultz polynomial of the wheel graph $W_n$ for $n \ge 3$:
$Sc(W_n, x) = n(n + 9)x + 3n(n - 3)x^2$. -/
theorem schultzPoly_wheelGraph {n : ℕ} (hn : 3 ≤ n) :
    schultzPoly (SimpleGraph.wheelGraph n) =
      ((n : ℝ) * ((n : ℝ) + 9)) • Polynomial.X +
        (3 * (n : ℝ) * ((n : ℝ) - 3)) • Polynomial.X ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  apply poly_eq_of_two_mul
  rw [two_mul_schultzPoly_dec,
    wheelGraph_double_sum hn (((n : ℝ) + 3) • Polynomial.X) ((6 : ℝ) • Polynomial.X)
      ((6 : ℝ) • Polynomial.X ^ 2)
      (fun a b ↦ (((wheelGraph n).degree a + (wheelGraph n).degree b : ℕ) : ℝ) •
        (Polynomial.X : Polynomial ℝ) ^ (wheelGraph n).dist a b)
      (fun i ↦ by
        simp [wheelGraph_degree_none, wheelGraph_degree_some hn, wheelGraph_dist_none_some])
      (fun i ↦ by
        simp [wheelGraph_degree_none, wheelGraph_degree_some hn, wheelGraph_dist_some_none,
          add_comm])
      (fun i j hij ↦ by
        rw [wheelGraph_degree_some hn i, wheelGraph_degree_some hn j,
          wheelGraph_dist_some_some hn i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        split_ifs <;> norm_num)]
  rw [smul_smul, smul_smul, smul_smul, two_mul_eq_two_smul, smul_add, smul_smul, smul_smul,
    ← add_smul]
  congr 1 <;> congr 1 <;> ring

/-- Exact Gutman polynomial of the wheel graph $W_n$ for $n \ge 3$:
$Gut(W_n, x) = 3n(n + 3)x + \frac{9n(n - 3)}{2} x^2$. -/
theorem gutmanPoly_wheelGraph {n : ℕ} (hn : 3 ≤ n) :
    gutmanPoly (SimpleGraph.wheelGraph n) =
      (3 * (n : ℝ) * ((n : ℝ) + 3)) • Polynomial.X +
        (9 * (n : ℝ) * ((n : ℝ) - 3) / 2) • Polynomial.X ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  apply poly_eq_of_two_mul
  rw [two_mul_gutmanPoly_dec,
    wheelGraph_double_sum hn ((3 * (n : ℝ)) • Polynomial.X) ((9 : ℝ) • Polynomial.X)
      ((9 : ℝ) • Polynomial.X ^ 2)
      (fun a b ↦ (((wheelGraph n).degree a * (wheelGraph n).degree b : ℕ) : ℝ) •
        (Polynomial.X : Polynomial ℝ) ^ (wheelGraph n).dist a b)
      (fun i ↦ by
        simp [wheelGraph_degree_none, wheelGraph_degree_some hn, wheelGraph_dist_none_some,
          mul_comm])
      (fun i ↦ by
        simp [wheelGraph_degree_none, wheelGraph_degree_some hn, wheelGraph_dist_some_none])
      (fun i j hij ↦ by
        rw [wheelGraph_degree_some hn i, wheelGraph_degree_some hn j,
          wheelGraph_dist_some_some hn i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
        split_ifs <;> norm_num)]
  rw [smul_smul, smul_smul, smul_smul, two_mul_eq_two_smul, smul_add, smul_smul, smul_smul,
    ← add_smul]
  congr 1 <;> congr 1 <;> ring

/-! ### Explicit model of the line graph of the wheel graph $W_n$ -/

private def wheelLineGraph (n : ℕ) (hn : 3 ≤ n) [NeZero n] : SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v :=
    match u, v with
    | .inl i, .inl j => i ≠ j
    | .inl i, .inr j => i = j ∨ i = j + 1
    | .inr i, .inl j => j = i ∨ j = i + 1
    | .inr i, .inr j => j = i + 1 ∨ i = j + 1
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact Ne.symm h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl i => exact h rfl
    | inr i =>
      rcases h with h | h <;> exact fin_add_one_ne_self hn i h.symm⟩

private def wheelLineGraphEdgeMap {n : ℕ} (hn : 3 ≤ n) [NeZero n] :
    Fin n ⊕ Fin n → (wheelGraph n).edgeSet
  | .inl i => ⟨s(none, some i), trivial⟩
  | .inr i => ⟨s(some i, some (i + 1)), TauCeti.cycleGraph_adj_add_one hn i⟩

private lemma wheelLineGraphEdgeMap_injective {n : ℕ} (hn : 3 ≤ n) [NeZero n] :
    Function.Injective (wheelLineGraphEdgeMap hn) := by
  intro u v h
  have hs : (wheelLineGraphEdgeMap hn u : Sym2 (Option (Fin n))) =
      (wheelLineGraphEdgeMap hn v : Sym2 (Option (Fin n))) := congr_arg Subtype.val h
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      simp only [wheelLineGraphEdgeMap, Sym2.eq_iff, Option.some.injEq,
        reduceCtorEq, and_false, or_false, true_and] at hs
      exact congr_arg Sum.inl hs
    | inr j =>
      simp only [wheelLineGraphEdgeMap, Sym2.eq_iff, reduceCtorEq, false_and, or_self] at hs
  | inr i =>
    cases v with
    | inl j =>
      simp only [wheelLineGraphEdgeMap, Sym2.eq_iff, reduceCtorEq, false_and, and_false,
        or_self] at hs
    | inr j =>
      simp only [wheelLineGraphEdgeMap, Sym2.eq_iff, Option.some.injEq] at hs
      rcases hs with ⟨rfl, _⟩ | ⟨h1, h2⟩
      · rfl
      · exfalso
        have hEq : j + 1 + 1 = j := by rw [← h1, h2]
        exact fin_ne_of_sub_eq (x := j + 1 + 1) (y := j) (fin_two_ne_zero hn)
          (by rw [← fin_one_add_one]; abel) hEq

private lemma wheelLineGraphEdgeMap_surjective {n : ℕ} (hn : 3 ≤ n) [NeZero n] :
    Function.Surjective (wheelLineGraphEdgeMap hn) := by
  rintro ⟨p, hp⟩
  induction p using Sym2.ind with
  | _ a b =>
    cases a with
    | none =>
      cases b with
      | none => exact False.elim hp
      | some i => exact ⟨.inl i, rfl⟩
    | some i =>
      cases b with
      | none => exact ⟨.inl i, Subtype.ext Sym2.eq_swap⟩
      | some j =>
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hp with rfl | rfl
        · exact ⟨.inr i, rfl⟩
        · exact ⟨.inr j, Subtype.ext Sym2.eq_swap⟩

private noncomputable def wheelLineGraphIso {n : ℕ} (hn : 3 ≤ n) [NeZero n] :
    wheelLineGraph n hn ≃g (wheelGraph n).lineGraph where
  toEquiv := Equiv.ofBijective (wheelLineGraphEdgeMap hn)
    ⟨wheelLineGraphEdgeMap_injective hn, wheelLineGraphEdgeMap_surjective hn⟩
  map_rel_iff' := by
    intro u v
    change (wheelGraph n).lineGraph.Adj (wheelLineGraphEdgeMap hn u)
        (wheelLineGraphEdgeMap hn v) ↔ (wheelLineGraph n hn).Adj u v
    rw [lineGraph_adj_iff_exists, (wheelLineGraphEdgeMap_injective hn).ne_iff]
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        simp only [wheelLineGraphEdgeMap, wheelLineGraph, ne_eq, Sum.inl.injEq]
        exact ⟨fun ⟨hij, _⟩ ↦ hij,
          fun hij ↦ ⟨hij, none, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩⟩
      | inr j =>
        simp only [wheelLineGraphEdgeMap, wheelLineGraph, ne_eq, reduceCtorEq, not_false_eq_true,
          true_and, Sym2.mem_iff]
        constructor
        · rintro ⟨w, (rfl | rfl), (h | h)⟩
          · exact absurd h (by simp)
          · exact absurd h (by simp)
          · exact Or.inl (Option.some.inj h)
          · exact Or.inr (Option.some.inj h)
        · rintro (rfl | rfl)
          · exact ⟨some i, Or.inr rfl, Or.inl rfl⟩
          · exact ⟨some (j + 1), Or.inr rfl, Or.inr rfl⟩
    | inr i =>
      cases v with
      | inl j =>
        simp only [wheelLineGraphEdgeMap, wheelLineGraph, ne_eq, reduceCtorEq, not_false_eq_true,
          true_and, Sym2.mem_iff]
        constructor
        · rintro ⟨w, (h | h), (rfl | rfl)⟩
          · exact absurd h (by simp)
          · exact Or.inl (Option.some.inj h)
          · exact absurd h (by simp)
          · exact Or.inr (Option.some.inj h)
        · rintro (rfl | rfl)
          · exact ⟨some j, Or.inl rfl, Or.inr rfl⟩
          · exact ⟨some (i + 1), Or.inr rfl, Or.inr rfl⟩
      | inr j =>
        simp only [wheelLineGraphEdgeMap, wheelLineGraph, ne_eq, Sum.inr.injEq, Sym2.mem_iff]
        constructor
        · rintro ⟨hij, w, (rfl | rfl), (h | h)⟩
          · exact absurd (Option.some.inj h) hij
          · exact Or.inr (Option.some.inj h)
          · exact Or.inl (Option.some.inj h).symm
          · exact absurd (add_right_cancel (Option.some.inj h)) hij
        · rintro (rfl | rfl)
          · exact ⟨(fin_add_one_ne_self hn i).symm, some (i + 1), Or.inr rfl, Or.inl rfl⟩
          · exact ⟨fin_add_one_ne_self hn j, some (j + 1), Or.inl rfl, Or.inr rfl⟩

private lemma wheelLineGraph_dist_inl_inl {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i j : Fin n) :
    (wheelLineGraph n hn).dist (.inl i) (.inl j) = if i = j then 0 else 1 := by
  split_ifs with h
  · subst h; simp
  · exact (dist_eq_one_iff_adj (G := wheelLineGraph n hn)).mpr h

private lemma wheelLineGraph_dist_inl_inr {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i j : Fin n) :
    (wheelLineGraph n hn).dist (.inl i) (.inr j) = if i = j ∨ i = j + 1 then 1 else 2 := by
  split_ifs with h
  · exact (dist_eq_one_iff_adj (G := wheelLineGraph n hn)).mpr h
  · have ha : (wheelLineGraph n hn).Adj (.inl i) (.inl j) := fun heq ↦ h (Or.inl heq)
    have hb : (wheelLineGraph n hn).Adj (.inl j) (.inr j) := Or.inl rfl
    have hle : (wheelLineGraph n hn).dist (.inl i) (.inr j) ≤ 2 :=
      SimpleGraph.dist_le (Walk.cons ha (Walk.cons hb Walk.nil))
    have hreach : (wheelLineGraph n hn).Reachable (.inl i) (.inr j) :=
      ⟨Walk.cons ha (Walk.cons hb Walk.nil)⟩
    have hne0 : (wheelLineGraph n hn).dist (.inl i) (.inr j) ≠ 0 := fun hz ↦
      Sum.inl_ne_inr (hreach.dist_eq_zero_iff.mp hz)
    have hne1 : (wheelLineGraph n hn).dist (.inl i) (.inr j) ≠ 1 := fun ho ↦
      h ((dist_eq_one_iff_adj (G := wheelLineGraph n hn)).mp ho)
    omega

private lemma wheelLineGraph_dist_inr_inl {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i j : Fin n) :
    (wheelLineGraph n hn).dist (.inr i) (.inl j) = if j = i ∨ j = i + 1 then 1 else 2 := by
  rw [dist_comm, wheelLineGraph_dist_inl_inr]

private lemma wheelLineGraph_dist_inr_inr {n : ℕ} (hn : 3 ≤ n) [NeZero n] (i j : Fin n) :
    (wheelLineGraph n hn).dist (.inr i) (.inr j) =
      if j = i then 0
      else if j = i + 1 ∨ j = i - 1 then 1
      else if j = i + 2 ∨ j = i - 2 then 2
      else 3 := by
  have hadj_iff : (wheelLineGraph n hn).Adj (.inr i) (.inr j) ↔ j = i + 1 ∨ j = i - 1 := by
    change (j = i + 1 ∨ i = j + 1) ↔ j = i + 1 ∨ j = i - 1
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (eq_sub_of_add_eq h.symm)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by rw [h, sub_add_cancel])
  split_ifs with h0 h1 h2
  · subst h0; simp
  · exact (dist_eq_one_iff_adj (G := wheelLineGraph n hn)).mpr (hadj_iff.mpr h1)
  · have hle : (wheelLineGraph n hn).dist (.inr i) (.inr j) ≤ 2 := by
      rcases h2 with rfl | rfl
      · have h1a : (wheelLineGraph n hn).Adj (.inr i) (.inr (i + 1)) := Or.inl rfl
        have h2a : (wheelLineGraph n hn).Adj (.inr (i + 1)) (.inr (i + 2)) :=
          Or.inl (by rw [← fin_one_add_one]; abel)
        exact SimpleGraph.dist_le (Walk.cons h1a (Walk.cons h2a Walk.nil))
      · have h1a : (wheelLineGraph n hn).Adj (.inr i) (.inr (i - 1)) := Or.inr (by abel)
        have h2a : (wheelLineGraph n hn).Adj (.inr (i - 1)) (.inr (i - 2)) :=
          Or.inr (by rw [← fin_one_add_one]; abel)
        exact SimpleGraph.dist_le (Walk.cons h1a (Walk.cons h2a Walk.nil))
    have ha : (wheelLineGraph n hn).Adj (.inr i) (.inl i) := Or.inl rfl
    have hb : (wheelLineGraph n hn).Adj (.inl i) (.inl j) := Ne.symm h0
    have hc : (wheelLineGraph n hn).Adj (.inl j) (.inr j) := Or.inl rfl
    have hreach : (wheelLineGraph n hn).Reachable (.inr i) (.inr j) :=
      ⟨Walk.cons ha (Walk.cons hb (Walk.cons hc Walk.nil))⟩
    have hne0 : (wheelLineGraph n hn).dist (.inr i) (.inr j) ≠ 0 := fun hz ↦
      h0 (Sum.inr.inj (hreach.dist_eq_zero_iff.mp hz)).symm
    have hne1 : (wheelLineGraph n hn).dist (.inr i) (.inr j) ≠ 1 := fun ho ↦
      h1 (hadj_iff.mp ((dist_eq_one_iff_adj (G := wheelLineGraph n hn)).mp ho))
    omega
  · have ha : (wheelLineGraph n hn).Adj (.inr i) (.inl i) := Or.inl rfl
    have hb : (wheelLineGraph n hn).Adj (.inl i) (.inl j) := Ne.symm h0
    have hc : (wheelLineGraph n hn).Adj (.inl j) (.inr j) := Or.inl rfl
    have hreach : (wheelLineGraph n hn).Reachable (.inr i) (.inr j) :=
      ⟨Walk.cons ha (Walk.cons hb (Walk.cons hc Walk.nil))⟩
    have hle : (wheelLineGraph n hn).dist (.inr i) (.inr j) ≤ 3 :=
      SimpleGraph.dist_le (Walk.cons ha (Walk.cons hb (Walk.cons hc Walk.nil)))
    have hne0 : (wheelLineGraph n hn).dist (.inr i) (.inr j) ≠ 0 := fun hz ↦
      h0 (Sum.inr.inj (hreach.dist_eq_zero_iff.mp hz)).symm
    have hne1 : (wheelLineGraph n hn).dist (.inr i) (.inr j) ≠ 1 := fun ho ↦
      h1 (hadj_iff.mp ((dist_eq_one_iff_adj (G := wheelLineGraph n hn)).mp ho))
    have hne2 : (wheelLineGraph n hn).dist (.inr i) (.inr j) ≠ 2 := by
      intro hdist2
      obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
      rw [hdist2] at hw
      cases w with
      | nil => simp at hw
      | @cons _ m _ hm1 w1 =>
        cases w1 with
        | nil => simp at hw
        | @cons _ _ _ hm2 w2 =>
          cases w2 with
          | nil =>
            cases m with
            | inl k =>
              rcases hm1 with rfl | rfl <;> rcases hm2 with hk | hk
              · exact h0 hk.symm
              · exact h1 (Or.inr (eq_sub_of_add_eq hk.symm))
              · exact h1 (Or.inl hk.symm)
              · exact h0 (add_right_cancel hk).symm
            | inr k =>
              rcases hm1 with rfl | hi <;> rcases hm2 with rfl | hk
              · exact h2 (Or.inl (by rw [← fin_one_add_one]; abel))
              · exact h0 (add_right_cancel hk).symm
              · exact h0 (by rw [hi])
              · exact h2 (Or.inr (by rw [hi, hk, ← fin_one_add_one]; abel))
          | cons _ _ => simp at hw
    omega

private lemma two_mul_edgeHosoyaPoly_wheelGraph_decomp {n : ℕ} (hn : 3 ≤ n) [NeZero n] :
    2 * edgeHosoyaPoly (SimpleGraph.wheelGraph n) =
      ((n : ℝ) * ((n : ℝ) + 3)) • Polynomial.X +
        (2 * (n : ℝ) * ((n : ℝ) - 2)) • Polynomial.X ^ 2 +
        ∑ i : Fin n, ∑ j : Fin n,
          if j = i then (0 : Polynomial ℝ)
          else if j = i + 1 ∨ j = i - 1 then Polynomial.X
          else if j = i + 2 ∨ j = i - 2 then Polynomial.X ^ 2
          else Polynomial.X ^ 3 := by
  let _ : Fintype (wheelGraph n).edgeSet := Fintype.ofFinite _
  rw [edgeHosoyaPoly_eq_hosoyaPoly_lineGraph, ← Iso.hosoyaPoly_eq (wheelLineGraphIso hn),
    two_mul_hosoyaPoly_dec]
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
  have hll :
      (∑ i : Fin n, ∑ j : Fin n, if (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inl j then
        (Polynomial.X : Polynomial ℝ) ^ (wheelLineGraph n hn).dist (.inl i) (.inl j) else 0) =
      ((n : ℝ) * ((n : ℝ) - 1)) • Polynomial.X := by
    have hrow : ∀ i : Fin n,
        (∑ j : Fin n, if (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inl j then
          (Polynomial.X : Polynomial ℝ) ^ (wheelLineGraph n hn).dist (.inl i) (.inl j) else 0) =
        ((n : ℝ) - 1) • Polynomial.X := by
      intro i
      have heq :
          (∑ j : Fin n, if (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inl j then
            (Polynomial.X : Polynomial ℝ) ^ (wheelLineGraph n hn).dist (.inl i) (.inl j) else 0) =
          ∑ j : Fin n, if j = i then (0 : Polynomial ℝ) else Polynomial.X := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [wheelLineGraph_dist_inl_inl]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji, Ne.symm hji]
      rw [heq, sum_fin_one_split i 0 Polynomial.X, zero_add]
    simp_rw [hrow, sum_fin_const_poly, smul_smul]
  have hlr :
      (∑ i : Fin n, ∑ j : Fin n, if (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inr j then
        (Polynomial.X : Polynomial ℝ) ^ (wheelLineGraph n hn).dist (.inl i) (.inr j) else 0) =
      (2 * (n : ℝ)) • Polynomial.X + ((n : ℝ) * ((n : ℝ) - 2)) • Polynomial.X ^ 2 := by
    have hrow : ∀ i : Fin n,
        (∑ j : Fin n, if (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inr j then
          (Polynomial.X : Polynomial ℝ) ^ (wheelLineGraph n hn).dist (.inl i) (.inr j) else 0) =
        (2 : ℝ) • Polynomial.X + ((n : ℝ) - 2) • Polynomial.X ^ 2 := by
      intro i
      have heq :
          (∑ j : Fin n, if (Sum.inl i : Fin n ⊕ Fin n) ≠ Sum.inr j then
            (Polynomial.X : Polynomial ℝ) ^ (wheelLineGraph n hn).dist (.inl i) (.inr j) else 0) =
          ∑ j : Fin n, if j = i ∨ j = i - 1 then Polynomial.X else Polynomial.X ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [wheelLineGraph_dist_inl_inr]
        have hiff : (i = j ∨ i = j + 1) ↔ (j = i ∨ j = i - 1) :=
          ⟨fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (by rw [h]; abel)),
           fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (by rw [h]; abel))⟩
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, ite_true, hiff]
        split_ifs <;> simp
      rw [heq, sum_fin_two_split hn i Polynomial.X (Polynomial.X ^ 2)]
    simp_rw [hrow, sum_fin_const_poly, smul_add, smul_smul]
    congr 1; congr 1; ring
  have hrl :
      (∑ i : Fin n, ∑ j : Fin n, if (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.inl j then
        (Polynomial.X : Polynomial ℝ) ^ (wheelLineGraph n hn).dist (.inr i) (.inl j) else 0) =
      (2 * (n : ℝ)) • Polynomial.X + ((n : ℝ) * ((n : ℝ) - 2)) • Polynomial.X ^ 2 := by
    have hrow : ∀ i : Fin n,
        (∑ j : Fin n, if (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.inl j then
          (Polynomial.X : Polynomial ℝ) ^ (wheelLineGraph n hn).dist (.inr i) (.inl j) else 0) =
        (2 : ℝ) • Polynomial.X + ((n : ℝ) - 2) • Polynomial.X ^ 2 := by
      intro i
      have heq :
          (∑ j : Fin n, if (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.inl j then
            (Polynomial.X : Polynomial ℝ) ^ (wheelLineGraph n hn).dist (.inr i) (.inl j) else 0) =
          ∑ j : Fin n, if j = i + 1 ∨ j = (i + 1) - 1 then Polynomial.X else Polynomial.X ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [wheelLineGraph_dist_inr_inl]
        have hiff : (j = i ∨ j = i + 1) ↔ (j = i + 1 ∨ j = (i + 1) - 1) := by
          rw [add_sub_cancel_right]; exact or_comm
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, ite_true, hiff]
        split_ifs <;> simp
      rw [heq, sum_fin_two_split hn (i + 1) Polynomial.X (Polynomial.X ^ 2)]
    simp_rw [hrow, sum_fin_const_poly, smul_add, smul_smul]
    congr 1; congr 1; ring
  have hrr :
      (∑ i : Fin n, ∑ j : Fin n, if (Sum.inr i : Fin n ⊕ Fin n) ≠ Sum.inr j then
        (Polynomial.X : Polynomial ℝ) ^ (wheelLineGraph n hn).dist (.inr i) (.inr j) else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if j = i then (0 : Polynomial ℝ)
        else if j = i + 1 ∨ j = i - 1 then Polynomial.X
        else if j = i + 2 ∨ j = i - 2 then Polynomial.X ^ 2
        else Polynomial.X ^ 3 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [wheelLineGraph_dist_inr_inr]
    by_cases hji : j = i
    · subst hji; simp
    · have hij : i ≠ j := Ne.symm hji
      simp only [ne_eq, Sum.inr.injEq, hij, not_false_eq_true, ite_true, hji, ite_false]
      split_ifs <;> simp
  rw [hll, hlr, hrl, hrr]
  have hcomb :
      ((n : ℝ) * ((n : ℝ) - 1)) • (Polynomial.X : Polynomial ℝ) +
        ((2 * (n : ℝ)) • Polynomial.X + ((n : ℝ) * ((n : ℝ) - 2)) • Polynomial.X ^ 2) +
        ((2 * (n : ℝ)) • Polynomial.X + ((n : ℝ) * ((n : ℝ) - 2)) • Polynomial.X ^ 2) =
      ((n : ℝ) * ((n : ℝ) + 3)) • Polynomial.X +
        (2 * (n : ℝ) * ((n : ℝ) - 2)) • Polynomial.X ^ 2 := by
    calc
      ((n : ℝ) * ((n : ℝ) - 1)) • (Polynomial.X : Polynomial ℝ) +
          ((2 * (n : ℝ)) • Polynomial.X + ((n : ℝ) * ((n : ℝ) - 2)) • Polynomial.X ^ 2) +
          ((2 * (n : ℝ)) • Polynomial.X + ((n : ℝ) * ((n : ℝ) - 2)) • Polynomial.X ^ 2)
        = (((n : ℝ) * ((n : ℝ) - 1)) • Polynomial.X + (2 * (n : ℝ)) • Polynomial.X +
            (2 * (n : ℝ)) • Polynomial.X) +
          (((n : ℝ) * ((n : ℝ) - 2)) • Polynomial.X ^ 2 +
            ((n : ℝ) * ((n : ℝ) - 2)) • Polynomial.X ^ 2) := by abel
      _ = ((n : ℝ) * ((n : ℝ) - 1) + 2 * (n : ℝ) + 2 * (n : ℝ)) • Polynomial.X +
          ((n : ℝ) * ((n : ℝ) - 2) + (n : ℝ) * ((n : ℝ) - 2)) • Polynomial.X ^ 2 := by
        simp only [← add_smul]
      _ = ((n : ℝ) * ((n : ℝ) + 3)) • Polynomial.X +
          (2 * (n : ℝ) * ((n : ℝ) - 2)) • Polynomial.X ^ 2 := by
        congr 1 <;> congr 1 <;> ring
  have hassoc :
      ((n : ℝ) * ((n : ℝ) - 1)) • (Polynomial.X : Polynomial ℝ) +
        ((2 * (n : ℝ)) • Polynomial.X + ((n : ℝ) * ((n : ℝ) - 2)) • Polynomial.X ^ 2) +
        (((2 * (n : ℝ)) • Polynomial.X + ((n : ℝ) * ((n : ℝ) - 2)) • Polynomial.X ^ 2) +
          ∑ i : Fin n, ∑ j : Fin n,
            if j = i then (0 : Polynomial ℝ)
            else if j = i + 1 ∨ j = i - 1 then Polynomial.X
            else if j = i + 2 ∨ j = i - 2 then Polynomial.X ^ 2
            else Polynomial.X ^ 3) =
      (((n : ℝ) * ((n : ℝ) - 1)) • Polynomial.X +
        ((2 * (n : ℝ)) • Polynomial.X + ((n : ℝ) * ((n : ℝ) - 2)) • Polynomial.X ^ 2) +
        ((2 * (n : ℝ)) • Polynomial.X + ((n : ℝ) * ((n : ℝ) - 2)) • Polynomial.X ^ 2)) +
        ∑ i : Fin n, ∑ j : Fin n,
          if j = i then (0 : Polynomial ℝ)
          else if j = i + 1 ∨ j = i - 1 then Polynomial.X
          else if j = i + 2 ∨ j = i - 2 then Polynomial.X ^ 2
          else Polynomial.X ^ 3 := by
    abel
  rw [hassoc, hcomb]

/-- Sharp edge-Hosoya polynomial of the wheel graph $W_n$ for $n \ge 5$:
$H_e(W_n, x) = \frac{n(n + 5)}{2} x + n(n - 1) x^2 + \frac{n(n - 5)}{2} x^3$. -/
theorem edgeHosoyaPoly_wheelGraph {n : ℕ} (hn : 5 ≤ n) :
    edgeHosoyaPoly (SimpleGraph.wheelGraph n) =
      ((n : ℝ) * ((n : ℝ) + 5) / 2) • Polynomial.X +
        ((n : ℝ) * ((n : ℝ) - 1)) • Polynomial.X ^ 2 +
        ((n : ℝ) * ((n : ℝ) - 5) / 2) • Polynomial.X ^ 3 := by
  have : NeZero n := ⟨by omega⟩
  apply poly_eq_of_two_mul
  rw [two_mul_edgeHosoyaPoly_wheelGraph_decomp (by omega)]
  have hrr :
      (∑ i : Fin n, ∑ j : Fin n,
        if j = i then (0 : Polynomial ℝ)
        else if j = i + 1 ∨ j = i - 1 then Polynomial.X
        else if j = i + 2 ∨ j = i - 2 then Polynomial.X ^ 2
        else Polynomial.X ^ 3) =
      (2 * (n : ℝ)) • Polynomial.X + (2 * (n : ℝ)) • Polynomial.X ^ 2 +
        ((n : ℝ) * ((n : ℝ) - 5)) • Polynomial.X ^ 3 := by
    have hrow : ∀ i : Fin n,
        (∑ j : Fin n,
          if j = i then (0 : Polynomial ℝ)
          else if j = i + 1 ∨ j = i - 1 then Polynomial.X
          else if j = i + 2 ∨ j = i - 2 then Polynomial.X ^ 2
          else Polynomial.X ^ 3) =
        (2 : ℝ) • Polynomial.X + (2 : ℝ) • Polynomial.X ^ 2 +
          ((n : ℝ) - 5) • Polynomial.X ^ 3 := fun i ↦ by
      rw [sum_fin_five_split hn i 0 Polynomial.X (Polynomial.X ^ 2) (Polynomial.X ^ 3), zero_add]
    simp_rw [hrow, sum_fin_const_poly, smul_add, smul_smul]
    congr 1; congr 1 <;> congr 1 <;> ring
  rw [hrr, two_mul_eq_two_smul, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  calc
    ((n : ℝ) * ((n : ℝ) + 3)) • (Polynomial.X : Polynomial ℝ) +
        (2 * (n : ℝ) * ((n : ℝ) - 2)) • Polynomial.X ^ 2 +
        ((2 * (n : ℝ)) • Polynomial.X + (2 * (n : ℝ)) • Polynomial.X ^ 2 +
          ((n : ℝ) * ((n : ℝ) - 5)) • Polynomial.X ^ 3)
      = (((n : ℝ) * ((n : ℝ) + 3)) • Polynomial.X + (2 * (n : ℝ)) • Polynomial.X) +
        ((2 * (n : ℝ) * ((n : ℝ) - 2)) • Polynomial.X ^ 2 + (2 * (n : ℝ)) • Polynomial.X ^ 2) +
        ((n : ℝ) * ((n : ℝ) - 5)) • Polynomial.X ^ 3 := by abel
    _ = ((n : ℝ) * ((n : ℝ) + 3) + 2 * (n : ℝ)) • Polynomial.X +
        (2 * (n : ℝ) * ((n : ℝ) - 2) + 2 * (n : ℝ)) • Polynomial.X ^ 2 +
        ((n : ℝ) * ((n : ℝ) - 5)) • Polynomial.X ^ 3 := by
      simp only [← add_smul]
    _ = (2 * ((n : ℝ) * ((n : ℝ) + 5) / 2)) • Polynomial.X +
        (2 * ((n : ℝ) * ((n : ℝ) - 1))) • Polynomial.X ^ 2 +
        (2 * ((n : ℝ) * ((n : ℝ) - 5) / 2)) • Polynomial.X ^ 3 := by
      congr 1
      · congr 1 <;> congr 1 <;> ring
      · congr 1; ring

/-- Exact edge-Hosoya polynomial of the wheel graph $W_3 \cong K_4$:
$H_e(W_3, x) = 12x + 3x^2$. -/
theorem edgeHosoyaPoly_wheelGraph_three :
    edgeHosoyaPoly (SimpleGraph.wheelGraph 3) =
      (12 : ℝ) • Polynomial.X + (3 : ℝ) • Polynomial.X ^ 2 := by
  apply poly_eq_of_two_mul
  rw [two_mul_edgeHosoyaPoly_wheelGraph_decomp (n := 3) (by omega)]
  have hfin3 : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i - 1 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hrr :
      (∑ i : Fin 3, ∑ j : Fin 3,
        if j = i then (0 : Polynomial ℝ)
        else if j = i + 1 ∨ j = i - 1 then Polynomial.X
        else if j = i + 2 ∨ j = i - 2 then Polynomial.X ^ 2
        else Polynomial.X ^ 3) = (6 : ℝ) • Polynomial.X := by
    have hrow : ∀ i : Fin 3,
        (∑ j : Fin 3,
          if j = i then (0 : Polynomial ℝ)
          else if j = i + 1 ∨ j = i - 1 then Polynomial.X
          else if j = i + 2 ∨ j = i - 2 then Polynomial.X ^ 2
          else Polynomial.X ^ 3) = (2 : ℝ) • Polynomial.X := by
      intro i
      have heq :
          (∑ j : Fin 3,
            if j = i then (0 : Polynomial ℝ)
            else if j = i + 1 ∨ j = i - 1 then Polynomial.X
            else if j = i + 2 ∨ j = i - 2 then Polynomial.X ^ 2
            else Polynomial.X ^ 3) =
          ∑ j : Fin 3, if j = i then (0 : Polynomial ℝ)
            else if j = i + 1 ∨ j = i - 1 then Polynomial.X else Polynomial.X ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with h0 h1 h2
        · rfl
        · rfl
        · rfl
        · exfalso
          rcases hfin3 i j with rfl | h1'
          · exact h0 rfl
          · exact h1 h1'
      rw [heq, sum_fin_three_split (n := 3) (by omega) i 0 Polynomial.X (Polynomial.X ^ 2)]
      norm_num
    simp_rw [hrow, sum_fin_const_poly, smul_smul]
    norm_num
  rw [hrr, two_mul_eq_two_smul, smul_add, smul_smul, smul_smul]
  have h1 : ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) + 3) = 18 := by norm_num
  have h2 : 2 * ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) - 2) = 6 := by norm_num
  rw [h1, h2]
  calc
    (18 : ℝ) • (Polynomial.X : Polynomial ℝ) + (6 : ℝ) • Polynomial.X ^ 2 +
        (6 : ℝ) • Polynomial.X
      = ((18 : ℝ) • Polynomial.X + (6 : ℝ) • Polynomial.X) + (6 : ℝ) • Polynomial.X ^ 2 := by
        abel
    _ = ((18 : ℝ) + 6) • Polynomial.X + (6 : ℝ) • Polynomial.X ^ 2 := by rw [← add_smul]
    _ = (2 * (12 : ℝ)) • Polynomial.X + (2 * (3 : ℝ)) • Polynomial.X ^ 2 := by norm_num

/-- Exact edge-Hosoya polynomial of the wheel graph $W_4$:
$H_e(W_4, x) = 18x + 10x^2$. -/
theorem edgeHosoyaPoly_wheelGraph_four :
    edgeHosoyaPoly (SimpleGraph.wheelGraph 4) =
      (18 : ℝ) • Polynomial.X + (10 : ℝ) • Polynomial.X ^ 2 := by
  apply poly_eq_of_two_mul
  rw [two_mul_edgeHosoyaPoly_wheelGraph_decomp (n := 4) (by omega)]
  have hfin4 : ∀ i j : Fin 4, j = i ∨ (j = i + 1 ∨ j = i - 1) ∨ j = i + 2 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hrr :
      (∑ i : Fin 4, ∑ j : Fin 4,
        if j = i then (0 : Polynomial ℝ)
        else if j = i + 1 ∨ j = i - 1 then Polynomial.X
        else if j = i + 2 ∨ j = i - 2 then Polynomial.X ^ 2
        else Polynomial.X ^ 3) = (8 : ℝ) • Polynomial.X + (4 : ℝ) • Polynomial.X ^ 2 := by
    have hrow : ∀ i : Fin 4,
        (∑ j : Fin 4,
          if j = i then (0 : Polynomial ℝ)
          else if j = i + 1 ∨ j = i - 1 then Polynomial.X
          else if j = i + 2 ∨ j = i - 2 then Polynomial.X ^ 2
          else Polynomial.X ^ 3) = (2 : ℝ) • Polynomial.X + Polynomial.X ^ 2 := by
      intro i
      have heq :
          (∑ j : Fin 4,
            if j = i then (0 : Polynomial ℝ)
            else if j = i + 1 ∨ j = i - 1 then Polynomial.X
            else if j = i + 2 ∨ j = i - 2 then Polynomial.X ^ 2
            else Polynomial.X ^ 3) =
          ∑ j : Fin 4, if j = i then (0 : Polynomial ℝ)
            else if j = i + 1 ∨ j = i - 1 then Polynomial.X else Polynomial.X ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with h0 h1 h2
        · rfl
        · rfl
        · rfl
        · exfalso
          rcases hfin4 i j with h0' | h1' | h2'
          · exact h0 h0'
          · exact h1 h1'
          · exact h2 (Or.inl h2')
      rw [heq, sum_fin_three_split (n := 4) (by omega) i 0 Polynomial.X (Polynomial.X ^ 2)]
      norm_num
    simp_rw [hrow, sum_fin_const_poly, smul_add, smul_smul]
    norm_num
  rw [hrr, two_mul_eq_two_smul, smul_add, smul_smul, smul_smul]
  have h1 : ((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) + 3) = 28 := by norm_num
  have h2 : 2 * ((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) - 2) = 16 := by norm_num
  rw [h1, h2]
  calc
    (28 : ℝ) • (Polynomial.X : Polynomial ℝ) + (16 : ℝ) • Polynomial.X ^ 2 +
        ((8 : ℝ) • Polynomial.X + (4 : ℝ) • Polynomial.X ^ 2)
      = ((28 : ℝ) • Polynomial.X + (8 : ℝ) • Polynomial.X) +
        ((16 : ℝ) • Polynomial.X ^ 2 + (4 : ℝ) • Polynomial.X ^ 2) := by abel
    _ = ((28 : ℝ) + 8) • Polynomial.X + ((16 : ℝ) + 4) • Polynomial.X ^ 2 := by
      simp only [← add_smul]
    _ = (2 * (18 : ℝ)) • Polynomial.X + (2 * (10 : ℝ)) • Polynomial.X ^ 2 := by norm_num

/-- Counterexample showing the cubic wheel edge-Hosoya formula fails at $n = 3$, where the
cubic formula yields negative $x^3$-coefficient $-3$ while $H_e(W_3, x) = 12x + 3x^2$. -/
theorem prop5_edgeHosoya_wheelGraph_three_counterexample :
    edgeHosoyaPoly (SimpleGraph.wheelGraph 3) ≠
      ((3 : ℝ) * ((3 : ℝ) + 5) / 2) • Polynomial.X +
        ((3 : ℝ) * ((3 : ℝ) - 1)) • Polynomial.X ^ 2 +
        ((3 : ℝ) * ((3 : ℝ) - 5) / 2) • Polynomial.X ^ 3 := by
  rw [edgeHosoyaPoly_wheelGraph_three]
  intro h
  have hc := congr_arg (fun p : Polynomial ℝ ↦ p.coeff 3) h
  simp [coeff_X, coeff_X_pow] at hc
  norm_num at hc

/-- Counterexample showing the cubic wheel edge-Hosoya formula fails at $n = 4$, where the
cubic formula yields negative $x^3$-coefficient $-2$ while $H_e(W_4, x) = 18x + 10x^2$. -/
theorem prop5_edgeHosoya_wheelGraph_four_counterexample :
    edgeHosoyaPoly (SimpleGraph.wheelGraph 4) ≠
      ((4 : ℝ) * ((4 : ℝ) + 5) / 2) • Polynomial.X +
        ((4 : ℝ) * ((4 : ℝ) - 1)) • Polynomial.X ^ 2 +
        ((4 : ℝ) * ((4 : ℝ) - 5) / 2) • Polynomial.X ^ 3 := by
  rw [edgeHosoyaPoly_wheelGraph_four]
  intro h
  have hc := congr_arg (fun p : Polynomial ℝ ↦ p.coeff 3) h
  simp [coeff_X, coeff_X_pow] at hc
  norm_num at hc

/-! ### Path graph line-graph isomorphism, degrees, and distance counts -/

/-- Explicit graph isomorphism $L(P_n) \cong P_{n - 1}$ for $n \ge 2$, sending each edge
$\{i, i + 1\}$ of `SimpleGraph.pathGraph n` to vertex $i$ of `SimpleGraph.pathGraph (n - 1)`. -/
def lineGraphPathGraphIso {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).lineGraph ≃g SimpleGraph.pathGraph (n - 1) where
  toFun e :=
    ⟨Sym2.lift ⟨fun a b : Fin n ↦ min a.val b.val, fun _ _ ↦ min_comm _ _⟩ e.1, by
      rcases e with ⟨p, hp⟩
      induction p using Sym2.ind with
      | _ a b =>
        simp only [Sym2.lift_mk]
        have hadj : a.val + 1 = b.val ∨ b.val + 1 = a.val := pathGraph_adj.mp hp
        omega⟩
  invFun k :=
    ⟨s(⟨k.val, by omega⟩, ⟨k.val + 1, by omega⟩), pathGraph_adj.mpr (Or.inl rfl)⟩
  left_inv e := by
    rcases e with ⟨p, hp⟩
    refine Subtype.ext ?_
    induction p using Sym2.ind with
    | _ a b =>
      have hadj : a.val + 1 = b.val ∨ b.val + 1 = a.val := pathGraph_adj.mp hp
      rcases hadj with h | h
      · have hmin : min a.val b.val = a.val := Nat.min_eq_left (by omega)
        simp only [Sym2.lift_mk, hmin]
        exact congr_arg₂ (fun x y ↦ s(x, y)) (Fin.ext rfl) (Fin.ext h)
      · have hmin : min a.val b.val = b.val := Nat.min_eq_right (by omega)
        simp only [Sym2.lift_mk, hmin]
        rw [Sym2.eq_swap]
        exact congr_arg₂ (fun x y ↦ s(x, y)) (Fin.ext h) (Fin.ext rfl)
  right_inv k := by
    refine Fin.ext ?_
    simp only [Sym2.lift_mk]
    exact Nat.min_eq_left (Nat.le_succ k.val)
  map_rel_iff' := by
    intro e₁ e₂
    rcases e₁ with ⟨p₁, hp₁⟩
    rcases e₂ with ⟨p₂, hp₂⟩
    induction p₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction p₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have h1 : a₁.val + 1 = b₁.val ∨ b₁.val + 1 = a₁.val := pathGraph_adj.mp hp₁
        have h2 : a₂.val + 1 = b₂.val ∨ b₂.val + 1 = a₂.val := pathGraph_adj.mp hp₂
        change (pathGraph (n - 1)).Adj ⟨min a₁.val b₁.val, _⟩ ⟨min a₂.val b₂.val, _⟩ ↔
          (pathGraph n).lineGraph.Adj ⟨s(a₁, b₁), hp₁⟩ ⟨s(a₂, b₂), hp₂⟩
        rw [pathGraph_adj, lineGraph_adj_iff_exists]
        simp only [ne_eq, Subtype.mk.injEq, Sym2.eq_iff, Sym2.mem_iff]
        constructor
        · rintro (h | h)
          · refine ⟨fun hEq ↦ by rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega,
              ⟨min a₂.val b₂.val, by omega⟩, ?_, ?_⟩
            · rcases h1 with h1 | h1
              · right; exact Fin.ext (by dsimp; omega)
              · left; exact Fin.ext (by dsimp; omega)
            · rcases h2 with h2 | h2
              · left; exact Fin.ext (by dsimp; omega)
              · right; exact Fin.ext (by dsimp; omega)
          · refine ⟨fun hEq ↦ by rcases hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega,
              ⟨min a₁.val b₁.val, by omega⟩, ?_, ?_⟩
            · rcases h1 with h1 | h1
              · left; exact Fin.ext (by dsimp; omega)
              · right; exact Fin.ext (by dsimp; omega)
            · rcases h2 with h2 | h2
              · right; exact Fin.ext (by dsimp; omega)
              · left; exact Fin.ext (by dsimp; omega)
        · rintro ⟨hne, w, hw1, hw2⟩
          have hw1v : w.val = a₁.val ∨ w.val = b₁.val := by rcases hw1 with rfl | rfl <;> simp
          have hw2v : w.val = a₂.val ∨ w.val = b₂.val := by rcases hw2 with rfl | rfl <;> simp
          have hne_min : min a₁.val b₁.val ≠ min a₂.val b₂.val := by
            intro hmin
            apply hne
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
          omega

private lemma pathGraph_degree_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    [DecidableRel (pathGraph n).Adj] :
    (pathGraph n).degree i = if i.val = 0 ∨ i.val = n - 1 then 1 else 2 := by
  by_cases h0 : i.val = 0
  · have hset : (pathGraph n).neighborFinset i = {⟨1, by omega⟩} := by
      ext j
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_singleton,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h0) h]
  · by_cases hlast : i.val = n - 1
    · have hset : (pathGraph n).neighborFinset i = {⟨n - 2, by omega⟩} := by
        ext j
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [← card_neighborFinset_eq_degree, hset, Finset.card_singleton,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hlast) h]
    · have hset : (pathGraph n).neighborFinset i =
          {⟨i.val - 1, by omega⟩, ⟨i.val + 1, by omega⟩} := by
        ext j
        simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      rw [← card_neighborFinset_eq_degree, hset, Finset.card_pair,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      intro h; have := congr_arg Fin.val h; dsimp at this; omega

private lemma pathGraph_sum_distPairSet {n k : ℕ} (hk1 : 1 ≤ k)
    {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → M) (hf : ∀ a b, f a b = f b a) :
    ∑ p ∈ distPairSet (pathGraph n) k, Sym2.lift ⟨f, hf⟩ p =
      ∑ i : Fin (n - k), f ⟨i.val, by omega⟩ ⟨i.val + k, by omega⟩ := by
  symm
  refine Finset.sum_nbij (fun i : Fin (n - k) ↦ s(⟨i.val, by omega⟩, ⟨i.val + k, by omega⟩))
    ?_ ?_ ?_ ?_
  · intro i _
    rw [mk_mem_distPairSet, dist_pathGraph_eq_natDist]
    refine ⟨fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega, ?_⟩
    simp only [Nat.dist]; omega
  · intro i₁ _ i₂ _ h
    simp only [Sym2.eq_iff, Fin.ext_iff] at h
    exact Fin.ext (by omega)
  · intro p hp
    rw [Finset.mem_coe, mem_distPairSet] at hp
    induction p using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mk_isDiag_iff, Sym2.lift_mk, dist_pathGraph_eq_natDist] at hp
      rcases hp with ⟨hab, hdist⟩
      have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
      have hdist' : (a.val - b.val) + (b.val - a.val) = k := hdist
      by_cases hlt : a.val < b.val
      · refine ⟨⟨a.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        exact congr_arg₂ (fun x y ↦ s(x, y)) (Fin.ext rfl) (Fin.ext (by dsimp; omega))
      · refine ⟨⟨b.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        rw [Sym2.eq_swap]
        exact congr_arg₂ (fun x y ↦ s(x, y)) (Fin.ext rfl) (Fin.ext (by dsimp; omega))
  · intro i _; rfl

private lemma sum_fin_endpoints {m : ℕ} (hm : 2 ≤ m) (cEnd cMid : ℕ) :
    (∑ i : Fin m, if i.val = 0 ∨ i.val = m - 1 then cEnd else cMid) =
      2 * cEnd + (m - 2) * cMid := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hf1 : (Finset.univ.filter fun i : Fin m ↦ i.val = 0 ∨ i.val = m - 1) =
      {⟨0, by omega⟩, ⟨m - 1, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
  have hc1 : (Finset.univ.filter fun i : Fin m ↦ i.val = 0 ∨ i.val = m - 1).card = 2 := by
    rw [hf1, Finset.card_pair]
    intro h; have := congr_arg Fin.val h; dsimp at this; omega
  have hc2 : (Finset.univ.filter fun i : Fin m ↦ ¬ (i.val = 0 ∨ i.val = m - 1)).card = m - 2 := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i : Fin m ↦ i.val = 0 ∨ i.val = m - 1)
    rw [hc1, Finset.card_univ, Fintype.card_fin] at hadd
    omega
  rw [hc1, hc2]

private lemma distPairCount_pathGraph {n k : ℕ} (hk1 : 1 ≤ k) :
    distPairCount (pathGraph n) k = n - k := by
  rw [distPairCount_def, Finset.card_eq_sum_ones]
  have h := pathGraph_sum_distPairSet (n := n) hk1 (fun _ _ ↦ (1 : ℕ)) (fun _ _ ↦ rfl)
  have hlhs : ∑ p ∈ distPairSet (pathGraph n) k, (1 : ℕ) =
      ∑ p ∈ distPairSet (pathGraph n) k,
        Sym2.lift ⟨fun _ _ : Fin n ↦ (1 : ℕ), fun _ _ ↦ rfl⟩ p := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    induction p using Sym2.ind with
    | _ a b => rfl
  rw [hlhs, h]
  simp

private lemma hosoyaPoly_pathGraph_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    hosoyaPoly (SimpleGraph.pathGraph n) =
      ∑ i ∈ Finset.Icc 1 (n - 1), ((n : ℝ) - (i : ℝ)) • Polynomial.X ^ i := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  rw [hosoyaPoly_eq_sum_distPairCount hconn, Fintype.card_fin]
  have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega)]
  have htop : distPairCount (pathGraph n) n = 0 :=
    distPairCount_eq_zero_of_card_le (pathGraph n) (by simp)
  rw [htop, Nat.cast_zero, zero_smul, zero_add]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_Icc.mp hi
  rw [distPairCount_pathGraph hi'.1, Nat.cast_sub (by omega)]

/-! ### Path graph Hosoya, Schultz, Gutman, and edge-Hosoya polynomials -/

/-- Exact Hosoya polynomial of the path graph $P_n$ for $n \ge 3$:
$H(P_n, x) = \sum_{i=1}^{n-1} (n - i) x^i$. -/
theorem hosoyaPoly_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    hosoyaPoly (SimpleGraph.pathGraph n) =
      ∑ i ∈ Finset.Icc 1 (n - 1), ((n : ℝ) - (i : ℝ)) • Polynomial.X ^ i :=
  hosoyaPoly_pathGraph_of_two_le (by omega)

/-- Exact Schultz polynomial of the path graph $P_n$ for $n \ge 3$:
$Sc(P_n, x) = \sum_{i=1}^{n-2} (4n - 2 - 4i) x^i + 2 x^{n-1}$. -/
theorem schultzPoly_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    schultzPoly (SimpleGraph.pathGraph n) =
      (∑ i ∈ Finset.Icc 1 (n - 2), (4 * (n : ℝ) - 2 - 4 * (i : ℝ)) • Polynomial.X ^ i) +
        (2 : ℝ) • Polynomial.X ^ (n - 1) := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  rw [schultzPoly_eq_sum_schultzCoeff hconn, Fintype.card_fin]
  have hsplit1 : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsplit2 : Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 2)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : n ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
  have hnot2 : n - 1 ∉ Finset.Icc 1 (n - 2) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit1, Finset.sum_insert hnot1,
    schultzCoeff_eq_zero_of_card_le (pathGraph n) (by simp), Nat.cast_zero, zero_smul, zero_add,
    hsplit2, Finset.sum_insert hnot2, add_comm]
  have hlast : schultzCoeff (pathGraph n) (n - 1) = 2 := by
    rw [schultzCoeff_dec,
      pathGraph_sum_distPairSet (n := n) (k := n - 1) (by omega)
        (fun a b ↦ (pathGraph n).degree a + (pathGraph n).degree b) (fun _ _ ↦ add_comm _ _)]
    have hsum :
        (∑ i : Fin (n - (n - 1)),
          ((pathGraph n).degree ⟨i.val, by omega⟩ +
            (pathGraph n).degree ⟨i.val + (n - 1), by omega⟩)) =
        ∑ _ : Fin (n - (n - 1)), (2 : ℕ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pathGraph_degree_eq (by omega), pathGraph_degree_eq (by omega)]
      dsimp only
      split_ifs <;> omega
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    have hsc : schultzCoeff (pathGraph n) k = 2 * 3 + (n - k - 2) * 4 := by
      rw [schultzCoeff_dec,
        pathGraph_sum_distPairSet (n := n) (k := k) hk'.1
          (fun a b ↦ (pathGraph n).degree a + (pathGraph n).degree b) (fun _ _ ↦ add_comm _ _)]
      have hterm : ∀ i : Fin (n - k),
          (pathGraph n).degree ⟨i.val, by omega⟩ +
            (pathGraph n).degree ⟨i.val + k, by omega⟩ =
          if i.val = 0 ∨ i.val = n - k - 1 then 3 else 4 := by
        intro i
        rw [pathGraph_degree_eq (by omega), pathGraph_degree_eq (by omega)]
        dsimp only
        split_ifs <;> omega
      simp_rw [hterm]
      exact sum_fin_endpoints (by omega) 3 4
    rw [hsc]
    congr 1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n - k), Nat.cast_ofNat]
    ring
  · rw [hlast]; norm_num

/-- Exact Gutman polynomial of the path graph $P_n$ for $n \ge 3$:
$Gut(P_n, x) = \sum_{i=1}^{n-2} 4(n - 1 - i) x^i + x^{n-1}$. -/
theorem gutmanPoly_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    gutmanPoly (SimpleGraph.pathGraph n) =
      (∑ i ∈ Finset.Icc 1 (n - 2), (4 * ((n : ℝ) - 1 - (i : ℝ))) • Polynomial.X ^ i) +
        Polynomial.X ^ (n - 1) := by
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  rw [gutmanPoly_eq_sum_gutmanCoeff hconn, Fintype.card_fin]
  have hsplit1 : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsplit2 : Finset.Icc 1 (n - 1) = insert (n - 1) (Finset.Icc 1 (n - 2)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot1 : n ∉ Finset.Icc 1 (n - 1) := by simp only [Finset.mem_Icc]; omega
  have hnot2 : n - 1 ∉ Finset.Icc 1 (n - 2) := by simp only [Finset.mem_Icc]; omega
  rw [hsplit1, Finset.sum_insert hnot1,
    gutmanCoeff_eq_zero_of_card_le (pathGraph n) (by simp), Nat.cast_zero, zero_smul, zero_add,
    hsplit2, Finset.sum_insert hnot2, add_comm]
  have hlast : gutmanCoeff (pathGraph n) (n - 1) = 1 := by
    rw [gutmanCoeff_dec,
      pathGraph_sum_distPairSet (n := n) (k := n - 1) (by omega)
        (fun a b ↦ (pathGraph n).degree a * (pathGraph n).degree b) (fun _ _ ↦ mul_comm _ _)]
    have hsum :
        (∑ i : Fin (n - (n - 1)),
          ((pathGraph n).degree ⟨i.val, by omega⟩ *
            (pathGraph n).degree ⟨i.val + (n - 1), by omega⟩)) =
        ∑ _ : Fin (n - (n - 1)), (1 : ℕ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pathGraph_degree_eq (by omega), pathGraph_degree_eq (by omega)]
      dsimp only
      split_ifs <;> omega
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' := Finset.mem_Icc.mp hk
    have hgt : gutmanCoeff (pathGraph n) k = 2 * 2 + (n - k - 2) * 4 := by
      rw [gutmanCoeff_dec,
        pathGraph_sum_distPairSet (n := n) (k := k) hk'.1
          (fun a b ↦ (pathGraph n).degree a * (pathGraph n).degree b) (fun _ _ ↦ mul_comm _ _)]
      have hterm : ∀ i : Fin (n - k),
          (pathGraph n).degree ⟨i.val, by omega⟩ *
            (pathGraph n).degree ⟨i.val + k, by omega⟩ =
          if i.val = 0 ∨ i.val = n - k - 1 then 2 else 4 := by
        intro i
        rw [pathGraph_degree_eq (by omega), pathGraph_degree_eq (by omega)]
        dsimp only
        split_ifs <;> omega
      simp_rw [hterm]
      exact sum_fin_endpoints (by omega) 2 4
    rw [hgt]
    congr 1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n),
      Nat.cast_sub (by omega : 2 ≤ n - k), Nat.cast_ofNat]
    ring
  · rw [hlast]; simp

/-- Exact edge-Hosoya polynomial of the path graph $P_n$ for $n \ge 3$:
$H_e(P_n, x) = \sum_{i=1}^{n-2} (n - 1 - i) x^i$. -/
theorem edgeHosoyaPoly_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    edgeHosoyaPoly (SimpleGraph.pathGraph n) =
      ∑ i ∈ Finset.Icc 1 (n - 2), ((n : ℝ) - 1 - (i : ℝ)) • Polynomial.X ^ i := by
  let _ : Fintype (pathGraph n).edgeSet := Fintype.ofFinite _
  rw [edgeHosoyaPoly_eq_hosoyaPoly_lineGraph,
    Iso.hosoyaPoly_eq (lineGraphPathGraphIso (by omega)),
    hosoyaPoly_pathGraph_of_two_le (by omega)]
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_sub (by omega), Nat.cast_one]

end Papers.arxiv_2411_05513

end
