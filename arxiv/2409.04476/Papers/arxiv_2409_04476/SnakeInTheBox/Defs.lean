module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Fuidio, Eduardo Canale, Rafael
   Sotelo, "QUBO formulation for the Snake-in-the-box and Coil-in-the-box problems",
   arXiv:2409.04476, https://arxiv.org/abs/2409.04476v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2409_04476.MaxCommonSubgraph.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Snake-in-the-Box Connectivity Penalty, Prefix Path Isomorphisms, and Cube Bounds

Core definitions and structural lemmas for the Snake-in-the-Box (SITB) QUBO formulation in
`arXiv:2409.04476v1`, built on `SimpleGraph.pathGraph`, `SimpleGraph.hypercubeGraph`, and
`Optimization.Qubo.quboObj` with standard Lean axioms.

## Main declarations

- **SITB connectivity penalty `hcSitb`**:
  `hcSitb`, `hcSitb_def`, `edgeFinset_pathGraph`, `hcSitb_eq_sum`, `hcSitb_nonneg`,
  `exists_nat_hcSitb`, `hcSitb_zero`, `hcSitb_one`, `hcSitb_eq_zero_iff`,
  `hcSitb_single_update_le`.
- **Prefix-set characterization and path isomorphisms**:
  `pathPrefixSet`, `pathPrefixSet_def`, `mem_pathPrefixSet`, `pathPrefixSet_univ`,
  `ncard_pathPrefixSet`, `eq_isoIndP_of_iff`, `hcSitb_of_iff_lt`,
  `hcSitb_isoIndP_pathPrefixSet`, `hcSitb_le_one_of_ne_zero`, `pathGraphIsoInducePrefix`,
  `pathGraphIsoInducePrefix_apply`, `pathGraphIsoInducePrefix_symm_apply`,
  `connected_induce_pathPrefixSet`, `pathGraph_embedding_lift`.
- **Quadratic matrix bridge for `hcSitb`**:
  `sitbPenaltyMatrix`, `sitbPenaltyMatrix_def`, `sitbPenaltyMatrix_apply`,
  `sitbPenaltyLinear`, `sitbPenaltyLinear_def`, `sitbPenaltyLinear_apply`,
  `sitbPenaltyConst`, `sitbPenaltyConst_def`, `isSymm_sitbPenaltyMatrix`,
  `quboObj_sitbPenalty_eq`.
- **Hypercube non-Hamiltonian-induced-path lemma and variable count**:
  `not_embedding_pathGraph_pow_two_hypercube`, `card_sitbCubeVars`.

## Source correspondence

- Section III-C (`\label{HCSITB}`, lines 190–221): `hcSitb`, `card_sitbCubeVars`, and the
  prefix/zero characterizations `hcSitb_eq_zero_iff`, `hcSitb_isoIndP_pathPrefixSet`.
- Section IV-B & Appendix VI-C (`\label{theorem_SITB}`, lines 395–399 and 798–860):
  `hcSitb_single_update_le`, `hcSitb_le_one_of_ne_zero`, `connected_induce_pathPrefixSet`,
  `pathGraph_embedding_lift`, and `not_embedding_pathGraph_pow_two_hypercube`.
-/

public section

namespace Papers.arxiv_2409_04476

open PaperLib

/-! ### Section 1: SITB Connectivity Penalty `hcSitb` -/

section ConnectivityPenalty

/-- Connectivity penalty `H_C(p) = (1 - p_{v_0})^2 + \sum_{uv \in E(P_N)} (p_u - p_v)^2`
enforcing that the active vertices of `P_N` form a connected prefix containing vertex `0`. -/
noncomputable def hcSitb {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ) : ℝ :=
  (1 - p ⟨0, hN⟩) ^ 2 +
    ∑ e ∈ (SimpleGraph.pathGraph N).edgeFinset,
      Sym2.lift ⟨fun u v ↦ (p u - p v) ^ 2, fun _ _ ↦ by ring⟩ e

lemma hcSitb_def {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ) :
    hcSitb hN p =
      (1 - p ⟨0, hN⟩) ^ 2 +
        ∑ e ∈ (SimpleGraph.pathGraph N).edgeFinset,
          Sym2.lift ⟨fun u v ↦ (p u - p v) ^ 2, fun _ _ ↦ by ring⟩ e := by
  rfl

private def pathEdge (N : ℕ) (k : Fin (N - 1)) : Sym2 (Fin N) :=
  s(⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩)

private lemma pathEdge_injective (N : ℕ) : Function.Injective (pathEdge N) := by
  intro k₁ k₂ h
  simp only [pathEdge, Sym2.eq_iff, Fin.ext_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext h1
  · omega

/-- Exact edge-finset enumeration of `SimpleGraph.pathGraph N` as the image of `Fin (N - 1)`. -/
theorem edgeFinset_pathGraph (N : ℕ) :
    (SimpleGraph.pathGraph N).edgeFinset =
      Finset.univ.image (fun k : Fin (N - 1) ↦ s(⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj,
      Finset.mem_image]
    constructor
    · rintro (huv | hvu)
      · refine ⟨⟨u.1, by omega⟩, Finset.mem_univ _, ?_⟩
        simp [huv]
      · refine ⟨⟨v.1, by omega⟩, Finset.mem_univ _, ?_⟩
        simp [hvu]
    · rintro ⟨k, -, hk⟩
      simp only [Sym2.eq_iff, Fin.ext_iff] at hk
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Explicit consecutive-difference sum formula for `hcSitb hN p`. -/
theorem hcSitb_eq_sum {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ) :
    hcSitb hN p =
      (1 - p ⟨0, hN⟩) ^ 2 +
        ∑ k : Fin (N - 1), (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2 := by
  rw [hcSitb_def]
  congr 1
  have hedge : (SimpleGraph.pathGraph N).edgeFinset = Finset.univ.image (pathEdge N) :=
    edgeFinset_pathGraph N
  rw [hedge, Finset.sum_image (fun k₁ _ k₂ _ h ↦ pathEdge_injective N h)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rfl

/-- `hcSitb hN p` is nonnegative for every real vector `p`. -/
theorem hcSitb_nonneg {N : ℕ} (hN : 0 < N) (p : Fin N → ℝ) : 0 ≤ hcSitb hN p := by
  rw [hcSitb_eq_sum]
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma exists_nat_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ a ∈ s, ∃ m : ℕ, f a = m) : ∃ m : ℕ, ∑ a ∈ s, f a = m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s has ih =>
    obtain ⟨m₁, hm₁⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨m₂, hm₂⟩ := ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    exact ⟨m₁ + m₂, by rw [Finset.sum_insert has, hm₁, hm₂, Nat.cast_add]⟩

private lemma binary_diff_sq_mem {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (a - b) ^ 2 = 0 ∨ (a - b) ^ 2 = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- On binary vectors `p`, `hcSitb hN p` takes natural-number values in `ℝ`. -/
theorem exists_nat_hcSitb {N : ℕ} (hN : 0 < N) {p : Fin N → ℝ}
    (hp : UnitCommitment.IsBinaryVec p) : ∃ m : ℕ, hcSitb hN p = m := by
  rw [hcSitb_eq_sum]
  have hp_iff := (UnitCommitment.isBinaryVec_iff p).mp hp
  have h0 : ∃ m₀ : ℕ, (1 - p ⟨0, hN⟩) ^ 2 = m₀ := by
    rcases binary_diff_sq_mem (Or.inr rfl) (hp_iff ⟨0, hN⟩) with h | h
    · exact ⟨0, h.trans Nat.cast_zero.symm⟩
    · exact ⟨1, h.trans Nat.cast_one.symm⟩
  have hsum :
      ∃ m₁ : ℕ, ∑ k : Fin (N - 1), (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2 = m₁ :=
    exists_nat_sum Finset.univ
      (fun k : Fin (N - 1) ↦ (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2) fun k _ ↦ by
        rcases binary_diff_sq_mem (hp_iff _) (hp_iff _) with h | h
        · exact ⟨0, h.trans Nat.cast_zero.symm⟩
        · exact ⟨1, h.trans Nat.cast_one.symm⟩
  obtain ⟨m₀, hm₀⟩ := h0
  obtain ⟨m₁, hm₁⟩ := hsum
  exact ⟨m₀ + m₁, by rw [hm₀, hm₁, Nat.cast_add]⟩

/-- Evaluating `hcSitb` at the zero vector yields `1`. -/
@[simp] theorem hcSitb_zero {N : ℕ} (hN : 0 < N) : hcSitb hN 0 = 1 := by
  rw [hcSitb_eq_sum]
  simp

/-- Evaluating `hcSitb` at the all-ones vector yields `0`. -/
@[simp] theorem hcSitb_one {N : ℕ} (hN : 0 < N) : hcSitb hN 1 = 0 := by
  rw [hcSitb_eq_sum]
  simp

private lemma eq_add_of_eq_succ {N : ℕ} {p : Fin N → ℝ}
    (hstep : ∀ k : Fin (N - 1), p ⟨k.1, by omega⟩ = p ⟨k.1 + 1, by omega⟩) :
    ∀ (i d : ℕ) (hid : i + d < N), p ⟨i, by omega⟩ = p ⟨i + d, hid⟩
  | _, 0, _ => rfl
  | i, d + 1, hid => (eq_add_of_eq_succ hstep i d (by omega)).trans (hstep ⟨i + d, by omega⟩)

private lemma eq_const_of_eq_succ {N : ℕ} {p : Fin N → ℝ}
    (hstep : ∀ k : Fin (N - 1), p ⟨k.1, by omega⟩ = p ⟨k.1 + 1, by omega⟩)
    {i j : ℕ} (hij : i ≤ j) (hj : j < N) :
    p ⟨i, lt_of_le_of_lt hij hj⟩ = p ⟨j, hj⟩ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  subst hd
  exact eq_add_of_eq_succ hstep i d hj

/-- `hcSitb hN p = 0` if and only if `p u = 1` for every vertex `u : Fin N`. -/
theorem hcSitb_eq_zero_iff {N : ℕ} (hN : 0 < N) {p : Fin N → ℝ} :
    hcSitb hN p = 0 ↔ ∀ u : Fin N, p u = 1 := by
  rw [hcSitb_eq_sum]
  constructor
  · intro hzero u
    have h0sq : (1 - p ⟨0, hN⟩) ^ 2 = 0 := by
      have hs : 0 ≤ ∑ k : Fin (N - 1), (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hsq : 0 ≤ (1 - p ⟨0, hN⟩) ^ 2 := sq_nonneg _
      linarith
    have hp0 : p ⟨0, hN⟩ = 1 := by
      linarith [sq_eq_zero_iff.mp h0sq]
    have hsum0 : ∑ k : Fin (N - 1), (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2 = 0 := by
      linarith
    have hstep : ∀ k : Fin (N - 1), p ⟨k.1, by omega⟩ = p ⟨k.1 + 1, by omega⟩ := fun k ↦ by
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 k
        (Finset.mem_univ k)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hk)
    have hconst := eq_const_of_eq_succ hstep (Nat.zero_le u.1) u.2
    rw [← hconst, hp0]
  · intro hall
    simp [hall]

private lemma sum_ite_one_le_one_of_subsingleton {ι : Type*} [Fintype ι] (P : ι → Prop)
    [DecidablePred P] (huniq : ∀ a b, P a → P b → a = b) :
    ∑ a : ι, (if P a then (1 : ℝ) else 0) ≤ 1 := by
  have hcard : (Finset.univ.filter P).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦
      huniq a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hsum : ∑ a : ι, (if P a then (1 : ℝ) else 0) = ((Finset.univ.filter P).card : ℝ) := by
    simp
  rw [hsum]
  exact_mod_cast hcard

private lemma binary_diff_sq_sub_le_one {a b c d : ℝ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) :
    (c - d) ^ 2 ≤ (a - b) ^ 2 + 1 := by
  rcases binary_diff_sq_mem ha hb with h1 | h1 <;>
    rcases binary_diff_sq_mem hc hd with h2 | h2 <;> linarith

/-- Changing a single entry of a binary vector `p` increases `hcSitb hN` by at most `2`. -/
theorem hcSitb_single_update_le {N : ℕ} (hN : 0 < N) {p p' : Fin N → ℝ}
    (hp : UnitCommitment.IsBinaryVec p) (hp' : UnitCommitment.IsBinaryVec p')
    (hsingle : ∃ u, ∀ w, w ≠ u → p' w = p w) :
    hcSitb hN p' ≤ hcSitb hN p + 2 := by
  obtain ⟨u, hu⟩ := hsingle
  have hp_iff := (UnitCommitment.isBinaryVec_iff p).mp hp
  have hp'_iff := (UnitCommitment.isBinaryVec_iff p').mp hp'
  rw [hcSitb_eq_sum, hcSitb_eq_sum]
  by_cases hu0 : u.1 = 0
  · have hhead : (1 - p' ⟨0, hN⟩) ^ 2 ≤ (1 - p ⟨0, hN⟩) ^ 2 + 1 :=
      binary_diff_sq_sub_le_one (Or.inr rfl) (hp_iff ⟨0, hN⟩) (Or.inr rfl) (hp'_iff ⟨0, hN⟩)
    have hterm : ∀ k : Fin (N - 1),
        (p' ⟨k.1, by omega⟩ - p' ⟨k.1 + 1, by omega⟩) ^ 2 ≤
          (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2 + if k.1 = 0 then 1 else 0 := by
      intro k
      split_ifs with hk
      · exact binary_diff_sq_sub_le_one
          (hp_iff ⟨k.1, by omega⟩) (hp_iff ⟨k.1 + 1, by omega⟩)
          (hp'_iff ⟨k.1, by omega⟩) (hp'_iff ⟨k.1 + 1, by omega⟩)
      · have hk1 : (⟨k.1, by omega⟩ : Fin N) ≠ u := Fin.ext_iff.not.mpr (by dsimp; omega)
        have hk2 : (⟨k.1 + 1, by omega⟩ : Fin N) ≠ u := Fin.ext_iff.not.mpr (by dsimp; omega)
        rw [hu _ hk1, hu _ hk2, add_zero]
    have hsum :
        ∑ k : Fin (N - 1), (p' ⟨k.1, by omega⟩ - p' ⟨k.1 + 1, by omega⟩) ^ 2 ≤
          (∑ k : Fin (N - 1), (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2) + 1 := by
      calc
        ∑ k : Fin (N - 1), (p' ⟨k.1, by omega⟩ - p' ⟨k.1 + 1, by omega⟩) ^ 2
            ≤ ∑ k : Fin (N - 1),
                ((p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2 +
                  if k.1 = 0 then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (∑ k : Fin (N - 1), (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2) +
              ∑ k : Fin (N - 1), (if k.1 = 0 then (1 : ℝ) else 0) :=
            Finset.sum_add_distrib
        _ ≤ (∑ k : Fin (N - 1), (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2) + 1 := by
            linarith [sum_ite_one_le_one_of_subsingleton (fun k : Fin (N - 1) ↦ k.1 = 0)
              (fun a b ha hb ↦ Fin.ext (ha.trans hb.symm))]
    linarith
  · have h0ne : (⟨0, hN⟩ : Fin N) ≠ u := Fin.ext_iff.not.mpr (by dsimp; omega)
    have hhead : (1 - p' ⟨0, hN⟩) ^ 2 = (1 - p ⟨0, hN⟩) ^ 2 := by rw [hu _ h0ne]
    have hterm : ∀ k : Fin (N - 1),
        (p' ⟨k.1, by omega⟩ - p' ⟨k.1 + 1, by omega⟩) ^ 2 ≤
          (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2 +
            (if k.1 + 1 = u.1 then (1 : ℝ) else 0) + (if k.1 = u.1 then (1 : ℝ) else 0) := by
      intro k
      by_cases h1 : k.1 + 1 = u.1
      · have hle := binary_diff_sq_sub_le_one
          (hp_iff ⟨k.1, by omega⟩) (hp_iff ⟨k.1 + 1, by omega⟩)
          (hp'_iff ⟨k.1, by omega⟩) (hp'_iff ⟨k.1 + 1, by omega⟩)
        split_ifs <;> first | omega | linarith
      · by_cases h2 : k.1 = u.1
        · have hle := binary_diff_sq_sub_le_one
            (hp_iff ⟨k.1, by omega⟩) (hp_iff ⟨k.1 + 1, by omega⟩)
            (hp'_iff ⟨k.1, by omega⟩) (hp'_iff ⟨k.1 + 1, by omega⟩)
          split_ifs; linarith
        · have hk1 : (⟨k.1, by omega⟩ : Fin N) ≠ u := Fin.ext_iff.not.mpr (by dsimp; omega)
          have hk2 : (⟨k.1 + 1, by omega⟩ : Fin N) ≠ u := Fin.ext_iff.not.mpr (by dsimp; omega)
          split_ifs
          rw [hu _ hk1, hu _ hk2, add_zero, add_zero]
    have hs1 : ∑ k : Fin (N - 1), (if k.1 + 1 = u.1 then (1 : ℝ) else 0) ≤ 1 :=
      sum_ite_one_le_one_of_subsingleton (fun k : Fin (N - 1) ↦ k.1 + 1 = u.1)
        (fun a b ha hb ↦ Fin.ext (by omega))
    have hs2 : ∑ k : Fin (N - 1), (if k.1 = u.1 then (1 : ℝ) else 0) ≤ 1 :=
      sum_ite_one_le_one_of_subsingleton (fun k : Fin (N - 1) ↦ k.1 = u.1)
        (fun a b ha hb ↦ Fin.ext (by omega))
    have hsum :
        ∑ k : Fin (N - 1), (p' ⟨k.1, by omega⟩ - p' ⟨k.1 + 1, by omega⟩) ^ 2 ≤
          (∑ k : Fin (N - 1), (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2) + 2 := by
      calc
        ∑ k : Fin (N - 1), (p' ⟨k.1, by omega⟩ - p' ⟨k.1 + 1, by omega⟩) ^ 2
            ≤ ∑ k : Fin (N - 1),
                ((p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2 +
                  (if k.1 + 1 = u.1 then (1 : ℝ) else 0) +
                  (if k.1 = u.1 then (1 : ℝ) else 0)) :=
              Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (∑ k : Fin (N - 1), (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2) +
              (∑ k : Fin (N - 1), (if k.1 + 1 = u.1 then (1 : ℝ) else 0)) +
              (∑ k : Fin (N - 1), (if k.1 = u.1 then (1 : ℝ) else 0)) := by
            simp only [Finset.sum_add_distrib]
        _ ≤ (∑ k : Fin (N - 1), (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2) + 2 := by
            linarith
    linarith

end ConnectivityPenalty

/-! ### Section 2: Prefix-Set Characterization and Path Isomorphisms -/

section PrefixCharacterization

/-- Canonical prefix vertex set `{u : Fin N | u.1 < m}` of `SimpleGraph.pathGraph N`. -/
def pathPrefixSet (N m : ℕ) : Set (Fin N) := {u | u.1 < m}

lemma pathPrefixSet_def (N m : ℕ) : pathPrefixSet N m = {u : Fin N | u.1 < m} := by rfl

@[simp, grind =] lemma mem_pathPrefixSet {N m : ℕ} {u : Fin N} :
    u ∈ pathPrefixSet N m ↔ u.1 < m := Iff.rfl

@[simp] theorem pathPrefixSet_univ (N : ℕ) : pathPrefixSet N N = Set.univ := by
  ext u
  simp [u.2]

/-- The cardinality `(pathPrefixSet N m).ncard` equals `m` whenever `m ≤ N`. -/
theorem ncard_pathPrefixSet {N m : ℕ} (hm : m ≤ N) : (pathPrefixSet N m).ncard = m := by
  let f : Fin m → Fin N := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hm⟩
  have hfinj : Function.Injective f := fun a b h ↦ Fin.ext (Fin.mk.inj h)
  have hset : pathPrefixSet N m = (Finset.univ.image f : Set (Fin N)) := by
    ext u
    simp only [mem_pathPrefixSet, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, f]
    exact ⟨fun hu ↦ ⟨⟨u.1, hu⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hfinj, Finset.card_fin]

/-- Any binary vector supported on `A` equals `isoIndP A`. -/
theorem eq_isoIndP_of_iff {V₁ : Type*} {p : V₁ → ℝ} (hp : UnitCommitment.IsBinaryVec p)
    {A : Set V₁} (h : ∀ u, p u = 1 ↔ u ∈ A) : p = isoIndP A := by
  classical
  ext u
  rw [isoIndP_apply]
  split_ifs with hu
  · exact (h u).mpr hu
  · exact ((UnitCommitment.isBinaryVec_iff p).mp hp u).resolve_right (fun h1 ↦ hu ((h u).mp h1))

/-- For a binary vector `p` matching the prefix `u.1 < m` with `1 ≤ m ≤ N`, `hcSitb hN p` equals
`0` if `m = N` and `1` otherwise. -/
theorem hcSitb_of_iff_lt {N m : ℕ} (hN : 0 < N) (hm1 : 1 ≤ m) (hmN : m ≤ N) {p : Fin N → ℝ}
    (hp : UnitCommitment.IsBinaryVec p) (hmem : ∀ u : Fin N, p u = 1 ↔ u.1 < m) :
    hcSitb hN p = if m = N then 0 else 1 := by
  have hp0 : ∀ u : Fin N, ¬(u.1 < m) → p u = 0 := fun u hu ↦
    ((UnitCommitment.isBinaryVec_iff p).mp hp u).resolve_right (mt (hmem u).mp hu)
  rw [hcSitb_eq_sum]
  have hhead : p ⟨0, hN⟩ = 1 := (hmem ⟨0, hN⟩).mpr (by dsimp; omega)
  rw [hhead, sub_self, zero_pow two_ne_zero, zero_add]
  by_cases hm_eq : m = N
  · subst hm_eq
    simp only [↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk1 : p ⟨k.1, by omega⟩ = 1 := (hmem _).mpr (by dsimp; omega)
    have hk2 : p ⟨k.1 + 1, by omega⟩ = 1 := (hmem _).mpr (by dsimp; omega)
    rw [hk1, hk2, sub_self, zero_pow two_ne_zero]
  · simp only [hm_eq, ↓reduceIte]
    have hm_lt : m < N := lt_of_le_of_ne hmN hm_eq
    let k₀ : Fin (N - 1) := ⟨m - 1, by omega⟩
    rw [Finset.sum_eq_single k₀]
    · have hk1 : p ⟨k₀.1, by omega⟩ = 1 := (hmem _).mpr (by dsimp [k₀]; omega)
      have hk2 : p ⟨k₀.1 + 1, by omega⟩ = 0 := hp0 _ (by dsimp [k₀]; omega)
      rw [hk1, hk2]; norm_num
    · intro k _ hkne
      have hne_val : k.1 ≠ m - 1 := fun h ↦ hkne (Fin.ext h)
      by_cases hk_lt : k.1 + 1 < m
      · have hk1 : p ⟨k.1, by omega⟩ = 1 := (hmem _).mpr (by dsimp; omega)
        have hk2 : p ⟨k.1 + 1, by omega⟩ = 1 := (hmem _).mpr (by dsimp; omega)
        rw [hk1, hk2, sub_self, zero_pow two_ne_zero]
      · have hk1 : p ⟨k.1, by omega⟩ = 0 := hp0 _ (by dsimp; omega)
        have hk2 : p ⟨k.1 + 1, by omega⟩ = 0 := hp0 _ (by dsimp; omega)
        rw [hk1, hk2, sub_self, zero_pow two_ne_zero]
    · intro hnot
      exact absurd (Finset.mem_univ k₀) hnot

/-- Exact value of `hcSitb` on the prefix indicator `isoIndP (pathPrefixSet N m)` for
`1 ≤ m ≤ N`: `0` if `m = N` and `1` otherwise. -/
theorem hcSitb_isoIndP_pathPrefixSet {N m : ℕ} (hN : 0 < N) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    hcSitb hN (isoIndP (pathPrefixSet N m)) = if m = N then 0 else 1 := by
  classical
  refine hcSitb_of_iff_lt hN hm1 hmN (isBinaryVec_isoIndP _) fun u ↦ ?_
  rw [isoIndP_apply, mem_pathPrefixSet]
  split_ifs with hu
  · simp [hu]
  · simp [hu]

private lemma exists_diff_of_ne {N : ℕ} {p : Fin N → ℝ} {a b : ℕ} (hab : a < b) (hb : b < N)
    (hne : p ⟨a, lt_trans hab hb⟩ ≠ p ⟨b, hb⟩) :
    ∃ k : Fin (N - 1), a ≤ k.1 ∧ k.1 < b ∧ p ⟨k.1, by omega⟩ ≠ p ⟨k.1 + 1, by omega⟩ := by
  by_contra hnone
  push Not at hnone
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_of_lt hab)
  subst hd
  have hwalk : ∀ (m : ℕ) (hm : m ≤ d), p ⟨a, lt_trans hab hb⟩ = p ⟨a + m, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have hk := hnone ⟨a + m, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      exact h1.trans hk
  exact hne (hwalk d le_rfl)

/-- If a nonzero binary vector `p` satisfies `hcSitb hN p ≤ 1`, then `p` is the indicator of a
nonempty prefix `{u : Fin N | u.1 < m}` with `1 ≤ m ≤ N`. -/
theorem hcSitb_le_one_of_ne_zero {N : ℕ} (hN : 0 < N) {p : Fin N → ℝ}
    (hp : UnitCommitment.IsBinaryVec p) (hle : hcSitb hN p ≤ 1) (hne : ∃ u, p u = 1) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ∧ ∀ u : Fin N, p u = 1 ↔ u.1 < m := by
  obtain ⟨u₀, hu₀⟩ := hne
  have hp_iff := (UnitCommitment.isBinaryVec_iff p).mp hp
  rw [hcSitb_eq_sum] at hle
  have hp0 : p ⟨0, hN⟩ = 1 := by
    by_contra h0ne
    have h0eq : p ⟨0, hN⟩ = 0 := (hp_iff ⟨0, hN⟩).resolve_right h0ne
    have hsum0 : ∑ k : Fin (N - 1), (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2 = 0 := by
      have h1 : (1 - p ⟨0, hN⟩) ^ 2 = 1 := by rw [h0eq]; norm_num
      have hs_nonneg : 0 ≤ ∑ k : Fin (N - 1), (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hstep : ∀ k : Fin (N - 1), p ⟨k.1, by omega⟩ = p ⟨k.1 + 1, by omega⟩ := fun k ↦ by
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 k
        (Finset.mem_univ k)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hk)
    have hconst := eq_const_of_eq_succ hstep (Nat.zero_le u₀.1) u₀.2
    linarith
  have hsum_le : ∑ k : Fin (N - 1), (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2 ≤ 1 := by
    have h0sq : (1 - p ⟨0, hN⟩) ^ 2 = 0 := by rw [hp0]; norm_num
    linarith
  have hanti : ∀ a b : Fin N, a.1 ≤ b.1 → p a = 0 → p b = 0 := by
    intro a b hab ha0
    by_contra hbne
    have hb1 : p b = 1 := (hp_iff b).resolve_left hbne
    have hab_lt : a.1 < b.1 := by
      rcases lt_or_eq_of_le hab with hlt | heq
      · exact hlt
      · obtain rfl := Fin.ext heq
        linarith
    have ha_pos : 0 < a.1 := by
      by_contra ha0'
      have ha_eq : a = ⟨0, hN⟩ := Fin.ext (by dsimp; omega)
      rw [ha_eq, hp0] at ha0
      norm_num at ha0
    have hne0a : p ⟨0, lt_trans ha_pos a.2⟩ ≠ p ⟨a.1, a.2⟩ := by
      change p ⟨0, hN⟩ ≠ p a
      rw [hp0, ha0]
      norm_num
    have hneab : p ⟨a.1, lt_trans hab_lt b.2⟩ ≠ p ⟨b.1, b.2⟩ := by
      change p a ≠ p b
      rw [ha0, hb1]
      norm_num
    obtain ⟨k₁, _, hk1_lt, hk1_ne⟩ := exists_diff_of_ne ha_pos a.2 hne0a
    obtain ⟨k₂, hk2_ge, _, hk2_ne⟩ := exists_diff_of_ne hab_lt b.2 hneab
    have hk_ne : k₁ ≠ k₂ := Fin.ext_iff.not.mpr (by omega)
    have hsq1 : (p ⟨k₁.1, by omega⟩ - p ⟨k₁.1 + 1, by omega⟩) ^ 2 = 1 := by
      rcases hp_iff ⟨k₁.1, by omega⟩ with h | h <;>
        rcases hp_iff ⟨k₁.1 + 1, by omega⟩ with h' | h'
      · exact absurd (h.trans h'.symm) hk1_ne
      · rw [h, h']; norm_num
      · rw [h, h']; norm_num
      · exact absurd (h.trans h'.symm) hk1_ne
    have hsq2 : (p ⟨k₂.1, by omega⟩ - p ⟨k₂.1 + 1, by omega⟩) ^ 2 = 1 := by
      rcases hp_iff ⟨k₂.1, by omega⟩ with h | h <;>
        rcases hp_iff ⟨k₂.1 + 1, by omega⟩ with h' | h'
      · exact absurd (h.trans h'.symm) hk2_ne
      · rw [h, h']; norm_num
      · rw [h, h']; norm_num
      · exact absurd (h.trans h'.symm) hk2_ne
    have hle_sum :
        (∑ k ∈ ({k₁, k₂} : Finset (Fin (N - 1))),
            (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2) ≤
          ∑ k : Fin (N - 1), (p ⟨k.1, by omega⟩ - p ⟨k.1 + 1, by omega⟩) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {k₁, k₂})
        (fun _ _ _ ↦ sq_nonneg _)
    rw [Finset.sum_pair hk_ne, hsq1, hsq2] at hle_sum
    linarith
  by_cases hall : ∀ u : Fin N, p u = 1
  · exact ⟨N, hN, le_rfl, fun u ↦ ⟨fun _ ↦ u.2, fun _ ↦ hall u⟩⟩
  · push Not at hall
    have hzero_nonempty : (Finset.univ.filter fun u : Fin N ↦ p u = 0).Nonempty := by
      obtain ⟨u, hu⟩ := hall
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, (hp_iff u).resolve_right hu⟩⟩
    let umin := (Finset.univ.filter fun u : Fin N ↦ p u = 0).min' hzero_nonempty
    have humin_mem : p umin = 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hzero_nonempty)).2
    have humin_min : ∀ u : Fin N, p u = 0 → umin ≤ u := fun u hu ↦
      Finset.min'_le _ u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
    refine ⟨umin.1, ?_, le_of_lt umin.2, fun u ↦ ?_⟩
    · by_contra h0
      have humin0 : umin = ⟨0, hN⟩ := Fin.ext (by dsimp; omega)
      rw [humin0, hp0] at humin_mem
      norm_num at humin_mem
    · constructor
      · intro hu1
        by_contra hge
        have hanti_u := hanti umin u (by omega) humin_mem
        linarith
      · intro hlt
        by_contra hu_ne1
        have hu0' : p u = 0 := (hp_iff u).resolve_right hu_ne1
        have hle_u := humin_min u hu0'
        exact absurd hlt (not_lt_of_ge hle_u)

/-- Canonical graph isomorphism `SimpleGraph.pathGraph m ≃g (SimpleGraph.pathGraph N).induce
(pathPrefixSet N m)` for `m ≤ N`. -/
def pathGraphIsoInducePrefix {N m : ℕ} (hm : m ≤ N) :
    SimpleGraph.pathGraph m ≃g (SimpleGraph.pathGraph N).induce (pathPrefixSet N m) where
  toFun i := ⟨⟨i.1, lt_of_lt_of_le i.2 hm⟩, mem_pathPrefixSet.mpr i.2⟩
  invFun u := ⟨u.1.1, mem_pathPrefixSet.mp u.2⟩
  left_inv _ := Fin.ext rfl
  right_inv _ := Subtype.ext (Fin.ext rfl)
  map_rel_iff' := by simp [SimpleGraph.pathGraph_adj]

@[simp, grind =] lemma pathGraphIsoInducePrefix_apply {N m : ℕ} (hm : m ≤ N) (i : Fin m) :
    pathGraphIsoInducePrefix hm i = ⟨⟨i.1, lt_of_lt_of_le i.2 hm⟩, mem_pathPrefixSet.mpr i.2⟩ := by
  rfl

@[simp, grind =] lemma pathGraphIsoInducePrefix_symm_apply {N m : ℕ} (hm : m ≤ N)
    (u : pathPrefixSet N m) :
    (pathGraphIsoInducePrefix hm).symm u = ⟨u.1.1, mem_pathPrefixSet.mp u.2⟩ := by
  rfl

/-- Every nonempty prefix induced subgraph `(SimpleGraph.pathGraph N).induce (pathPrefixSet N m)`
(`1 ≤ m ≤ N`) is connected. -/
theorem connected_induce_pathPrefixSet {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ((SimpleGraph.pathGraph N).induce (pathPrefixSet N m)).Connected :=
  (pathGraphIsoInducePrefix hmN).connected_iff.mp (SimpleGraph.connected_pathGraph.mpr (by omega))

/-- Lifting an induced path embedding `f : SimpleGraph.pathGraph k ↪g G₂` (`k ≤ N`) to a graph
isomorphism from `(SimpleGraph.pathGraph N).induce (pathPrefixSet N k)` onto
`G₂.induce (Set.range f)`. -/
theorem pathGraph_embedding_lift {V₂ : Type*} {G₂ : SimpleGraph V₂} {N k : ℕ} (hk : k ≤ N)
    (f : SimpleGraph.pathGraph k ↪g G₂) :
    Nonempty ((SimpleGraph.pathGraph N).induce (pathPrefixSet N k) ≃g G₂.induce (Set.range f)) :=
  ⟨((pathGraphIsoInducePrefix hk).symm.trans (SimpleGraph.induceUnivIso _).symm).trans
    (embeddingToInduceIso f)⟩

end PrefixCharacterization

/-! ### Section 3: Quadratic Matrix Bridge for `hcSitb` -/

section PenaltyMatrixBridge

/-- Symmetric quadratic matrix realizing `δ * hcSitb hN p` via `Optimization.Qubo.quboObj`. -/
noncomputable def sitbPenaltyMatrix (N : ℕ) (δ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun u v ↦
    if u = v then
      δ * ((if u.1 = 0 then (1 : ℝ) else 0) + ((SimpleGraph.pathGraph N).degree u : ℝ))
    else if (SimpleGraph.pathGraph N).Adj u v then -δ
    else 0

lemma sitbPenaltyMatrix_def (N : ℕ) (δ : ℝ) :
    sitbPenaltyMatrix N δ =
      Matrix.of fun u v ↦
        if u = v then
          δ * ((if u.1 = 0 then (1 : ℝ) else 0) + ((SimpleGraph.pathGraph N).degree u : ℝ))
        else if (SimpleGraph.pathGraph N).Adj u v then -δ
        else 0 := by
  rfl

@[simp, grind =] lemma sitbPenaltyMatrix_apply (N : ℕ) (δ : ℝ) (u v : Fin N) :
    sitbPenaltyMatrix N δ u v =
      if u = v then
        δ * ((if u.1 = 0 then (1 : ℝ) else 0) + ((SimpleGraph.pathGraph N).degree u : ℝ))
      else if (SimpleGraph.pathGraph N).Adj u v then -δ
      else 0 := by
  rfl

/-- Linear vector realizing `δ * hcSitb hN p` via `Optimization.Qubo.quboObj`. -/
def sitbPenaltyLinear (N : ℕ) (hN : 0 < N) (δ : ℝ) : Fin N → ℝ :=
  fun u ↦ if u = ⟨0, hN⟩ then -2 * δ else 0

lemma sitbPenaltyLinear_def (N : ℕ) (hN : 0 < N) (δ : ℝ) :
    sitbPenaltyLinear N hN δ = fun u ↦ if u = ⟨0, hN⟩ then -2 * δ else 0 := by
  rfl

@[simp, grind =] lemma sitbPenaltyLinear_apply (N : ℕ) (hN : 0 < N) (δ : ℝ) (u : Fin N) :
    sitbPenaltyLinear N hN δ u = if u.1 = 0 then -2 * δ else 0 := by
  simp [sitbPenaltyLinear, Fin.ext_iff]

/-- Constant offset `δ` realizing `δ * hcSitb hN p` via `Optimization.Qubo.quboObj`. -/
def sitbPenaltyConst (δ : ℝ) : ℝ := δ

lemma sitbPenaltyConst_def (δ : ℝ) : sitbPenaltyConst δ = δ := by rfl

/-- `sitbPenaltyMatrix N δ` is symmetric. -/
theorem isSymm_sitbPenaltyMatrix (N : ℕ) (δ : ℝ) : (sitbPenaltyMatrix N δ).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, sitbPenaltyMatrix_apply]
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp [huv, hvu, (SimpleGraph.pathGraph N).adj_comm]

private lemma two_mul_sum_edgeFinset_lift {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (f : V → V → ℝ) (hf : ∀ u v, f u v = f v u) :
    2 * ∑ e ∈ H.edgeFinset, Sym2.lift (β := ℝ) ⟨f, hf⟩ e =
      ∑ u : V, ∑ v : V, if H.Adj u v then f u v else (0 : ℝ) := by
  classical
  let S : Finset (V × V) := Finset.univ.filter fun p ↦ H.Adj p.1 p.2
  have hrhs : (∑ u : V, ∑ v : V, if H.Adj u v then f u v else (0 : ℝ)) =
      ∑ p ∈ S, f p.1 p.2 := by
    rw [← Fintype.sum_prod_type (fun p : V × V ↦ if H.Adj p.1 p.2 then f p.1 p.2 else (0 : ℝ)),
      Finset.sum_filter]
  have hfib_sum : (∑ e ∈ H.edgeFinset, ∑ p ∈ S with s(p.1, p.2) = e, f p.1 p.2) =
      ∑ p ∈ S, f p.1 p.2 :=
    Finset.sum_fiberwise_of_maps_to
      (fun p hp ↦ H.mem_edgeFinset.mpr (H.mem_edgeSet.mp (Finset.mem_filter.mp hp).2)) _
  rw [hrhs, ← hfib_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : H.Adj u v := H.mem_edgeFinset.mp he
    have hfib : S.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext ⟨a, b⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq, Sym2.rel_iff',
        Prod.mk.injEq, Prod.swap_prod_mk, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
    rw [hfib, Finset.sum_pair (fun h ↦ hadj.ne (Prod.mk.inj h).1)]
    change 2 * f u v = f u v + f v u
    rw [hf v u, two_mul]

private lemma sum_edgeFinset_sub_sq {N : ℕ} (p : Fin N → ℝ) :
    ∑ e ∈ (SimpleGraph.pathGraph N).edgeFinset,
        Sym2.lift ⟨fun u v ↦ (p u - p v) ^ 2, fun _ _ ↦ by ring⟩ e =
      (∑ u : Fin N, ((SimpleGraph.pathGraph N).degree u : ℝ) * p u * p u) -
        ∑ u : Fin N, ∑ v : Fin N,
          if (SimpleGraph.pathGraph N).Adj u v then p u * p v else 0 := by
  let G := SimpleGraph.pathGraph N
  have h2 := two_mul_sum_edgeFinset_lift G (fun u v ↦ (p u - p v) ^ 2) (fun _ _ ↦ by ring)
  have hdeg : ∀ u : Fin N,
      ∑ v : Fin N, (if G.Adj u v then (1 : ℝ) else 0) = (G.degree u : ℝ) := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    simp
  have hleft :
      (∑ u : Fin N, ∑ v : Fin N, if G.Adj u v then p u ^ 2 else 0) =
        ∑ u : Fin N, (G.degree u : ℝ) * p u * p u := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hmul : (∑ v : Fin N, if G.Adj u v then p u ^ 2 else 0) =
        (∑ v : Fin N, if G.Adj u v then (1 : ℝ) else 0) * p u ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
    rw [hmul, hdeg u]
    ring
  have hright :
      (∑ u : Fin N, ∑ v : Fin N, if G.Adj u v then p v ^ 2 else 0) =
        ∑ v : Fin N, (G.degree v : ℝ) * p v * p v := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hcongr : (∑ u : Fin N, if G.Adj u v then p v ^ 2 else 0) =
        ∑ u : Fin N, if G.Adj v u then p v ^ 2 else 0 :=
      Finset.sum_congr rfl fun u _ ↦ by simp only [G.adj_comm]
    have hmul : (∑ u : Fin N, if G.Adj v u then p v ^ 2 else 0) =
        (∑ u : Fin N, if G.Adj v u then (1 : ℝ) else 0) * p v ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> ring
    rw [hcongr, hmul, hdeg v]
    ring
  have hexpand :
      (∑ u : Fin N, ∑ v : Fin N, if G.Adj u v then (p u - p v) ^ 2 else 0) =
        (∑ u : Fin N, ∑ v : Fin N, if G.Adj u v then p u ^ 2 else 0) +
          (∑ u : Fin N, ∑ v : Fin N, if G.Adj u v then p v ^ 2 else 0) -
          2 * ∑ u : Fin N, ∑ v : Fin N, if G.Adj u v then p u * p v else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
  rw [hexpand, hleft, hright] at h2
  linarith

/-- Exact quadratic identity realizing `δ * hcSitb hN p` as `Optimization.Qubo.quboObj` for all
real vectors `p : Fin N → ℝ`. -/
theorem quboObj_sitbPenalty_eq {N : ℕ} (hN : 0 < N) (δ : ℝ) (p : Fin N → ℝ) :
    Optimization.Qubo.quboObj (sitbPenaltyMatrix N δ) (sitbPenaltyLinear N hN δ)
        (sitbPenaltyConst δ) p =
      δ * hcSitb hN p := by
  rw [Optimization.Qubo.quboObj_eq_sum, hcSitb_def, sum_edgeFinset_sub_sq, sitbPenaltyConst_def]
  have hsplit :
      (∑ u : Fin N, ∑ v : Fin N, sitbPenaltyMatrix N δ u v * p u * p v) =
        δ * (p ⟨0, hN⟩) ^ 2 +
          δ * (∑ u : Fin N, ((SimpleGraph.pathGraph N).degree u : ℝ) * p u * p u) -
          δ * ∑ u : Fin N, ∑ v : Fin N,
            if (SimpleGraph.pathGraph N).Adj u v then p u * p v else 0 := by
    have hdiag_and_adj :
        ∀ u v : Fin N, sitbPenaltyMatrix N δ u v * p u * p v =
          (if u = v ∧ u.1 = 0 then δ * p u * p v else 0) +
          (if u = v then δ * ((SimpleGraph.pathGraph N).degree u : ℝ) * p u * p v else 0) -
          (if (SimpleGraph.pathGraph N).Adj u v then δ * (p u * p v) else 0) := by
      intro u v
      rw [sitbPenaltyMatrix_apply]
      by_cases huv : u = v
      · subst huv
        (by_cases hu0 : u.1 = 0 <;> simp [hu0]); ring
      · (by_cases hadj : (SimpleGraph.pathGraph N).Adj u v <;> simp [huv, hadj]); ring
    simp_rw [hdiag_and_adj, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ u : Fin N, ∑ v : Fin N, if u = v ∧ u.1 = 0 then δ * p u * p v else 0) =
        δ * (p ⟨0, hN⟩) ^ 2 := by
      have hinner : ∀ u : Fin N,
          (∑ v : Fin N, if u = v ∧ u.1 = 0 then δ * p u * p v else 0) =
            if u = ⟨0, hN⟩ then δ * (p ⟨0, hN⟩) ^ 2 else 0 := by
        intro u
        by_cases hu : u = ⟨0, hN⟩
        · subst hu
          simp [sq, mul_assoc]
        · have hu0 : u.1 ≠ 0 := fun h ↦ hu (Fin.ext h)
          simp [hu, hu0]
      simp [hinner]
    have h2 :
        (∑ u : Fin N, ∑ v : Fin N,
          if u = v then δ * ((SimpleGraph.pathGraph N).degree u : ℝ) * p u * p v else 0) =
        δ * ∑ u : Fin N, ((SimpleGraph.pathGraph N).degree u : ℝ) * p u * p u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      simp [mul_assoc]
    have h3 :
        (∑ u : Fin N, ∑ v : Fin N,
          if (SimpleGraph.pathGraph N).Adj u v then δ * (p u * p v) else 0) =
        δ * ∑ u : Fin N, ∑ v : Fin N,
          if (SimpleGraph.pathGraph N).Adj u v then p u * p v else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
    rw [h1, h2, h3]
  have hlin : (∑ u : Fin N, sitbPenaltyLinear N hN δ u * p u) = -2 * δ * p ⟨0, hN⟩ := by
    have hcongr : (∑ u : Fin N, sitbPenaltyLinear N hN δ u * p u) =
        ∑ u : Fin N, if u = ⟨0, hN⟩ then -2 * δ * p ⟨0, hN⟩ else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [sitbPenaltyLinear_apply]
      by_cases hu : u = ⟨0, hN⟩
      · subst hu; simp
      · have hu0 : u.1 ≠ 0 := fun h ↦ hu (Fin.ext h)
        simp [hu, hu0]
    rw [hcongr]
    simp
  rw [hsplit, hlin]
  ring

end PenaltyMatrixBridge

/-! ### Section 4: Hypercube Non-Hamiltonian-Induced-Path Lemma and Variable Count -/

section HypercubeBounds

/-- For `2 ≤ n`, the hypercube graph `SimpleGraph.hypercubeGraph n` admits no induced path
embedding of all `2 ^ n` vertices `SimpleGraph.pathGraph (2 ^ n)`. -/
theorem not_embedding_pathGraph_pow_two_hypercube {n : ℕ} (hn : 2 ≤ n) :
    ¬ Nonempty (SimpleGraph.pathGraph (2 ^ n) ↪g SimpleGraph.hypercubeGraph n) := by
  rintro ⟨f⟩
  have hcard : Fintype.card (Fin (2 ^ n)) = Fintype.card (Fin n → Bool) := by
    simp [Fintype.card_pi]
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard⟩).2
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  let v₀ : Fin (2 ^ n) := ⟨0, hpos⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := Fin.ext_iff.not.mpr (by dsimp [i₀, i₁]; omega)
  let y₀ : Fin n → Bool := Function.update (f v₀) i₀ (!(f v₀ i₀))
  let y₁ : Fin n → Bool := Function.update (f v₀) i₁ (!(f v₀ i₁))
  have hadj₀ : (SimpleGraph.hypercubeGraph n).Adj (f v₀) y₀ :=
    SimpleGraph.adj_hypercubeGraph_update (f v₀) i₀ (Bool.not_ne_self _)
  have hadj₁ : (SimpleGraph.hypercubeGraph n).Adj (f v₀) y₁ :=
    SimpleGraph.adj_hypercubeGraph_update (f v₀) i₁ (Bool.not_ne_self _)
  obtain ⟨w₀, hw₀⟩ := hsurj y₀
  obtain ⟨w₁, hw₁⟩ := hsurj y₁
  have hpadj₀ : (SimpleGraph.pathGraph (2 ^ n)).Adj v₀ w₀ :=
    f.map_rel_iff.mp (hw₀ ▸ hadj₀)
  have hpadj₁ : (SimpleGraph.pathGraph (2 ^ n)).Adj v₀ w₁ :=
    f.map_rel_iff.mp (hw₁ ▸ hadj₁)
  rw [SimpleGraph.pathGraph_adj] at hpadj₀ hpadj₁
  have hw_eq : w₀ = w₁ := by
    apply Fin.ext
    rcases hpadj₀ with h0 | h0 <;> rcases hpadj₁ with h1 | h1 <;> dsimp [v₀] at * <;> omega
  have hy_eq : y₀ = y₁ := by rw [← hw₀, ← hw₁, hw_eq]
  have hcoord := congrFun hy_eq i₀
  simp only [y₀, y₁, Function.update_self, Function.update_of_ne hi_ne] at hcoord
  exact Bool.not_ne_self (f v₀ i₀) hcoord

/-- Variable count of the SITB QUBO formulation: `|V₁ × V₂ ⊕ V₁ ⊕ V₂| = 2^(2n) + 2^(n+1)`. -/
theorem card_sitbCubeVars (n : ℕ) :
    Fintype.card ((Fin (2 ^ n) × (Fin n → Bool)) ⊕ Fin (2 ^ n) ⊕ (Fin n → Bool)) =
      2 ^ (2 * n) + 2 ^ (n + 1) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
    Fintype.card_bool, Finset.prod_const, Finset.card_univ]
  rw [← pow_add, ← two_mul, pow_succ]
  ring

end HypercubeBounds

end Papers.arxiv_2409_04476
