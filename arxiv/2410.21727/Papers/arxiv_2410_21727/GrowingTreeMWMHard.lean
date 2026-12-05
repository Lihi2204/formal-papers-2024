module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianle Jiang, Yuhao Zhang, "Edge Arrival
   Online Matching: The Power of Free Disposal on Acyclic Graphs", arXiv:2410.21727,
   https://arxiv.org/abs/2410.21727. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21727.OnlineAlgs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online Maximum Weight Matching on Growing Trees: Ordinal Hardness (Theorem 5)

Formalization of Section 6.2 (`main.tex:1020-1099`) of Jiang–Zhang (`arXiv:2410.21727`):

* The pair of ordinally indistinguishable weighted growing-tree instances `mwmHardInst1`
  (`I_1(n, ε)`) and `mwmHardInst2` (`I_2(n, C)`).
* **Theorem 5** (`thm:weightedhard`, `main.tex:1024-1099`): no ordinal fractional algorithm,
  ordinal stepwise randomized algorithm, or ordinal distribution-over-deterministic randomized
  algorithm can be better than `1/2`-competitive for MWM on Growing Trees.

## Main definitions

* `Papers.arxiv_2410_21727.mwmHardEdge`: underlying edge sequence of `I_1` and `I_2`.
* `Papers.arxiv_2410_21727.mwmHardInst1`: weighted instance `I_1(n, ε)`.
* `Papers.arxiv_2410_21727.mwmHardInst2`: weighted instance `I_2(n, C)`.

## Main results

* `Papers.arxiv_2410_21727.mwmHardInst_sameWeightOrder`: `I_1(n, ε)` and `I_2(n, C)` induce the
  exact same pairwise weight ordering whenever `ε > 0` and `C > 1`.
* `Papers.arxiv_2410_21727.thm_weighted_growingTree_hard_frac`,
  `Papers.arxiv_2410_21727.thm_weighted_growingTree_hard_rand`,
  `Papers.arxiv_2410_21727.thm_weighted_growingTree_hard_distDet`: Theorem 5
  (`thm:weightedhard`).
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2410_21727

section WeightedGrowingTreeHardness

variable {V : Type*}

/-- Edge at arrival position `p` in the Section 6.2 hard tree (`main.tex:1027`):
for `p = 2*i` this is the leaf edge `(u_i, v_i) = (vert (2*i), vert (2*i + 1))`, and
for `p = 2*i + 1` this is the spine edge `(u_i, u_{i+1}) = (vert (2*i), vert (2*i + 2))`. -/
def mwmHardEdge (vert : ℕ ↪ V) (p : ℕ) : Sym2 V :=
  s(vert (2 * (p / 2)), vert (p + 1))

/-- Ordinal rank of arrival position `p`: `i` for `(u_i, v_i)` (`p = 2*i`) and `i + 1` for
`(u_i, u_{i+1})` (`p = 2*i + 1`). -/
def mwmHardRank (p : ℕ) : ℕ :=
  (p + 1) / 2

/-- Hard instance `I_1(n, ε)` (`main.tex:1027`): edge `p` has weight `1 + mwmHardRank p * ε`. -/
noncomputable def mwmHardInst1 (vert : ℕ ↪ V) (n : ℕ) (ε : ℝ) : List (Sym2 V × ℝ) :=
  (List.range (2 * n)).map fun p ↦ (mwmHardEdge vert p, 1 + (mwmHardRank p : ℝ) * ε)

/-- Hard instance `I_2(n, C)` (`main.tex:1027`): edge `p` has weight `C ^ (mwmHardRank p)`. -/
noncomputable def mwmHardInst2 (vert : ℕ ↪ V) (n : ℕ) (C : ℝ) : List (Sym2 V × ℝ) :=
  (List.range (2 * n)).map fun p ↦ (mwmHardEdge vert p, C ^ (mwmHardRank p))

private theorem mwmHardEdge_inj (vert : ℕ ↪ V) : Function.Injective (mwmHardEdge vert) := by
  intro p q heq
  unfold mwmHardEdge at heq
  rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
  · have := vert.injective h2; omega
  · have := vert.injective h1; have := vert.injective h2; omega

private theorem mwmHardEdges_growingTree (vert : ℕ ↪ V) (m : ℕ) :
    IsGrowingTreeArrival ((List.range m).map (mwmHardEdge vert)) := by
  have hact : ∀ k, 1 ≤ k → ∀ w,
      w ∈ activeVerts ((List.range k).map (mwmHardEdge vert)) ↔ ∃ j ≤ k, w = vert j := by
    intro k hk w
    rw [mem_activeVerts_iff]
    constructor
    · rintro ⟨e, he, hwe⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      rw [List.mem_range] at hp
      rw [mwmHardEdge, Sym2.mem_iff] at hwe
      rcases hwe with rfl | rfl
      · exact ⟨2 * (p / 2), by omega, rfl⟩
      · exact ⟨p + 1, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hj0 : j = 0
      · subst hj0
        exact ⟨mwmHardEdge vert 0, List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩,
          by simp [mwmHardEdge]⟩
      · refine ⟨mwmHardEdge vert (j - 1),
          List.mem_map.mpr ⟨j - 1, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
        rw [mwmHardEdge, Nat.sub_add_cancel (by omega : 1 ≤ j)]; simp
  refine ⟨⟨(List.nodup_range).map (mwmHardEdge_inj vert), fun e he ↦ ?_⟩, fun i hi hlen ↦ ?_⟩
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
    rw [mwmHardEdge, Sym2.mk_isDiag_iff]
    intro h; have := vert.injective h; omega
  · rw [List.length_map, List.length_range] at hlen
    refine ⟨vert (2 * (i / 2)), vert (i + 1), ?_, ?_, ?_⟩
    · simp [mwmHardEdge]
    · rw [← List.map_take, List.take_range, min_eq_left (le_of_lt hlen), hact i hi]
      exact ⟨2 * (i / 2), by omega, rfl⟩
    · rw [← List.map_take, List.take_range, min_eq_left (le_of_lt hlen), hact i hi]
      rintro ⟨j, hj, heq⟩; have := vert.injective heq; omega

theorem mwmHardInst1_valid (vert : ℕ ↪ V) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsWeightedGrowingTreeArrival (mwmHardInst1 vert n ε) := by
  refine ⟨?_, fun p hp ↦ ?_⟩
  · have hE : arrivalEdges (mwmHardInst1 vert n ε) =
        (List.range (2 * n)).map (mwmHardEdge vert) := by
      rw [arrivalEdges_eq_map, mwmHardInst1, List.map_map]; rfl
    rw [hE]; exact mwmHardEdges_growingTree vert (2 * n)
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    dsimp only; positivity

theorem mwmHardInst2_valid (vert : ℕ ↪ V) (n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    IsWeightedGrowingTreeArrival (mwmHardInst2 vert n C) := by
  refine ⟨?_, fun p hp ↦ ?_⟩
  · have hE : arrivalEdges (mwmHardInst2 vert n C) =
        (List.range (2 * n)).map (mwmHardEdge vert) := by
      rw [arrivalEdges_eq_map, mwmHardInst2, List.map_map]; rfl
    rw [hE]; exact mwmHardEdges_growingTree vert (2 * n)
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hp
    dsimp only; positivity

/-- `I_1(n, ε)` and `I_2(n, C)` have identical underlying edge sequences and identical pairwise
weight orderings whenever `ε > 0` and `C > 1` (`main.tex:1078`). -/
theorem mwmHardInst_sameWeightOrder (vert : ℕ ↪ V) (n : ℕ) {ε C : ℝ} (hε : 0 < ε) (hC : 1 < C) :
    SameWeightOrder (mwmHardInst1 vert n ε) (mwmHardInst2 vert n C) := by
  refine ⟨?_, fun i j hi1 hj1 hi2 hj2 ↦ ?_⟩
  · rw [arrivalEdges_eq_map, arrivalEdges_eq_map, mwmHardInst1, mwmHardInst2,
      List.map_map, List.map_map]; rfl
  · simp only [mwmHardInst1, mwmHardInst2, List.getElem_map, List.getElem_range]
    have h1 : 1 + (mwmHardRank i : ℝ) * ε ≤ 1 + (mwmHardRank j : ℝ) * ε ↔
        mwmHardRank i ≤ mwmHardRank j := by
      constructor <;> intro h
      · have hle : (mwmHardRank i : ℝ) ≤ (mwmHardRank j : ℝ) := by nlinarith
        exact_mod_cast hle
      · have hle : (mwmHardRank i : ℝ) ≤ (mwmHardRank j : ℝ) := by exact_mod_cast h
        nlinarith
    have h2 : C ^ mwmHardRank i ≤ C ^ mwmHardRank j ↔ mwmHardRank i ≤ mwmHardRank j :=
      pow_le_pow_iff_right₀ hC
    exact h1.trans h2.symm

private theorem weighted_disposal_prefix [DecidableEq V]
    (A : WeightedFracOnlineAlg V IsWeightedGrowingTreeArrival) {L : List (Sym2 V × ℝ)}
    (hL : IsWeightedGrowingTreeArrival L) {k : ℕ} (hk : k ≤ L.length)
    {e : Sym2 V} (he : e ∈ arrivalEdges (L.take k)) :
    A.frac L e ≤ A.frac (L.take k) e := by
  suffices ∀ d (hd : k + d ≤ L.length),
      A.frac (L.take (k + d)) e ≤ A.frac (L.take k) e by
    have hEq : L.take (k + (L.length - k)) = L := by
      rw [Nat.add_sub_of_le hk, List.take_length]
    simpa [hEq] using this (L.length - k) (by omega)
  intro d
  induction d with
  | zero => intro _; exact le_rfl
  | succ d ih =>
    intro hd
    have htake : L.take (k + d + 1) = L.take (k + d) ++ [L[k + d]'(by omega)] :=
      List.take_succ_eq_append_getElem (by omega)
    have he_kd : e ∈ arrivalEdges (L.take (k + d)) := by
      rw [arrivalEdges_eq_map] at he ⊢
      exact ((List.take_prefix_take_left (l := L) (by omega : k ≤ k + d)).map Prod.fst).subset he
    have hstep := A.disposal (L.take (k + d)) (L[k + d]'(by omega))
      (htake ▸ hL.take (k + d + 1)) e he_kd
    exact (htake ▸ hstep).trans (ih (by omega))

private theorem frac_le_one_of_mem [DecidableEq V] {E : List (Sym2 V)} {x : Sym2 V → ℝ}
    (hx : IsFractionalMatching E x) {e : Sym2 V} (he : e ∈ E) : x e ≤ 1 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hmem : s(a, b) ∈ E.toFinset.filter (a ∈ ·) :=
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he, by simp⟩
    calc x s(a, b)
        ≤ ∑ e' ∈ E.toFinset.filter (a ∈ ·), x e' :=
          Finset.single_le_sum (fun e' _ ↦ hx.nonneg e') hmem
      _ = incidentSum E x a := (incidentSum_eq_sum E x a).symm
      _ ≤ 1 := hx.incident_le_one a

/-- **Theorem 5** (`thm:weightedhard`, `main.tex:1024-1099`), fractional form:
no ordinal fractional online matching algorithm on Growing Trees can achieve competitive ratio
strictly greater than `1/2`. -/
theorem thm_weighted_growingTree_hard_frac [DecidableEq V] [Infinite V]
    (A : WeightedFracOnlineAlg V IsWeightedGrowingTreeArrival) (hord : A.IsOrdinal)
    {c : ℝ} (hc : 1 / 2 < c) : ¬ A.IsCompetitive c := by
  intro hcomp
  let vert : ℕ ↪ V := Infinite.natEmbedding V
  set δ : ℝ := min (c - 1 / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
  have hδ_c : 1 / 2 + δ ≤ c := by linarith [min_le_left (c - 1 / 2) (1 / 4)]
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (8 / δ)
  let n : ℕ := max 2 m₀
  have hn2 : 2 ≤ n := le_max_left _ _
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge : 8 / δ ≤ (n : ℝ) :=
    (le_of_lt hm₀).trans (by exact_mod_cast le_max_right 2 m₀)
  have h2_le : (2 : ℝ) ≤ δ * (n : ℝ) / 4 := by
    have hmul : 8 ≤ δ * (n : ℝ) := by
      have := (div_le_iff₀ hδ_pos).mp hn_ge; linarith
    linarith
  set ε : ℝ := δ / (8 * (n : ℝ))
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  have hnε : (n : ℝ) * ε = δ / 8 := by
    dsimp only [ε]; field_simp [ne_of_gt hn_pos]
  set C : ℝ := max 2 (4 * (n : ℝ) / δ)
  have hC_ge2 : 2 ≤ C := le_max_left _ _
  have hC_gt1 : 1 < C := by linarith
  have hC_pos : 0 < C := by linarith
  have h2n_div_C : 2 * (n : ℝ) / C ≤ δ / 2 := by
    have hC_ge : 4 * (n : ℝ) / δ ≤ C := le_max_right _ _
    rw [div_le_iff₀ hC_pos]
    have hmul : 4 * (n : ℝ) ≤ δ * C := by
      have := (div_le_iff₀ hδ_pos).mp hC_ge; linarith
    linarith
  set I₁ := mwmHardInst1 vert n ε
  set I₂ := mwmHardInst2 vert n C
  have hI₁ : IsWeightedGrowingTreeArrival I₁ := mwmHardInst1_valid vert n (le_of_lt hε_pos)
  have hI₂ : IsWeightedGrowingTreeArrival I₂ := mwmHardInst2_valid vert n (le_of_lt hC_pos)
  have hsame : SameWeightOrder I₁ I₂ := mwmHardInst_sameWeightOrder vert n hε_pos hC_gt1
  have hfrac_eq : A.frac I₁ = A.frac I₂ :=
    (WeightedFracOnlineAlg.isOrdinal_iff.mp hord) I₁ I₂ hI₁ hI₂ hsame
  have hI₁_len : I₁.length = 2 * n := by simp [I₁, mwmHardInst1]
  have hI₂_len : I₂.length = 2 * n := by simp [I₂, mwmHardInst2]
  have hedge_wt1 : ∀ p (hp : p < 2 * n),
      edgeWeight I₁ (mwmHardEdge vert p) = 1 + (mwmHardRank p : ℝ) * ε := by
    intro p hp
    refine edgeWeight_eq_of_mem hI₁.growingTree.simple.nodup ?_
    exact List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩
  have hedge_wt2 : ∀ (k : ℕ) (hk : k ≤ 2 * n) (p : ℕ) (hp : p < k),
      edgeWeight (I₂.take k) (mwmHardEdge vert p) = C ^ (mwmHardRank p) := by
    intro k hk p hp
    refine edgeWeight_eq_of_mem (hI₂.take k).growingTree.simple.nodup ?_
    have htake_eq : I₂.take k =
        (List.range k).map fun q ↦ (mwmHardEdge vert q, C ^ mwmHardRank q) := by
      change (mwmHardInst2 vert n C).take k = _
      rw [mwmHardInst2, ← List.map_take, List.take_range, min_eq_left hk]
    rw [htake_eq]
    exact List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩
  -- Step 1: On prefix `P_k = I₂.take (2*k + 2)` (`k < n`), spine edge `2*k + 1` has `≥ 1/2 + δ/2`.
  have hspine_lb : ∀ k (hk : k < n),
      1 / 2 + δ / 2 ≤ A.frac (I₂.take (2 * k + 2)) (mwmHardEdge vert (2 * k + 1)) := by
    intro k hk
    set m := 2 * k + 2
    have hm_le : m ≤ 2 * n := by omega
    set P := I₂.take m
    have hP : IsWeightedGrowingTreeArrival P := hI₂.take m
    have hP_edges : arrivalEdges P = (List.range m).map (mwmHardEdge vert) := by
      dsimp only [P, I₂]
      rw [arrivalEdges_eq_map, mwmHardInst2, ← List.map_take, List.take_range,
        min_eq_left hm_le, List.map_map]; rfl
    have he_mem : mwmHardEdge vert (2 * k + 1) ∈ arrivalEdges P := by
      rw [hP_edges]; exact List.mem_map.mpr ⟨2 * k + 1, List.mem_range.mpr (by omega), rfl⟩
    have hM1 : IsEdgeMatching (arrivalEdges P) {mwmHardEdge vert (2 * k + 1)} :=
      ⟨fun e he ↦ (Finset.mem_singleton.mp he) ▸ he_mem,
       fun e he ↦ (Finset.mem_singleton.mp he) ▸ hP.growingTree.simple.not_isDiag _ he_mem,
       fun _ h1 _ h2 hne ↦ absurd ((Finset.mem_singleton.mp h1).trans
         (Finset.mem_singleton.mp h2).symm) hne⟩
    have hcomp_P := (WeightedFracOnlineAlg.isCompetitive_iff.mp hcomp) P hP _ hM1
    have hrank_last : mwmHardRank (2 * k + 1) = k + 1 := by unfold mwmHardRank; omega
    have hwt_last : edgeWeight P (mwmHardEdge vert (2 * k + 1)) = C ^ (k + 1) := by
      rw [hedge_wt2 m hm_le (2 * k + 1) (by omega), hrank_last]
    have hmwt : matchingWeight P {mwmHardEdge vert (2 * k + 1)} = C ^ (k + 1) := by
      rw [matchingWeight_eq_sum, Finset.sum_singleton, hwt_last]
    have hCk1_pos : (0 : ℝ) < C ^ (k + 1) := pow_pos hC_pos _
    have hlb : (1 / 2 + δ) * C ^ (k + 1) ≤ fracWeight P (A.frac P) := by
      rw [hmwt] at hcomp_P
      calc (1 / 2 + δ) * C ^ (k + 1) ≤ c * C ^ (k + 1) := by gcongr
        _ ≤ fracWeight P (A.frac P) := hcomp_P
    -- Upper bound `fracWeight P (A.frac P)`: split out the last edge `2 * k + 1`.
    have hP_finset : (arrivalEdges P).toFinset = (Finset.range m).image (mwmHardEdge vert) := by
      ext e; simp [hP_edges]
    have hsum_P : fracWeight P (A.frac P) =
        ∑ p ∈ Finset.range m, A.frac P (mwmHardEdge vert p) * C ^ (mwmHardRank p) := by
      rw [fracWeight_eq_sum, hP_finset, Finset.sum_image (fun a _ b _ h ↦ mwmHardEdge_inj vert h)]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [hedge_wt2 m hm_le p (Finset.mem_range.mp hp)]
    have hub : fracWeight P (A.frac P) ≤
        A.frac P (mwmHardEdge vert (2 * k + 1)) * C ^ (k + 1) + (2 * (n : ℝ)) * C ^ k := by
      rw [hsum_P, show m = (2 * k + 1) + 1 from rfl, Finset.sum_range_succ, hrank_last]
      have hrest : ∑ p ∈ Finset.range (2 * k + 1),
          A.frac P (mwmHardEdge vert p) * C ^ (mwmHardRank p) ≤ (2 * (n : ℝ)) * C ^ k := by
        calc ∑ p ∈ Finset.range (2 * k + 1),
              A.frac P (mwmHardEdge vert p) * C ^ (mwmHardRank p)
            ≤ ∑ _p ∈ Finset.range (2 * k + 1), C ^ k := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hp_lt : p < 2 * k + 1 := Finset.mem_range.mp hp
              have hmem_p : mwmHardEdge vert p ∈ arrivalEdges P := by
                rw [hP_edges]; exact List.mem_map.mpr ⟨p, List.mem_range.mpr (by omega), rfl⟩
              have hfx : A.frac P (mwmHardEdge vert p) ≤ 1 :=
                frac_le_one_of_mem (A.feasible P hP) hmem_p
              have hfx0 : 0 ≤ A.frac P (mwmHardEdge vert p) := (A.feasible P hP).nonneg _
              have hrk : mwmHardRank p ≤ k := by unfold mwmHardRank; omega
              have hpow : C ^ mwmHardRank p ≤ C ^ k :=
                (pow_le_pow_iff_right₀ hC_gt1).mpr hrk
              calc A.frac P (mwmHardEdge vert p) * C ^ mwmHardRank p
                  ≤ 1 * C ^ k := mul_le_mul hfx hpow (by positivity) (by norm_num)
                _ = C ^ k := one_mul _
          _ = ((2 * k + 1 : ℕ) : ℝ) * C ^ k := by simp
          _ ≤ (2 * (n : ℝ)) * C ^ k := by
              have h2k : ((2 * k + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
                exact_mod_cast (by omega : 2 * k + 1 ≤ 2 * n)
              gcongr
      linarith
    have hdiv : (1 / 2 + δ) * C ^ (k + 1) ≤
        (A.frac P (mwmHardEdge vert (2 * k + 1)) + 2 * (n : ℝ) / C) * C ^ (k + 1) := by
      have hpow_eq : (2 * (n : ℝ) / C) * C ^ (k + 1) = (2 * (n : ℝ)) * C ^ k := by
        rw [pow_succ]; field_simp [ne_of_gt hC_pos]
      linarith
    have hcancel : 1 / 2 + δ ≤ A.frac P (mwmHardEdge vert (2 * k + 1)) + 2 * (n : ℝ) / C :=
      le_of_mul_le_mul_right hdiv hCk1_pos
    linarith
  -- Step 2: For every `i < n - 1`, `A.frac I₂ (e_i) + A.frac I₂ (f_{i+1}) ≤ 1/2 - δ/2`.
  have hpair_ub : ∀ i (hi : i + 1 < n),
      A.frac I₂ (mwmHardEdge vert (2 * i + 1)) + A.frac I₂ (mwmHardEdge vert (2 * i + 2)) ≤
        1 / 2 - δ / 2 := by
    intro i hi
    set m := 2 * (i + 1) + 2
    have hm_le : m ≤ I₂.length := by rw [hI₂_len]; omega
    set P := I₂.take m
    have hP : IsWeightedGrowingTreeArrival P := hI₂.take m
    have hP_edges : arrivalEdges P = (List.range m).map (mwmHardEdge vert) := by
      dsimp only [P, I₂]
      rw [arrivalEdges_eq_map, mwmHardInst2, ← List.map_take, List.take_range,
        min_eq_left (by omega : m ≤ 2 * n), List.map_map]; rfl
    have he1_P : mwmHardEdge vert (2 * i + 1) ∈ arrivalEdges P := by
      rw [hP_edges]; exact List.mem_map.mpr ⟨2 * i + 1, List.mem_range.mpr (by omega), rfl⟩
    have he2_P : mwmHardEdge vert (2 * i + 2) ∈ arrivalEdges P := by
      rw [hP_edges]; exact List.mem_map.mpr ⟨2 * i + 2, List.mem_range.mpr (by omega), rfl⟩
    have he3_P : mwmHardEdge vert (2 * i + 3) ∈ arrivalEdges P := by
      rw [hP_edges]; exact List.mem_map.mpr ⟨2 * i + 3, List.mem_range.mpr (by omega), rfl⟩
    -- All three edges are distinct and incident to `vert (2 * (i + 1))`.
    let w := vert (2 * (i + 1))
    have hw1 : w ∈ mwmHardEdge vert (2 * i + 1) := by
      simp only [mwmHardEdge, w]; rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega]; simp
    have hw2 : w ∈ mwmHardEdge vert (2 * i + 2) := by
      simp only [mwmHardEdge, w]; rw [show 2 * ((2 * i + 2) / 2) = 2 * (i + 1) by omega]; simp
    have hw3 : w ∈ mwmHardEdge vert (2 * i + 3) := by
      simp only [mwmHardEdge, w]; rw [show 2 * ((2 * i + 3) / 2) = 2 * (i + 1) by omega]; simp
    have hne12 : mwmHardEdge vert (2 * i + 1) ≠ mwmHardEdge vert (2 * i + 2) := fun h ↦ by
      have := mwmHardEdge_inj vert h; omega
    have hne13 : mwmHardEdge vert (2 * i + 1) ≠ mwmHardEdge vert (2 * i + 3) := fun h ↦ by
      have := mwmHardEdge_inj vert h; omega
    have hne23 : mwmHardEdge vert (2 * i + 2) ≠ mwmHardEdge vert (2 * i + 3) := fun h ↦ by
      have := mwmHardEdge_inj vert h; omega
    have hsub3 : ({mwmHardEdge vert (2 * i + 1), mwmHardEdge vert (2 * i + 2),
        mwmHardEdge vert (2 * i + 3)} : Finset (Sym2 V)) ⊆
        (arrivalEdges P).toFinset.filter (w ∈ ·) := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he1_P, hw1⟩
      · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he2_P, hw2⟩
      · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he3_P, hw3⟩
    have hsum3 : A.frac P (mwmHardEdge vert (2 * i + 1)) +
        A.frac P (mwmHardEdge vert (2 * i + 2)) +
        A.frac P (mwmHardEdge vert (2 * i + 3)) ≤ 1 := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub3
        fun e _ _ ↦ (A.feasible P hP).nonneg e
      rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_insert (by simp [hne23]),
        Finset.sum_singleton, ← incidentSum_eq_sum] at hle
      linarith [hle, (A.feasible P hP).incident_le_one w]
    have hlb3 := hspine_lb (i + 1) hi
    have hdisp1 := weighted_disposal_prefix A hI₂ hm_le he1_P
    have hdisp2 := weighted_disposal_prefix A hI₂ hm_le he2_P
    have h3eq : 2 * (i + 1) + 1 = 2 * i + 3 := by omega
    rw [h3eq] at hlb3
    linarith
  -- Step 3: Upper bound `fracWeight I₁ (A.frac I₁)` and compare with the leaf matching `M`.
  have hI₁_edges : arrivalEdges I₁ = (List.range (2 * n)).map (mwmHardEdge vert) := by
    dsimp only [I₁]
    rw [arrivalEdges_eq_map, mwmHardInst1, List.map_map]; rfl
  have hI₁_finset : (arrivalEdges I₁).toFinset =
      (Finset.range (2 * n)).image (mwmHardEdge vert) := by
    ext e; simp [hI₁_edges]
  have hfw_I₁ : fracWeight I₁ (A.frac I₁) =
      ∑ p ∈ Finset.range (2 * n),
        A.frac I₂ (mwmHardEdge vert p) * (1 + (mwmHardRank p : ℝ) * ε) := by
    rw [fracWeight_eq_sum, hI₁_finset, Finset.sum_image (fun a _ b _ h ↦ mwmHardEdge_inj vert h)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hfrac_eq, hedge_wt1 p (Finset.mem_range.mp hp)]
  -- Group `∑ p ∈ range (2*n)` into `p = 0`, `p = 2*n - 1`, and pairs `(2*i + 1, 2*i + 2)`.
  have hsum_split : ∀ k (hk : 1 ≤ k) (f : ℕ → ℝ),
      ∑ p ∈ Finset.range (2 * k), f p =
        f 0 + f (2 * k - 1) + ∑ i ∈ Finset.range (k - 1), (f (2 * i + 1) + f (2 * i + 2)) := by
    intro k hk f
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    induction m with
    | zero =>
      simp [Finset.sum_range_succ]
    | succ m ih =>
      have h1 : 2 * (m + 2) = 2 * (m + 1) + 2 := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega)]
      have hsub1 : m + 1 + 1 - 1 = m + 1 := by omega
      have hsub0 : m + 1 - 1 = m := by omega
      have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h3 : 2 * (m + 1) + 2 - 1 = 2 * (m + 1) + 1 := by omega
      have h4 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [hsub1, hsub0, Finset.sum_range_succ, h2, h3, h4]; ring
  have hfw_ub : fracWeight I₁ (A.frac I₁) ≤
      2 + (n : ℝ) * ε + (n : ℝ) * (1 / 2 - δ / 2) * (1 + (n : ℝ) * ε) := by
    rw [hfw_I₁, hsum_split n (by omega)]
    have hf0 : A.frac I₂ (mwmHardEdge vert 0) * (1 + (mwmHardRank 0 : ℝ) * ε) ≤ 1 := by
      have hm0 : mwmHardEdge vert 0 ∈ arrivalEdges I₂ := by
        dsimp only [I₂]
        rw [arrivalEdges_eq_map, mwmHardInst2, List.map_map]
        exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩
      have hle1 := frac_le_one_of_mem (A.feasible I₂ hI₂) hm0
      have hr0 : mwmHardRank 0 = 0 := rfl
      rw [hr0]; simp only [CharP.cast_eq_zero, zero_mul, add_zero, mul_one]; exact hle1
    have hflast : A.frac I₂ (mwmHardEdge vert (2 * n - 1)) *
        (1 + (mwmHardRank (2 * n - 1) : ℝ) * ε) ≤ 1 + (n : ℝ) * ε := by
      have hmL : mwmHardEdge vert (2 * n - 1) ∈ arrivalEdges I₂ := by
        dsimp only [I₂]
        rw [arrivalEdges_eq_map, mwmHardInst2, List.map_map]
        exact List.mem_map.mpr ⟨2 * n - 1, List.mem_range.mpr (by omega), rfl⟩
      have hle1 := frac_le_one_of_mem (A.feasible I₂ hI₂) hmL
      have hrL : mwmHardRank (2 * n - 1) = n := by unfold mwmHardRank; omega
      rw [hrL]
      nlinarith
    have hmid : ∑ i ∈ Finset.range (n - 1),
        (A.frac I₂ (mwmHardEdge vert (2 * i + 1)) * (1 + (mwmHardRank (2 * i + 1) : ℝ) * ε) +
         A.frac I₂ (mwmHardEdge vert (2 * i + 2)) * (1 + (mwmHardRank (2 * i + 2) : ℝ) * ε)) ≤
        (n : ℝ) * (1 / 2 - δ / 2) * (1 + (n : ℝ) * ε) := by
      calc ∑ i ∈ Finset.range (n - 1),
            (A.frac I₂ (mwmHardEdge vert (2 * i + 1)) * (1 + (mwmHardRank (2 * i + 1) : ℝ) * ε) +
             A.frac I₂ (mwmHardEdge vert (2 * i + 2)) * (1 + (mwmHardRank (2 * i + 2) : ℝ) * ε))
          ≤ ∑ _i ∈ Finset.range (n - 1), (1 / 2 - δ / 2) * (1 + (n : ℝ) * ε) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_lt : i + 1 < n := by have := Finset.mem_range.mp hi; omega
            have hr1 : mwmHardRank (2 * i + 1) = i + 1 := by unfold mwmHardRank; omega
            have hr2 : mwmHardRank (2 * i + 2) = i + 1 := by unfold mwmHardRank; omega
            rw [hr1, hr2, ← add_mul]
            have hp := hpair_ub i hi_lt
            have hwt_le : 1 + ((i + 1 : ℕ) : ℝ) * ε ≤ 1 + (n : ℝ) * ε := by
              have hle_n : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hi_lt
              nlinarith
            have hwt_nn : 0 ≤ 1 + ((i + 1 : ℕ) : ℝ) * ε := by positivity
            have hsum_nn : 0 ≤ A.frac I₂ (mwmHardEdge vert (2 * i + 1)) +
                A.frac I₂ (mwmHardEdge vert (2 * i + 2)) :=
              add_nonneg ((A.feasible I₂ hI₂).nonneg _) ((A.feasible I₂ hI₂).nonneg _)
            calc (A.frac I₂ (mwmHardEdge vert (2 * i + 1)) +
                    A.frac I₂ (mwmHardEdge vert (2 * i + 2))) *
                  (1 + ((i + 1 : ℕ) : ℝ) * ε)
                ≤ (1 / 2 - δ / 2) * (1 + ((i + 1 : ℕ) : ℝ) * ε) :=
                  mul_le_mul_of_nonneg_right hp hwt_nn
              _ ≤ (1 / 2 - δ / 2) * (1 + (n : ℝ) * ε) :=
                  mul_le_mul_of_nonneg_left hwt_le (by linarith)
        _ = ((n - 1 : ℕ) : ℝ) * ((1 / 2 - δ / 2) * (1 + (n : ℝ) * ε)) := by simp
        _ ≤ (n : ℝ) * ((1 / 2 - δ / 2) * (1 + (n : ℝ) * ε)) := by
            have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            have hpos_fac : 0 ≤ (1 / 2 - δ / 2) * (1 + (n : ℝ) * ε) := by
              have : 0 ≤ 1 / 2 - δ / 2 := by linarith
              positivity
            exact mul_le_mul_of_nonneg_right hn1 hpos_fac
        _ = (n : ℝ) * (1 / 2 - δ / 2) * (1 + (n : ℝ) * ε) := by ring
    linarith
  -- Construct integral matching `M = { (u_i, v_i) | i < n }` of weight `≥ n` in `I₁`.
  let M : Finset (Sym2 V) := (Finset.range n).image fun i ↦ mwmHardEdge vert (2 * i)
  have hM : IsEdgeMatching (arrivalEdges I₁) M := by
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_, fun e₁ h1 e₂ h2 hne w hw1 hw2 ↦ ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      rw [hI₁_edges]
      exact List.mem_map.mpr
        ⟨2 * i, List.mem_range.mpr (by have := Finset.mem_range.mp hi; omega), rfl⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      rw [mwmHardEdge, Sym2.mk_isDiag_iff]
      intro h; have := vert.injective h; omega
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
      have hij : i ≠ j := fun h ↦ hne (by rw [h])
      rw [mwmHardEdge, Sym2.mem_iff] at hw1 hw2
      rcases hw1 with rfl | rfl <;> rcases hw2 with h | h <;>
        have := vert.injective h <;> omega
  have hM_wt : (n : ℝ) ≤ matchingWeight I₁ M := by
    rw [matchingWeight_eq_sum, Finset.sum_image (fun a _ b _ h ↦ by
      have := mwmHardEdge_inj vert h; omega)]
    calc (n : ℝ) = ∑ _i ∈ Finset.range n, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ Finset.range n, edgeWeight I₁ (mwmHardEdge vert (2 * i)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [hedge_wt1 (2 * i) (by have := Finset.mem_range.mp hi; omega)]
          have : 0 ≤ (mwmHardRank (2 * i) : ℝ) * ε := by positivity
          linarith
  have hcomp_I₁ := (WeightedFracOnlineAlg.isCompetitive_iff.mp hcomp) I₁ hI₁ M hM
  have hlb_I₁ : (1 / 2 + δ) * (n : ℝ) ≤ fracWeight I₁ (A.frac I₁) := by
    calc (1 / 2 + δ) * (n : ℝ) ≤ c * matchingWeight I₁ M :=
          mul_le_mul hδ_c hM_wt (le_of_lt hn_pos) (by linarith)
      _ ≤ fracWeight I₁ (A.frac I₁) := hcomp_I₁
  rw [hnε] at hfw_ub
  have hδn : (0 : ℝ) < δ * (n : ℝ) := mul_pos hδ_pos hn_pos
  have hδ2n : (0 : ℝ) < δ * δ * (n : ℝ) := mul_pos (mul_pos hδ_pos hδ_pos) hn_pos
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  nlinarith

/-- **Theorem 5** (`thm:weightedhard`), stepwise randomized form: no ordinal `WeightedRandOnlineAlg`
on Growing Trees can be better than `1/2`-competitive. -/
theorem thm_weighted_growingTree_hard_rand [DecidableEq V] [Infinite V]
    (A : WeightedRandOnlineAlg V IsWeightedGrowingTreeArrival) (hord : A.IsOrdinal)
    {c : ℝ} (hc : 1 / 2 < c) : ¬ A.IsCompetitive c := by
  intro hcomp
  have hpre : ∀ (L : List (Sym2 V × ℝ)) (p : Sym2 V × ℝ),
      IsWeightedGrowingTreeArrival (L ++ [p]) → IsWeightedGrowingTreeArrival L :=
    fun _ _ h ↦ h.of_append_singleton
  have hnodup : ∀ (L : List (Sym2 V × ℝ)) (p : Sym2 V × ℝ),
      IsWeightedGrowingTreeArrival (L ++ [p]) → p.1 ∉ arrivalEdges L := by
    intro L p hLp
    have hgt : IsGrowingTreeArrival (arrivalEdges L ++ [p.1]) := by
      simpa [arrivalEdges_append, arrivalEdges_singleton] using hLp.growingTree
    exact hgt.simple.not_mem_of_append_singleton
  exact thm_weighted_growingTree_hard_frac (A.toFracOnlineAlg hpre hnodup)
    (A.toFracOnlineAlg_isOrdinal hpre hnodup hord) hc
    (A.toFracOnlineAlg_isCompetitive hpre hnodup hcomp)

/-- **Theorem 5** (`thm:weightedhard`), general randomized (distribution over deterministic) form:
no ordinal `WeightedDistDetOnlineAlg` on Growing Trees can be better than `1/2`-competitive. -/
theorem thm_weighted_growingTree_hard_distDet [DecidableEq V] [Infinite V]
    (μ : WeightedDistDetOnlineAlg V IsWeightedGrowingTreeArrival) (hord : μ.IsOrdinal)
    {c : ℝ} (hc : 1 / 2 < c) : ¬ μ.IsCompetitive c := by
  intro hcomp
  have hnodup : ∀ (L : List (Sym2 V × ℝ)) (p : Sym2 V × ℝ),
      IsWeightedGrowingTreeArrival (L ++ [p]) → p.1 ∉ arrivalEdges L := by
    intro L p hLp
    have hgt : IsGrowingTreeArrival (arrivalEdges L ++ [p.1]) := by
      simpa [arrivalEdges_append, arrivalEdges_singleton] using hLp.growingTree
    exact hgt.simple.not_mem_of_append_singleton
  exact thm_weighted_growingTree_hard_frac (μ.toFracOnlineAlg hnodup)
    (μ.toFracOnlineAlg_isOrdinal hnodup hord) hc
    (μ.toFracOnlineAlg_isCompetitive hnodup hcomp)

end WeightedGrowingTreeHardness

end Papers.arxiv_2410_21727

end
