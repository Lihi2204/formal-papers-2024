module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Kowalik, "Edge-coloring sparse
   graphs with $\Delta$ colors in quasilinear time", arXiv:2401.13839,
   https://arxiv.org/abs/2401.13839. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13839.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Lower Bound for the Number of Weak Edges

Formalization of Section 2 (`sec:lower`) of Łukasz Kowalik,
*Edge-coloring sparse graphs with $\Delta$ colors in quasilinear time* (`arXiv:2401.13839`):

- Discharging rule and charge conservation (`initCharge`, `transferCharge`, `finalCharge`).
- Claim 1 (`claim:deg2`, `main.tex:299-302`): `degree_ge_two_of_receives_charge`.
- Claim 2 (`claim:big-vertices`, `main.tex:315-318`): `finalCharge_ge_half_of_large_degree`.
- Claim 3 (`claim:small-vertices`, `main.tex:334-337`):
  `finalCharge_ge_three_halves_of_strong_small_degree`.
- Theorem 3 (`thm:lower-bound-weak`, `main.tex:275-280`): `card_weakEdgeFinset_ge`, showing that
  every nonempty graph with no isolated vertices and `Δ(G) ≥ 2 * ad(G)` has at least
  `|E(G)| / (2 * ad(G)^2)` `Δ(G)`-weak edges.
- Theorem 4 (`thm:best`, `main.tex:357-360`): `exists_large_graph_no_weak_edges`, showing that
  for every `ε > 0` there are arbitrarily large graphs with no isolated vertices, no weak edges,
  and `Δ(G) ≥ (2 - ε) * ad(G)`.
-/

public section

namespace Papers.arxiv_2401_13839

open SimpleGraph

section Discharging

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Initial vertex charge `ch(v) = d(v) - ad(G)` (`main.tex:286`). -/
noncomputable def initCharge (v : V) : ℝ :=
  (G.degree v : ℝ) - G.averageDegree

/-- Condition under which vertex `x` sends charge to vertex `y` (`main.tex:292-294`):
`d(x) ≥ ad(G) + 1/2`, `d(y) < ad(G) + 1/2`, and `xy` is `Δ(G)`-strong. -/
def transferCond (x y : V) : Prop :=
  G.averageDegree + (1 : ℝ) / 2 ≤ (G.degree x : ℝ) ∧
    (G.degree y : ℝ) < G.averageDegree + (1 : ℝ) / 2 ∧
    IsStrongEdge G G.maxDegree s(x, y)

/-- Amount of charge sent from `x` to `y` (`main.tex:293`). -/
noncomputable def transferCharge (x y : V) : ℝ :=
  let _ : Decidable (transferCond G x y) := Classical.propDecidable _
  if transferCond G x y then
    (initCharge G x - (1 : ℝ) / 2) /
      ((G.degree x : ℝ) - (G.maxDegree : ℝ) + (G.degree y : ℝ) - 1)
  else 0

/-- Final vertex charge `ch'(v)` after discharging (`main.tex:304`). -/
noncomputable def finalCharge (v : V) : ℝ :=
  initCharge G v + ∑ u : V, (transferCharge G u v - transferCharge G v u)

/-- Total initial charge is zero (`main.tex:288`). -/
theorem sum_initCharge_eq_zero [Nonempty V] : ∑ v : V, initCharge G v = 0 := by
  simp only [initCharge, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h := G.averageDegree_mul_card_eq_sum_degrees
  linarith

/-- Total final charge equals total initial charge, hence zero (`main.tex:304`). -/
theorem sum_finalCharge_eq_zero [Nonempty V] : ∑ v : V, finalCharge G v = 0 := by
  simp only [finalCharge, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun v u ↦ transferCharge G u v), sub_self, add_zero]
  exact sum_initCharge_eq_zero G

/-- Average degree is at least `1` when `V` is nonempty and `G` has no isolated vertices
(`main.tex:312`). -/
theorem one_le_averageDegree [Nonempty V] (hno_iso : ∀ v : V, 0 < G.degree v) :
    (1 : ℝ) ≤ G.averageDegree := by
  have hsum : (Fintype.card V : ℝ) ≤ ∑ v : V, (G.degree v : ℝ) := by
    calc (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
      _ ≤ ∑ v : V, (G.degree v : ℝ) :=
        Finset.sum_le_sum fun v _ ↦ Nat.one_le_cast.mpr (hno_iso v)
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [G.averageDegree_eq_sum_degrees_div, le_div_iff₀ hcard, one_mul]
  exact hsum

/-- Denominator in the discharging formula is at least `1` whenever `transferCond G x y` holds
(`main.tex:296`). -/
theorem one_le_transfer_denom {x y : V} (h : transferCond G x y) :
    (1 : ℝ) ≤ (G.degree x : ℝ) - (G.maxDegree : ℝ) + (G.degree y : ℝ) - 1 := by
  have hsum := degree_add_degree_ge_of_isStrongEdge G le_rfl h.2.2
  have hcast : ((G.maxDegree : ℝ) + 2) ≤ (G.degree x : ℝ) + (G.degree y : ℝ) := by
    exact_mod_cast hsum
  linarith

/-- Every charge transfer is nonnegative (`main.tex:295`). -/
theorem transferCharge_nonneg (x y : V) : 0 ≤ transferCharge G x y := by
  classical
  unfold transferCharge
  split_ifs with h
  · have hnum : 0 ≤ initCharge G x - (1 : ℝ) / 2 := by
      unfold initCharge; linarith [h.1]
    have hden : 0 < (G.degree x : ℝ) - (G.maxDegree : ℝ) + (G.degree y : ℝ) - 1 :=
      lt_of_lt_of_le zero_lt_one (one_le_transfer_denom G h)
    exact div_nonneg hnum hden.le
  · exact le_rfl

/-- **Claim 1** (`claim:deg2`, `main.tex:299-302`): if a vertex `y` satisfies the charge-receiving
condition from some vertex `x`, then `d(y) ≥ 2`. -/
theorem degree_ge_two_of_transferCond {x y : V} (h : transferCond G x y) : 2 ≤ G.degree y :=
  two_le_degree_of_isStrongEdge G le_rfl h.2.2

/-- **Claim 1** (`claim:deg2`, `main.tex:299-302`, positive-receipt form): if a vertex `y` receives
positive charge, then `d(y) ≥ 2`. -/
theorem degree_ge_two_of_receives_charge {y : V} (hpos : 0 < ∑ x : V, transferCharge G x y) :
    2 ≤ G.degree y := by
  classical
  by_contra hlt
  have hzero : ∀ x : V, transferCharge G x y = 0 := by
    intro x
    unfold transferCharge
    split_ifs with hc
    · exact absurd (degree_ge_two_of_transferCond G hc) hlt
    · rfl
  simp [hzero] at hpos

/-- **Claim 2** (`claim:big-vertices`, `main.tex:315-318`): for any vertex `v` with
`d(v) ≥ ad(G) + 1/2`, the final charge satisfies `ch'(v) ≥ 1/2`. -/
theorem finalCharge_ge_half_of_large_degree [Nonempty V] (hno_iso : ∀ v : V, 0 < G.degree v)
    (hΔ : 2 * G.averageDegree ≤ (G.maxDegree : ℝ)) {v : V}
    (hv : G.averageDegree + (1 : ℝ) / 2 ≤ (G.degree v : ℝ)) :
    (1 : ℝ) / 2 ≤ finalCharge G v := by
  classical
  have hrec : ∀ u : V, transferCharge G u v = 0 := by
    intro u
    unfold transferCharge
    split_ifs with hc
    · linarith [hc.2.1]
    · rfl
  have hfc : finalCharge G v = initCharge G v - ∑ u : V, transferCharge G v u := by
    simp [finalCharge, hrec, sub_eq_add_neg]
  rw [hfc]
  let S : Finset V := Finset.univ.filter fun u ↦ transferCond G v u
  have hsum_eq : ∑ u : V, transferCharge G v u = ∑ u ∈ S, transferCharge G v u := by
    rw [Finset.sum_subset (Finset.subset_univ S)]
    intro u _ hu
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    simp [transferCharge, hu]
  rw [hsum_eq]
  by_cases hS : S.Nonempty
  · obtain ⟨w, hwS, hwmin⟩ := Finset.exists_min_image S (fun u ↦ G.degree u) hS
    have hw_cond : transferCond G v w := (Finset.mem_filter.mp hwS).2
    have hnum_nonneg : 0 ≤ initCharge G v - (1 : ℝ) / 2 := by
      unfold initCharge; linarith
    have hden_w : (1 : ℝ) ≤ (G.degree v : ℝ) - (G.maxDegree : ℝ) + (G.degree w : ℝ) - 1 :=
      one_le_transfer_denom G hw_cond
    have hden_w_pos : 0 < (G.degree v : ℝ) - (G.maxDegree : ℝ) + (G.degree w : ℝ) - 1 :=
      lt_of_lt_of_le zero_lt_one hden_w
    have hterm : ∀ u ∈ S, transferCharge G v u ≤
        (initCharge G v - (1 : ℝ) / 2) /
          ((G.degree v : ℝ) - (G.maxDegree : ℝ) + (G.degree w : ℝ) - 1) := by
      intro u hu
      have hu_cond : transferCond G v u := (Finset.mem_filter.mp hu).2
      have hwu : (G.degree w : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_le.mpr (hwmin u hu)
      simp only [transferCharge, hu_cond, ↓reduceIte]
      exact div_le_div_of_nonneg_left hnum_nonneg hden_w_pos (by linarith)
    have hsum_le : ∑ u ∈ S, transferCharge G v u ≤
        (S.card : ℝ) * ((initCharge G v - (1 : ℝ) / 2) /
          ((G.degree v : ℝ) - (G.maxDegree : ℝ) + (G.degree w : ℝ) - 1)) := by
      calc ∑ u ∈ S, transferCharge G v u
          ≤ ∑ _u ∈ S, ((initCharge G v - (1 : ℝ) / 2) /
              ((G.degree v : ℝ) - (G.maxDegree : ℝ) + (G.degree w : ℝ) - 1)) :=
            Finset.sum_le_sum hterm
        _ = (S.card : ℝ) * _ := by simp
    have had1 : (1 : ℝ) ≤ G.averageDegree := one_le_averageDegree G hno_iso
    have hsub : S ⊆ (G.neighborFinset v).filter fun u ↦ G.degree u < G.maxDegree := by
      intro u hu
      have hu_cond : transferCond G v u := (Finset.mem_filter.mp hu).2
      have hu_adj : G.Adj v u := hu_cond.2.2.1
      have hu_lt : (G.degree u : ℝ) < (G.maxDegree : ℝ) := by linarith [hu_cond.2.1]
      exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v u).mpr hu_adj, by exact_mod_cast hu_lt⟩
    have hw_lt : G.degree w < G.maxDegree := by
      have : (G.degree w : ℝ) < (G.maxDegree : ℝ) := by linarith [hw_cond.2.1]
      exact_mod_cast this
    have hsplit : ((G.neighborFinset v).filter fun u ↦ G.degree u < G.maxDegree).card +
        degCount G G.maxDegree v = G.degree v := by
      rw [degCount_eq_card_filter, ← G.card_neighborFinset_eq_degree v]
      have hpart := Finset.card_filter_add_card_filter_not (s := G.neighborFinset v)
        (p := fun u ↦ G.degree u = G.maxDegree)
      rw [add_comm] at hpart
      convert hpart using 2
      congr 1
      ext u
      simp only [Finset.mem_filter, G.mem_neighborFinset]
      constructor
      · rintro ⟨hadj, hlt⟩; exact ⟨hadj, Nat.ne_of_lt hlt⟩
      · rintro ⟨hadj, hne⟩
        exact ⟨hadj, lt_of_le_of_ne (G.degree_le_maxDegree u) hne⟩
    have hdD : G.maxDegree + 1 ≤ degCount G G.maxDegree v + G.degree w := by
      have hge := degCount_ge_of_isStrongEdge G hw_cond.2.2
      simp only [Nat.ne_of_lt hw_lt, ↓reduceIte, add_zero] at hge
      exact hge
    have hcard_le : (S.card : ℝ) ≤
        (G.degree v : ℝ) - (G.maxDegree : ℝ) + (G.degree w : ℝ) - 1 := by
      have hnat : S.card ≤ ((G.neighborFinset v).filter fun u ↦ G.degree u < G.maxDegree).card :=
        Finset.card_le_card hsub
      have hnat2 : S.card + G.maxDegree + 1 ≤ G.degree v + G.degree w := by omega
      have hcast : (S.card : ℝ) + (G.maxDegree : ℝ) + 1 ≤ (G.degree v : ℝ) + (G.degree w : ℝ) := by
        exact_mod_cast hnat2
      linarith
    have htotal : ∑ u ∈ S, transferCharge G v u ≤ initCharge G v - (1 : ℝ) / 2 := by
      calc ∑ u ∈ S, transferCharge G v u
          ≤ (S.card : ℝ) * ((initCharge G v - (1 : ℝ) / 2) /
              ((G.degree v : ℝ) - (G.maxDegree : ℝ) + (G.degree w : ℝ) - 1)) := hsum_le
        _ ≤ ((G.degree v : ℝ) - (G.maxDegree : ℝ) + (G.degree w : ℝ) - 1) *
              ((initCharge G v - (1 : ℝ) / 2) /
                ((G.degree v : ℝ) - (G.maxDegree : ℝ) + (G.degree w : ℝ) - 1)) := by
            exact mul_le_mul_of_nonneg_right hcard_le (div_nonneg hnum_nonneg hden_w_pos.le)
        _ = initCharge G v - (1 : ℝ) / 2 := mul_div_cancel₀ _ hden_w_pos.ne'
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [hS, Finset.sum_empty, sub_zero]
    unfold initCharge
    linarith

/-- **Claim 3** (`claim:small-vertices`, `main.tex:334-337`): for any strong vertex `v` of degree
`d(v) < ad(G) + 1/2`, the final charge satisfies `ch'(v) ≥ 3/2`. -/
theorem finalCharge_ge_three_halves_of_strong_small_degree [Nonempty V]
    (hno_iso : ∀ v : V, 0 < G.degree v) (hΔ : 2 * G.averageDegree ≤ (G.maxDegree : ℝ))
    {v : V} (hstrong : IsStrongVertex G G.maxDegree v)
    (hv : (G.degree v : ℝ) < G.averageDegree + (1 : ℝ) / 2) :
    (3 : ℝ) / 2 ≤ finalCharge G v := by
  classical
  have had1 : (1 : ℝ) ≤ G.averageDegree := one_le_averageDegree G hno_iso
  have hsend : ∀ u : V, transferCharge G v u = 0 := by
    intro u
    unfold transferCharge
    split_ifs with hc
    · linarith [hc.1]
    · rfl
  have hfc : finalCharge G v = initCharge G v + ∑ u : V, transferCharge G u v := by
    simp [finalCharge, hsend]
  rw [hfc]
  have hcond_nbr : ∀ u ∈ G.neighborFinset v, transferCond G u v := by
    intro u hu
    have huv : G.Adj u v := ((G.mem_neighborFinset v u).mp hu).symm
    have hedge_strong : IsStrongEdge G G.maxDegree s(u, v) := by
      refine ⟨huv, fun hw ↦ hstrong ⟨u, ?_⟩⟩
      rwa [Sym2.eq_swap]
    have hdD := degCount_ge_of_isStrongEdge G hedge_strong
    have hv_lt_Δ : G.degree v < G.maxDegree := by
      have : (G.degree v : ℝ) < (G.maxDegree : ℝ) := by linarith
      exact_mod_cast this
    simp only [Nat.ne_of_lt hv_lt_Δ, ↓reduceIte, add_zero] at hdD
    have hdu_ge : G.maxDegree + 1 ≤ G.degree u + G.degree v := by
      have hle := degCount_le_degree G G.maxDegree u
      omega
    have hdu_cast : (G.maxDegree : ℝ) + 1 ≤ (G.degree u : ℝ) + (G.degree v : ℝ) := by
      exact_mod_cast hdu_ge
    exact ⟨by linarith, hv, hedge_strong⟩
  have hdv2 : 2 ≤ G.degree v := by
    have hne : (G.neighborFinset v).Nonempty := by
      rw [← Finset.card_pos, G.card_neighborFinset_eq_degree v]
      exact hno_iso v
    obtain ⟨u₀, hu₀⟩ := hne
    exact degree_ge_two_of_transferCond G (hcond_nbr u₀ hu₀)
  have hdv2_r : (2 : ℝ) ≤ (G.degree v : ℝ) := Nat.ofNat_le_cast.mpr hdv2
  have hdv1_pos : (0 : ℝ) < (G.degree v : ℝ) - 1 := by linarith
  have hterm : ∀ u ∈ G.neighborFinset v,
      ((G.maxDegree : ℝ) - G.averageDegree - (1 : ℝ) / 2) / ((G.degree v : ℝ) - 1) ≤
        transferCharge G u v := by
    intro u hu
    have hc := hcond_nbr u hu
    simp only [transferCharge, hc, ↓reduceIte, initCharge]
    have hden_pos : 0 < (G.degree u : ℝ) - (G.maxDegree : ℝ) + (G.degree v : ℝ) - 1 :=
      lt_of_lt_of_le zero_lt_one (one_le_transfer_denom G hc)
    rw [div_le_div_iff₀ hdv1_pos hden_pos]
    have hdu_le : (G.degree u : ℝ) ≤ (G.maxDegree : ℝ) :=
      Nat.cast_le.mpr (G.degree_le_maxDegree u)
    have hgap : 0 ≤ (G.maxDegree : ℝ) - (G.degree v : ℝ) + 1 - (G.averageDegree + 1 / 2) := by
      linarith
    have hdiff : ((G.degree u : ℝ) - G.averageDegree - 1 / 2) * ((G.degree v : ℝ) - 1) -
        ((G.maxDegree : ℝ) - G.averageDegree - 1 / 2) *
          ((G.degree u : ℝ) - (G.maxDegree : ℝ) + (G.degree v : ℝ) - 1) =
        ((G.maxDegree : ℝ) - (G.degree u : ℝ)) *
          ((G.maxDegree : ℝ) - (G.degree v : ℝ) + 1 - (G.averageDegree + 1 / 2)) := by
      ring
    nlinarith
  have hsum_ge : (G.degree v : ℝ) *
      (((G.maxDegree : ℝ) - G.averageDegree - (1 : ℝ) / 2) / ((G.degree v : ℝ) - 1)) ≤
      ∑ u : V, transferCharge G u v := by
    calc (G.degree v : ℝ) *
            (((G.maxDegree : ℝ) - G.averageDegree - (1 : ℝ) / 2) / ((G.degree v : ℝ) - 1))
        = ∑ _u ∈ G.neighborFinset v,
            (((G.maxDegree : ℝ) - G.averageDegree - (1 : ℝ) / 2) / ((G.degree v : ℝ) - 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree v]
      _ ≤ ∑ u ∈ G.neighborFinset v, transferCharge G u v := Finset.sum_le_sum hterm
      _ ≤ ∑ u : V, transferCharge G u v :=
          Finset.sum_le_univ_sum_of_nonneg fun u ↦ transferCharge_nonneg G u v
  have hfinal_alg : (3 : ℝ) / 2 ≤ ((G.degree v : ℝ) - G.averageDegree) +
      (G.degree v : ℝ) *
        (((G.maxDegree : ℝ) - G.averageDegree - (1 : ℝ) / 2) / ((G.degree v : ℝ) - 1)) := by
    rw [← sub_nonneg]
    have hmul : 0 ≤ (((G.degree v : ℝ) - G.averageDegree) +
        (G.degree v : ℝ) *
          (((G.maxDegree : ℝ) - G.averageDegree - (1 : ℝ) / 2) / ((G.degree v : ℝ) - 1)) -
        3 / 2) * ((G.degree v : ℝ) - 1) := by
      have hsimp : (((G.degree v : ℝ) - G.averageDegree) +
          (G.degree v : ℝ) *
            (((G.maxDegree : ℝ) - G.averageDegree - (1 : ℝ) / 2) / ((G.degree v : ℝ) - 1)) -
          3 / 2) * ((G.degree v : ℝ) - 1) =
        ((G.degree v : ℝ) - 2) * ((G.degree v : ℝ) - 1) +
          (G.degree v : ℝ) * ((G.maxDegree : ℝ) - 2 * G.averageDegree) +
          (G.averageDegree - 1 / 2) := by
        field_simp [hdv1_pos.ne']
        ring
      rw [hsimp]
      nlinarith
    exact nonneg_of_mul_nonneg_left hmul hdv1_pos
  unfold initCharge
  linarith

/-- **Theorem 3** (`thm:lower-bound-weak`, `main.tex:275-280`): let `G = (V, E)` be a nonempty
simple graph with no isolated vertices and `Δ(G) ≥ 2 * ad(G)`. Then the number of `Δ(G)`-weak
edges in `G` is at least `|E(G)| / (2 * ad(G)^2)`. -/
theorem card_weakEdgeFinset_ge [Nonempty V] (hno_iso : ∀ v : V, 0 < G.degree v)
    (hΔ : 2 * G.averageDegree ≤ (G.maxDegree : ℝ)) :
    (G.edgeFinset.card : ℝ) / (2 * G.averageDegree ^ 2) ≤
      ((weakEdgeFinset G G.maxDegree).card : ℝ) := by
  classical
  have had1 : (1 : ℝ) ≤ G.averageDegree := one_le_averageDegree G hno_iso
  have had_pos : 0 < G.averageDegree := lt_of_lt_of_le zero_lt_one had1
  let Vw : Finset V := Finset.univ.filter (IsWeakVertex G G.maxDegree)
  let Vs : Finset V := Finset.univ.filter (IsStrongVertex G G.maxDegree)
  have hstrong_bound : ∀ v ∈ Vs, (1 : ℝ) / 2 ≤ finalCharge G v := by
    intro v hv
    have hsv : IsStrongVertex G G.maxDegree v := (Finset.mem_filter.mp hv).2
    by_cases hdeg : G.averageDegree + (1 : ℝ) / 2 ≤ (G.degree v : ℝ)
    · exact finalCharge_ge_half_of_large_degree G hno_iso hΔ hdeg
    · push Not at hdeg
      linarith [finalCharge_ge_three_halves_of_strong_small_degree G hno_iso hΔ hsv hdeg]
  have hweak_bound : ∀ v ∈ Vw, 1 - G.averageDegree ≤ finalCharge G v := by
    intro v _
    by_cases hdeg : G.averageDegree + (1 : ℝ) / 2 ≤ (G.degree v : ℝ)
    · linarith [finalCharge_ge_half_of_large_degree G hno_iso hΔ hdeg]
    · push Not at hdeg
      have hsend : ∀ u : V, transferCharge G v u = 0 := by
        intro u
        unfold transferCharge
        split_ifs with hc
        · linarith [hc.1]
        · rfl
      have hfc : finalCharge G v = initCharge G v + ∑ u : V, transferCharge G u v := by
        simp [finalCharge, hsend]
      have hsum_nn : 0 ≤ ∑ u : V, transferCharge G u v :=
        Finset.sum_nonneg fun u _ ↦ transferCharge_nonneg G u v
      have hdv1 : (1 : ℝ) ≤ (G.degree v : ℝ) := Nat.one_le_cast.mpr (hno_iso v)
      rw [hfc]
      unfold initCharge
      linarith
  have hdisj : Disjoint Vw Vs := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : Vw ∪ Vs = Finset.univ := by
    ext v
    simp only [Vw, Vs, isStrongVertex_iff_not_weak, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact iff_true_intro (em _)
  have hcard_sum : (Vw.card : ℝ) + (Vs.card : ℝ) = (Fintype.card V : ℝ) := by
    have hnat : Vw.card + Vs.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    exact_mod_cast hnat
  have hzero : (Vw.card : ℝ) * (1 - G.averageDegree) + (Vs.card : ℝ) * ((1 : ℝ) / 2) ≤ 0 := by
    calc (Vw.card : ℝ) * (1 - G.averageDegree) + (Vs.card : ℝ) * ((1 : ℝ) / 2)
        = ∑ _v ∈ Vw, (1 - G.averageDegree) + ∑ _v ∈ Vs, ((1 : ℝ) / 2) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Vw, finalCharge G v + ∑ v ∈ Vs, finalCharge G v :=
          add_le_add (Finset.sum_le_sum hweak_bound) (Finset.sum_le_sum hstrong_bound)
      _ = ∑ v ∈ Vw ∪ Vs, finalCharge G v := (Finset.sum_union hdisj).symm
      _ = ∑ v : V, finalCharge G v := by rw [hunion]
      _ = 0 := sum_finalCharge_eq_zero G
  have hVw_ge : (Fintype.card V : ℝ) / (2 * G.averageDegree) ≤ (Vw.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hVw_le_edges : Vw.card ≤ 2 * (weakEdgeFinset G G.maxDegree).card := by
    have hsub : Vw ⊆ (weakEdgeFinset G G.maxDegree).biUnion Sym2.toFinset := by
      intro v hv
      obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hv).2
      exact Finset.mem_biUnion.mpr ⟨s(v, w), (mem_weakEdgeFinset G).mpr hw,
        Sym2.mem_toFinset.mpr (Sym2.mem_mk_left v w)⟩
    calc Vw.card ≤ ((weakEdgeFinset G G.maxDegree).biUnion Sym2.toFinset).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ e ∈ weakEdgeFinset G G.maxDegree, e.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ weakEdgeFinset G G.maxDegree, 2 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          induction e using Sym2.ind with
          | _ a b =>
            have hmem : s(a, b).toFinset ⊆ {a, b} := by
              intro x hx
              simp only [Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_insert,
                Finset.mem_singleton] at hx ⊢
              exact hx
            exact (Finset.card_le_card hmem).trans (Finset.card_le_two)
      _ = 2 * (weakEdgeFinset G G.maxDegree).card := by simp [mul_comm]
  have hVw_le_r : (Vw.card : ℝ) ≤ 2 * ((weakEdgeFinset G G.maxDegree).card : ℝ) := by
    exact_mod_cast hVw_le_edges
  have hhand : G.averageDegree * (Fintype.card V : ℝ) = 2 * (G.edgeFinset.card : ℝ) :=
    G.averageDegree_mul_card_eq_two_mul_card_edgeFinset
  rw [div_le_iff₀ (by positivity)]
  nlinarith

end Discharging

section Sharpness

/-- Vertex type of the tightness construction in Theorem 4 (`thm:best`, `main.tex:362-372`):
`Δ - d + 2` copies of `K_{d-1, d}`, where `V_d = Fin k × Fin (d - 1)` has degree `d` and
`V_Δ = Fin k × Fin d` has degree `Δ = d(d - 1)` after turning each slice `Fin k × {j}` into a
clique. -/
abbrev BestVert (d : ℕ) : Type :=
  (Fin (d * (d - 1) - d + 2) × Fin (d - 1)) ⊕ (Fin (d * (d - 1) - d + 2) × Fin d)

/-- The graph `G` from the proof of Theorem 4 (`thm:best`, `main.tex:365-372`). -/
@[expose]
def bestGraph (d : ℕ) : SimpleGraph (BestVert d) where
  Adj u v :=
    match u, v with
    | Sum.inl (i, _), Sum.inr (j, _) => i = j
    | Sum.inr (i, _), Sum.inl (j, _) => i = j
    | Sum.inr (i₁, a₁), Sum.inr (i₂, a₂) => a₁ = a₂ ∧ i₁ ≠ i₂
    | Sum.inl _, Sum.inl _ => False
  symm := ⟨fun u v h ↦ by
    cases u with
    | inl p =>
      cases v with
      | inl q => exact h
      | inr q => exact h.symm
    | inr p =>
      cases v with
      | inl q => exact h.symm
      | inr q => exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl p => exact h
    | inr p => exact h.2 rfl⟩

instance instDecidableRelBestGraph (d : ℕ) : DecidableRel (bestGraph d).Adj := by
  intro u v
  cases u with
  | inl p =>
    cases v with
    | inl q => exact isFalse id
    | inr q => exact inferInstanceAs (Decidable (p.1 = q.1))
  | inr p =>
    cases v with
    | inl q => exact inferInstanceAs (Decidable (p.1 = q.1))
    | inr q => exact inferInstanceAs (Decidable (p.2 = q.2 ∧ p.1 ≠ q.1))

private lemma bestGraph_k_eq (d : ℕ) (hd : 3 ≤ d) :
    d * (d - 1) - d + 2 = (d - 1) * (d - 1) + 1 := by
  cases d with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ r =>
      have h2 : r + 2 - 1 = r + 1 := by omega
      rw [h2]
      have h1 : (r + 2) * (r + 1) = (r + 1) * (r + 1) + (r + 1) := by ring
      have h3 : (r + 1) * (r + 1) + (r + 1) ≥ r + 2 := by nlinarith
      rw [h1]
      omega

private lemma bestGraph_degree_inl {d : ℕ} (_hd : 3 ≤ d)
    (p : Fin (d * (d - 1) - d + 2) × Fin (d - 1)) :
    (bestGraph d).degree (Sum.inl p) = d := by
  classical
  rw [← (bestGraph d).card_neighborFinset_eq_degree]
  have heq : (bestGraph d).neighborFinset (Sum.inl p) =
      Finset.univ.image (fun b : Fin d ↦ (Sum.inr (p.1, b) : BestVert d)) := by
    ext v
    rw [mem_neighborFinset]
    cases v with
    | inl q => simp [bestGraph]
    | inr q =>
      rcases q with ⟨q1, q2⟩
      simp only [bestGraph, Finset.mem_image, Finset.mem_univ, true_and, Sum.inr.injEq,
        Prod.mk.injEq]
      constructor
      · intro h; exact ⟨q2, h, rfl⟩
      · rintro ⟨_, h, _⟩; exact h
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
    Finset.card_univ, Fintype.card_fin]

private lemma bestGraph_degree_inr {d : ℕ} (hd : 3 ≤ d)
    (p : Fin (d * (d - 1) - d + 2) × Fin d) :
    (bestGraph d).degree (Sum.inr p) = d * (d - 1) := by
  classical
  rw [← (bestGraph d).card_neighborFinset_eq_degree]
  let leftNbrs : Finset (BestVert d) :=
    Finset.univ.image (fun a : Fin (d - 1) ↦ (Sum.inl (p.1, a) : BestVert d))
  let rightNbrs : Finset (BestVert d) :=
    (Finset.univ.erase p.1).image (fun i ↦ (Sum.inr (i, p.2) : BestVert d))
  have heq : (bestGraph d).neighborFinset (Sum.inr p) = leftNbrs ∪ rightNbrs := by
    ext v
    rw [mem_neighborFinset]
    cases v with
    | inl q =>
      rcases q with ⟨q1, q2⟩
      simp only [bestGraph, Finset.mem_union, leftNbrs, rightNbrs, Finset.mem_image,
        Finset.mem_univ, true_and, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq, and_false,
        exists_false, or_false]
      constructor
      · intro h; exact ⟨q2, h, rfl⟩
      · rintro ⟨_, h, _⟩; exact h
    | inr q =>
      rcases q with ⟨q1, q2⟩
      simp only [bestGraph, Finset.mem_union, leftNbrs, rightNbrs, Finset.mem_image,
        Finset.mem_univ, Finset.mem_erase, reduceCtorEq, and_false, exists_false, Sum.inr.injEq,
        Prod.mk.injEq, false_or]
      constructor
      · rintro ⟨ha, hi⟩
        exact ⟨q1, ⟨hi.symm, trivial⟩, rfl, ha⟩
      · rintro ⟨i, ⟨hi, _⟩, rfl, ha⟩
        exact ⟨ha, hi.symm⟩
  have hdisj : Disjoint leftNbrs rightNbrs := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [leftNbrs, rightNbrs, Finset.mem_image] at hv1 hv2
    obtain ⟨_, _, rfl⟩ := hv1
    obtain ⟨_, _, h⟩ := hv2
    cases h
  rw [heq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
    Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ p.1),
    Finset.card_univ, Fintype.card_fin]
  have hk := bestGraph_k_eq d hd
  have hle : d ≤ d * (d - 1) := by
    calc d = d * 1 := (mul_one d).symm
      _ ≤ d * (d - 1) := Nat.mul_le_mul_left d (by omega)
  omega

private lemma bestGraph_d_lt_delta {d : ℕ} (hd : 3 ≤ d) : d < d * (d - 1) := by
  have : 2 ≤ d - 1 := by omega
  nlinarith

private lemma bestGraph_maxDegree {d : ℕ} (hd : 3 ≤ d) :
    (bestGraph d).maxDegree = d * (d - 1) := by
  have hlt := bestGraph_d_lt_delta hd
  have hkpos : 0 < d * (d - 1) - d + 2 := by omega
  have hdpos : 0 < d := by omega
  refine le_antisymm ?_ ?_
  · have : Nonempty (BestVert d) := ⟨Sum.inr (⟨0, hkpos⟩, ⟨0, hdpos⟩)⟩
    obtain ⟨v, hv⟩ := (bestGraph d).exists_maximal_degree_vertex
    rw [hv]
    cases v with
    | inl p => rw [bestGraph_degree_inl hd p]; exact hlt.le
    | inr p => rw [bestGraph_degree_inr hd p]
  · let v₀ : BestVert d := Sum.inr (⟨0, hkpos⟩, ⟨0, hdpos⟩)
    calc d * (d - 1) = (bestGraph d).degree v₀ :=
          (bestGraph_degree_inr hd (⟨0, hkpos⟩, ⟨0, hdpos⟩)).symm
      _ ≤ (bestGraph d).maxDegree := (bestGraph d).degree_le_maxDegree v₀

private lemma bestGraph_degCount_inl {d : ℕ} (hd : 3 ≤ d)
    (p : Fin (d * (d - 1) - d + 2) × Fin (d - 1)) :
    degCount (bestGraph d) (d * (d - 1)) (Sum.inl p) = d := by
  rw [degCount_eq_card_filter]
  have hfilt : ((bestGraph d).neighborFinset (Sum.inl p)).filter
      (fun u ↦ (bestGraph d).degree u = d * (d - 1)) =
      (bestGraph d).neighborFinset (Sum.inl p) := by
    rw [Finset.filter_eq_self]
    intro v hv
    rw [mem_neighborFinset] at hv
    cases v with
    | inl q => exact False.elim hv
    | inr q => exact bestGraph_degree_inr hd q
  rw [hfilt, (bestGraph d).card_neighborFinset_eq_degree, bestGraph_degree_inl hd p]

private lemma bestGraph_degCount_inr {d : ℕ} (hd : 3 ≤ d)
    (p : Fin (d * (d - 1) - d + 2) × Fin d) :
    degCount (bestGraph d) (d * (d - 1)) (Sum.inr p) = d * (d - 1) - d + 1 := by
  classical
  have hlt := bestGraph_d_lt_delta hd
  rw [degCount_eq_card_filter]
  let rightNbrs : Finset (BestVert d) :=
    (Finset.univ.erase p.1).image (fun i ↦ (Sum.inr (i, p.2) : BestVert d))
  have heq : ((bestGraph d).neighborFinset (Sum.inr p)).filter
      (fun v ↦ (bestGraph d).degree v = d * (d - 1)) = rightNbrs := by
    ext v
    rw [Finset.mem_filter, mem_neighborFinset]
    cases v with
    | inl q =>
      simp only [bestGraph_degree_inl hd q, Nat.ne_of_lt hlt, and_false, rightNbrs,
        Finset.mem_image, reduceCtorEq, and_false, exists_false]
    | inr q =>
      rw [bestGraph_degree_inr hd q]
      rcases q with ⟨q1, q2⟩
      simp only [bestGraph, and_true, rightNbrs, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, Sum.inr.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨ha, hi⟩
        exact ⟨q1, hi.symm, rfl, ha⟩
      · rintro ⟨i, hi, rfl, ha⟩
        exact ⟨ha, hi.symm⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by simpa using h),
    Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ, Fintype.card_fin]
  omega

private lemma bestGraph_no_weak_edges {d : ℕ} (hd : 3 ≤ d) :
    weakEdgeFinset (bestGraph d) (bestGraph d).maxDegree = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_weakEdgeFinset] at he
  rw [bestGraph_maxDegree hd] at he
  have hlt := bestGraph_d_lt_delta hd
  have hle : d ≤ d * (d - 1) := hlt.le
  induction e using Sym2.ind with
  | _ u v =>
    rw [isWeakEdge_mk_iff] at he
    have hnot : ∀ a b : BestVert d, ¬ IsWeakAt (bestGraph d) (d * (d - 1)) a b := by
      rintro a b ⟨hadj, hbound⟩
      cases a with
      | inl p =>
        cases b with
        | inl q => exact hadj
        | inr q =>
          rw [bestGraph_degCount_inl hd p, bestGraph_degree_inr hd q] at hbound
          simp only [↓reduceIte] at hbound
          omega
      | inr p =>
        cases b with
        | inl q =>
          rw [bestGraph_degCount_inr hd p, bestGraph_degree_inl hd q] at hbound
          simp only [Nat.ne_of_lt hlt, ↓reduceIte, add_zero] at hbound
          omega
        | inr q =>
          rw [bestGraph_degCount_inr hd p, bestGraph_degree_inr hd q] at hbound
          simp only [↓reduceIte] at hbound
          have hk := bestGraph_k_eq d hd
          nlinarith
    rcases he with h1 | h2
    · exact hnot u v h1
    · exact hnot v u h2

private lemma bestGraph_averageDegree {d : ℕ} (hd : 3 ≤ d) :
    (bestGraph d).averageDegree =
      ((d : ℝ) + 1) / (2 * (d : ℝ) - 1) * ((d * (d - 1) : ℕ) : ℝ) := by
  have hkpos : 0 < d * (d - 1) - d + 2 := by
    have := bestGraph_k_eq d hd; omega
  have hcard : (Fintype.card (BestVert d) : ℝ) =
      ((d * (d - 1) - d + 2 : ℕ) : ℝ) * (2 * (d : ℝ) - 1) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    push_cast
    rw [hd1]
    ring
  have hsum : ∑ v : BestVert d, ((bestGraph d).degree v : ℝ) =
      ((d * (d - 1) - d + 2 : ℕ) : ℝ) * ((d : ℝ) + 1) * ((d * (d - 1) : ℕ) : ℝ) := by
    rw [Fintype.sum_sum_type]
    have hL : ∑ p : Fin (d * (d - 1) - d + 2) × Fin (d - 1),
        ((bestGraph d).degree (Sum.inl p) : ℝ) =
        ((d * (d - 1) - d + 2 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) * (d : ℝ) := by
      simp_rw [bestGraph_degree_inl hd]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have hR : ∑ p : Fin (d * (d - 1) - d + 2) × Fin d,
        ((bestGraph d).degree (Sum.inr p) : ℝ) =
        ((d * (d - 1) - d + 2 : ℕ) : ℝ) * (d : ℝ) * ((d * (d - 1) : ℕ) : ℝ) := by
      simp_rw [bestGraph_degree_inr hd]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [hL, hR]
    have hprod : ((d * (d - 1) : ℕ) : ℝ) = (d : ℝ) * ((d - 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hprod]
    ring
  rw [(bestGraph d).averageDegree_eq_sum_degrees_div, hsum, hcard]
  have hk_ne : ((d * (d - 1) - d + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
  have h2d_ne : (2 * (d : ℝ) - 1) ≠ 0 := by
    have : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
    linarith
  field_simp [hk_ne, h2d_ne]

/-- **Theorem 4** (`thm:best`, `main.tex:357-360`): for every `ε > 0` and every `N : ℕ`, there
exists a simple graph `G` on `n ≥ N` vertices with no isolated vertices, no `Δ(G)`-weak edges,
and `Δ(G) ≥ (2 - ε) * ad(G)`. -/
theorem exists_large_graph_no_weak_edges {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      N ≤ n ∧
      (∀ v : Fin n, 0 < G.degree v) ∧
      weakEdgeFinset G G.maxDegree = ∅ ∧
      (2 - ε) * G.averageDegree ≤ (G.maxDegree : ℝ) := by
  classical
  let d : ℕ := max 3 (max N (Nat.ceil (3 / ε)))
  have hd3 : 3 ≤ d := le_max_left _ _
  have hdN : N ≤ d := le_trans (le_max_left _ _) (le_max_right _ _)
  have hdε : 3 / ε ≤ (d : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _)))
  let e : BestVert d ≃ Fin (Fintype.card (BestVert d)) := Fintype.equivFin (BestVert d)
  let G : SimpleGraph (Fin (Fintype.card (BestVert d))) := (bestGraph d).map e.toEmbedding
  have : DecidableRel G.Adj := inferInstance
  have hiso : bestGraph d ≃g G :=
    SimpleGraph.Iso.map e (bestGraph d)
  refine ⟨Fintype.card (BestVert d), G, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
    have hk := bestGraph_k_eq d hd3
    have hk1 : 1 ≤ d * (d - 1) - d + 2 := by omega
    nlinarith
  · intro v
    have hdeg : G.degree v = (bestGraph d).degree (hiso.symm v) :=
      (hiso.symm.degree_eq v).symm
    rw [hdeg]
    cases hiso.symm v with
    | inl p => rw [bestGraph_degree_inl hd3 p]; omega
    | inr p => rw [bestGraph_degree_inr hd3 p]; have := bestGraph_d_lt_delta hd3; omega
  · have hΔ : G.maxDegree = (bestGraph d).maxDegree := hiso.maxDegree_eq.symm
    rw [Finset.eq_empty_iff_forall_notMem]
    intro edge hedge
    rw [mem_weakEdgeFinset, hΔ] at hedge
    have hpre : Sym2.map hiso.symm edge ∈ weakEdgeFinset (bestGraph d) (bestGraph d).maxDegree := by
      rw [mem_weakEdgeFinset]
      induction edge using Sym2.ind with
      | _ u v =>
        simp only [Sym2.map_mk, isWeakEdge_mk_iff] at hedge ⊢
        have hweak_symm : ∀ a b, IsWeakAt G (bestGraph d).maxDegree a b →
            IsWeakAt (bestGraph d) (bestGraph d).maxDegree (hiso.symm a) (hiso.symm b) := by
          intro a b ⟨hab, hbound⟩
          refine ⟨hiso.symm.map_rel_iff.mpr hab, ?_⟩
          have hd_b : (bestGraph d).degree (hiso.symm b) = G.degree b := hiso.symm.degree_eq b
          have hdc : degCount (bestGraph d) (bestGraph d).maxDegree (hiso.symm a) =
              degCount G (bestGraph d).maxDegree a := by
            rw [degCount_eq_card_filter, degCount_eq_card_filter]
            refine Finset.card_bij (fun w _ ↦ hiso w) ?_ ?_ ?_
            · intro w hw
              simp only [Finset.mem_filter, mem_neighborFinset] at hw ⊢
              refine ⟨?_, ?_⟩
              · simpa using hiso.map_rel_iff.mpr hw.1
              · rw [hiso.degree_eq w]; exact hw.2
            · intro w₁ _ w₂ _ h; exact hiso.injective h
            · intro w hw
              simp only [Finset.mem_filter, mem_neighborFinset] at hw
              refine ⟨hiso.symm w, Finset.mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr
                (hiso.symm.map_rel_iff.mpr hw.1), ?_⟩, hiso.apply_symm_apply w⟩
              rw [hiso.symm.degree_eq w]; exact hw.2
          rw [hdc, hd_b]
          exact hbound
        rcases hedge with h1 | h2
        · exact Or.inl (hweak_symm u v h1)
        · exact Or.inr (hweak_symm v u h2)
    rw [bestGraph_no_weak_edges hd3] at hpre
    exact Finset.notMem_empty _ hpre
  · rw [← hiso.averageDegree_eq, ← hiso.maxDegree_eq, bestGraph_averageDegree hd3,
      bestGraph_maxDegree hd3]
    have hd_r : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd3
    have hΔ_nn : (0 : ℝ) ≤ ((d * (d - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
    have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
    have h3_le : 3 / ((d : ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ hd1_pos]
      have : 3 ≤ ε * (d : ℝ) := by linarith [(div_le_iff₀ hε).mp hdε]
      nlinarith
    have hfac : (2 - ε) * (((d : ℝ) + 1) / (2 * (d : ℝ) - 1)) ≤ 1 := by
      have h1 : (2 - ε) ≤ 2 - 3 / ((d : ℝ) + 1) := by linarith
      have h2 : (2 - 3 / ((d : ℝ) + 1)) * (((d : ℝ) + 1) / (2 * (d : ℝ) - 1)) = 1 := by
        field_simp [hd1_pos.ne', h2d_pos.ne']
        ring
      have hpos_rat : 0 ≤ ((d : ℝ) + 1) / (2 * (d : ℝ) - 1) := by positivity
      linarith [mul_le_mul_of_nonneg_right h1 hpos_rat]
    nlinarith

end Sharpness

end Papers.arxiv_2401_13839
