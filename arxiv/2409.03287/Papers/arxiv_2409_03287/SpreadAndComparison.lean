module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi Shetty, B. R. Rakshith, Sayinath
   Udupa N. V., "On the $\mathcal{ABS}$ spectrum and energy of graphs", arXiv:2409.03287v1,
   https://arxiv.org/abs/2409.03287v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03287.Defs

import Papers.arxiv_2409_03287.EigenvalueCharacterization
import Papers.arxiv_2409_03287.SpectralMatrixTools
import Papers.arxiv_2409_03287.SpectralRadiusBounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral Spread and Star-Degree Upper Bound

Formalization (under standard Lean axioms) of the $\mathcal{ABS}$ spectral spread bounds and
the star-degree upper bound on $\mathcal{ABS}$ energy with its equality characterization
from Section 4 (`\label{sec5}`) of Shetty, Rakshith, and Sayinath Udupa,
"On the $\mathcal{ABS}$ spectrum and energy of graphs" (`arXiv:2409.03287`).

## Main declarations

- **$\mathcal{ABS}$ spectral spread bounds**: `spread_absEigenvalues_bounds`.
- **Star-degree upper bound on $\mathcal{ABS}$ energy and equality characterization**:
  `absEnergy_le_star_bound`, `absEnergy_eq_star_bound_iff`.

## Source correspondence

Corresponds to `abse.tex`, Section 4 (`\label{sec5}`):
- Lemma 4.3 (`\label{spread bound}`): `spread_absEigenvalues_bounds`.
- Theorem 4.3: `absEnergy_le_star_bound` and `absEnergy_eq_star_bound_iff`.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2409_03287

open scoped Papers.arxiv_2409_03287
open SimpleGraph Matrix

/-! ### 1. Shared Spectral and Degree Helpers -/

section SharedHelpers

private lemma one_le_degree_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩

private lemma exists_vertex_degree_eq_maxDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ∃ u : V, G.degree u = G.maxDegree := by
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ (fun v ↦ G.degree v) Finset.univ_nonempty
  exact ⟨u, le_antisymm (G.degree_le_maxDegree u)
    (G.maxDegree_le_of_forall_degree_le _ fun w ↦ hu w (Finset.mem_univ w))⟩

private lemma degree_toSimpleGraph_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.ConnectedComponent) [Fintype c]
    [DecidableRel c.toSimpleGraph.Adj] (u : c) :
    c.toSimpleGraph.degree u = G.degree u.1 := by
  rw [← c.toSimpleGraph.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (w : c) _ ↦ w.1)
    (fun w hw ↦ (G.mem_neighborFinset u.1 w.1).mpr
      ((c.toSimpleGraph_adj u.2 w.2).mp ((c.toSimpleGraph.mem_neighborFinset u w).mp hw)))
    (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  intro v hv
  have huv : G.Adj u.1 v := (G.mem_neighborFinset u.1 v).mp hv
  have hv_mem : v ∈ c := by
    rw [← u.2]; exact ConnectedComponent.sound (Adj.reachable huv.symm)
  exact ⟨⟨v, hv_mem⟩, (c.toSimpleGraph.mem_neighborFinset u ⟨v, hv_mem⟩).mpr
    ((c.toSimpleGraph_adj u.2 hv_mem).mpr huv), rfl⟩

private lemma absEigenvalues_last_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 1 ≤ Fintype.card V) :
    absEigenvalues G ⟨Fintype.card V - 1, by omega⟩ ≤ 0 := by
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have hsum := sum_absEigenvalues_eq_zero G
  have hle : (Fintype.card V : ℝ) * absEigenvalues G last ≤
      ∑ i : Fin (Fintype.card V), absEigenvalues G i := by
    calc (Fintype.card V : ℝ) * absEigenvalues G last
        = ∑ _i : Fin (Fintype.card V), absEigenvalues G last := by simp [nsmul_eq_mul]
      _ ≤ ∑ i : Fin (Fintype.card V), absEigenvalues G i :=
          Finset.sum_le_sum fun i _ ↦
            absEigenvalues_antitone G (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt))
  rw [hsum] at hle
  exact nonpos_of_mul_nonpos_right hle (Nat.cast_pos.mpr (by omega))

private lemma absEigenvalues_zero_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 1 ≤ Fintype.card V) :
    0 ≤ absEigenvalues G ⟨0, by omega⟩ := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  simpa [absSpectralRadius_def, weightedSpectralRadius_def, absEigenvalues_def] using
    absSpectralRadius_nonneg G

private lemma row_sq_sum_absMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ u), (absMatrix G u k) ^ 2 =
      ∑ k ∈ G.neighborFinset u, absWeight (G.degree u) (G.degree k) ^ 2 := by
  have h0 : (absMatrix G u u) ^ 2 = 0 := by simp
  have hsplit : ∑ k : V, (absMatrix G u k) ^ 2 =
      (absMatrix G u u) ^ 2 +
        ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ u), (absMatrix G u k) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext k; simp [eq_comm]
  rw [h0, zero_add] at hsplit
  rw [← hsplit, G.neighborFinset_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases huk : G.Adj u k <;> simp [absMatrix_apply, huk]

private lemma div_sub_two_le_div_sub_two {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (s - 2) / s ≤ (t - 2) / t := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  rw [div_le_div_iff₀ hs ht]
  nlinarith

private lemma spread_ge_star_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 1 ≤ Fintype.card V) :
    2 * Real.sqrt ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1)) ≤
      absEigenvalues G ⟨0, by omega⟩ +
        |absEigenvalues G ⟨Fintype.card V - 1, by omega⟩| := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases Nat.lt_or_ge G.maxDegree 2 with hlt2 | hge2
  · have hnonpos :
        (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1) ≤ 0 := by
      interval_cases G.maxDegree <;> norm_num
    rw [Real.sqrt_eq_zero_of_nonpos hnonpos, mul_zero]
    linarith [absEigenvalues_zero_nonneg G hcard,
      abs_nonneg (absEigenvalues G ⟨Fintype.card V - 1, by omega⟩)]
  · obtain ⟨u, hu⟩ := exists_vertex_degree_eq_maxDegree G
    have hsp := spread_ge_two_mul_sqrt_row_sq_sum (isHermitian_absMatrix G) u
    change 2 * Real.sqrt (∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ u), (absMatrix G u k) ^ 2) ≤
      absEigenvalues G ⟨0, by omega⟩ - absEigenvalues G ⟨Fintype.card V - 1, by omega⟩ at hsp
    rw [row_sq_sum_absMatrix_eq] at hsp
    have hΔ_real : (2 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hge2
    have hterm_ge : ∀ k ∈ G.neighborFinset u,
        ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1) ≤
          absWeight (G.degree u) (G.degree k) ^ 2 := fun k hk ↦ by
      have hadj : G.Adj u k := (G.mem_neighborFinset u k).mp hk
      have hdk : (1 : ℝ) ≤ (G.degree k : ℝ) := by exact_mod_cast one_le_degree_of_adj hadj.symm
      rw [absWeight_sq_of_two_le (by rw [hu]; linarith)]
      have h1 := div_sub_two_le_div_sub_two (s := (G.maxDegree : ℝ) + 1)
        (t := (G.degree u : ℝ) + (G.degree k : ℝ)) (by linarith) (by rw [hu]; linarith)
      linarith [show (((G.maxDegree : ℝ) + 1) - 2) / ((G.maxDegree : ℝ) + 1) =
        ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1) by ring]
    have hsum_ge :
        (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1) ≤
          ∑ k ∈ G.neighborFinset u, absWeight (G.degree u) (G.degree k) ^ 2 := by
      calc (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1)
          = ∑ _k ∈ G.neighborFinset u,
              ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1) := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hu, nsmul_eq_mul, mul_div_assoc]
        _ ≤ ∑ k ∈ G.neighborFinset u, absWeight (G.degree u) (G.degree k) ^ 2 :=
            Finset.sum_le_sum hterm_ge
    have hsqrt_le :
        2 * Real.sqrt ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1)) ≤
          2 * Real.sqrt (∑ k ∈ G.neighborFinset u, absWeight (G.degree u) (G.degree k) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_ge) (by norm_num)
    rw [abs_of_nonpos (absEigenvalues_last_nonpos G hcard)]
    linarith

private lemma card_le_two_of_connected_of_adj_deg_sum_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {u w : V}
    (hadj : G.Adj u w) (hdeg2 : G.degree u + G.degree w ≤ 2) : Fintype.card V ≤ 2 := by
  classical
  have hdu1 := one_le_degree_of_adj hadj
  have hdw1 := one_le_degree_of_adj hadj.symm
  have hsub : (Finset.univ : Finset V) ⊆ {u, w} := fun z _ ↦ by
    obtain ⟨p⟩ := hconn u z
    suffices h : ∀ {x y : V} (q : G.Walk x y), (x = u ∨ x = w) → y ∈ ({u, w} : Finset V) from
      h p (Or.inl rfl)
    intro x y q
    induction q with
    | nil =>
        intro hx; rcases hx with hxu | hxw
        · simp [hxu]
        · simp [hxw]
    | @cons x b d hxb _ ih =>
        intro hx; apply ih
        rcases hx with hxu | hxw
        · right
          obtain ⟨t, ht⟩ := Finset.card_eq_one.mp
            ((G.card_neighborFinset_eq_degree u).trans (by omega))
          have hb := ht ▸ (G.mem_neighborFinset u b).mpr (hxu ▸ hxb)
          have hw := ht ▸ (G.mem_neighborFinset u w).mpr hadj
          exact (Finset.mem_singleton.mp hb).trans (Finset.mem_singleton.mp hw).symm
        · left
          obtain ⟨t, ht⟩ := Finset.card_eq_one.mp
            ((G.card_neighborFinset_eq_degree w).trans (by omega))
          have hb := ht ▸ (G.mem_neighborFinset w b).mpr (hxw ▸ hxb)
          have hu := ht ▸ (G.mem_neighborFinset w u).mpr hadj.symm
          exact (Finset.mem_singleton.mp hb).trans (Finset.mem_singleton.mp hu).symm
  simpa using (Finset.card_le_card hsub).trans Finset.card_le_two

end SharedHelpers

/-! ### 2. Bounds on the $\mathcal{ABS}$ Spectral Spread (Lemma 4.3) -/

section SpreadBounds

/-- **Bounds on the $\mathcal{ABS}$ spectral spread**: for any connected finite simple graph `G`
of order at least `2` with maximum degree $\Delta$ and minimum degree $\delta$,
$$2\sqrt{\frac{\Delta(\Delta + \delta - 2)}{\Delta + \delta}} \le \eta_1(G) + |\eta_n(G)|
  \le 2\sqrt{|E(G)| - H(G)}.$$ -/
theorem spread_absEigenvalues_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    2 * Real.sqrt ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + (G.minDegree : ℝ) - 2) /
        ((G.maxDegree : ℝ) + (G.minDegree : ℝ))) ≤
      absEigenvalues G ⟨0, by omega⟩ +
        |absEigenvalues G ⟨Fintype.card V - 1, by omega⟩| ∧
    absEigenvalues G ⟨0, by omega⟩ +
        |absEigenvalues G ⟨Fintype.card V - 1, by omega⟩| ≤
      2 * Real.sqrt ((G.edgeFinset.card : ℝ) - harmonicIndex G) := by
  have : Nonempty V := hconn.nonempty
  let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  constructor
  · obtain ⟨u, hu⟩ := exists_vertex_degree_eq_maxDegree G
    have hsp := spread_ge_two_mul_sqrt_row_sq_sum (isHermitian_absMatrix G) u
    change 2 * Real.sqrt (∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ u), (absMatrix G u k) ^ 2) ≤
      absEigenvalues G i₀ - absEigenvalues G last at hsp
    rw [row_sq_sum_absMatrix_eq] at hsp
    have hδ1 : 1 ≤ G.minDegree := G.le_minDegree_of_forall_le_degree 1 fun w ↦ by
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨z, hzw⟩ := exists_ne w; obtain ⟨p⟩ := hconn w z
      cases p with
      | nil => exact absurd rfl hzw.symm
      | cons hadj _ => exact one_le_degree_of_adj hadj
    have hδ_real : (1 : ℝ) ≤ (G.minDegree : ℝ) := by exact_mod_cast hδ1
    have hΔ_real : (1 : ℝ) ≤ (G.maxDegree : ℝ) := by
      exact_mod_cast (hδ1.trans G.minDegree_le_maxDegree)
    have hterm_ge : ∀ k ∈ G.neighborFinset u,
        ((G.maxDegree : ℝ) + (G.minDegree : ℝ) - 2) / ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) ≤
          absWeight (G.degree u) (G.degree k) ^ 2 := fun k hk ↦ by
      have hadj : G.Adj u k := (G.mem_neighborFinset u k).mp hk
      have hdk1 : (1 : ℝ) ≤ (G.degree k : ℝ) := by exact_mod_cast one_le_degree_of_adj hadj.symm
      rw [absWeight_sq_of_two_le (by rw [hu]; linarith)]
      refine div_sub_two_le_div_sub_two (by linarith) ?_
      rw [hu]; linarith [Nat.cast_le (α := ℝ).mpr (G.minDegree_le_degree k)]
    have hsum_ge :
        (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + (G.minDegree : ℝ) - 2) /
          ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) ≤
          ∑ k ∈ G.neighborFinset u, absWeight (G.degree u) (G.degree k) ^ 2 := by
      calc (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + (G.minDegree : ℝ) - 2) /
              ((G.maxDegree : ℝ) + (G.minDegree : ℝ))
          = ∑ _k ∈ G.neighborFinset u,
              ((G.maxDegree : ℝ) + (G.minDegree : ℝ) - 2) /
                ((G.maxDegree : ℝ) + (G.minDegree : ℝ)) := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hu, nsmul_eq_mul, mul_div_assoc]
        _ ≤ ∑ k ∈ G.neighborFinset u, absWeight (G.degree u) (G.degree k) ^ 2 :=
            Finset.sum_le_sum hterm_ge
    have hsqrt_le :
        2 * Real.sqrt ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) + (G.minDegree : ℝ) - 2) /
            ((G.maxDegree : ℝ) + (G.minDegree : ℝ))) ≤
          2 * Real.sqrt (∑ k ∈ G.neighborFinset u, absWeight (G.degree u) (G.degree k) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum_ge) (by norm_num)
    rw [abs_of_nonpos (absEigenvalues_last_nonpos G (by omega))]
    linarith
  · have hne : i₀ ≠ last := fun h ↦ by
      have := congrArg Fin.val h; simp [i₀, last] at this; omega
    have htwo_le : absEigenvalues G i₀ ^ 2 + absEigenvalues G last ^ 2 ≤
        ∑ i : Fin (Fintype.card V), absEigenvalues G i ^ 2 := by
      calc absEigenvalues G i₀ ^ 2 + absEigenvalues G last ^ 2
          = ∑ i ∈ ({i₀, last} : Finset _), absEigenvalues G i ^ 2 := by rw [Finset.sum_pair hne]
        _ ≤ ∑ i : Fin (Fintype.card V), absEigenvalues G i ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    rw [sum_absEigenvalues_sq_eq] at htwo_le
    have hsq_le : (absEigenvalues G i₀ + |absEigenvalues G last|) ^ 2 ≤
        4 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) := by
      have habs_sq : |absEigenvalues G last| ^ 2 = absEigenvalues G last ^ 2 := sq_abs _
      nlinarith [sq_nonneg (absEigenvalues G i₀ - |absEigenvalues G last|)]
    calc absEigenvalues G i₀ + |absEigenvalues G last|
        = Real.sqrt ((absEigenvalues G i₀ + |absEigenvalues G last|) ^ 2) :=
          (Real.sqrt_sq (add_nonneg (absEigenvalues_zero_nonneg G (by omega)) (abs_nonneg _))).symm
      _ ≤ Real.sqrt (4 * ((G.edgeFinset.card : ℝ) - harmonicIndex G)) := Real.sqrt_le_sqrt hsq_le
      _ = 2 * Real.sqrt ((G.edgeFinset.card : ℝ) - harmonicIndex G) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 2),
            Real.sqrt_sq (by norm_num)]

end SpreadBounds

/-! ### 3. Star-Degree Upper Bound on $\mathcal{ABS}$ Energy (Theorem 4.3) -/

section StarDegreeEnergyBound

private lemma starBoundParam_nonneg (d : ℕ) :
    0 ≤ (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1) := by
  rcases Nat.lt_or_ge d 2 with hlt | hge
  · interval_cases d <;> norm_num
  · have hd : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hge
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)

private lemma starObjective_le_and_eq_iff {n : ℕ} (hn : 2 ≤ n) {S a x : ℝ}
    (ha : 0 ≤ a) (hlo : 2 * S / (n : ℝ) ≤ a ^ 2) (hax : a ≤ x) (hxS : x ^ 2 ≤ S) :
    2 * x + Real.sqrt (2 * ((n : ℝ) - 2) * (S - x ^ 2)) ≤
      2 * a + Real.sqrt (2 * ((n : ℝ) - 2) * (S - a ^ 2)) ∧
    (2 * x + Real.sqrt (2 * ((n : ℝ) - 2) * (S - x ^ 2)) =
      2 * a + Real.sqrt (2 * ((n : ℝ) - 2) * (S - a ^ 2)) ↔ x = a) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn2_nn : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have ha2_le_x2 : a ^ 2 ≤ x ^ 2 := by nlinarith
  have ha2_le_S : a ^ 2 ≤ S := ha2_le_x2.trans hxS
  rcases eq_or_lt_of_le hax with rfl | hlt
  · exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · have hn3 : 3 ≤ n := by
      by_contra hlt3
      have hn2 : n = 2 := by omega
      subst hn2; simp only [Nat.cast_ofNat] at hlo
      have : a ^ 2 < x ^ 2 := by nlinarith
      linarith
    have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    set u : ℝ := Real.sqrt (2 * ((n : ℝ) - 2) * (S - x ^ 2))
    set v : ℝ := Real.sqrt (2 * ((n : ℝ) - 2) * (S - a ^ 2))
    have hu_sq : u ^ 2 = 2 * ((n : ℝ) - 2) * (S - x ^ 2) :=
      Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hn2_nn) (by linarith))
    have hv_sq : v ^ 2 = 2 * ((n : ℝ) - 2) * (S - a ^ 2) :=
      Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hn2_nn) (by linarith))
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hv_nn : 0 ≤ v := Real.sqrt_nonneg _
    have h2S : 2 * S ≤ a ^ 2 * (n : ℝ) := (div_le_iff₀ hn_pos).mp hlo
    have hv_bound : v ≤ ((n : ℝ) - 2) * a := by
      have hv_sq_le : v ^ 2 ≤ (((n : ℝ) - 2) * a) ^ 2 := by rw [hv_sq]; nlinarith
      rw [← Real.sqrt_sq (mul_nonneg hn2_nn ha)]
      exact Real.sqrt_le_sqrt (hv_sq.symm ▸ hv_sq_le)
    have ha2_lt_x2 : a ^ 2 < x ^ 2 := by nlinarith
    have hu_lt_v : u < v := by
      have hu2_lt_v2 : u ^ 2 < v ^ 2 := by rw [hu_sq, hv_sq]; nlinarith
      nlinarith
    have hvu_pos : 0 < v + u := by linarith
    have hvu_lt : v + u < ((n : ℝ) - 2) * (x + a) := by nlinarith
    have hdiff_eq : (v - u) * (v + u) = 2 * (x - a) * (((n : ℝ) - 2) * (x + a)) := by
      calc (v - u) * (v + u) = v ^ 2 - u ^ 2 := by ring
        _ = 2 * (x - a) * (((n : ℝ) - 2) * (x + a)) := by rw [hv_sq, hu_sq]; ring
    have hstrict_mul : 2 * (x - a) * (v + u) < (v - u) * (v + u) := by
      rw [hdiff_eq]
      exact mul_lt_mul_of_pos_left hvu_lt (by linarith)
    have hstrict : 2 * x + u < 2 * a + v := by
      have : 2 * (x - a) < v - u := lt_of_mul_lt_mul_right hstrict_mul hvu_pos.le
      linarith
    exact ⟨hstrict.le, ⟨fun heq ↦ absurd heq hstrict.ne, fun hxa ↦ absurd hxa hlt.ne'⟩⟩

private lemma finset_sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 ∧
      ((∑ i ∈ s, f i) ^ 2 = (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 →
        ∀ i ∈ s, ∀ j ∈ s, f i = f j) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    set μ : ℝ := (∑ i ∈ s, f i) / (s.card : ℝ)
    have hsum_μ : ∑ i ∈ s, f i = (s.card : ℝ) * μ := (mul_div_cancel₀ _ hcard_pos.ne').symm
    have hvar : ∑ i ∈ s, (f i - μ) ^ 2 =
        (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2 / (s.card : ℝ) := by
      calc ∑ i ∈ s, (f i - μ) ^ 2
          = (∑ i ∈ s, f i ^ 2) - 2 * μ * (∑ i ∈ s, f i) + (s.card : ℝ) * μ ^ 2 := by
            simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
            ring
        _ = (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2 / (s.card : ℝ) := by
            rw [hsum_μ]; field_simp [hcard_pos.ne']; ring
    have hvar_nn : 0 ≤ ∑ i ∈ s, (f i - μ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hle : (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
      have h1 : (∑ i ∈ s, f i) ^ 2 / (s.card : ℝ) ≤ ∑ i ∈ s, f i ^ 2 := by linarith
      rwa [div_le_iff₀ hcard_pos, mul_comm] at h1
    refine ⟨hle, fun heq i hi j hj ↦ ?_⟩
    have hvar0 : ∑ k ∈ s, (f k - μ) ^ 2 = 0 := by
      rw [hvar, heq, mul_div_cancel_left₀ _ hcard_pos.ne', sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hvar0
    linarith [sq_eq_zero_iff.mp (hzero i hi), sq_eq_zero_iff.mp (hzero j hj)]

private lemma absEnergy_le_star_bound_with_eq_conds {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    (havg : 2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) / (Fintype.card V : ℝ) ≤
      (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1)) :
    absEnergy G ≤
      2 * Real.sqrt ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1)) +
        Real.sqrt (2 * ((Fintype.card V : ℝ) - 2) *
          ((G.edgeFinset.card : ℝ) - harmonicIndex G -
            (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1))) ∧
    (absEnergy G =
      2 * Real.sqrt ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1)) +
        Real.sqrt (2 * ((Fintype.card V : ℝ) - 2) *
          ((G.edgeFinset.card : ℝ) - harmonicIndex G -
            (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1))) →
      absEigenvalues G ⟨0, by omega⟩ =
        Real.sqrt ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1)) ∧
      absEigenvalues G ⟨Fintype.card V - 1, by omega⟩ =
        -Real.sqrt ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1)) ∧
      ∀ i j : Fin (Fintype.card V), 0 < i.1 → i.1 < Fintype.card V - 1 →
        0 < j.1 → j.1 < Fintype.card V - 1 →
        |absEigenvalues G i| = |absEigenvalues G j|) := by
  set n := Fintype.card V
  set S : ℝ := (G.edgeFinset.card : ℝ) - harmonicIndex G
  set A : ℝ := (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1)
  let i₀ : Fin n := ⟨0, by omega⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  let mid : Finset (Fin n) := (Finset.univ.erase i₀).erase last
  have hi₀_ne_last : i₀ ≠ last := fun h ↦ by
    have := congrArg Fin.val h; simp [i₀, last] at this; omega
  have hmid_card : mid.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₀_ne_last.symm, Finset.mem_univ last⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    omega
  have hη₀_nn : 0 ≤ absEigenvalues G i₀ := absEigenvalues_zero_nonneg G (by omega)
  have hηn_np : absEigenvalues G last ≤ 0 := absEigenvalues_last_nonpos G (by omega)
  have hsplit_energy : absEnergy G =
      (absEigenvalues G i₀ + |absEigenvalues G last|) + ∑ i ∈ mid, |absEigenvalues G i| := by
    rw [absEnergy_eq_sum_absEigenvalues,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) _
        (Finset.mem_erase.mpr ⟨hi₀_ne_last.symm, Finset.mem_univ last⟩),
      abs_of_nonneg hη₀_nn, add_assoc]
  have hsplit_sq : ∑ i ∈ mid, |absEigenvalues G i| ^ 2 =
      2 * S - absEigenvalues G i₀ ^ 2 - absEigenvalues G last ^ 2 := by
    have htot := sum_absEigenvalues_sq_eq G
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) _
        (Finset.mem_erase.mpr ⟨hi₀_ne_last.symm, Finset.mem_univ last⟩)] at htot
    rw [Finset.sum_congr rfl fun _ _ ↦ sq_abs _]; linarith
  set x : ℝ := (absEigenvalues G i₀ + |absEigenvalues G last|) / 2
  have h_amgm : 2 * x ^ 2 ≤ absEigenvalues G i₀ ^ 2 + absEigenvalues G last ^ 2 := by
    have hdiff := sq_nonneg (absEigenvalues G i₀ - |absEigenvalues G last|)
    dsimp [x]
    linarith [show 2 * ((absEigenvalues G i₀ + |absEigenvalues G last|) / 2) ^ 2 +
      (absEigenvalues G i₀ - |absEigenvalues G last|) ^ 2 / 2 =
      absEigenvalues G i₀ ^ 2 + absEigenvalues G last ^ 2 by
      rw [← sq_abs (absEigenvalues G last)]; ring]
  have hxS : x ^ 2 ≤ S := by
    have hmid_nn : 0 ≤ ∑ i ∈ mid, |absEigenvalues G i| ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hn2_nn : (0 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
    linarith
  obtain ⟨hcs, hcs_eq⟩ := finset_sq_sum_le_card_mul_sum_sq mid (fun i ↦ |absEigenvalues G i|)
  have hcast_mid : (mid.card : ℝ) = (n : ℝ) - 2 := by
    rw [hmid_card, Nat.cast_sub hcard, Nat.cast_ofNat]
  rw [hcast_mid, hsplit_sq] at hcs hcs_eq
  have hmid_le_sqrt : ∑ i ∈ mid, |absEigenvalues G i| ≤
      Real.sqrt (2 * ((n : ℝ) - 2) * (S - x ^ 2)) := by
    have h1 : (∑ i ∈ mid, |absEigenvalues G i|) ^ 2 ≤ 2 * ((n : ℝ) - 2) * (S - x ^ 2) := by
      nlinarith
    calc ∑ i ∈ mid, |absEigenvalues G i|
        = Real.sqrt ((∑ i ∈ mid, |absEigenvalues G i|) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).symm
      _ ≤ Real.sqrt (2 * ((n : ℝ) - 2) * (S - x ^ 2)) := Real.sqrt_le_sqrt h1
  set a : ℝ := Real.sqrt A
  have ha_sq : a ^ 2 = A := Real.sq_sqrt (starBoundParam_nonneg G.maxDegree)
  have hax : a ≤ x := by
    have hsp := spread_ge_star_bound G (by omega)
    have h2x : 2 * x = absEigenvalues G i₀ + |absEigenvalues G last| := by dsimp [x]; ring
    linarith
  obtain ⟨hobj_le, hobj_eq⟩ :=
    starObjective_le_and_eq_iff hcard (Real.sqrt_nonneg _) (ha_sq.symm ▸ havg) hax hxS
  rw [ha_sq] at hobj_le hobj_eq
  have hlhs_eq : absEnergy G = 2 * x + ∑ i ∈ mid, |absEigenvalues G i| := by
    rw [hsplit_energy]; dsimp [x]; ring
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have hxa : x = a := hobj_eq.mp (by linarith)
  have hsum_eq_sqrt : ∑ i ∈ mid, |absEigenvalues G i| =
      Real.sqrt (2 * ((n : ℝ) - 2) * (S - x ^ 2)) := by linarith
  have hsq_eq_mid : (∑ i ∈ mid, |absEigenvalues G i|) ^ 2 =
      2 * ((n : ℝ) - 2) * (S - x ^ 2) := by
    rw [hsum_eq_sqrt, Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hn2_nn) (by linarith))]
  have h_amgm_eq : absEigenvalues G i₀ ^ 2 + absEigenvalues G last ^ 2 = 2 * x ^ 2 := by
    by_contra hne_amgm
    have hlt_amgm : 2 * x ^ 2 < absEigenvalues G i₀ ^ 2 + absEigenvalues G last ^ 2 :=
      lt_of_le_of_ne h_amgm (Ne.symm hne_amgm)
    rcases eq_or_lt_of_le hn2_nn with hn2_0 | hn2_pos
    · have hn2 : n = 2 := Nat.cast_injective (by linarith : (n : ℝ) = 2)
      have hmid_empty : mid = ∅ := Finset.card_eq_zero.mp (by omega)
      simp only [hmid_empty, Finset.sum_empty] at hsplit_sq
      have hS_le : S ≤ a ^ 2 := by
        have havg2 : 2 * S / (2 : ℝ) ≤ a ^ 2 := by
          have hcast2 : (n : ℝ) = 2 := by exact_mod_cast hn2
          have havg' : 2 * S / (n : ℝ) ≤ a ^ 2 := ha_sq.symm ▸ havg
          rwa [hcast2] at havg'
        linarith
      have ha2_le_x2 : a ^ 2 ≤ x ^ 2 := by nlinarith [Real.sqrt_nonneg A]
      linarith
    · nlinarith
  have hη_abs_eq : absEigenvalues G i₀ = |absEigenvalues G last| := by
    have hdiff_sq : (absEigenvalues G i₀ - |absEigenvalues G last|) ^ 2 = 0 := by
      have habs_sq : |absEigenvalues G last| ^ 2 = absEigenvalues G last ^ 2 := sq_abs _
      dsimp [x] at h_amgm_eq; linarith
    linarith [sq_eq_zero_iff.mp hdiff_sq]
  have hη₀_val : absEigenvalues G i₀ = a := by dsimp [x] at hxa; linarith
  have hηn_val : absEigenvalues G last = -a := by
    rw [abs_of_nonpos hηn_np] at hη_abs_eq; linarith
  refine ⟨hη₀_val, hηn_val, fun i j hi0 hin hj0 hjn ↦ ?_⟩
  have hcs_att : (∑ i ∈ mid, |absEigenvalues G i|) ^ 2 =
      ((n : ℝ) - 2) * (2 * S - absEigenvalues G i₀ ^ 2 - absEigenvalues G last ^ 2) := by
    calc (∑ i ∈ mid, |absEigenvalues G i|) ^ 2
        = 2 * ((n : ℝ) - 2) * (S - x ^ 2) := hsq_eq_mid
      _ = ((n : ℝ) - 2) * (2 * S - 2 * x ^ 2) := by ring
      _ = ((n : ℝ) - 2) * (2 * S - (absEigenvalues G i₀ ^ 2 + absEigenvalues G last ^ 2)) := by
          rw [← h_amgm_eq]
      _ = ((n : ℝ) - 2) * (2 * S - absEigenvalues G i₀ ^ 2 - absEigenvalues G last ^ 2) := by ring
  have hi_mem : i ∈ mid := by
    simp only [mid, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨Fin.ne_of_val_ne (by dsimp [last]; omega), Fin.ne_of_val_ne (by dsimp [i₀]; omega)⟩
  have hj_mem : j ∈ mid := by
    simp only [mid, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨Fin.ne_of_val_ne (by dsimp [last]; omega), Fin.ne_of_val_ne (by dsimp [i₀]; omega)⟩
  exact hcs_eq hcs_att i hi_mem j hj_mem

private lemma isBipartite_component_of_minEigenvalue_eq_neg_max {V : Type*}
    {G : SimpleGraph V} (H : G.ConnectedComponent)
    [Fintype H] [DecidableEq H] [Nonempty H] [DecidableRel H.toSimpleGraph.Adj]
    (hr_pos : 0 < absSpectralRadius H.toSimpleGraph)
    (hmin : absEigenvalues H.toSimpleGraph
        ⟨Fintype.card H - 1, Nat.sub_lt Fintype.card_pos zero_lt_one⟩ =
      -absSpectralRadius H.toSimpleGraph) :
    H.toSimpleGraph.IsBipartite := by
  have hcardH1 : 1 ≤ Fintype.card H := Fintype.card_pos
  let M := absMatrix H.toSimpleGraph
  let hH := isHermitian_absMatrix H.toSimpleGraph
  let hMs := isSymm_absMatrix H.toSimpleGraph
  set rad := absSpectralRadius H.toSimpleGraph
  let e : Fin (Fintype.card H) ≃ H := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card H))
  let last : Fin (Fintype.card H) := ⟨Fintype.card H - 1, by omega⟩
  have hk_eig : hH.eigenvalues (e last) = -rad := by
    have heq := hH.eigenvalues_apply_equivOfCardEq last
    rw [heq]; exact hmin
  let v : H → ℝ := (hH.eigenvectorBasis (e last)).ofLp
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hnorm := hH.eigenvectorBasis.orthonormal.1 (e last)
    have hzero : hH.eigenvectorBasis (e last) = 0 := PiLp.ext fun u ↦ congrFun hv0 u
    rw [hzero, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hMv : M *ᵥ v = (-rad) • v := by
    simpa [v, hk_eig] using hH.mulVec_eigenvectorBasis (e last)
  let y : H → ℝ := fun u ↦ |v u|
  have hy_nn : ∀ u : H, 0 ≤ y u := fun u ↦ abs_nonneg (v u)
  have hy_ne : y ≠ 0 := by
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hv_ne
    exact Function.ne_iff.mpr ⟨u₀, abs_ne_zero.mpr hu₀⟩
  have hle_My : ∀ u : H, rad * y u ≤ (M *ᵥ y) u := fun u ↦ by
    calc rad * y u = |(-rad) * v u| := by rw [abs_mul, abs_neg, abs_of_pos hr_pos]
      _ = |(M *ᵥ v) u| := by rw [← smul_eq_mul, ← Pi.smul_apply, ← hMv]
      _ = |∑ w : H, M u w * v w| := rfl
      _ ≤ ∑ w : H, |M u w * v w| := Finset.abs_sum_le_sum_abs _ _
      _ = (M *ᵥ y) u := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          have hnn : 0 ≤ M u w := by
            simp only [M, absMatrix_apply]; split_ifs <;> [exact absWeight_nonneg _ _; exact le_rfl]
          rw [abs_mul, abs_of_nonneg hnn]
  have hray_le : y ⬝ᵥ (M *ᵥ y) ≤ rad * (y ⬝ᵥ y) := by
    have h := hMs.dotProduct_mulVec_le_maxEigenvalue_mul y
    rwa [hMs.maxEigenvalue_eq_eigenvalues₀_zero] at h
  have hray_ge : rad * (y ⬝ᵥ y) ≤ y ⬝ᵥ (M *ᵥ y) := by
    calc rad * (y ⬝ᵥ y) = ∑ u : H, y u * (rad * y u) := by
          simp only [dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ u : H, y u * (M *ᵥ y) u :=
          Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hle_My u) (hy_nn u)
      _ = y ⬝ᵥ (M *ᵥ y) := rfl
  have hMy : M *ᵥ y = rad • y := by
    have hdot : y ⬝ᵥ (M *ᵥ y) = hMs.maxEigenvalue * (y ⬝ᵥ y) := by
      rw [hMs.maxEigenvalue_eq_eigenvalues₀_zero]; exact le_antisymm hray_le hray_ge
    have h := hMs.mulVec_eq_maxEigenvalue_smul_of_dotProduct hdot
    rwa [hMs.maxEigenvalue_eq_eigenvalues₀_zero] at h
  have hconnH : H.toSimpleGraph.Connected := H.connected_toSimpleGraph
  have hcardH3 : 3 ≤ Fintype.card H := by
    by_contra hlt3
    have hM0 : M = 0 := by
      ext u w; simp only [M, absMatrix_apply, Matrix.zero_apply, ite_eq_right_iff]; intro hadj
      have hdu1 := one_le_degree_of_adj hadj; have hdw1 := one_le_degree_of_adj hadj.symm
      have := H.toSimpleGraph.degree_lt_card_verts u; have := H.toSimpleGraph.degree_lt_card_verts w
      exact absWeight_eq_zero_of_add_eq_two
        (by exact_mod_cast (by omega : H.toSimpleGraph.degree u + H.toSimpleGraph.degree w = 2))
    rw [hM0, Matrix.zero_mulVec] at hMy
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hy_ne
    have h0 := congrFun hMy u₀; simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h0
    exact mul_ne_zero hr_pos.ne' hu₀ h0.symm
  have hirr : M.IsIrreducible := by
    have : Nontrivial H := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    refine isIrreducible_weightedAdjMatrix_of_connected hconnH absWeight_nonneg fun u w hadj ↦ ?_
    refine absWeight_pos ?_; by_contra hle2
    have hnat : H.toSimpleGraph.degree u + H.toSimpleGraph.degree w ≤ 2 := by
      exact_mod_cast le_of_not_gt hle2
    have := card_le_two_of_connected_of_adj_deg_sum_le_two hconnH hadj hnat; omega
  have hy_pos : ∀ u : H, 0 < y u := by
    by_contra hnot; push Not at hnot; obtain ⟨a, ha⟩ := hnot
    have ha0 : y a = 0 := le_antisymm ha (hy_nn a)
    have hstep : ∀ {x z : H}, 0 < M x z → y x = 0 → y z = 0 := fun {x z} hMxz hx0 ↦ by
      have hsum0 : ∑ t : H, M x t * y t = 0 := by
        refine le_antisymm ?_ (Finset.sum_nonneg fun t _ ↦ mul_nonneg (hirr.nonneg x t) (hy_nn t))
        calc ∑ t : H, M x t * y t = (M *ᵥ y) x := rfl
          _ = rad * y x := congrFun hMy x
          _ ≤ 0 := by rw [hx0, mul_zero]
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
        mul_nonneg (hirr.nonneg x t) (hy_nn t)).mp hsum0 z (Finset.mem_univ z)
      exact (mul_eq_zero.mp hterm).resolve_left hMxz.ne'
    have hpath : ∀ {x z : H} (p : @Quiver.Path H M.toQuiver x z), y x = 0 → y z = 0 := by
      intro x z p; let _ : Quiver H := M.toQuiver
      induction p with | nil => exact id | cons _ e ih => exact fun hx ↦ hstep e.down (ih hx)
    exact hy_ne (funext fun b ↦ let ⟨p, _⟩ := hirr.connected a b; hpath p ha0)
  have hv_nonzero : ∀ u : H, v u ≠ 0 := fun u ↦ abs_ne_zero.mp (hy_pos u).ne'
  refine ⟨SimpleGraph.Coloring.mk (fun u ↦ if 0 < v u then (0 : Fin 2) else 1) ?_⟩
  intro u w hadj
  have hMuw_pos : 0 < M u w := by
    simp only [M, absMatrix_apply, hadj, ↓reduceIte]
    refine absWeight_pos ?_; by_contra hle2
    have hnat : H.toSimpleGraph.degree u + H.toSimpleGraph.degree w ≤ 2 := by
      exact_mod_cast le_of_not_gt hle2
    have := card_le_two_of_connected_of_adj_deg_sum_le_two hconnH hadj hnat; omega
  have hsum_abs : ∑ z : H, M u z * |v z| = |∑ z : H, M u z * v z| := by
    have h1 : (M *ᵥ y) u = rad * y u := congrFun hMy u
    have h2 : (M *ᵥ v) u = (-rad) * v u := congrFun hMv u
    change ∑ z : H, M u z * |v z| = rad * |v u| at h1
    change ∑ z : H, M u z * v z = (-rad) * v u at h2
    rw [h1, h2, abs_mul, abs_neg, abs_of_pos hr_pos]
  by_cases hvu : 0 < v u
  · have hneg_sum : ∑ z : H, M u z * v z < 0 := by
      have h2 : ∑ z : H, M u z * v z = (-rad) * v u := congrFun hMv u
      have hpos_prod : 0 < rad * v u := mul_pos hr_pos hvu
      linarith
    rw [abs_of_neg hneg_sum, ← Finset.sum_neg_distrib] at hsum_abs
    have hle_z : ∀ z ∈ Finset.univ, -(M u z * v z) ≤ M u z * |v z| := fun z _ ↦ by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs (v z)) (hirr.nonneg u z)
    have hw_eq := (Finset.sum_eq_sum_iff_of_le hle_z).mp hsum_abs.symm w (Finset.mem_univ w)
    rw [← mul_neg] at hw_eq
    have hvw_neg : -v w = |v w| := mul_left_cancel₀ hMuw_pos.ne' hw_eq
    have hvw_not_pos : ¬ 0 < v w := by linarith [abs_nonneg (v w)]
    simp [hvu, hvw_not_pos]
  · have hvu_lt : v u < 0 := lt_of_le_of_ne (not_lt.mp hvu) (hv_nonzero u)
    have hpos_sum : 0 < ∑ z : H, M u z * v z := by
      have h2 : ∑ z : H, M u z * v z = (-rad) * v u := congrFun hMv u
      have hpos_prod : 0 < rad * (-v u) := mul_pos hr_pos (neg_pos.mpr hvu_lt)
      linarith
    rw [abs_of_pos hpos_sum] at hsum_abs
    have hle_z : ∀ z ∈ Finset.univ, M u z * v z ≤ M u z * |v z| := fun z _ ↦
      mul_le_mul_of_nonneg_left (le_abs_self (v z)) (hirr.nonneg u z)
    have hw_eq := (Finset.sum_eq_sum_iff_of_le hle_z).mp hsum_abs.symm w (Finset.mem_univ w)
    have hvw_abs : v w = |v w| := mul_left_cancel₀ hMuw_pos.ne' hw_eq
    have hvw_pos : 0 < v w := by linarith [hy_pos w]
    simp [hvu, hvw_pos]

private lemma starGraph_degree_eq (d : ℕ) (x : Fin (d + 1)) :
    (SimpleGraph.starGraph (0 : Fin (d + 1))).degree x = if x = 0 then d else 1 := by
  by_cases hx : x = 0
  · subst hx
    rw [← (SimpleGraph.starGraph (0 : Fin (d + 1))).card_neighborFinset_eq_degree]
    have hset : (SimpleGraph.starGraph (0 : Fin (d + 1))).neighborFinset 0 =
        Finset.univ.erase 0 := by
      ext y; simp [starGraph_adj, ne_comm]
    simp [hset]
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hx
    rw [← (SimpleGraph.starGraph (0 : Fin (d + 1))).card_neighborFinset_eq_degree]
    have hset : (SimpleGraph.starGraph (0 : Fin (d + 1))).neighborFinset k.succ = {0} := by
      ext y
      simp only [mem_neighborFinset, starGraph_adj, Fin.succ_ne_zero, false_or,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simp [h, Fin.succ_ne_zero], h⟩⟩
    simp [hset, Fin.succ_ne_zero]

private lemma component_iso_star_of_maxDegree_eq {V : Type*}
    {G : SimpleGraph V} (H : G.ConnectedComponent)
    [Fintype H] [DecidableEq H] [DecidableRel H.toSimpleGraph.Adj]
    {d : ℕ} (hd : 2 ≤ d) [Nonempty H] (u₀ : H) (hu₀ : H.toSimpleGraph.degree u₀ = d)
    (hbip : H.toSimpleGraph.IsBipartite)
    (hspec : absSpectralRadius H.toSimpleGraph ≤
      Real.sqrt ((d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1))) :
    Nonempty (H.toSimpleGraph ≃g SimpleGraph.starGraph (0 : Fin (d + 1))) := by
  obtain ⟨c⟩ := hbip
  let N := H.toSimpleGraph.neighborFinset u₀
  have hN_card : N.card = d := (H.toSimpleGraph.card_neighborFinset_eq_degree u₀).trans hu₀
  let eN : Fin d ≃ N := (Fintype.equivFinOfCardEq ((Fintype.card_coe N).trans hN_card)).symm
  let f : Fin (d + 1) → H := fun i ↦
    if hi : i = 0 then u₀ else (eN ⟨i.1 - 1, by have := i.2; omega⟩).1
  have hf_zero : f 0 = u₀ := rfl
  have hf_succ : ∀ k : Fin d, f k.succ = (eN k).1 := fun k ↦ by simp [f, Fin.succ_ne_zero]
  have hfinj : Function.Injective f := by
    intro i j hij
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · exact hi.trans hj.symm
    · simp only [hi, hf_zero] at hij
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj; rw [hf_succ] at hij
      exact absurd hij ((H.toSimpleGraph.mem_neighborFinset u₀ _).mp (eN k).2).ne
    · simp only [hj, hf_zero] at hij
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi; rw [hf_succ] at hij
      exact absurd hij.symm ((H.toSimpleGraph.mem_neighborFinset u₀ _).mp (eN k).2).ne
    · obtain ⟨ki, rfl⟩ := Fin.exists_succ_eq.mpr hi
      obtain ⟨kj, rfl⟩ := Fin.exists_succ_eq.mpr hj
      rw [hf_succ, hf_succ] at hij; exact congrArg Fin.succ (eN.injective (Subtype.ext hij))
  have hadj_iff : ∀ i j : Fin (d + 1),
      (SimpleGraph.starGraph (0 : Fin (d + 1))).Adj i j ↔ H.toSimpleGraph.Adj (f i) (f j) := by
    intro i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi; subst hj; simp
    · subst hi; obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj
      simp only [starGraph_adj, Fin.succ_ne_zero, and_true, true_or, hf_zero, hf_succ]
      exact ⟨fun _ ↦ (H.toSimpleGraph.mem_neighborFinset u₀ _).mp (eN k).2,
        fun _ ↦ (Fin.succ_ne_zero k).symm⟩
    · subst hj; obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi
      simp only [starGraph_adj, Fin.succ_ne_zero, and_true, or_true, hf_zero, hf_succ]
      exact ⟨fun _ ↦ ((H.toSimpleGraph.mem_neighborFinset u₀ _).mp (eN k).2).symm,
        fun _ ↦ Fin.succ_ne_zero k⟩
    · obtain ⟨ki, rfl⟩ := Fin.exists_succ_eq.mpr hi
      obtain ⟨kj, rfl⟩ := Fin.exists_succ_eq.mpr hj
      simp only [starGraph_adj, Fin.succ_ne_zero, or_self, and_false, false_iff, hf_succ]
      intro hadj
      have h1 := c.valid ((H.toSimpleGraph.mem_neighborFinset u₀ _).mp (eN ki).2)
      have h2 := c.valid ((H.toSimpleGraph.mem_neighborFinset u₀ _).mp (eN kj).2)
      have hc12 : c (eN ki).1 = c (eN kj).1 := by
        apply Fin.ext
        have h1_ne : (c u₀).1 ≠ (c (eN ki).1).1 := Fin.val_ne_of_ne h1
        have h2_ne : (c u₀).1 ≠ (c (eN kj).1).1 := Fin.val_ne_of_ne h2
        have h0_lt := (c u₀).2
        have h1_lt := (c (eN ki).1).2
        have h2_lt := (c (eN kj).1).2
        omega
      exact c.valid hadj hc12
  let K := SimpleGraph.starGraph (0 : Fin (d + 1))
  let femb : Fin (d + 1) ↪ H := ⟨f, hfinj⟩
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (absMatrix H.toSimpleGraph).submatrix femb femb
  have hB_herm : B.IsHermitian := (isHermitian_absMatrix H.toSimpleGraph).submatrix femb
  have hle_B : ∀ i j : Fin (d + 1), absMatrix K i j ≤ B i j := fun i j ↦ by
    simp only [absMatrix_apply, B, Matrix.submatrix_apply, femb, Function.Embedding.coeFn_mk]
    split_ifs with hK hH₁ hH₂
    · have hK_sum : (K.degree i : ℝ) + (K.degree j : ℝ) = (d : ℝ) + 1 := by
        simp only [K, starGraph_adj] at hK
        rcases hK with ⟨hij, rfl | rfl⟩
        · rw [starGraph_degree_eq d 0, starGraph_degree_eq d j]; simp [hij.symm]
        · rw [starGraph_degree_eq d i, starGraph_degree_eq d 0]; simp [hij, add_comm]
      have hH_sum : (d : ℝ) + 1 ≤
          (H.toSimpleGraph.degree (f i) : ℝ) + (H.toSimpleGraph.degree (f j) : ℝ) := by
        simp only [K, starGraph_adj] at hK
        rcases hK with ⟨_, rfl | rfl⟩
        · rw [hf_zero, hu₀]
          have h1 : (1 : ℝ) ≤ (H.toSimpleGraph.degree (f j) : ℝ) := by
            exact_mod_cast one_le_degree_of_adj hH₁.symm
          linarith
        · rw [hf_zero, hu₀]
          have h1 : (1 : ℝ) ≤ (H.toSimpleGraph.degree (f i) : ℝ) := by
            exact_mod_cast one_le_degree_of_adj hH₁
          linarith
      refine absWeight_le_of_le (by rw [hK_sum]; positivity) ?_
      rw [hK_sum]; exact hH_sum
    · exact absurd ((hadj_iff i j).mp hK) hH₁
    · exact absurd ((hadj_iff i j).mpr hH₂) hK
    · exact le_rfl
  have hnn_K : ∀ i j : Fin (d + 1), 0 ≤ absMatrix K i j := fun i j ↦ by
    simp only [absMatrix_apply]; split_ifs <;> [exact absWeight_nonneg _ _; exact le_rfl]
  have hmono := maxEigenvalue_mono_of_nonneg (isHermitian_absMatrix K) hB_herm hnn_K hle_B
  have ⟨_, hinter⟩ := cauchy_interlacing_submatrix
    (isHermitian_absMatrix H.toSimpleGraph) femb ⟨0, by rw [Fintype.card_fin]; omega⟩
  have hK_rad : (isHermitian_absMatrix K).eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ =
      Real.sqrt ((d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1)) := by
    rw [← absSpectralRadius_starGraph d, absSpectralRadius_def, weightedSpectralRadius_def,
      weightedAdjEigenvalues_def]
    rfl
  have hB_eq_K : absMatrix K = B := by
    by_contra hne_mat
    have hK_conn : K.Connected := by
      refine ⟨fun i j ↦ ?_⟩
      by_cases hi : i = 0
      · subst hi; by_cases hj : j = 0
        · subst hj; exact ⟨.nil⟩
        · exact ⟨SimpleGraph.Adj.toWalk (G := K) ⟨Ne.symm hj, Or.inl rfl⟩⟩
      · by_cases hj : j = 0
        · subst hj; exact ⟨SimpleGraph.Adj.toWalk (G := K) ⟨hi, Or.inr rfl⟩⟩
        · exact ⟨(SimpleGraph.Adj.toWalk (G := K) ⟨hi, Or.inr rfl⟩).append
            (SimpleGraph.Adj.toWalk (G := K) ⟨Ne.symm hj, Or.inl rfl⟩)⟩
    have hirr_K : (absMatrix K).IsIrreducible := by
      have : Nontrivial (Fin (d + 1)) :=
        Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
      refine isIrreducible_weightedAdjMatrix_of_connected hK_conn
        absWeight_nonneg fun i j hadj ↦ absWeight_pos ?_
      simp only [K, starGraph_adj] at hadj
      rcases hadj with ⟨hij, rfl | rfl⟩
      · rw [starGraph_degree_eq d 0, starGraph_degree_eq d j]; simp only [↓reduceIte, hij.symm]
        exact_mod_cast (by omega : 2 < d + 1)
      · rw [starGraph_degree_eq d i, starGraph_degree_eq d 0]; simp only [hij, ↓reduceIte]
        exact_mod_cast (by omega : 2 < 1 + d)
    have hlt := maxEigenvalue_lt_of_isIrreducible
      (isHermitian_absMatrix K) hB_herm hirr_K hle_B hne_mat
    change _ ≤ absSpectralRadius H.toSimpleGraph at hinter
    linarith
  have hdeg_leaf : ∀ k : Fin d, H.toSimpleGraph.degree (f k.succ) = 1 := fun k ↦ by
    have hent := congrFun (congrFun hB_eq_K 0) k.succ
    have hadjK : (SimpleGraph.starGraph (0 : Fin (d + 1))).Adj 0 k.succ :=
      ⟨(Fin.succ_ne_zero k).symm, Or.inl rfl⟩
    have hadjH : H.toSimpleGraph.Adj (f 0) (f k.succ) := (hadj_iff 0 k.succ).mp hadjK
    rw [hf_zero] at hadjH
    dsimp only [K] at hent
    simp only [absMatrix_apply, hadjK, hadjH, ↓reduceIte, B, Matrix.submatrix_apply, femb,
      Function.Embedding.coeFn_mk, starGraph_degree_eq d 0, starGraph_degree_eq d k.succ,
      Fin.succ_ne_zero, hf_zero, hu₀, Nat.cast_one] at hent
    have h1le : 1 ≤ H.toSimpleGraph.degree (f k.succ) := one_le_degree_of_adj hadjH.symm
    by_contra hne1
    have h2le : (2 : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ d + 1)
    have hlt_deg : (d : ℝ) + 1 < (d : ℝ) + (H.toSimpleGraph.degree (f k.succ) : ℝ) := by
      exact_mod_cast (by omega : d + 1 < d + H.toSimpleGraph.degree (f k.succ))
    have hstrict := absWeight_lt_of_lt h2le hlt_deg
    linarith
  have hsurj : Function.Surjective f := fun x ↦ by
    obtain ⟨p⟩ := H.connected_toSimpleGraph u₀ x
    suffices h : ∀ {a b : H} (q : H.toSimpleGraph.Walk a b),
        a ∈ Set.range f → b ∈ Set.range f from h p ⟨0, hf_zero⟩
    intro a b q
    induction q with
    | nil => exact id
    | @cons a b z hab _ ih =>
        rintro ⟨i, rfl⟩; apply ih
        by_cases hi0 : i = 0
        · subst hi0; rw [hf_zero] at hab
          exact ⟨(eN.symm ⟨b, (H.toSimpleGraph.mem_neighborFinset u₀ b).mpr hab⟩).succ,
            by simp [hf_succ]⟩
        · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi0
          have hadj0 : H.toSimpleGraph.Adj (f k.succ) u₀ :=
            ((H.toSimpleGraph.mem_neighborFinset u₀ _).mp (eN k).2).symm
          obtain ⟨t, ht⟩ := Finset.card_eq_one.mp
            ((H.toSimpleGraph.card_neighborFinset_eq_degree (f k.succ)).trans (hdeg_leaf k))
          have hb_t := ht ▸ (H.toSimpleGraph.mem_neighborFinset (f k.succ) b).mpr hab
          have hu_t := ht ▸ (H.toSimpleGraph.mem_neighborFinset (f k.succ) u₀).mpr hadj0
          have hbu : b = u₀ :=
            (Finset.mem_singleton.mp hb_t).trans (Finset.mem_singleton.mp hu_t).symm
          exact ⟨0, hf_zero.trans hbu.symm⟩
  exact ⟨(RelIso.mk (Equiv.ofBijective f ⟨hfinj, hsurj⟩) fun {a b} ↦ (hadj_iff a b).symm).symm⟩

private lemma component_iso_K2_or_K1_of_all_absEigenvalues_zero {V : Type*}
    {G : SimpleGraph V} (H : G.ConnectedComponent)
    [Fintype H] [DecidableEq H] [DecidableRel H.toSimpleGraph.Adj]
    (hall0 : ∀ i : Fin (Fintype.card H), absEigenvalues H.toSimpleGraph i = 0) :
    Nonempty (H.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2))) ∨
      Nonempty (H.toSimpleGraph ≃g (⊥ : SimpleGraph (Fin 1))) := by
  have : Nonempty H := H.connected_toSimpleGraph.nonempty
  obtain ⟨p, q, hpq, ⟨iso⟩⟩ :=
    (all_absEigenvalues_eq_iff H.toSimpleGraph).mp fun i j ↦ (hall0 i).trans (hall0 j).symm
  have hne_pk : Nonempty ((Σ _ : Fin p, Fin 2) ⊕ Fin q) := ⟨iso (Classical.arbitrary H)⟩
  have hconn : (pK2UnionqK1 p q).Connected :=
    ⟨fun x y ↦ let ⟨w⟩ := H.connected_toSimpleGraph (iso.symm x) (iso.symm y)
      ⟨(w.map iso.toEmbedding).copy (iso.apply_symm_apply x) (iso.apply_symm_apply y)⟩⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp1
  · have hq1 : 1 ≤ q := by have := Fintype.card_pos (α := H); omega
    have hq_le1 : q ≤ 1 := by
      by_contra hq2
      obtain ⟨w⟩ := hconn (Sum.inr ⟨0, by omega⟩) (Sum.inr ⟨1, by omega⟩)
      suffices h : ∀ {a b : (Σ _ : Fin 0, Fin 2) ⊕ Fin q} (w' : (pK2UnionqK1 0 q).Walk a b),
          a = b from absurd (h w) (by simp)
      intro a b w'
      induction w' with
      | nil => rfl
      | @cons a b d hab _ _ =>
          rcases a with ⟨i, _⟩ | j₁ <;> rcases b with ⟨i', _⟩ | j₂
          · exact Fin.elim0 i
          · exact Fin.elim0 i
          · exact Fin.elim0 i'
          · simp at hab
    have hq_eq1 : q = 1 := by omega
    subst hq_eq1; right
    exact ⟨iso.trans
      { toFun := fun _ ↦ 0, invFun := fun _ ↦ Sum.inr 0
        left_inv := by
          rintro (⟨i, _⟩ | j)
          · exact Fin.elim0 i
          · fin_cases j; rfl
        right_inv := fun i ↦ by fin_cases i; rfl
        map_rel_iff' := by
          rintro (⟨i, _⟩ | j₁) (⟨i', _⟩ | j₂)
          · exact Fin.elim0 i
          · exact Fin.elim0 i
          · exact Fin.elim0 i'
          · simp }⟩
  · have hp_le1 : p ≤ 1 := by
      by_contra hp2
      obtain ⟨w⟩ := hconn (Sum.inl ⟨⟨0, by omega⟩, 0⟩) (Sum.inl ⟨⟨1, by omega⟩, 0⟩)
      suffices h : ∀ {a b : (Σ _ : Fin p, Fin 2) ⊕ Fin q} (w' : (pK2UnionqK1 p q).Walk a b),
          ∀ i₀, a = Sum.inl ⟨i₀, 0⟩ ∨ a = Sum.inl ⟨i₀, 1⟩ →
            b = Sum.inl ⟨i₀, 0⟩ ∨ b = Sum.inl ⟨i₀, 1⟩ by
        rcases h w ⟨0, by omega⟩ (Or.inl rfl) with h0 | h1
        · simp at h0
        · simp at h1
      intro a b w' i₀ ha
      induction w' with
      | nil => exact ha
      | @cons a b d hab _ ih =>
          apply ih
          rcases ha with rfl | rfl <;> rcases b with ⟨i', b'⟩ | j' <;>
            simp only [pK2UnionqK1_adj_inl_inl, pK2UnionqK1_adj_inl_inr] at hab
          · obtain ⟨rfl, _⟩ := hab; fin_cases b' <;> simp
          · obtain ⟨rfl, _⟩ := hab; fin_cases b' <;> simp
    have hq0 : q = 0 := by
      by_contra hq1
      obtain ⟨w⟩ := hconn (Sum.inl ⟨⟨0, by omega⟩, 0⟩) (Sum.inr ⟨0, by omega⟩)
      suffices h : ∀ {a b : (Σ _ : Fin p, Fin 2) ⊕ Fin q} (w' : (pK2UnionqK1 p q).Walk a b),
          (∃ x, a = Sum.inl x) → (∃ y, b = Sum.inl y) by
        obtain ⟨y, hy⟩ := h w ⟨_, rfl⟩; simp at hy
      intro a b w' ha
      induction w' with
      | nil => exact ha
      | @cons a b d hab _ ih =>
          apply ih; rcases ha with ⟨x, rfl⟩; rcases b with y | j
          · exact ⟨y, rfl⟩
          · simp at hab
    have hp_eq1 : p = 1 := by omega
    subst hp_eq1; subst hq0; left
    exact ⟨iso.trans
      { toFun := fun | .inl ⟨_, b⟩ => b | .inr j => Fin.elim0 j
        invFun := fun b ↦ .inl ⟨0, b⟩
        left_inv := by
          rintro (⟨i, b⟩ | j)
          · fin_cases i; rfl
          · exact Fin.elim0 j
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          rintro (⟨i₁, b₁⟩ | j₁) (⟨i₂, b₂⟩ | j₂)
          · fin_cases i₁; fin_cases i₂; simp
          · exact Fin.elim0 j₂
          · exact Fin.elim0 j₁
          · exact Fin.elim0 j₁ }⟩

private lemma iso_pStarUnionqK2UnionrK1_of_component_decomp {V : Type*} [Fintype V]
    (G : SimpleGraph V) {d : ℕ} (H₀ : G.ConnectedComponent)
    (hH₀ : Nonempty (H₀.toSimpleGraph ≃g SimpleGraph.starGraph (0 : Fin (d + 1))))
    (hother : ∀ H : G.ConnectedComponent, H ≠ H₀ →
      Nonempty (H.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2))) ∨
        Nonempty (H.toSimpleGraph ≃g (⊥ : SimpleGraph (Fin 1)))) :
    ∃ q r : ℕ, 1 * (d + 1) + 2 * q + r = Fintype.card V ∧
      Nonempty (G ≃g pStarUnionqK2UnionrK1 1 d q r) := by
  classical
  let C₂ : Finset G.ConnectedComponent := Finset.univ.filter fun H ↦ H ≠ H₀ ∧ Fintype.card H = 2
  let C₁ : Finset G.ConnectedComponent := Finset.univ.filter fun H ↦ H ≠ H₀ ∧ Fintype.card H ≠ 2
  have hC₂_iso : ∀ H ∈ C₂, Nonempty (H.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2))) := by
    intro H hH; obtain ⟨hne, hcard2⟩ := (Finset.mem_filter.mp hH).2
    rcases hother H hne with h2 | ⟨⟨e1⟩⟩
    · exact h2
    · have := Fintype.card_congr e1.toEquiv; simp at this; omega
  have hC₁_iso : ∀ H ∈ C₁, Nonempty (H.toSimpleGraph ≃g (⊥ : SimpleGraph (Fin 1))) := by
    intro H hH; obtain ⟨hne, hcard_ne2⟩ := (Finset.mem_filter.mp hH).2
    rcases hother H hne with ⟨⟨e2⟩⟩ | h1
    · have := Fintype.card_congr e2.toEquiv; simp at this; omega
    · exact h1
  let e₀ := Classical.choice hH₀
  let eC₂ : C₂ ≃ Fin C₂.card := Fintype.equivFinOfCardEq (Fintype.card_coe C₂)
  let eC₁ : C₁ ≃ Fin C₁.card := Fintype.equivFinOfCardEq (Fintype.card_coe C₁)
  let iso₂ : ∀ i : Fin C₂.card, (eC₂.symm i).1.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2)) :=
    fun i ↦ Classical.choice (hC₂_iso _ (eC₂.symm i).2)
  let iso₁ : ∀ j : Fin C₁.card, (eC₁.symm j).1.toSimpleGraph ≃g (⊥ : SimpleGraph (Fin 1)) :=
    fun j ↦ Classical.choice (hC₁_iso _ (eC₁.symm j).2)
  let W := (Σ _ : Fin 1, Fin (d + 1)) ⊕ ((Σ _ : Fin C₂.card, Fin 2) ⊕ Fin C₁.card)
  let toSig : W → Σ c : G.ConnectedComponent, c
    | .inl ⟨_, x⟩ => ⟨H₀, e₀.symm x⟩
    | .inr (.inl ⟨i, b⟩) => ⟨(eC₂.symm i).1, (iso₂ i).symm b⟩
    | .inr (.inr j) => ⟨(eC₁.symm j).1, (iso₁ j).symm 0⟩
  have hinj : Function.Injective toSig := by
    rintro (⟨a₁, x₁⟩ | ⟨i₁, b₁⟩ | j₁) (⟨a₂, x₂⟩ | ⟨i₂, b₂⟩ | j₂) h
    · rw [Subsingleton.elim a₁ 0, Subsingleton.elim a₂ 0]
      have hx : e₀.symm x₁ = e₀.symm x₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      exact congrArg (fun x : Fin (d + 1) ↦ (Sum.inl ⟨(0 : Fin 1), x⟩ : W)) (e₀.symm.injective hx)
    · exfalso; exact (Finset.mem_filter.mp (eC₂.symm i₂).2).2.1 (Sigma.mk.inj_iff.mp h).1.symm
    · exfalso; exact (Finset.mem_filter.mp (eC₁.symm j₂).2).2.1 (Sigma.mk.inj_iff.mp h).1.symm
    · exfalso; exact (Finset.mem_filter.mp (eC₂.symm i₁).2).2.1 (Sigma.mk.inj_iff.mp h).1
    · have hc : (eC₂.symm i₁).1 = (eC₂.symm i₂).1 := (Sigma.mk.inj_iff.mp h).1
      have hi : i₁ = i₂ := eC₂.symm.injective (Subtype.ext hc)
      subst hi
      have hb : (iso₂ i₁).symm b₁ = (iso₂ i₁).symm b₂ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      exact congrArg (fun b : Fin 2 ↦ (Sum.inr (.inl ⟨i₁, b⟩) : W)) ((iso₂ i₁).symm.injective hb)
    · exfalso
      exact (Finset.mem_filter.mp (eC₁.symm j₂).2).2.2
        ((Sigma.mk.inj_iff.mp h).1 ▸ (Finset.mem_filter.mp (eC₂.symm i₁).2).2.2)
    · exfalso; exact (Finset.mem_filter.mp (eC₁.symm j₁).2).2.1 (Sigma.mk.inj_iff.mp h).1
    · exfalso
      exact (Finset.mem_filter.mp (eC₁.symm j₁).2).2.2
        ((Sigma.mk.inj_iff.mp h).1.symm ▸ (Finset.mem_filter.mp (eC₂.symm i₂).2).2.2)
    · have hc : (eC₁.symm j₁).1 = (eC₁.symm j₂).1 := (Sigma.mk.inj_iff.mp h).1
      exact congrArg (fun j : Fin C₁.card ↦ (Sum.inr (.inr j) : W))
        (eC₁.symm.injective (Subtype.ext hc))
  have hsurj : Function.Surjective toSig := by
    rintro ⟨c, u⟩
    by_cases hc : c = H₀
    · subst hc; exact ⟨.inl ⟨0, e₀ u⟩, by simp [toSig]⟩
    · by_cases h2 : Fintype.card c = 2
      · let i := eC₂ ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc, h2⟩⟩
        refine ⟨.inr (.inl ⟨i, iso₂ i (by simpa [i] using u)⟩), ?_⟩
        dsimp only [toSig]
        have hsub : eC₂.symm i = ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc, h2⟩⟩ :=
          eC₂.symm_apply_apply _
        have hci : (eC₂.symm i).1 = c := congrArg Subtype.val hsub
        refine Sigma.ext hci ?_
        have hinv := (iso₂ i).symm_apply_apply (by simpa [i] using u : (eC₂.symm i).1)
        exact (heq_of_eq hinv).trans (by simp [i])
      · let j := eC₁ ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc, h2⟩⟩
        refine ⟨.inr (.inr j), ?_⟩
        dsimp only [toSig]
        have hsub : eC₁.symm j = ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc, h2⟩⟩ :=
          eC₁.symm_apply_apply _
        have hcj : (eC₁.symm j).1 = c := congrArg Subtype.val hsub
        refine Sigma.ext hcj ?_
        have hsub_c : Subsingleton c := Fintype.card_le_one_iff_subsingleton.mp (by
          rcases hother c hc with ⟨⟨e2⟩⟩ | ⟨⟨e1⟩⟩
          · have := Fintype.card_congr e2.toEquiv; simp at this; omega
          · have := Fintype.card_congr e1.toEquiv; simp at this; omega)
        have hsub_j : Subsingleton (eC₁.symm j).1 := hcj ▸ hsub_c
        exact Subsingleton.helim (congrArg (fun x : G.ConnectedComponent ↦ (x : Type _)) hcj) _ _
  let isoSig : pStarUnionqK2UnionrK1 1 d C₂.card C₁.card ≃g
      SimpleGraph.sigmaGraph (fun c : G.ConnectedComponent ↦ c.toSimpleGraph) :=
    { toEquiv := Equiv.ofBijective toSig ⟨hinj, hsurj⟩
      map_rel_iff' := by
        intro w₁ w₂
        change (SimpleGraph.sigmaGraph (fun c : G.ConnectedComponent ↦ c.toSimpleGraph)).Adj
          (toSig w₁) (toSig w₂) ↔ (pStarUnionqK2UnionrK1 1 d C₂.card C₁.card).Adj w₁ w₂
        rcases w₁ with ⟨a₁, x₁⟩ | ⟨i₁, b₁⟩ | j₁ <;>
          rcases w₂ with ⟨a₂, x₂⟩ | ⟨i₂, b₂⟩ | j₂
        · rw [Subsingleton.elim a₁ 0, Subsingleton.elim a₂ 0]
          rw [pStarUnionqK2UnionrK1_def]
          simp [toSig, sigmaGraph_adj_mk_mk, e₀.symm.map_rel_iff]
        · exact ⟨fun h ↦ absurd h (sigmaGraph_adj_of_fst_ne _
              (Finset.mem_filter.mp (eC₂.symm i₂).2).2.1.symm),
            by simp⟩
        · exact ⟨fun h ↦ absurd h (sigmaGraph_adj_of_fst_ne _
              (Finset.mem_filter.mp (eC₁.symm j₂).2).2.1.symm),
            by simp⟩
        · exact ⟨fun h ↦ absurd h (sigmaGraph_adj_of_fst_ne _
              (Finset.mem_filter.mp (eC₂.symm i₁).2).2.1),
            by simp⟩
        · by_cases hi : i₁ = i₂
          · subst hi
            rw [pStarUnionqK2UnionrK1_def]
            simp [toSig, sigmaGraph_adj_mk_mk, (iso₂ i₁).symm.map_rel_iff]
          · have hne_c : (eC₂.symm i₁).1 ≠ (eC₂.symm i₂).1 := fun h ↦
              hi (eC₂.symm.injective (Subtype.ext h))
            exact ⟨fun h ↦ absurd h (sigmaGraph_adj_of_fst_ne _ hne_c),
              fun h ↦ by
                simp only [pStarUnionqK2UnionrK1_adj_inr_inr, pK2UnionqK1_adj_inl_inl] at h
                exact absurd h.1 hi⟩
        · have hne_c : (eC₂.symm i₁).1 ≠ (eC₁.symm j₂).1 := fun h ↦
            (Finset.mem_filter.mp (eC₁.symm j₂).2).2.2
              (h ▸ (Finset.mem_filter.mp (eC₂.symm i₁).2).2.2)
          exact ⟨fun h ↦ absurd h (sigmaGraph_adj_of_fst_ne _ hne_c),
            by simp⟩
        · exact ⟨fun h ↦ absurd h (sigmaGraph_adj_of_fst_ne _
              (Finset.mem_filter.mp (eC₁.symm j₁).2).2.1),
            by simp⟩
        · have hne_c : (eC₁.symm j₁).1 ≠ (eC₂.symm i₂).1 := fun h ↦
            (Finset.mem_filter.mp (eC₁.symm j₁).2).2.2
              (h.symm ▸ (Finset.mem_filter.mp (eC₂.symm i₂).2).2.2)
          exact ⟨fun h ↦ absurd h (sigmaGraph_adj_of_fst_ne _ hne_c),
            by simp⟩
        · by_cases hj : j₁ = j₂
          · subst hj; simp [toSig]
          · have hne_c : (eC₁.symm j₁).1 ≠ (eC₁.symm j₂).1 := fun h ↦
              hj (eC₁.symm.injective (Subtype.ext h))
            exact ⟨fun h ↦ absurd h (sigmaGraph_adj_of_fst_ne _ hne_c),
              by simp⟩ }
  let isoG := G.connectedComponentSigmaIso.trans isoSig.symm
  have hcard_eq := Fintype.card_congr isoG.toEquiv
  simp only [Fintype.card_sum, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, one_mul, mul_comm _ 2] at hcard_eq
  exact ⟨C₂.card, C₁.card, by omega, ⟨isoG⟩⟩

private lemma roots_charpoly_absMatrix_pStarUnionqK2UnionrK1_zero (d q r : ℕ) :
    (absMatrix (pStarUnionqK2UnionrK1 0 d q r)).charpoly.roots =
      Multiset.replicate (Fintype.card ((Σ _ : Fin 0, Fin (d + 1)) ⊕
        ((Σ _ : Fin q, Fin 2) ⊕ Fin r))) 0 := by
  have hdeg_le : ∀ z : (Σ _ : Fin 0, Fin (d + 1)) ⊕ ((Σ _ : Fin q, Fin 2) ⊕ Fin r),
      (pStarUnionqK2UnionrK1 0 d q r).degree z ≤ 1 := by
    rintro (⟨i₀, _⟩ | ⟨i₀, b₀⟩ | j₀)
    · exact Fin.elim0 i₀
    · rw [← (pStarUnionqK2UnionrK1 0 d q r).card_neighborFinset_eq_degree]
      have hsub : (pStarUnionqK2UnionrK1 0 d q r).neighborFinset (.inr (.inl ⟨i₀, b₀⟩)) ⊆
          {.inr (.inl ⟨i₀, 1 - b₀⟩)} := by
        intro z hz; rw [(pStarUnionqK2UnionrK1 0 d q r).mem_neighborFinset] at hz
        rcases z with ⟨i₁, _⟩ | ⟨i₁, b₁⟩ | j₁
        · exact Fin.elim0 i₁
        · simp only [pStarUnionqK2UnionrK1_adj_inr_inr, pK2UnionqK1_adj_inl_inl] at hz
          obtain ⟨rfl, hb⟩ := hz; fin_cases b₀ <;> fin_cases b₁ <;> simp at hb ⊢
        · simp at hz
      exact (Finset.card_le_card hsub).trans (by simp)
    · rw [← (pStarUnionqK2UnionrK1 0 d q r).card_neighborFinset_eq_degree]
      have hempty : (pStarUnionqK2UnionrK1 0 d q r).neighborFinset (.inr (.inr j₀)) = ∅ := by
        ext z; rw [(pStarUnionqK2UnionrK1 0 d q r).mem_neighborFinset]
        rcases z with ⟨i₁, _⟩ | _ | _ <;> simp
      simp [hempty]
  have hmat0 : absMatrix (pStarUnionqK2UnionrK1 0 d q r) = 0 := by
    ext x y; simp only [absMatrix_apply, Matrix.zero_apply, ite_eq_right_iff]; intro hxy
    have h1 : 1 ≤ ((pStarUnionqK2UnionrK1 0 d q r).neighborFinset x).card :=
      Finset.one_le_card.mpr ⟨y, ((pStarUnionqK2UnionrK1 0 d q r).mem_neighborFinset x y).mpr hxy⟩
    have h2 : 1 ≤ ((pStarUnionqK2UnionrK1 0 d q r).neighborFinset y).card :=
      Finset.one_le_card.mpr
        ⟨x, ((pStarUnionqK2UnionrK1 0 d q r).mem_neighborFinset y x).mpr hxy.symm⟩
    have h3 : ((pStarUnionqK2UnionrK1 0 d q r).neighborFinset x).card ≤ 1 := by
      rw [(pStarUnionqK2UnionrK1 0 d q r).card_neighborFinset_eq_degree]
      exact hdeg_le x
    have h4 : ((pStarUnionqK2UnionrK1 0 d q r).neighborFinset y).card ≤ 1 := by
      rw [(pStarUnionqK2UnionrK1 0 d q r).card_neighborFinset_eq_degree]
      exact hdeg_le y
    have hsum2 : (pStarUnionqK2UnionrK1 0 d q r).degree x +
        (pStarUnionqK2UnionrK1 0 d q r).degree y = 2 := by
      rw [← (pStarUnionqK2UnionrK1 0 d q r).card_neighborFinset_eq_degree,
        ← (pStarUnionqK2UnionrK1 0 d q r).card_neighborFinset_eq_degree]
      omega
    exact absWeight_eq_zero_of_add_eq_two
      (by convert (by exact_mod_cast hsum2 :
        ((pStarUnionqK2UnionrK1 0 d q r).degree x : ℝ) +
          ((pStarUnionqK2UnionrK1 0 d q r).degree y : ℝ) = 2))
  rw [hmat0, Matrix.charpoly_zero, Polynomial.roots_X_pow, Multiset.nsmul_singleton]

private lemma roots_charpoly_absMatrix_pStarUnionqK2UnionrK1_one (d q r : ℕ) :
    (absMatrix (pStarUnionqK2UnionrK1 1 d q r)).charpoly.roots =
      (absMatrix (SimpleGraph.starGraph (0 : Fin (d + 1)))).charpoly.roots +
        Multiset.replicate (2 * q + r) 0 := by
  have h1 : (absMatrix (pStarUnionqK2UnionrK1 1 d q r)).charpoly.roots =
      (absMatrix (disjointCopies 1 (SimpleGraph.starGraph (0 : Fin (d + 1))))).charpoly.roots +
        (absMatrix (pK2UnionqK1 q r)).charpoly.roots := by
    convert roots_charpoly_absMatrix_sum
      (disjointCopies 1 (SimpleGraph.starGraph (0 : Fin (d + 1)))) (pK2UnionqK1 q r)
  rw [h1, roots_charpoly_absMatrix_disjointCopies, one_smul]
  congr 1
  convert roots_charpoly_absMatrix_pK2UnionqK1 q r

private lemma star_bound_equality_of_iso_pStarUnionqK2UnionrK1 {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {p q r : ℕ}
    (hp : p ≤ 1) (e : G ≃g pStarUnionqK2UnionrK1 p G.maxDegree q r) :
    absEnergy G =
      2 * Real.sqrt ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1)) +
        Real.sqrt (2 * ((Fintype.card V : ℝ) - 2) *
          ((G.edgeFinset.card : ℝ) - harmonicIndex G -
            (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1))) := by
  set d := G.maxDegree
  have hedge_eq : G.edgeFinset.card = (pStarUnionqK2UnionrK1 p d q r).edgeFinset.card := by
    simp only [SimpleGraph.edgeFinset, Set.toFinset_card]
    exact Fintype.card_congr e.mapEdgeSet
  have habs_rhs : absEnergy (pStarUnionqK2UnionrK1 p d q r) =
      (p : ℝ) * (2 * Real.sqrt ((d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1))) :=
    absEnergy_pStarUnionqK2UnionrK1 p d q r
  rw [Iso.absEnergy_eq e, Iso.harmonicIndex_eq e, hedge_eq]
  change absEnergy (pStarUnionqK2UnionrK1 p d q r) =
    2 * Real.sqrt ((d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1)) +
      Real.sqrt (2 * ((Fintype.card V : ℝ) - 2) *
        (((pStarUnionqK2UnionrK1 p d q r).edgeFinset.card : ℝ) -
          harmonicIndex (pStarUnionqK2UnionrK1 p d q r) -
          (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1)))
  rw [habs_rhs, mul_comm (p : ℝ)]
  have hsq_G₀ : 2 * (((pStarUnionqK2UnionrK1 p d q r).edgeFinset.card : ℝ) -
      harmonicIndex (pStarUnionqK2UnionrK1 p d q r)) =
      ((absMatrix (pStarUnionqK2UnionrK1 p d q r)).charpoly.roots.map (· ^ 2)).sum := by
    rw [← sum_absEigenvalues_sq_eq (pStarUnionqK2UnionrK1 p d q r), roots_charpoly_absMatrix,
      Multiset.map_map, ← Finset.sum_eq_multiset_sum]
    rfl
  rcases Nat.eq_zero_or_pos p with rfl | hp1
  · have hdeg_le1 : ∀ x : _, (pStarUnionqK2UnionrK1 0 d q r).degree x ≤ 1 := by
      rintro (⟨i, _⟩ | ⟨i, b⟩ | j)
      · exact Fin.elim0 i
      · rw [← (pStarUnionqK2UnionrK1 0 d q r).card_neighborFinset_eq_degree]
        have hsub : (pStarUnionqK2UnionrK1 0 d q r).neighborFinset (.inr (.inl ⟨i, b⟩)) ⊆
            {.inr (.inl ⟨i, 1 - b⟩)} := by
          intro y hy; rw [(pStarUnionqK2UnionrK1 0 d q r).mem_neighborFinset] at hy
          rcases y with ⟨i', _⟩ | ⟨i', b'⟩ | j'
          · exact Fin.elim0 i'
          · simp only [pStarUnionqK2UnionrK1_adj_inr_inr, pK2UnionqK1_adj_inl_inl] at hy
            obtain ⟨rfl, hb⟩ := hy; fin_cases b <;> fin_cases b' <;> simp at hb ⊢
          · simp at hy
        exact (Finset.card_le_card hsub).trans (by simp)
      · rw [← (pStarUnionqK2UnionrK1 0 d q r).card_neighborFinset_eq_degree]
        have hempty : (pStarUnionqK2UnionrK1 0 d q r).neighborFinset (.inr (.inr j)) = ∅ := by
          ext y; rw [(pStarUnionqK2UnionrK1 0 d q r).mem_neighborFinset]
          rcases y with ⟨i', _⟩ | _ | _ <;> simp
        simp [hempty]
    have hd_le1 : d ≤ 1 := by
      rcases isEmpty_or_nonempty V with _ | _
      · simp [d]
      · obtain ⟨u, hu⟩ := exists_vertex_degree_eq_maxDegree G
        have hcard_e : ((pStarUnionqK2UnionrK1 0 d q r).neighborFinset (e u)).card = d := by
          convert hu using 1
          rw [(pStarUnionqK2UnionrK1 0 d q r).card_neighborFinset_eq_degree]
          exact e.degree_eq u
        have hle_e : ((pStarUnionqK2UnionrK1 0 d q r).neighborFinset (e u)).card ≤ 1 := by
          rw [(pStarUnionqK2UnionrK1 0 d q r).card_neighborFinset_eq_degree]
          exact hdeg_le1 (e u)
        omega
    have hA0 : (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1) = 0 := by
      interval_cases d <;> norm_num
    rw [roots_charpoly_absMatrix_pStarUnionqK2UnionrK1_zero, Multiset.map_replicate,
      zero_pow two_ne_zero, Multiset.sum_replicate, nsmul_eq_mul, mul_zero] at hsq_G₀
    rw [hA0, show ((pStarUnionqK2UnionrK1 0 d q r).edgeFinset.card : ℝ) -
      harmonicIndex (pStarUnionqK2UnionrK1 0 d q r) = 0 by linarith]; norm_num
  · have hp_eq1 : p = 1 := by omega
    subst hp_eq1
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · have hA0 : (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1) = 0 := by
        interval_cases d <;> norm_num
      have hroots0 : (absMatrix (pStarUnionqK2UnionrK1 1 d q r)).charpoly.roots =
          Multiset.replicate (Fintype.card ((Σ _ : Fin 1, Fin (d + 1)) ⊕
            ((Σ _ : Fin q, Fin 2) ⊕ Fin r))) 0 := by
        rw [roots_charpoly_absMatrix_pStarUnionqK2UnionrK1_one]
        interval_cases d
        · have hstar0 : (absMatrix (SimpleGraph.starGraph (0 : Fin 1))).charpoly.roots =
              Multiset.replicate 1 0 := by
            have e1 : SimpleGraph.starGraph (0 : Fin 1) ≃g (⊥ : SimpleGraph (Fin 1)) :=
              { toEquiv := Equiv.refl _
                map_rel_iff' := by intro x y; fin_cases x; fin_cases y; simp }
            rw [Iso.charpoly_absMatrix_eq e1, roots_charpoly_absMatrix_bot, Fintype.card_fin]
          rw [hstar0, ← Multiset.replicate_add]; congr 1; simp; omega
        · rw [roots_charpoly_absMatrix_starGraph le_rfl]
          norm_num [← Multiset.replicate_add]
          simp only [← Multiset.singleton_add, ← Multiset.replicate_one, ← Multiset.replicate_add]
          congr 1; omega
      rw [hroots0, Multiset.map_replicate, zero_pow two_ne_zero, Multiset.sum_replicate,
        nsmul_eq_mul, mul_zero] at hsq_G₀
      rw [hA0, show ((pStarUnionqK2UnionrK1 1 d q r).edgeFinset.card : ℝ) -
        harmonicIndex (pStarUnionqK2UnionrK1 1 d q r) = 0 by linarith]; norm_num
    · have hroots : (absMatrix (pStarUnionqK2UnionrK1 1 d q r)).charpoly.roots =
          {Real.sqrt ((d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1))} +
            {-Real.sqrt ((d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1))} +
            Multiset.replicate (d - 1 + (2 * q + r)) 0 := by
        rw [roots_charpoly_absMatrix_pStarUnionqK2UnionrK1_one,
          roots_charpoly_absMatrix_starGraph (by omega)]
        simp only [add_assoc, ← Multiset.replicate_add]
      rw [hroots] at hsq_G₀
      simp only [Multiset.map_add, Multiset.map_singleton, Multiset.map_replicate,
        zero_pow two_ne_zero, Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_replicate,
        nsmul_eq_mul, mul_zero, add_zero, neg_sq,
        Real.sq_sqrt (starBoundParam_nonneg d)] at hsq_G₀
      have hdiff : ((pStarUnionqK2UnionrK1 1 d q r).edgeFinset.card : ℝ) -
          harmonicIndex (pStarUnionqK2UnionrK1 1 d q r) =
          (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1) := by linarith
      rw [hdiff, sub_self, mul_zero, Real.sqrt_zero, add_zero, Nat.cast_one, mul_one]

/-- **Star-degree upper bound on $\mathcal{ABS}$ energy**: for any finite simple graph `G`
of order $n \ge 2$ with maximum degree $\Delta$ satisfying
$\frac{2(|E(G)| - H(G))}{n} \le \frac{\Delta(\Delta - 1)}{\Delta + 1}$,
$$\mathcal{E}_{\mathcal{ABS}}(G) \le 2\sqrt{\frac{\Delta(\Delta - 1)}{\Delta + 1}} +
  \sqrt{2(n - 2)\left(|E(G)| - H(G) - \frac{\Delta(\Delta - 1)}{\Delta + 1}\right)}.$$ -/
theorem absEnergy_le_star_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    (havg : 2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) / (Fintype.card V : ℝ) ≤
      (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1)) :
    absEnergy G ≤
      2 * Real.sqrt ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1)) +
        Real.sqrt (2 * ((Fintype.card V : ℝ) - 2) *
          ((G.edgeFinset.card : ℝ) - harmonicIndex G -
            (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1))) :=
  (absEnergy_le_star_bound_with_eq_conds G hcard havg).1

/-- **Equality characterization for the star-degree upper bound on $\mathcal{ABS}$ energy**:
under the hypotheses of `absEnergy_le_star_bound`, equality holds if and only if
$G \cong p K_{1,\Delta} \cup q K_2 \cup r K_1$ with $p \le 1$ and $p(\Delta + 1) + 2q + r = |V|$. -/
theorem absEnergy_eq_star_bound_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : 2 ≤ Fintype.card V)
    (havg : 2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) / (Fintype.card V : ℝ) ≤
      (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1)) :
    absEnergy G =
      2 * Real.sqrt ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1)) +
        Real.sqrt (2 * ((Fintype.card V : ℝ) - 2) *
          ((G.edgeFinset.card : ℝ) - harmonicIndex G -
            (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / ((G.maxDegree : ℝ) + 1))) ↔
      ∃ p q r : ℕ, p ≤ 1 ∧ p * (G.maxDegree + 1) + 2 * q + r = Fintype.card V ∧
        Nonempty (G ≃g pStarUnionqK2UnionrK1 p G.maxDegree q r) := by
  classical
  constructor
  · intro heq
    obtain ⟨hη₀, hηn, hmid_eq⟩ := (absEnergy_le_star_bound_with_eq_conds G hcard havg).2 heq
    set d := G.maxDegree
    rcases Nat.lt_or_ge d 2 with hd2 | hd2
    · have hA0 : (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1) = 0 := by
        interval_cases d <;> norm_num
      rw [hA0, Real.sqrt_zero] at hη₀ hηn; rw [neg_zero] at hηn
      have hall0 : ∀ i : Fin (Fintype.card V), absEigenvalues G i = 0 := fun i ↦ by
        have hle := absEigenvalues_antitone G
          (Fin.mk_le_mk.mpr (Nat.zero_le i.1) : (⟨0, by omega⟩ : Fin (Fintype.card V)) ≤ i)
        have hge := absEigenvalues_antitone G
          (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt i.isLt) : i ≤ ⟨Fintype.card V - 1, by omega⟩)
        linarith
      obtain ⟨q, r, hqr, ⟨iso⟩⟩ :=
        (all_absEigenvalues_eq_iff G).mp fun i j ↦ (hall0 i).trans (hall0 j).symm
      let e0 : pK2UnionqK1 q r ≃g pStarUnionqK2UnionrK1 0 d q r :=
        { toFun := Sum.inr
          invFun := fun | .inl ⟨i, _⟩ => Fin.elim0 i | .inr y => y
          left_inv := fun _ ↦ rfl
          right_inv := by
            rintro (⟨i, _⟩ | y)
            · exact Fin.elim0 i
            · rfl
          map_rel_iff' := by rw [pStarUnionqK2UnionrK1_def]; simp }
      exact ⟨0, q, r, Nat.zero_le 1, by omega, ⟨iso.trans e0⟩⟩
    · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      set A : ℝ := (d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1)
      have ha_pos : 0 < Real.sqrt A := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        exact Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) (by linarith)) (by linarith))
      obtain ⟨u₀, hu₀⟩ := exists_vertex_degree_eq_maxDegree G
      let H₀ : G.ConnectedComponent := G.connectedComponentMk u₀
      let v₀ : H₀ := ⟨u₀, rfl⟩
      have : Nonempty H₀ := ⟨v₀⟩
      have hv₀_deg : H₀.toSimpleGraph.degree v₀ = d := by
        rw [degree_toSimpleGraph_eq]; exact hu₀
      have hcomp_eig_mem : ∀ (H : G.ConnectedComponent) (i : Fin (Fintype.card H)),
          absEigenvalues H.toSimpleGraph i ∈ (absMatrix G).charpoly.roots := fun H i ↦ by
        rw [roots_charpoly_absMatrix_eq_sum_connectedComponents]
        refine Multiset.mem_sum.mpr ⟨H, Finset.mem_univ H, ?_⟩
        rw [roots_charpoly_absMatrix]
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩
      have hcomp_eig_bounds : ∀ (H : G.ConnectedComponent) (i : Fin (Fintype.card H)),
          -Real.sqrt A ≤ absEigenvalues H.toSimpleGraph i ∧
            absEigenvalues H.toSimpleGraph i ≤ Real.sqrt A := fun H i ↦ by
        have hmem := hcomp_eig_mem H i; rw [roots_charpoly_absMatrix] at hmem
        obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmem; rw [← hj]
        exact ⟨hηn ▸ absEigenvalues_antitone G (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt)),
          hη₀ ▸ absEigenvalues_antitone G (Fin.zero_le j)⟩
      have hH₀_card : 1 ≤ Fintype.card H₀ := Fintype.card_pos_iff.mpr ⟨v₀⟩
      have hH₀_sp := spread_ge_star_bound H₀.toSimpleGraph hH₀_card
      have hH₀_max_ge : d ≤ H₀.toSimpleGraph.maxDegree :=
        hv₀_deg ▸ H₀.toSimpleGraph.degree_le_maxDegree v₀
      have hH₀_max_le : H₀.toSimpleGraph.maxDegree ≤ d := by
        obtain ⟨w, hw⟩ := exists_vertex_degree_eq_maxDegree H₀.toSimpleGraph
        rw [← hw, degree_toSimpleGraph_eq]; exact G.degree_le_maxDegree w.1
      have hH₀_max : H₀.toSimpleGraph.maxDegree = d := le_antisymm hH₀_max_le hH₀_max_ge
      rw [hH₀_max] at hH₀_sp
      have hH₀_top_le := (hcomp_eig_bounds H₀ ⟨0, by omega⟩).2
      have hH₀_bot_ge : -Real.sqrt A ≤
          absEigenvalues H₀.toSimpleGraph ⟨Fintype.card H₀ - 1, by omega⟩ :=
        (hcomp_eig_bounds H₀ ⟨Fintype.card H₀ - 1, by omega⟩).1
      rw [abs_of_nonpos (absEigenvalues_last_nonpos H₀.toSimpleGraph hH₀_card)] at hH₀_sp
      have hH₀_top_eq : absEigenvalues H₀.toSimpleGraph ⟨0, by omega⟩ = Real.sqrt A := by linarith
      have hH₀_bot_eq :
          absEigenvalues H₀.toSimpleGraph ⟨Fintype.card H₀ - 1, by omega⟩ = -Real.sqrt A := by
        linarith
      have hH₀_rad : absSpectralRadius H₀.toSimpleGraph = Real.sqrt A := by
        simpa [absSpectralRadius_def, weightedSpectralRadius_def, absEigenvalues_def] using
          hH₀_top_eq
      have hH₀_bip : H₀.toSimpleGraph.IsBipartite :=
        isBipartite_component_of_minEigenvalue_eq_neg_max H₀ (hH₀_rad.symm ▸ ha_pos)
          (hH₀_bot_eq.trans (congrArg Neg.neg hH₀_rad.symm))
      obtain ⟨isoH₀⟩ :=
        component_iso_star_of_maxDegree_eq H₀ hd2 v₀ hv₀_deg hH₀_bip hH₀_rad.le
      have hH₀_roots : (absMatrix H₀.toSimpleGraph).charpoly.roots =
          {Real.sqrt A} + {-Real.sqrt A} + Multiset.replicate (d - 1) 0 := by
        rw [Iso.charpoly_absMatrix_eq isoH₀, roots_charpoly_absMatrix_starGraph (by omega)]
      have h0_mem_G : (0 : ℝ) ∈ (absMatrix G).charpoly.roots := by
        rw [roots_charpoly_absMatrix_eq_sum_connectedComponents]
        refine Multiset.mem_sum.mpr ⟨H₀, Finset.mem_univ H₀, ?_⟩
        rw [hH₀_roots, Multiset.mem_add, Multiset.mem_replicate]; exact Or.inr ⟨by omega, rfl⟩
      rw [roots_charpoly_absMatrix] at h0_mem_G
      obtain ⟨j₀, -, hj₀⟩ := Multiset.mem_map.mp h0_mem_G
      have hj₀_0 : 0 < j₀.1 := Nat.pos_of_ne_zero fun h ↦ by
        have : j₀ = ⟨0, by omega⟩ := Fin.ext h; rw [this, hη₀] at hj₀; linarith
      have hj₀_last : j₀.1 < Fintype.card V - 1 :=
        lt_of_le_of_ne (Nat.le_sub_one_of_lt j₀.2) fun h ↦ by
          have : j₀ = ⟨Fintype.card V - 1, by omega⟩ := Fin.ext h; rw [this, hηn] at hj₀; linarith
      have hmid_zero : ∀ i : Fin (Fintype.card V), 0 < i.1 → i.1 < Fintype.card V - 1 →
          absEigenvalues G i = 0 := fun i hi0 hil ↦ by
        have h := hmid_eq i j₀ hi0 hil hj₀_0 hj₀_last; rw [hj₀, abs_zero] at h
        exact abs_eq_zero.mp h
      have hG_roots : (absMatrix G).charpoly.roots =
          {Real.sqrt A} + {-Real.sqrt A} + Multiset.replicate (Fintype.card V - 2) 0 := by
        rw [roots_charpoly_absMatrix]
        let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
        let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
        let mid : Finset (Fin (Fintype.card V)) := (Finset.univ.erase i₀).erase last
        have hi₀_ne : i₀ ≠ last := fun h ↦ by
          have := congrArg Fin.val h; simp [i₀, last] at this; omega
        have hmid_c : mid.card = Fintype.card V - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₀_ne.symm, Finset.mem_univ last⟩),
            Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
          omega
        have hval : (Finset.univ : Finset (Fin (Fintype.card V))).val =
            i₀ ::ₘ last ::ₘ mid.val := by
          rw [← Finset.insert_erase (Finset.mem_univ i₀), Finset.insert_val_of_notMem
            (Finset.notMem_erase _ _), ← Finset.insert_erase
            (Finset.mem_erase.mpr ⟨hi₀_ne.symm, Finset.mem_univ last⟩),
            Finset.insert_val_of_notMem (Finset.notMem_erase _ _)]
        rw [hval, Multiset.map_cons, Multiset.map_cons, hη₀, hηn]
        have hmid_map : Multiset.map (absEigenvalues G) mid.val =
            Multiset.replicate (Fintype.card V - 2) 0 := by
          rw [← hmid_c]
          refine Multiset.eq_replicate.mpr ⟨by simp, fun x hx ↦ ?_⟩
          obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hx
          have hi' : i ∈ mid := hi
          simp only [mid, i₀, last, Finset.mem_erase, Finset.mem_univ, and_true] at hi'
          exact hmid_zero i (Nat.pos_of_ne_zero (fun h ↦ hi'.2 (Fin.ext h)))
            (lt_of_le_of_ne (Nat.le_sub_one_of_lt i.isLt) (fun h ↦ hi'.1 (Fin.ext h)))
        rw [hmid_map, ← Multiset.singleton_add (-Real.sqrt A),
          ← Multiset.singleton_add (Real.sqrt A), add_assoc]
      have hother_all0 : ∀ H : G.ConnectedComponent, H ≠ H₀ →
          ∀ i : Fin (Fintype.card H), absEigenvalues H.toSimpleGraph i = 0 := by
        intro H hne i
        have hsum_comp := roots_charpoly_absMatrix_eq_sum_connectedComponents G
        rw [hG_roots, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ H₀),
          hH₀_roots] at hsum_comp
        have hmem_other : absEigenvalues H.toSimpleGraph i ∈
            ∑ c ∈ Finset.univ.erase H₀, (absMatrix c.toSimpleGraph).charpoly.roots := by
          refine Multiset.mem_sum.mpr ⟨H, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ H⟩, ?_⟩
          rw [roots_charpoly_absMatrix]
          exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩
        have hmem_tot : absEigenvalues H.toSimpleGraph i ∈
            ({Real.sqrt A} + {-Real.sqrt A} + Multiset.replicate (d - 1) 0) +
              ∑ c ∈ Finset.univ.erase H₀, (absMatrix c.toSimpleGraph).charpoly.roots :=
          Multiset.mem_add.mpr (Or.inr hmem_other)
        rw [← hsum_comp, Multiset.mem_add, Multiset.mem_add, Multiset.mem_singleton,
          Multiset.mem_singleton, Multiset.mem_replicate] at hmem_tot
        rcases hmem_tot with (h | h) | ⟨_, h⟩
        · exfalso
          have hcnt := congrArg (fun m : Multiset ℝ ↦ m.count (Real.sqrt A)) hsum_comp
          simp only [Multiset.count_add, Multiset.count_singleton,
            show Real.sqrt A ≠ -Real.sqrt A by linarith, ↓reduceIte,
            Multiset.count_replicate, ha_pos.ne'.symm, add_zero] at hcnt
          have hpos_cnt : 0 < (∑ c ∈ Finset.univ.erase H₀,
              (absMatrix c.toSimpleGraph).charpoly.roots).count (Real.sqrt A) :=
            Multiset.count_pos.mpr (h ▸ hmem_other)
          omega
        · exfalso
          have hcnt := congrArg (fun m : Multiset ℝ ↦ m.count (-Real.sqrt A)) hsum_comp
          simp only [Multiset.count_add, Multiset.count_singleton,
            show -Real.sqrt A ≠ Real.sqrt A by linarith, ↓reduceIte,
            Multiset.count_replicate, (neg_ne_zero.mpr ha_pos.ne').symm, add_zero] at hcnt
          have hpos_cnt : 0 < (∑ c ∈ Finset.univ.erase H₀,
              (absMatrix c.toSimpleGraph).charpoly.roots).count (-Real.sqrt A) :=
            Multiset.count_pos.mpr (h ▸ hmem_other)
          omega
        · exact h
      obtain ⟨q, r, hpqr, hdecomp⟩ := iso_pStarUnionqK2UnionrK1_of_component_decomp G H₀ ⟨isoH₀⟩
        fun H hne ↦ component_iso_K2_or_K1_of_all_absEigenvalues_zero H (hother_all0 H hne)
      exact ⟨1, q, r, le_rfl, hpqr, hdecomp⟩
  · rintro ⟨p, q, r, hp, _, ⟨e⟩⟩
    exact star_bound_equality_of_iso_pStarUnionqK2UnionrK1 G hp e

end StarDegreeEnergyBound

end Papers.arxiv_2409_03287
