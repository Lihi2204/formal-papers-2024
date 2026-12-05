module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bhattacharya, Martín Costa, Ermiya
   Farokhnejad, Silvio Lattanzi, Nikos Parotsidis, "Almost Optimal Fully Dynamic $k$-Center
   Clustering with Recourse", arXiv:2410.11470, https://arxiv.org/abs/2410.11470. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2410_11470.Defs
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `AlmostCover` Subroutine and Boosting Analysis (`claim:output-almost-cover`)

This module formalizes the Mettu–Plaxton `AlmostCover(W)` subroutine and its `M`-fold boosted
variant (Algorithm 1, Lines 9–13 of `arXiv:2410.11470`), and proves Claim
`claim:output-almost-cover`: a single call to `AlmostCover(W)` covers `⌈|W| / 4⌉` points within
radius `μ_k^{1/2}(W)` with constant probability at least `(1 - 2 e⁻¹) / 3 > 0`, so `M` independent
calls succeed with probability at least `1 - (1 - (1 - 2 e⁻¹) / 3)^M`.

## Main definitions

* `Papers.arxiv_2410_11470.sampleCenters`: center set `S ⊆ W` formed by `2k` i.i.d. uniform
  samples from `W`.
* `Papers.arxiv_2410_11470.almostCoverSet`: the `⌈|W| / 4⌉` points of `W` closest to `S`.
* `Papers.arxiv_2410_11470.almostCover`: returns `(S, W \ C, C)` with exact quarter-reduction.
* `Papers.arxiv_2410_11470.boostedAlmostCover`: runs `M` independent copies of `almostCover`
  and selects the one minimizing `clusterCost S C`.
* `Papers.arxiv_2410_11470.almostCoverSuccessProb`: the constant `(1 - 2 e⁻¹) / 3`.

## Main results

* `almostCover_card_covered`, `almostCover_card_remaining`: exact size guarantees
  `|C| = ⌈|W| / 4⌉` and `4 * |W \ C| ≤ 3 * |W|`.
* `almostCover_prob_le_muCover_half`: Claim `claim:output-almost-cover` — single-call success
  probability is at least `(1 - 2 e⁻¹) / 3 > 0`.
* `boostedAlmostCover_fail_prob_le`: `M`-fold boosting reduces failure probability to at most
  `(1 - (1 - 2 e⁻¹) / 3)^M`.
-/

public section

namespace Papers.arxiv_2410_11470

open scoped BigOperators ENNReal NNReal

section AlmostCoverDefs

variable {V : Type*} [PseudoMetricSpace V] [LinearOrder V]

/-- Total order comparing points first by distance to center set `S` and breaking ties
lexicographically via `LinearOrder V`. -/
def distTieLE (S : Finset V) (x y : V) : Prop :=
  pointDist S x < pointDist S y ∨ (pointDist S x = pointDist S y ∧ x ≤ y)

private theorem distTieLE_total (S : Finset V) : Std.Total (distTieLE S) :=
  ⟨fun x y => by
    rcases lt_trichotomy (pointDist S x) (pointDist S y) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total x y with hxy | hyx
      · exact Or.inl (Or.inr ⟨h, hxy⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hyx⟩)
    · exact Or.inr (Or.inl h)⟩

private theorem distTieLE_trans (S : Finset V) : IsTrans V (distTieLE S) :=
  ⟨fun _ _ _ h1 h2 => by
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, l1.trans l2⟩⟩

private theorem distTieLE_antisymm (S : Finset V) : Std.Antisymm (distTieLE S) :=
  ⟨fun _ _ h1 h2 => by
    rcases h1 with h1 | ⟨_, l1⟩ <;> rcases h2 with h2 | ⟨_, l2⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd h1 (by simp_all)
    · exact absurd h2 (by simp_all)
    · exact le_antisymm l1 l2⟩

private theorem pointDist_le_of_distTieLE {S : Finset V} {x y : V} (h : distTieLE S x y) :
    pointDist S x ≤ pointDist S y := by
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- The set of centers `S ⊆ W` formed by a `2k`-tuple of sampled points from `W`. -/
def sampleCenters {k : ℕ} {W : Finset V} (samp : Fin (2 * k) → ↥W) : Finset V :=
  Finset.univ.image fun j => (samp j).1

omit [PseudoMetricSpace V] in
theorem sampleCenters_subset {k : ℕ} {W : Finset V} (samp : Fin (2 * k) → ↥W) :
    sampleCenters samp ⊆ W := by
  intro x hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
  exact (samp j).2

omit [PseudoMetricSpace V] in
theorem sampleCenters_card_le {k : ℕ} {W : Finset V} (samp : Fin (2 * k) → ↥W) :
    (sampleCenters samp).card ≤ 2 * k := by
  calc (sampleCenters samp).card
      ≤ (Finset.univ : Finset (Fin (2 * k))).card := Finset.card_image_le
    _ = 2 * k := by simp

omit [PseudoMetricSpace V] in
theorem sampleCenters_nonempty {k : ℕ} (hk : 1 ≤ k) {W : Finset V} (samp : Fin (2 * k) → ↥W) :
    (sampleCenters samp).Nonempty :=
  ⟨(samp ⟨0, by omega⟩).1, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- The `⌈|W| / 4⌉` points of `W` closest to `S` (breaking ties by `LinearOrder V`). -/
noncomputable def almostCoverSet (S W : Finset V) : Finset V := by
  classical
  have : Std.Total (distTieLE S) := distTieLE_total S
  have : IsTrans V (distTieLE S) := distTieLE_trans S
  have : Std.Antisymm (distTieLE S) := distTieLE_antisymm S
  exact ((W.sort (distTieLE S)).take ((W.card + 3) / 4)).toFinset

theorem almostCoverSet_subset (S W : Finset V) : almostCoverSet S W ⊆ W := by
  classical
  have : Std.Total (distTieLE S) := distTieLE_total S
  have : IsTrans V (distTieLE S) := distTieLE_trans S
  have : Std.Antisymm (distTieLE S) := distTieLE_antisymm S
  intro x hx
  rw [almostCoverSet, List.mem_toFinset] at hx
  have hm := List.mem_of_mem_take hx
  exact (Finset.mem_sort (distTieLE S)).1 hm

theorem almostCoverSet_card (S : Finset V) {W : Finset V} (hW : W.Nonempty) :
    (almostCoverSet S W).card = (W.card + 3) / 4 := by
  classical
  have : Std.Total (distTieLE S) := distTieLE_total S
  have : IsTrans V (distTieLE S) := distTieLE_trans S
  have : Std.Antisymm (distTieLE S) := distTieLE_antisymm S
  have hnd : ((W.sort (distTieLE S)).take ((W.card + 3) / 4)).Nodup :=
    (W.sort_nodup (distTieLE S)).take
  have hle : (W.card + 3) / 4 ≤ W.card := by
    have hpos := Finset.card_pos.2 hW
    omega
  rw [almostCoverSet, List.toFinset_card_of_nodup hnd, List.length_take, Finset.length_sort,
    Nat.min_eq_left hle]

theorem card_sdiff_almostCoverSet_le (S W : Finset V) :
    4 * (W \ almostCoverSet S W).card ≤ 3 * W.card := by
  by_cases hW : W.Nonempty
  · rw [Finset.card_sdiff, Finset.inter_eq_left.2 (almostCoverSet_subset S W),
      almostCoverSet_card S hW]
    have hpos := Finset.card_pos.2 hW
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hW]
    simp

theorem card_sdiff_almostCoverSet_ge (S : Finset V) {W : Finset V} (hW : 16 ≤ W.card) :
    3 * W.card ≤ 4 * (W \ almostCoverSet S W).card + 3 := by
  have hne : W.Nonempty := Finset.card_pos.1 (by omega)
  rw [Finset.card_sdiff, Finset.inter_eq_left.2 (almostCoverSet_subset S W),
    almostCoverSet_card S hne]
  omega

/-- Key geometric characterization of `almostCoverSet`: if at least `⌈|W| / 4⌉` points of `W` lie
within distance `r` of `S`, then all points of `almostCoverSet S W` lie within distance `r` of
`S`. -/
theorem clusterCost_almostCoverSet_le_of_card_ge {S W : Finset V} {r : ℝ≥0}
    (hcard : (W.card + 3) / 4 ≤ (W.filter fun x => decide (pointDist S x ≤ (r : ℝ≥0∞))).card) :
    clusterCost S (almostCoverSet S W) ≤ (r : ℝ≥0∞) := by
  classical
  have : Std.Total (distTieLE S) := distTieLE_total S
  have : IsTrans V (distTieLE S) := distTieLE_trans S
  have : Std.Antisymm (distTieLE S) := distTieLE_antisymm S
  rw [clusterCost_le_iff]
  intro x hx
  by_contra hgt
  push Not at hgt
  let L := W.sort (distTieLE S)
  let q := (W.card + 3) / 4
  have hx_take : x ∈ L.take q := by simpa [almostCoverSet, L, q] using hx
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx_take
  have hiq : i < q := lt_of_lt_of_le hi (List.length_take_le q L)
  have hiL : i < L.length :=
    lt_of_lt_of_le hi (by rw [List.length_take]; exact Nat.min_le_right _ _)
  have hLi : L[i] = x := by
    simpa [List.getElem_take] using hget
  -- Every element `y ∈ W` with `pointDist S y ≤ r` must appear strictly before index `i` in `L`.
  have hsub : (W.filter fun y => decide (pointDist S y ≤ (r : ℝ≥0∞))) ⊆ (L.take i).toFinset := by
    intro y hy
    obtain ⟨hyW, hyr⟩ := Finset.mem_filter.1 hy
    have hyr' : pointDist S y ≤ (r : ℝ≥0∞) := of_decide_eq_true hyr
    have hyL : y ∈ L := (Finset.mem_sort (distTieLE S)).2 hyW
    obtain ⟨j, hjL, hjget⟩ := List.getElem_of_mem hyL
    have hji : j < i := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hij
      · rw [hLi] at hjget; subst hjget; exact (not_le_of_gt hgt) hyr'
      · have hpw := List.pairwise_iff_getElem.1 (W.pairwise_sort (distTieLE S)) i j hiL hjL hij
        have hle : pointDist S x ≤ pointDist S y := by
          rw [← hLi, ← hjget]
          exact pointDist_le_of_distTieLE hpw
        exact (not_le_of_gt (hgt.trans_le hle)) hyr'
    rw [List.mem_toFinset]
    have hmem_take : L[j] ∈ L.take i := by
      rw [List.mem_iff_getElem]
      exact ⟨j, by rw [List.length_take]; exact lt_min hji hjL, by simp⟩
    rwa [hjget] at hmem_take
  have hle_i : (W.filter fun y => decide (pointDist S y ≤ (r : ℝ≥0∞))).card ≤ i := by
    calc (W.filter fun y => decide (pointDist S y ≤ (r : ℝ≥0∞))).card
        ≤ (L.take i).toFinset.card := Finset.card_le_card hsub
      _ ≤ (L.take i).length := List.toFinset_card_le _
      _ ≤ i := List.length_take_le i L
  omega

/-- Downward closure of `almostCoverSet`: any point `x ∈ W` strictly closer to `S` than some
point `y ∈ almostCoverSet S W` also belongs to `almostCoverSet S W`. -/
theorem mem_almostCoverSet_of_pointDist_lt {S W : Finset V} {x y : V}
    (hxW : x ∈ W) (hy : y ∈ almostCoverSet S W) (hlt : pointDist S x < pointDist S y) :
    x ∈ almostCoverSet S W := by
  classical
  have : Std.Total (distTieLE S) := distTieLE_total S
  have : IsTrans V (distTieLE S) := distTieLE_trans S
  have : Std.Antisymm (distTieLE S) := distTieLE_antisymm S
  let L := W.sort (distTieLE S)
  let q := (W.card + 3) / 4
  have hy_take : y ∈ L.take q := by simpa [almostCoverSet, L, q] using hy
  obtain ⟨iy, hiy, hyget⟩ := List.getElem_of_mem hy_take
  have hiyq : iy < q := lt_of_lt_of_le hiy (List.length_take_le q L)
  have hiyL : iy < L.length :=
    lt_of_lt_of_le hiy (by rw [List.length_take]; exact Nat.min_le_right _ _)
  have hLy : L[iy] = y := by simpa [List.getElem_take] using hyget
  have hxL : x ∈ L := (Finset.mem_sort (distTieLE S)).2 hxW
  obtain ⟨ix, hixL, hxget⟩ := List.getElem_of_mem hxL
  have hix_lt : ix < iy := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt_idx
    · rw [hLy] at hxget; subst hxget; exact lt_irrefl _ hlt
    · have hpw := List.pairwise_iff_getElem.1 (W.pairwise_sort (distTieLE S)) iy ix hiyL hixL
        hlt_idx
      have hle : pointDist S y ≤ pointDist S x := by
        rw [← hLy, ← hxget]
        exact pointDist_le_of_distTieLE hpw
      exact (not_le_of_gt hlt) hle
  have hix_take : ix < (L.take q).length := by
    rw [List.length_take]; exact lt_min (hix_lt.trans hiyq) hixL
  have hx_in : x ∈ L.take q := by
    rw [List.mem_iff_getElem]
    exact ⟨ix, hix_take, by simpa [List.getElem_take] using hxget⟩
  simpa [almostCoverSet, L, q] using hx_in

/-- Output of a single `AlmostCover(W)` call: `(S, remaining, covered)`. -/
noncomputable def almostCover {k : ℕ} {W : Finset V} (samp : Fin (2 * k) → ↥W) :
    Finset V × Finset V × Finset V :=
  let S := sampleCenters samp
  let C := almostCoverSet S W
  (S, W \ C, C)

theorem almostCover_components {k : ℕ} {W : Finset V} (samp : Fin (2 * k) → ↥W) :
    (almostCover samp).1 = sampleCenters samp ∧
    (almostCover samp).2.2 = almostCoverSet (sampleCenters samp) W ∧
    (almostCover samp).2.1 = W \ almostCoverSet (sampleCenters samp) W := by
  exact ⟨rfl, rfl, rfl⟩

/-- Operational work of a single `AlmostCover(W)` call: `O(k * |W|)` distance evaluations and
quarter-selection. -/
@[expose] def almostCoverWork (k : ℕ) (W : Finset V) : ℕ :=
  (2 * k + 1) * W.card

/-- Output of `M`-fold boosted `AlmostCover(W)` (Algorithm 1, Lines 9–13): chooses the run `m⋆`
minimizing `clusterCost S_m C_m`. -/
noncomputable def boostedAlmostCover {k M : ℕ} (hM : 1 ≤ M) {W : Finset V}
    (samps : Fin M → Fin (2 * k) → ↥W) : Finset V × Finset V × Finset V := by
  classical
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  let mStar := (Finset.exists_min_image Finset.univ
    (fun m => clusterCost (sampleCenters (samps m)) (almostCoverSet (sampleCenters (samps m)) W))
    hne).choose
  exact almostCover (samps mStar)

theorem boostedAlmostCover_cost_le {k M : ℕ} (hM : 1 ≤ M) {W : Finset V}
    (samps : Fin M → Fin (2 * k) → ↥W) (m : Fin M) :
    let res := boostedAlmostCover hM samps
    clusterCost res.1 res.2.2 ≤
      clusterCost (sampleCenters (samps m)) (almostCoverSet (sampleCenters (samps m)) W) := by
  classical
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  exact (Finset.exists_min_image Finset.univ
    (fun j => clusterCost (sampleCenters (samps j)) (almostCoverSet (sampleCenters (samps j)) W))
    hne).choose_spec.2 m (Finset.mem_univ m)

theorem boostedAlmostCover_eq_some_run {k M : ℕ} (hM : 1 ≤ M) {W : Finset V}
    (samps : Fin M → Fin (2 * k) → ↥W) :
    ∃ m : Fin M, boostedAlmostCover hM samps = almostCover (samps m) := by
  classical
  have hne : (Finset.univ : Finset (Fin M)).Nonempty := ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  exact ⟨(Finset.exists_min_image Finset.univ
    (fun j => clusterCost (sampleCenters (samps j)) (almostCoverSet (sampleCenters (samps j)) W))
    hne).choose, rfl⟩

/-- Operational work of `M`-fold boosted `AlmostCover(W)`. -/
@[expose] def boostedAlmostCoverWork (k M : ℕ) (W : Finset V) : ℕ :=
  M * almostCoverWork k W

end AlmostCoverDefs

section AlmostCoverProbability

/-- The constant success probability `(1 - 2 e⁻¹) / 3` from Claim `claim:output-almost-cover`. -/
noncomputable def almostCoverSuccessProb : ℝ :=
  (1 - 2 * Real.exp (-1)) / 3

theorem almostCoverSuccessProb_pos : 0 < almostCoverSuccessProb := by
  unfold almostCoverSuccessProb
  have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hinv : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    rw [div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)]
    linarith
  linarith

theorem almostCoverSuccessProb_lt_one : almostCoverSuccessProb < 1 := by
  unfold almostCoverSuccessProb
  have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  linarith

/-- Elementary zero-calculus lower bound replacing the footnote in Claim
`claim:output-almost-cover`: for any `k ≥ 1` and `α_1, ..., α_k ∈ [0, 1]` summing to at least
`1 / 2`, we have `∑_i α_i (1 - (1 - α_i)^{2k}) ≥ (1 - e⁻¹) / 2`. -/
theorem sum_mul_one_sub_pow_ge {k : ℕ} (hk : 1 ≤ k) {α : Fin k → ℝ}
    (h0 : ∀ i, 0 ≤ α i) (h1 : ∀ i, α i ≤ 1) (hsum : (1 / 2 : ℝ) ≤ ∑ i : Fin k, α i) :
    (1 - Real.exp (-1)) / 2 ≤ ∑ i : Fin k, α i * (1 - (1 - α i) ^ (2 * k)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hterm : ∀ i : Fin k,
      2 * (k : ℝ) * (α i * (1 - (1 - α i) ^ (2 * k))) ≥ 2 * (k : ℝ) * α i - Real.exp (-1) := by
    intro i
    have h1ma_nn : 0 ≤ 1 - α i := sub_nonneg.2 (h1 i)
    have h1ma_exp : 1 - α i ≤ Real.exp (-α i) := by
      have h := Real.add_one_le_exp (-α i)
      linarith
    have hpow : (1 - α i) ^ (2 * k) ≤ Real.exp (-(2 * (k : ℝ) * α i)) := by
      calc (1 - α i) ^ (2 * k)
          ≤ (Real.exp (-α i)) ^ (2 * k) := pow_le_pow_left₀ h1ma_nn h1ma_exp (2 * k)
        _ = Real.exp ((2 * k : ℕ) * (-α i)) := (Real.exp_nat_mul (-α i) (2 * k)).symm
        _ = Real.exp (-(2 * (k : ℝ) * α i)) := by congr 1; push_cast; ring
    set u := 2 * (k : ℝ) * α i
    have hu_nn : 0 ≤ u := mul_nonneg (by positivity) (h0 i)
    -- Key tangent inequality: `u * exp(-u) ≤ exp(-1)`, since `u ≤ exp(u - 1)`.
    have htan : u * Real.exp (-u) ≤ Real.exp (-1) := by
      have hlin : u ≤ Real.exp (u - 1) := by
        have h := Real.add_one_le_exp (u - 1)
        linarith
      calc u * Real.exp (-u)
          ≤ Real.exp (u - 1) * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right hlin (Real.exp_pos (-u)).le
        _ = Real.exp ((u - 1) + (-u)) := (Real.exp_add _ _).symm
        _ = Real.exp (-1) := by ring_nf
    calc 2 * (k : ℝ) * (α i * (1 - (1 - α i) ^ (2 * k)))
        = u * (1 - (1 - α i) ^ (2 * k)) := by simp [u]; ring
      _ ≥ u * (1 - Real.exp (-u)) := by
          gcongr
      _ = u - u * Real.exp (-u) := by ring
      _ ≥ u - Real.exp (-1) := by linarith
  have hsum_scaled :
      2 * (k : ℝ) * (∑ i : Fin k, α i * (1 - (1 - α i) ^ (2 * k))) ≥
        (k : ℝ) * (1 - Real.exp (-1)) := by
    calc 2 * (k : ℝ) * (∑ i : Fin k, α i * (1 - (1 - α i) ^ (2 * k)))
        = ∑ i : Fin k, 2 * (k : ℝ) * (α i * (1 - (1 - α i) ^ (2 * k))) := Finset.mul_sum _ _ _
      _ ≥ ∑ i : Fin k, (2 * (k : ℝ) * α i - Real.exp (-1)) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = 2 * (k : ℝ) * (∑ i : Fin k, α i) - (k : ℝ) * Real.exp (-1) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≥ 2 * (k : ℝ) * (1 / 2) - (k : ℝ) * Real.exp (-1) := by
          have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ))
          linarith
      _ = (k : ℝ) * (1 - Real.exp (-1)) := by ring
  nlinarith

variable {V : Type*} [PseudoMetricSpace V] [LinearOrder V]

/-- **Claim `claim:output-almost-cover`** (Section 3.3.1): In a single call to `almostCover` on
nonempty `W` with `2k` i.i.d. uniform samples, the probability that the covered radius
`clusterCost S C` is at most `μ_k^{1/2}(W)` is at least `almostCoverSuccessProb = (1 - 2e⁻¹)/3`. -/
theorem almostCover_prob_le_muCover_half {k : ℕ} (hk : 1 ≤ k) {W : Finset V} (hW : W.Nonempty) :
    have : Nonempty ↥W := ⟨⟨hW.choose, hW.choose_spec⟩⟩
    almostCoverSuccessProb ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Fin (2 * k) → ↥W)).toOuterMeasure
        {samp | clusterCost (sampleCenters samp) (almostCoverSet (sampleCenters samp) W) ≤
          (muCover k (1 / 2) W : ℝ≥0∞)}).toReal := by
  classical
  have : Nonempty ↥W := ⟨⟨hW.choose, hW.choose_spec⟩⟩
  set μ := muCover k (1 / 2) W
  set Ω := Fin (2 * k) → ↥W
  set U := Cslib.Probability.PMF.uniformOfFintype Ω
  have hhalf_le : ((1 / 2 : ℝ≥0)) ≤ 1 := by norm_num
  obtain ⟨C, hC, hCeq⟩ := exists_optimal_muCover hk hhalf_le W
  have hCdiam : ∀ i : Fin k, finsetDiam (C i) ≤ μ := familyMaxDiam_le_iff.1 hCeq.le
  -- Define `ballCount samp = |{x ∈ W | pointDist (sampleCenters samp) x ≤ μ}|`.
  let ballCount : Ω → ℕ := fun samp =>
    (W.filter fun x => decide (pointDist (sampleCenters samp) x ≤ (μ : ℝ≥0∞))).card
  -- Pointwise lower bound: if `samp` hits `C i`, every point of `C i` is within `μ` of `S`.
  have hball_ge : ∀ samp : Ω,
      ∑ i : Fin k, ((C i).card : ℝ) * (if ∃ j : Fin (2 * k), (samp j).1 ∈ C i then 1 else 0) ≤
        (ballCount samp : ℝ) := by
    intro samp
    let hit : Finset (Fin k) := Finset.univ.filter fun i => ∃ j : Fin (2 * k), (samp j).1 ∈ C i
    have hsub : hit.biUnion C ⊆
        W.filter fun x => decide (pointDist (sampleCenters samp) x ≤ (μ : ℝ≥0∞)) := by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hi).2
      refine Finset.mem_filter.2 ⟨hC.subset i hxi, decide_eq_true ?_⟩
      refine pointDist_le_coe_iff.2 ⟨(samp j).1, Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩
      exact (nndist_le_finsetDiam hxi hj).trans (hCdiam i)
    have hcard_le : (hit.biUnion C).card ≤ ballCount samp := Finset.card_le_card hsub
    have hcard_eq : (hit.biUnion C).card = ∑ i ∈ hit, (C i).card :=
      Finset.card_biUnion fun i _ j _ hij => hC.disjoint hij
    have hsum_eq : ∑ i : Fin k, ((C i).card : ℝ) *
          (if ∃ j : Fin (2 * k), (samp j).1 ∈ C i then 1 else 0) =
        ∑ i ∈ hit, ((C i).card : ℝ) := by
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      rfl
    rw [hsum_eq, ← Nat.cast_sum, ← hcard_eq]
    exact_mod_cast hcard_le
  -- Exact hit probability for each cluster `C i`: `1 - (1 - |C i| / |W|)^(2k)`.
  let α : Fin k → ℝ := fun i => ((C i).card : ℝ) / (W.card : ℝ)
  have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hW)
  have hhit_prob : ∀ i : Fin k,
      ∑ samp : Ω, (U samp).toReal * (if ∃ j : Fin (2 * k), (samp j).1 ∈ C i then (1 : ℝ) else 0) =
        1 - (1 - α i) ^ (2 * k) := by
    intro i
    let E : Set ↥W := {w | w.1 ∈ C i}
    have hU_iid :
        U = Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype ↥W) (2 * k) :=
      (Cslib.Probability.PMF.iid_uniformOfFintype (α := ↥W) (2 * k)).symm
    have hsum_evt :
        (∑ samp : Ω, (U samp).toReal *
          (if ∃ j : Fin (2 * k), (samp j).1 ∈ C i then (1 : ℝ) else 0)) =
        (U.toOuterMeasure {samp : Ω | ∃ j : Fin (2 * k), samp j ∈ E}).toReal := by
      simpa [E] using
        (Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite U
          {samp : Ω | ∃ j : Fin (2 * k), samp j ∈ E}).symm
    rw [hsum_evt, hU_iid, Cslib.Probability.PMF.toOuterMeasure_iid_exists]
    -- Compute `((uniformOfFintype ↥W).toOuterMeasure E)` = `|C i| / |W|`.
    have hE_prob :
        ((Cslib.Probability.PMF.uniformOfFintype ↥W).toOuterMeasure E).toReal = α i := by
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
      have hcardE : (Finset.univ.filter fun w : ↥W => w ∈ E).card = (C i).card := by
        refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
        · intro w hw; exact (Finset.mem_filter.1 hw).2
        · intro w₁ _ w₂ _ h; exact Subtype.ext h
        · intro x hx; exact ⟨⟨x, hC.subset i hx⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
      rw [hcardE, Fintype.card_coe]
    have hle1 : (Cslib.Probability.PMF.uniformOfFintype ↥W).toOuterMeasure E ≤ 1 :=
      Cslib.Probability.PMF.toOuterMeasure_le_one _ _
    have hpow_le1 : (1 - (Cslib.Probability.PMF.uniformOfFintype ↥W).toOuterMeasure E) ^ (2 * k) ≤
        1 := pow_le_one₀ bot_le tsub_le_self
    rw [ENNReal.toReal_sub_of_le hpow_le1 ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_pow, ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one,
      hE_prob]
  -- Lower bound `𝔼[ballCount]` via `sum_mul_one_sub_pow_ge`.
  have hExp_ge : ((1 - Real.exp (-1)) / 2) * (W.card : ℝ) ≤
      ∑ samp : Ω, (U samp).toReal * (ballCount samp : ℝ) := by
    have hα0 : ∀ i, 0 ≤ α i := fun i => by positivity
    have hα1 : ∀ i, α i ≤ 1 := fun i => by
      rw [div_le_one hWpos]
      exact_mod_cast Finset.card_le_card (hC.subset i)
    have hαsum : (1 / 2 : ℝ) ≤ ∑ i : Fin k, α i := by
      have hc := hC.cover_ge
      have hhalf : (((1 / 2 : ℝ≥0)) : ℝ) = 1 / 2 := by norm_num
      rw [hhalf] at hc
      have hsum_eq : ∑ i : Fin k, α i = (∑ i : Fin k, ((C i).card : ℝ)) / (W.card : ℝ) := by
        simp [α, Finset.sum_div]
      rw [hsum_eq, le_div_iff₀ hWpos]
      linarith
    have hcalc := sum_mul_one_sub_pow_ge hk hα0 hα1 hαsum
    calc ((1 - Real.exp (-1)) / 2) * (W.card : ℝ)
        ≤ (∑ i : Fin k, α i * (1 - (1 - α i) ^ (2 * k))) * (W.card : ℝ) :=
          mul_le_mul_of_nonneg_right hcalc hWpos.le
      _ = ∑ i : Fin k, ((C i).card : ℝ) * (1 - (1 - α i) ^ (2 * k)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [α]
          field_simp
      _ = ∑ i : Fin k, ((C i).card : ℝ) *
            (∑ samp : Ω, (U samp).toReal *
              (if ∃ j : Fin (2 * k), (samp j).1 ∈ C i then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hhit_prob i]
      _ = ∑ samp : Ω, (U samp).toReal *
            (∑ i : Fin k, ((C i).card : ℝ) *
              (if ∃ j : Fin (2 * k), (samp j).1 ∈ C i then (1 : ℝ) else 0)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun samp _ =>
            Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ samp : Ω, (U samp).toReal * (ballCount samp : ℝ) :=
          Finset.sum_le_sum fun samp _ =>
            mul_le_mul_of_nonneg_left (hball_ge samp) ENNReal.toReal_nonneg
  -- Reverse Markov inequality on `ballCount ∈ [0, |W|]`.
  let goodBall : Set Ω := {samp | (W.card + 3) / 4 ≤ ballCount samp}
  set p := (U.toOuterMeasure goodBall).toReal
  have hExp_le : ∑ samp : Ω, (U samp).toReal * (ballCount samp : ℝ) ≤
      (W.card : ℝ) * ((1 - p) / 4 + p) := by
    have hpt : ∀ samp : Ω,
        (ballCount samp : ℝ) ≤
          (W.card : ℝ) / 4 + (3 / 4 : ℝ) * (W.card : ℝ) *
            (if samp ∈ goodBall then (1 : ℝ) else 0) := by
      intro samp
      by_cases hg : samp ∈ goodBall
      · simp only [hg, ↓reduceIte, mul_one]
        have hleW : ballCount samp ≤ W.card := Finset.card_le_card (Finset.filter_subset _ W)
        have hleW' : (ballCount samp : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hleW
        linarith
      · simp only [hg, ↓reduceIte, mul_zero, add_zero]
        have hlt : ballCount samp < (W.card + 3) / 4 := Nat.lt_of_not_ge hg
        have h4 : 4 * ballCount samp < W.card := by omega
        have h4' : (4 : ℝ) * (ballCount samp : ℝ) < (W.card : ℝ) := by exact_mod_cast h4
        linarith
    have hp_eq : ∑ samp : Ω, (U samp).toReal * (if samp ∈ goodBall then (1 : ℝ) else 0) = p :=
      (Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite U goodBall).symm
    calc ∑ samp : Ω, (U samp).toReal * (ballCount samp : ℝ)
        ≤ ∑ samp : Ω, (U samp).toReal *
            ((W.card : ℝ) / 4 + (3 / 4 : ℝ) * (W.card : ℝ) *
              (if samp ∈ goodBall then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun samp _ =>
            mul_le_mul_of_nonneg_left (hpt samp) ENNReal.toReal_nonneg
      _ = (W.card : ℝ) / 4 + (3 / 4 : ℝ) * (W.card : ℝ) * p := by
          rw [Cslib.Probability.PMF.sum_affine, hp_eq]
      _ = (W.card : ℝ) * ((1 - p) / 4 + p) := by ring
  have hp_ge : almostCoverSuccessProb ≤ p := by
    have hcomb : ((1 - Real.exp (-1)) / 2) * (W.card : ℝ) ≤ (W.card : ℝ) * ((1 - p) / 4 + p) :=
      hExp_ge.trans hExp_le
    have hdiv : (1 - Real.exp (-1)) / 2 ≤ (1 - p) / 4 + p := by nlinarith
    unfold almostCoverSuccessProb
    linarith
  -- Transfer from `goodBall` to `{samp | clusterCost S C ≤ μ}` via `clusterCost_almostCoverSet_le`.
  have hmono : goodBall ⊆
      {samp | clusterCost (sampleCenters samp) (almostCoverSet (sampleCenters samp) W) ≤
        (μ : ℝ≥0∞)} :=
    fun samp hs => clusterCost_almostCoverSet_le_of_card_ge hs
  have houter_le : U.toOuterMeasure goodBall ≤
      U.toOuterMeasure {samp | clusterCost (sampleCenters samp)
        (almostCoverSet (sampleCenters samp) W) ≤ (μ : ℝ≥0∞)} :=
    MeasureTheory.OuterMeasure.mono U.toOuterMeasure hmono
  have htoReal_le : p ≤
      (U.toOuterMeasure {samp | clusterCost (sampleCenters samp)
        (almostCoverSet (sampleCenters samp) W) ≤ (μ : ℝ≥0∞)}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) houter_le
  exact hp_ge.trans htoReal_le

/-- **Boosting guarantee for `boostedAlmostCover`** (Algorithm 1, Lines 9–13): Running `M ≥ 1`
independent copies of `almostCover` on nonempty `W` and taking the minimum-cost run reduces the
failure probability (that `clusterCost S C > μ_k^{1/2}(W)`) to at most
`(1 - almostCoverSuccessProb)^M`. -/
theorem boostedAlmostCover_fail_prob_le {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    {W : Finset V} (hW : W.Nonempty) :
    have : Nonempty ↥W := ⟨⟨hW.choose, hW.choose_spec⟩⟩
    ((Cslib.Probability.PMF.uniformOfFintype (Fin M → Fin (2 * k) → ↥W)).toOuterMeasure
      {samps | ¬ (clusterCost (boostedAlmostCover hM samps).1
        (boostedAlmostCover hM samps).2.2 ≤ (muCover k (1 / 2) W : ℝ≥0∞))}).toReal ≤
      (1 - almostCoverSuccessProb) ^ M := by
  classical
  have : Nonempty ↥W := ⟨⟨hW.choose, hW.choose_spec⟩⟩
  set μ := muCover k (1 / 2) W
  set Ω := Fin (2 * k) → ↥W
  let badSingle : Set Ω :=
    {samp | ¬ (clusterCost (sampleCenters samp) (almostCoverSet (sampleCenters samp) W) ≤
      (μ : ℝ≥0∞))}
  let badAll : Set (Fin M → Ω) := {samps | ∀ m : Fin M, samps m ∈ badSingle}
  have hsub : {samps : Fin M → Ω | ¬ (clusterCost (boostedAlmostCover hM samps).1
      (boostedAlmostCover hM samps).2.2 ≤ (μ : ℝ≥0∞))} ⊆ badAll := by
    intro samps hbad m hm_good
    exact hbad ((boostedAlmostCover_cost_le hM samps m).trans hm_good)
  have hU_iid :
      Cslib.Probability.PMF.uniformOfFintype (Fin M → Ω) =
        Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype Ω) M :=
    (Cslib.Probability.PMF.iid_uniformOfFintype (α := Ω) M).symm
  have hmono :
      ((Cslib.Probability.PMF.uniformOfFintype (Fin M → Ω)).toOuterMeasure
        {samps | ¬ (clusterCost (boostedAlmostCover hM samps).1
          (boostedAlmostCover hM samps).2.2 ≤ (μ : ℝ≥0∞))}).toReal ≤
      ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype Ω) M).toOuterMeasure
        badAll).toReal := by
    rw [← hU_iid]
    exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (MeasureTheory.OuterMeasure.mono _ hsub)
  have hsingle_bad :
      ((Cslib.Probability.PMF.uniformOfFintype Ω).toOuterMeasure badSingle).toReal ≤
        1 - almostCoverSuccessProb := by
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (Cslib.Probability.PMF.uniformOfFintype Ω)
      {samp : Ω | clusterCost (sampleCenters samp) (almostCoverSet (sampleCenters samp) W) ≤
        (μ : ℝ≥0∞)}
    have hgood := almostCover_prob_le_muCover_half (k := k) hk hW
    have hcompl : ({samp : Ω | clusterCost (sampleCenters samp)
        (almostCoverSet (sampleCenters samp) W) ≤ (μ : ℝ≥0∞)})ᶜ = badSingle := rfl
    rw [hcompl] at hadd
    linarith
  calc ((Cslib.Probability.PMF.uniformOfFintype (Fin M → Ω)).toOuterMeasure
          {samps | ¬ (clusterCost (boostedAlmostCover hM samps).1
            (boostedAlmostCover hM samps).2.2 ≤ (μ : ℝ≥0∞))}).toReal
      ≤ ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype Ω) M).toOuterMeasure
          badAll).toReal := hmono
    _ = (((Cslib.Probability.PMF.uniformOfFintype Ω).toOuterMeasure badSingle) ^ M).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_iid_forall]
    _ = ((Cslib.Probability.PMF.uniformOfFintype Ω).toOuterMeasure badSingle).toReal ^ M :=
        ENNReal.toReal_pow _ M
    _ ≤ (1 - almostCoverSuccessProb) ^ M :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg hsingle_bad M

end AlmostCoverProbability

end Papers.arxiv_2410_11470
