module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Jansson, Ottmar Cronie, "Comparison
   of Point Process Learning and its special case Takacs-Fiksel estimation", arXiv:2405.19523
   (v1), https://arxiv.org/abs/2405.19523. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19523.MonteCarloErrata
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Block Cross-Validation Counterexamples for Theorem 3 (Erratum 4)

Constructs compiling counterexamples on genuine carriers (`PointConfig ℝ`, `volume`, and `Bool`)
witnessing Erratum 4 of Jansson and Cronie (`arXiv:2405.19523v1`, Section 3 & Appendix A.1.2):
- `erratum_thm3_reversed_refinement_forces_measure_zero` and
  `erratum_thm3_no_reversed_refinement_on_Icc`: reversed inclusion `A_{ik} ⊆ A_{j(k+1)}` with
  shrinking cell measures forces measure zero.
- `erratum_thm3_symPart_two_points_same_cell` and `erratum_thm3_symmetric_pair_counterexample`:
  nested disconnected dyadic cells `symPart` refuting deterministic cell-multiplicity `∈ {0, 1}`
  (`main.tex:2747-2748`) and proving sharpness of `hPair` / `IsPapangelouGNZ` in Theorem 3.
- `erratum_thm3_condExp_sum_l2_counterexample`: refuting multi-σ-algebra `L^2` contraction across
  sums (`main.tex:2905-2943`).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2405_19523

/-! ### 2. Theorem 3 reversed refinement, symmetric pair, and $L^2$ condExp sum (Erratum 4) -/

section Theorem3Counterexamples

/-- **Erratum 4a (Theorem 3 reversed refinement forces measure zero)**: if a finite-measure
covering partition family satisfies `A_part k i ⊆ A_part (k + 1) j` and shrinking cell measures
`max_i μ.real (A_part k i) → 0`, then `μ A = 0`. -/
theorem erratum_thm3_reversed_refinement_forces_measure_zero {S : Type*} [MeasurableSpace S]
    (μ : Measure S) {A : Set S} (hAfin : μ A ≠ ∞) (A_part : (k : ℕ) → Fin k → Set S)
    (hPartUnion : ∀ k ≥ 2, (⋃ i : Fin k, A_part k i) = A)
    (hRev : ∀ k ≥ 2, ∀ i : Fin k, ∃ j : Fin (k + 1), A_part k i ⊆ A_part (k + 1) j)
    (hSize : ∀ ε > 0, ∀ᶠ k in atTop, ∀ i : Fin k, μ.real (A_part k i) < ε) :
    μ A = 0 := by
  have hSub (k : ℕ) (hk : 2 ≤ k) (i : Fin k) : A_part k i ⊆ A :=
    hPartUnion k hk ▸ subset_iUnion _ i
  have hChain (i₀ : Fin 2) (n : ℕ) : ∃ j : Fin (n + 2), A_part 2 i₀ ⊆ A_part (n + 2) j := by
    induction n with
    | zero => exact ⟨i₀, Subset.rfl⟩
    | succ n ih =>
        obtain ⟨j, hj⟩ := ih; obtain ⟨j', hj'⟩ := hRev (n + 2) (by omega) j
        exact ⟨j', hj.trans hj'⟩
  have hZero (i₀ : Fin 2) : μ (A_part 2 i₀) = 0 := by
    rw [← measureReal_eq_zero_iff (ne_top_of_le_ne_top hAfin (measure_mono (hSub 2 le_rfl i₀)))]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hSize ε hε); obtain ⟨j, hj⟩ := hChain i₀ N
    simpa only [zero_add] using (measureReal_mono hj (ne_top_of_le_ne_top hAfin
      (measure_mono (hSub (N + 2) (by omega) j)))).trans (hN (N + 2) (by omega) j).le
  exact hPartUnion 2 le_rfl ▸ measure_iUnion_null hZero

/-- On `[0, 1] ⊆ ℝ` with Lebesgue measure, no partition sequence with `A_{ik} ⊆ A_{j(k+1)}` can
have cell measures tending to `0`. -/
theorem erratum_thm3_no_reversed_refinement_on_Icc (A_part : (k : ℕ) → Fin k → Set ℝ)
    (hPartUnion : ∀ k ≥ 2, (⋃ i : Fin k, A_part k i) = Icc (0 : ℝ) 1)
    (hRev : ∀ k ≥ 2, ∀ i : Fin k, ∃ j : Fin (k + 1), A_part k i ⊆ A_part (k + 1) j) :
    ¬ (∀ ε > 0, ∀ᶠ k in atTop, ∀ i : Fin k, volume.real (A_part k i) < ε) := fun hSize ↦ by
  have h0 := erratum_thm3_reversed_refinement_forces_measure_zero volume
    (by simp [Real.volume_Icc]) A_part hPartUnion hRev hSize
  simp [Real.volume_Icc] at h0

/-- Symmetric dyadic refining partition of `[0, 1)`. -/
def symPart (k : ℕ) (i : Fin k) : Set ℝ :=
  let m := Nat.log 2 k
  if i.1 < 2 ^ m then
    Ico ((i.1 : ℝ) / (2 : ℝ) ^ (m + 1)) (((i.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)) ∪
      Ico ((i.1 : ℝ) / (2 : ℝ) ^ (m + 1) + 1 / 2)
        (((i.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) + 1 / 2)
  else ∅

private lemma measurableSet_symPart (k : ℕ) (i : Fin k) : MeasurableSet (symPart k i) := by
  dsimp only [symPart]; split_ifs
  exacts [measurableSet_Ico.union measurableSet_Ico, MeasurableSet.empty]

private lemma symPart_bounds {k : ℕ} {i : Fin k} (hi : i.1 < 2 ^ Nat.log 2 k) :
    0 ≤ (i.1 : ℝ) / (2 : ℝ) ^ (Nat.log 2 k + 1) ∧
      ((i.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (Nat.log 2 k + 1) ≤ 1 / 2 := by
  refine ⟨by positivity, ?_⟩; rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
  have hle : ((i.1 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.log 2 k := by exact_mod_cast hi
  nlinarith [show (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 k by positivity]

private lemma symPart_subset {k : ℕ} (i : Fin k) : symPart k i ⊆ Ico 0 1 := by
  dsimp only [symPart]; split_ifs with hi
  · obtain ⟨h0, hhalf⟩ := symPart_bounds hi
    exact union_subset (Ico_subset_Ico h0 (by linarith))
      (Ico_subset_Ico (by linarith) (by linarith))
  · exact empty_subset _

private lemma pairwise_disjoint_symPart (k : ℕ) : Pairwise (Disjoint on symPart k) := by
  intro i j hij; dsimp only [Function.onFun, symPart]
  by_cases hi : i.1 < 2 ^ Nat.log 2 k <;> by_cases hj : j.1 < 2 ^ Nat.log 2 k
  · simp only [hi, hj, ↓reduceIte, Set.disjoint_left, mem_union, mem_Ico]; intro x hx1 hx2
    have hlt {a b : Fin k} (hab : a.1 < b.1) :
        ((a.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (Nat.log 2 k + 1) ≤
          (b.1 : ℝ) / (2 : ℝ) ^ (Nat.log 2 k + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hab) (by positivity)
    obtain ⟨_, hai⟩ := symPart_bounds hi; obtain ⟨_, hbj⟩ := symPart_bounds hj
    rcases lt_trichotomy i.1 j.1 with hij' | heq | hij'
    · have := hlt hij'
      rcases hx1 with h | h <;> rcases hx2 with g | g <;> linarith [h.1, h.2, g.1, g.2]
    · exact hij (Fin.ext heq)
    · have := hlt hij'
      rcases hx1 with h | h <;> rcases hx2 with g | g <;> linarith [h.1, h.2, g.1, g.2]
  all_goals simp [hi, hj]

private lemma iUnion_symPart {k : ℕ} (hk : 1 ≤ k) : (⋃ i : Fin k, symPart k i) = Ico 0 1 := by
  refine Subset.antisymm (iUnion_subset fun i ↦ symPart_subset i) fun x hx ↦ ?_
  set m := Nat.log 2 k; have h2m : 2 ^ m ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hmem (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1 / 2) :
      ∃ i : Fin k, i.1 < 2 ^ m ∧ (i.1 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ y ∧
        y < ((i.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) := by
    let n := ⌊y * (2 : ℝ) ^ (m + 1)⌋₊
    have hn_lt : n < 2 ^ m := Nat.floor_lt (by positivity) |>.mpr <| by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
    refine ⟨⟨n, hn_lt.trans_le h2m⟩, hn_lt,
      (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity)), ?_⟩
    rw [lt_div_iff₀ (by positivity), Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
  rw [mem_iUnion]; by_cases hhalf : x < 1 / 2
  · obtain ⟨i, hi, hlo, hhi⟩ := hmem x hx.1 hhalf; refine ⟨i, ?_⟩
    dsimp only [symPart]; rw [ite_eq_left_iff.mpr fun hc ↦ absurd hi hc]; exact Or.inl ⟨hlo, hhi⟩
  · obtain ⟨i, hi, hlo, hhi⟩ := hmem (x - 1 / 2) (by linarith [hx.1]) (by linarith [hx.2])
    refine ⟨i, ?_⟩; dsimp only [symPart]
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hi hc]; exact Or.inr ⟨by linarith, by linarith⟩

private lemma symPart_refine {k : ℕ} (hk : 1 ≤ k) (j : Fin (k + 1)) :
    ∃ i : Fin k, symPart (k + 1) j ⊆ symPart k i := by
  have h2m : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hlt : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
  by_cases hj : j.1 < 2 ^ Nat.log 2 (k + 1)
  · by_cases hpow : k + 1 < 2 ^ (Nat.log 2 k + 1)
    · have hm : Nat.log 2 (k + 1) = Nat.log 2 k :=
        (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr ⟨h2m.trans (Nat.le_succ _), hpow⟩
      have hj' : j.1 < 2 ^ Nat.log 2 k := hm ▸ hj
      refine ⟨⟨j.1, hj'.trans_le h2m⟩, ?_⟩
      dsimp only [symPart]; rw [hm, ite_eq_left_iff.mpr fun hc ↦ absurd hj' hc]
    · have hm : Nat.log 2 (k + 1) = Nat.log 2 k + 1 :=
        (by omega : k + 1 = 2 ^ (Nat.log 2 k + 1)) ▸ Nat.log_pow (by norm_num) _
      have hj2 : j.1 / 2 < 2 ^ Nat.log 2 k :=
        (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by rw [← pow_succ, ← hm]; exact hj)
      refine ⟨⟨j.1 / 2, hj2.trans_le h2m⟩, ?_⟩; dsimp only [symPart]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, ite_eq_left_iff.mpr fun h ↦ absurd hj2 h, hm]
      have h1 : ((j.1 / 2 : ℕ) : ℝ) / (2 : ℝ) ^ (Nat.log 2 k + 1) ≤
          (j.1 : ℝ) / (2 : ℝ) ^ (Nat.log 2 k + 1 + 1) := by
        rw [pow_succ _ (Nat.log 2 k + 1), div_le_div_iff₀ (by positivity) (by positivity)]
        have hle : ((2 * (j.1 / 2) : ℕ) : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast Nat.mul_div_le j.1 2
        push_cast at hle; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 k + 1) by positivity]
      have h2 : ((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (Nat.log 2 k + 1 + 1) ≤
          ((j.1 / 2 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (Nat.log 2 k + 1) := by
        rw [pow_succ _ (Nat.log 2 k + 1), div_le_div_iff₀ (by positivity) (by positivity)]
        have hle : ((j.1 + 1 : ℕ) : ℝ) ≤ 2 * ((j.1 / 2 + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : j.1 + 1 ≤ 2 * (j.1 / 2 + 1))
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 k + 1) by positivity]
      exact union_subset_union (Ico_subset_Ico h1 h2) (Ico_subset_Ico (by linarith) (by linarith))
  · refine ⟨⟨0, hk⟩, ?_⟩; dsimp only [symPart]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]; exact empty_subset _

private lemma volume_real_symPart_le {k : ℕ} (hk : 1 ≤ k) (i : Fin k) :
    volume.real (symPart k i) ≤ 2 / (k : ℝ) := by
  dsimp only [symPart]; split_ifs with hi
  · have hlt : k < 2 * 2 ^ Nat.log 2 k := by
      simpa [pow_succ'] using Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
    have hdiff : ((i.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (Nat.log 2 k + 1) -
        (i.1 : ℝ) / (2 : ℝ) ^ (Nat.log 2 k + 1) = 1 / (2 : ℝ) ^ (Nat.log 2 k + 1) := by
      push_cast; ring
    have hdiff' : ((i.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (Nat.log 2 k + 1) + 1 / 2 -
        ((i.1 : ℝ) / (2 : ℝ) ^ (Nat.log 2 k + 1) + 1 / 2) =
        1 / (2 : ℝ) ^ (Nat.log 2 k + 1) := by push_cast; ring
    refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_def, measureReal_def, Real.volume_Ico, Real.volume_Ico, hdiff, hdiff',
      ENNReal.toReal_ofReal (by positivity), ← add_div, one_add_one_eq_two, pow_succ,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hk' : (k : ℝ) ≤ 2 * (2 : ℝ) ^ Nat.log 2 k := by exact_mod_cast hlt.le
    nlinarith [show (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 k by positivity]
  · simp only [measureReal_empty]; positivity

/-- Involutive pairing map on `ℝ` swapping `[0, 1/2)` and `[1/2, 1)`. -/
def symMate (u : ℝ) : ℝ := if u < 1 / 2 then u + 1 / 2 else u - 1 / 2

/-- Two-point configuration `{u, symMate u}` on `ℝ`. -/
def symPair (u : ℝ) : PointConfig ℝ := PointConfig.ofFinset {u, symMate u}

private lemma symMate_mem_symPart (k : ℕ) (i : Fin k) {u : ℝ} (hu : u ∈ Ico 0 1) :
    symMate u ∈ symPart k i ↔ u ∈ symPart k i := by
  dsimp only [symPart, symMate]
  by_cases hi : i.1 < 2 ^ Nat.log 2 k <;> by_cases hu2 : u < 1 / 2 <;>
    simp only [hi, hu2, ↓reduceIte, mem_empty_iff_false, mem_union, mem_Ico]
  · obtain ⟨h0i, hai⟩ := symPart_bounds hi
    exact ⟨fun hx ↦ hx.elim (fun hc ↦ absurd hc.2 (not_lt.mpr (by linarith [hu.1, hai])))
        (fun hc ↦ Or.inl ⟨by linarith [hc.1], by linarith [hc.2]⟩),
      fun hx ↦ hx.elim (fun hc ↦ Or.inr ⟨by linarith [hc.1], by linarith [hc.2]⟩)
        (fun hc ↦ absurd hu2 (not_lt.mpr (by linarith [hc.1, h0i])))⟩
  · obtain ⟨_, hai⟩ := symPart_bounds hi
    exact ⟨fun hx ↦ hx.elim (fun hc ↦ Or.inr ⟨by linarith [hc.1], by linarith [hc.2]⟩)
        (fun hc ↦ absurd hc.1 (not_le.mpr (by linarith [hu.2]))),
      fun hx ↦ hx.elim (fun hc ↦ absurd (hc.2.trans_le hai) (not_lt.mpr (not_lt.mp hu2)))
        (fun hc ↦ Or.inl ⟨by linarith [hc.1], by linarith [hc.2]⟩)⟩

private lemma measurable_symPair : Measurable symPair := by
  classical
  have hm : Measurable symMate :=
    Measurable.ite measurableSet_Iio (measurable_id.add_const _) (measurable_id.sub_const _)
  have hne (u : ℝ) : symMate u ≠ u := by dsimp only [symMate]; split_ifs <;> linarith
  rw [measurable_pointConfig_iff]; intro Λ _ hΛm
  have heq : (fun u : ℝ ↦ ((symPair u).pts ∩ Λ).ncard) =
      fun u ↦ (if u ∈ Λ then 1 else 0) + (if symMate u ∈ Λ then 1 else 0) := funext fun u ↦ by
    have hi : (symPair u).pts ∩ Λ = ↑(({u, symMate u} : Finset ℝ).filter (· ∈ Λ)) := by
      ext v; simp [symPair]
    rw [hi, Set.ncard_coe_finset, Finset.card_filter, Finset.sum_pair (hne u).symm]
  rw [heq]; exact (Measurable.ite hΛm measurable_const measurable_const).add
    (Measurable.ite (hm hΛm) measurable_const measurable_const)

private lemma symPart_tendsto_zero :
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ i : Fin k, volume.real (symPart k i) < ε := fun ε hε ↦ by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine eventually_atTop.mpr ⟨max N 1, fun k hk i ↦
    (volume_real_symPart_le ((le_max_right N 1).trans hk) i).trans_lt ?_⟩
  rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega)), mul_comm]
  exact (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hk)))

/-- **Erratum 4b(i) (Theorem 3 deterministic cell-multiplicity step, `main.tex:2747-2748`)**:
for the finite configuration `x = {0, 1/2} ⊆ [0, 1)`, the nested partition `symPart` satisfies
shrinking Lebesgue cell measures `max_i vol(symPart k i) → 0` and nested refinement, yet cell `0`
contains **both** points of `x` (`#(x ∩ symPart k 0) = 2`) for every `k ≥ 2`, refuting the
deterministic claim `#(A_{ik} ∩ x) ∈ {0, 1}` for large `k` under `max_i |A_{ik}| → 0` alone. -/
theorem erratum_thm3_symPart_two_points_same_cell :
    let A : Set ℝ := Ico 0 1
    let x : PointConfig ℝ := PointConfig.ofFinset {0, 1 / 2}
    x.pts ⊆ A ∧ x.pts.Finite ∧
    (∀ k ≥ 2, ∀ i : Fin k, MeasurableSet (symPart k i)) ∧
    (∀ k ≥ 2, Pairwise (Disjoint on symPart k)) ∧
    (∀ k ≥ 2, (⋃ i : Fin k, symPart k i) = A) ∧
    (∀ k ≥ 2, ∀ j : Fin (k + 1), ∃ i : Fin k, symPart (k + 1) j ⊆ symPart k i) ∧
    (∀ ε > 0, ∀ᶠ k in atTop, ∀ i : Fin k, volume.real (symPart k i) < ε) ∧
    ∀ (k : ℕ) (hk : 2 ≤ k), (x.pts ∩ symPart k ⟨0, by omega⟩).ncard = 2 := by
  intro A x
  have hxA : x.pts ⊆ A := fun u hu ↦ by
    simp only [x, PointConfig.pts_ofFinset, Finset.coe_insert, Finset.coe_singleton,
      mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl
    · simp [A]
    · simp [A]; norm_num
  refine ⟨hxA, by simp [x], fun k _ ↦ measurableSet_symPart k,
    fun k _ ↦ pairwise_disjoint_symPart k, fun k hk ↦ iUnion_symPart (by omega),
    fun k hk ↦ symPart_refine (by omega), symPart_tendsto_zero, fun k hk ↦ ?_⟩
  have h0lt : 0 < 2 ^ Nat.log 2 k := by positivity
  have h0_mem : (0 : ℝ) ∈ symPart k ⟨0, by omega⟩ := by
    dsimp only [symPart]; rw [ite_eq_left_iff.mpr fun hc ↦ absurd h0lt hc]
    exact Or.inl ⟨by norm_num, by positivity⟩
  have hhalf_mem : (1 / 2 : ℝ) ∈ symPart k ⟨0, by omega⟩ :=
    by simpa [symMate] using
      (symMate_mem_symPart k ⟨0, by omega⟩ (by simp : (0 : ℝ) ∈ Ico 0 1)).mpr h0_mem
  have hinter : x.pts ∩ symPart k ⟨0, by omega⟩ = ↑({0, 1 / 2} : Finset ℝ) := Set.ext fun u ↦ by
    simp only [x, PointConfig.pts_ofFinset, Finset.coe_insert, Finset.coe_singleton,
      mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h.elim (· ▸ h0_mem) (· ▸ hhalf_mem)⟩⟩
  rw [hinter, Set.ncard_coe_finset, Finset.card_pair (by norm_num)]

/-- **Erratum 4b(ii) (Sharpness of `hPair` / `IsPapangelouGNZ` in Theorem 3)**: on `A = [0, 1)`
with `P = volume.restrict A` and `symPair`, all partition-refinement, cell-measure shrinkage,
null-avoidance, diffuse-singleton, boundedness, and compensator conditions hold, while
`IsPapangelouGNZ` fails for every bounded nonnegative `lam₀` (whereas Theorem 3 holds under
`hSize` + bounded nonnegative `IsPapangelouGNZ` by
`tendstoInMeasure_blockSumPredError_of_isPapangelouGNZ`), showing that `hPair` / `IsPapangelouGNZ`
cannot be dropped from `tendstoInMeasure_blockSumPredError_measure`. -/
theorem erratum_thm3_symmetric_pair_counterexample :
    let A : Set ℝ := Ico 0 1
    let P : Measure ℝ := volume.restrict A
    let X : ℝ → PointConfig ℝ := symPair
    let h : ℝ → PointConfig ℝ → ℝ := fun _ x ↦ by classical exact if x.pts = ∅ then 1 else 0
    let lam : ℝ → PointConfig ℝ → ℝ := fun _ _ ↦ 1
    let ξ : (k : ℕ) → Fin k → ℝ → PointConfig ℝ → ℝ :=
      fun k i u _ ↦ (symPart k i).indicator (fun _ ↦ (1 : ℝ)) u
    IsProbabilityMeasure P ∧ Measurable X ∧
    (∀ k ≥ 2, ∀ i : Fin k, MeasurableSet (symPart k i)) ∧
    (∀ k ≥ 2, Pairwise (Disjoint on symPart k)) ∧
    (∀ k ≥ 2, (⋃ i : Fin k, symPart k i) = A) ∧
    (∀ k ≥ 2, ∀ j : Fin (k + 1), ∃ i : Fin k, symPart (k + 1) j ⊆ symPart k i) ∧
    (∀ ε > 0, ∀ᶠ k in atTop, ∀ i : Fin k, volume.real (symPart k i) < ε) ∧
    (∀ N ⊆ A, MeasurableSet N → volume N = 0 → P {ω | ((X ω).pts ∩ N).Nonempty} = 0) ∧
    (∀ u : ℝ, P {ω | u ∈ (X ω).pts} = 0) ∧
    (∀ lam₀ : ℝ → PointConfig ℝ → ℝ, ∀ M₀ : ℝ, Measurable (Function.uncurry lam₀) →
      (∀ u ∈ A, ∀ x, 0 ≤ lam₀ u x) → (∀ u ∈ A, ∀ x, lam₀ u x ≤ M₀) →
      ¬ IsPapangelouGNZ P volume X lam₀) ∧
    (∀ k ≥ 2, ∀ i : Fin k, ∀ u ∈ A, ∀ ω,
      ξ k i u ((X ω).window (A \ symPart k i)) =
        pplCompensator P lam (fun v ↦ (symPart k i).indicator (fun _ ↦ (1 : ℝ)) v)
          (fun ω' ↦ (X ω').window (A \ symPart k i))
          (fun ω' ↦ (X ω').window (symPart k i)) u ω) ∧
    (∀ k ≥ 2, ∀ ω ∈ A,
      1 ≤ (∑ i : Fin k, predictionError volume (ξ k i) h A
        (blockCVSplit (symPart k i) ((X ω).window A)).val
        (blockCVSplit (symPart k i) ((X ω).window A)).train) -
        innovationError volume lam h A ((X ω).window A)) ∧
    ¬ TendstoInMeasure P (fun k ω ↦
        (∑ i : Fin k, predictionError volume (ξ k i) h A
          (blockCVSplit (symPart k i) ((X ω).window A)).val
          (blockCVSplit (symPart k i) ((X ω).window A)).train) -
        innovationError volume lam h A ((X ω).window A)) atTop 0 := by
  classical intro A P X h lam ξ
  have hPA : P A = 1 := (Measure.restrict_apply_self volume A).trans (by simp [A, Real.volume_Ico])
  have hP : IsProbabilityMeasure P :=
    ⟨(Measure.restrict_apply_univ A).trans (by simp [A, Real.volume_Ico])⟩
  have hpts (ω v : ℝ) : v ∈ (X ω).pts ↔ v = ω ∨ v = symMate ω := by simp [X, symPair]
  have hNull : ∀ N ⊆ A, MeasurableSet N → volume N = 0 →
      P {ω | ((X ω).pts ∩ N).Nonempty} = 0 := fun N _ hNm hN0 ↦ by
    have hsub : {ω | ((X ω).pts ∩ N).Nonempty} ⊆
        N ∪ ((· + (1 / 2 : ℝ)) ⁻¹' N) ∪ ((· - (1 / 2 : ℝ)) ⁻¹' N) := fun ω ⟨v, hvX, hvN⟩ ↦ by
      rcases (hpts ω v).mp hvX with rfl | rfl
      · exact Or.inl (Or.inl hvN)
      · dsimp only [symMate] at hvN; split_ifs at hvN; exacts [Or.inl (Or.inr hvN), Or.inr hvN]
    exact le_antisymm ((Measure.restrict_le_self _).trans ((measure_mono hsub).trans
      (measure_union_null (measure_union_null hN0
        (((measurePreserving_add_right volume (1 / 2)).measure_preimage
          hNm.nullMeasurableSet).trans hN0))
        (((measurePreserving_sub_right volume (1 / 2)).measure_preimage
          hNm.nullMeasurableSet).trans hN0)).le)) bot_le
  have hDiffuse : ∀ u : ℝ, P {ω | u ∈ (X ω).pts} = 0 := fun u ↦ by
    have hpt (c : ℝ) : P {c} = 0 := by simp [P]
    have hsub : {ω | u ∈ (X ω).pts} ⊆ {u} ∪ ({u - 1 / 2} ∪ {u + 1 / 2}) := fun ω hω ↦ by
      simp only [mem_union, mem_singleton_iff]; rcases (hpts ω u).mp hω with rfl | hω
      · exact Or.inl rfl
      · dsimp only [symMate] at hω; split_ifs at hω <;>
          [exact Or.inr (Or.inl (by linarith)); exact Or.inr (Or.inr (by linarith))]
    exact measure_mono_null hsub (measure_union_null (hpt _) (measure_union_null (hpt _) (hpt _)))
  have hNotGNZ : ∀ lam₀ : ℝ → PointConfig ℝ → ℝ, ∀ M₀ : ℝ, Measurable (Function.uncurry lam₀) →
      (∀ u ∈ A, ∀ x, 0 ≤ lam₀ u x) → (∀ u ∈ A, ∀ x, lam₀ u x ≤ M₀) →
      ¬ IsPapangelouGNZ P volume X lam₀ := fun lam₀ M₀ hLm hLnn hLbdd hGNZ ↦ by
    have hM₀_nn : 0 ≤ M₀ :=
      (hLnn 0 (by simp [A]) PointConfig.empty).trans (hLbdd 0 (by simp [A]) PointConfig.empty)
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * M₀ ^ 2); let k := max n 2 + 1
    let B := Ico (0 : ℝ) (1 / (2 * (k : ℝ))) ∪ Ico (1 / 2 : ℝ) (1 / 2 + 1 / (2 * (k : ℝ)))
    have hk_pos : (0 : ℝ) < k := by positivity
    have hhalf_lt : 1 / (2 * (k : ℝ)) < 1 / 2 := by
      have : (3 : ℝ) ≤ k := by exact_mod_cast Nat.succ_le_succ (le_max_right n 2)
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hBA : B ⊆ A := fun u hu ↦ hu.elim
      (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (hhalf_lt.trans one_half_lt_one)⟩)
      (fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)
    have hBm : MeasurableSet B := measurableSet_Ico.union measurableSet_Ico
    have hBb : IsBounded B := (Metric.isBounded_Ico 0 1).subset hBA
    have hvolB : volume.real B = 1 / (k : ℝ) := by
      have hdisjB : Disjoint (Ico (0 : ℝ) (1 / (2 * (k : ℝ))))
          (Ico (1 / 2 : ℝ) (1 / 2 + 1 / (2 * (k : ℝ)))) :=
        Set.disjoint_left.mpr fun u hu1 hu2 ↦ by linarith [hu1.2, hu2.1]
      rw [measureReal_union hdisjB measurableSet_Ico
          (Real.volume_Ico.trans_ne ENNReal.ofReal_ne_top)
          (Real.volume_Ico.trans_ne ENNReal.ofReal_ne_top),
        measureReal_def, measureReal_def, Real.volume_Ico, Real.volume_Ico, sub_zero,
        add_sub_cancel_left, ENNReal.toReal_ofReal (by positivity)]; ring
    let h₁ : ℝ → PointConfig ℝ → ℝ := fun _ y ↦ ((y.pts ∩ B).ncard : ℝ)
    have h₁_meas : Measurable (Function.uncurry h₁) :=
      (measurable_from_top.comp (measurable_ncard_inter_of_isBounded hBb hBm)).comp measurable_snd
    have hcw_const (z : PointConfig ℝ) (c : ℝ) :
        configWindowSum B z (fun _ ↦ c) = ((z.pts ∩ B).ncard : ℝ) * c := by
      rw [configWindowSum_eq_sum_windowFinset hBb, Finset.sum_const, nsmul_eq_mul,
        PointConfig.windowFinset_def, ← Set.ncard_eq_toFinset_card _ (z.finite_inter hBb)]
    have hnc_le2 (ω : ℝ) : ((X ω).pts ∩ B).ncard ≤ 2 :=
      (Set.ncard_le_ncard (fun v hv ↦ by simpa using (hpts ω v).mp hv.1)
        (Finset.finite_toSet ({ω, symMate ω} : Finset ℝ))).trans
        (by rw [Set.ncard_coe_finset]; exact Finset.card_insert_le _ _)
    have hCountB_meas : Measurable fun ω ↦ (((X ω).pts ∩ B).ncard : ℝ) :=
      measurable_from_top.comp ((measurable_ncard_inter_of_isBounded hBb hBm).comp
        measurable_symPair)
    have hCountB_int : Integrable (fun ω ↦ (((X ω).pts ∩ B).ncard : ℝ)) P :=
      Integrable.of_bound hCountB_meas.aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hnc_le2 ω)
    have hPair_int : Integrable (fun ω ↦
        (((X ω).pts ∩ B).ncard : ℝ) * (((X ω).pts ∩ B).ncard - 1)) P :=
      Integrable.of_bound (hCountB_meas.mul (hCountB_meas.sub measurable_const)
        ).aestronglyMeasurable 2 (Eventually.of_forall fun ω ↦ by
          have hc := hnc_le2 ω; interval_cases ((X ω).pts ∩ B).ncard <;> norm_num)
    have hlam_int_meas : Measurable fun ω : ℝ ↦ ∫ u in B, lam₀ u (X ω) ∂volume :=
      (show Measurable (Function.uncurry fun ω u ↦ lam₀ u (X ω)) from
        hLm.comp (measurable_snd.prodMk (measurable_symPair.comp measurable_fst))
        ).stronglyMeasurable.integral_prod_right.measurable
    have hlam_int_bdd (ω : ℝ) : 0 ≤ (∫ u in B, lam₀ u (X ω) ∂volume) ∧
        (∫ u in B, lam₀ u (X ω) ∂volume) ≤ M₀ * volume.real B := by
      have : IsFiniteMeasure (volume.restrict B) :=
        ⟨by simpa [Measure.restrict_apply_univ] using hBb.measure_lt_top⟩
      have hint : Integrable (fun u ↦ lam₀ u (X ω)) (volume.restrict B) := Integrable.of_bound
        (hLm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable M₀
        (ae_restrict_mem hBm |>.mono fun u huB ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hLnn u (hBA huB) (X ω))]
          exact hLbdd u (hBA huB) (X ω))
      exact ⟨setIntegral_nonneg hBm fun u huB ↦ hLnn u (hBA huB) (X ω),
        (integral_mono_ae hint (integrable_const M₀) (ae_restrict_mem hBm |>.mono fun u huB ↦
          hLbdd u (hBA huB) (X ω))).trans_eq (by simp [mul_comm])⟩
    have hsum₁ : (fun ω ↦ configWindowSum B (X ω) (fun u ↦ h₁ u ((X ω).erasePt u))) =
        fun ω ↦ (((X ω).pts ∩ B).ncard : ℝ) * (((X ω).pts ∩ B).ncard - 1) := funext fun ω ↦ by
      rw [configWindowSum_congr (g := fun _ ↦ (((X ω).pts ∩ B).ncard : ℝ) - 1) fun u hu ↦ by
        have hset : ((X ω).erasePt u).pts ∩ B = ((X ω).pts ∩ B) \ {u} := by
          ext v; simp only [PointConfig.pts_erasePt, mem_inter_iff, Set.mem_sdiff]; tauto
        simp only [h₁, hset, Set.ncard_sdiff_singleton_of_mem hu,
          Nat.cast_sub ((Set.ncard_pos ((X ω).finite_inter hBb)).mpr ⟨u, hu⟩), Nat.cast_one],
        hcw_const (X ω) _]
    have hr₁_eq (ω : ℝ) : (∫ u in B, h₁ u (X ω) * lam₀ u (X ω) ∂volume) =
        (((X ω).pts ∩ B).ncard : ℝ) * ∫ u in B, lam₀ u (X ω) ∂volume := integral_const_mul _ _
    have hr₁_int : Integrable (fun ω ↦ ∫ u in B, h₁ u (X ω) * lam₀ u (X ω) ∂volume) P := by
      rw [funext hr₁_eq]; refine (hCountB_int.const_mul (M₀ * volume.real B)).mono
        (hCountB_meas.mul hlam_int_meas).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hlam_int_bdd ω).1),
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg hM₀_nn measureReal_nonneg) (Nat.cast_nonneg _))]
      exact (mul_le_mul_of_nonneg_left (hlam_int_bdd ω).2 (Nat.cast_nonneg _)).trans_eq (by ring)
    have hgnz₁ := (isPapangelouGNZ_iff.mp hGNZ) hBb hBm h₁_meas (hsum₁ ▸ hPair_int)
      (by rwa [show (fun ω ↦ configWindowSum B (X ω) (fun u ↦ |h₁ u ((X ω).erasePt u)|)) = _ from
        hsum₁ ▸ funext fun _ ↦ configWindowSum_congr fun _ _ ↦ abs_of_nonneg (Nat.cast_nonneg _)])
      hr₁_int (by rwa [show (fun ω ↦ ∫ u in B, |h₁ u (X ω) * lam₀ u (X ω)| ∂volume) = _ from
        funext fun _ ↦ setIntegral_congr_fun hBm fun u huB ↦ abs_of_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (hLnn u (hBA huB) _))])
    rw [hsum₁, funext hr₁_eq] at hgnz₁
    have hle₁ : ∫ ω, (((X ω).pts ∩ B).ncard : ℝ) * (((X ω).pts ∩ B).ncard - 1) ∂P ≤
        M₀ * volume.real B * ∫ ω, (((X ω).pts ∩ B).ncard : ℝ) ∂P := by
      rw [hgnz₁, ← integral_const_mul]
      exact integral_mono (by rwa [← funext hr₁_eq]) (hCountB_int.const_mul _) fun ω ↦
        (mul_le_mul_of_nonneg_left (hlam_int_bdd ω).2 (Nat.cast_nonneg _)).trans_eq (by ring)
    have hsum₂ := funext fun ω : ℝ ↦ (hcw_const (X ω) (1 : ℝ)).trans (mul_one _)
    have hr₂_int : Integrable (fun ω ↦ ∫ u in B, (1 : ℝ) * lam₀ u (X ω) ∂volume) P :=
      (integrable_const (M₀ * volume.real B)).mono
        (by simpa only [one_mul] using hlam_int_meas.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          simp only [one_mul, Real.norm_of_nonneg (hlam_int_bdd ω).1,
            Real.norm_of_nonneg (mul_nonneg hM₀_nn measureReal_nonneg)]; exact (hlam_int_bdd ω).2)
    have hgnz₂ := (isPapangelouGNZ_iff.mp hGNZ) hBb hBm (h := fun _ _ ↦ (1 : ℝ)) measurable_const
      (hsum₂ ▸ hCountB_int) (by simpa only [abs_one, hsum₂] using hCountB_int) hr₂_int
      (by simpa only [one_mul, show ∀ ω, (∫ u in B, |lam₀ u (X ω)| ∂volume) =
        ∫ u in B, lam₀ u (X ω) ∂volume from fun ω ↦ setIntegral_congr_fun hBm fun u huB ↦
          abs_of_nonneg (hLnn u (hBA huB) _)] using hr₂_int)
    rw [hsum₂] at hgnz₂
    have hle₂ : ∫ ω, (((X ω).pts ∩ B).ncard : ℝ) ∂P ≤ M₀ * volume.real B := by
      rw [hgnz₂]; simp only [one_mul]
      exact (integral_mono (by simpa only [one_mul] using hr₂_int) (integrable_const _)
        fun ω ↦ (hlam_int_bdd ω).2).trans_eq (by simp [integral_const])
    have hupper : ∫ ω, (((X ω).pts ∩ B).ncard : ℝ) * (((X ω).pts ∩ B).ncard - 1) ∂P ≤
        M₀ ^ 2 / (k : ℝ) ^ 2 :=
      (hle₁.trans (mul_le_mul_of_nonneg_left hle₂
        (mul_nonneg hM₀_nn measureReal_nonneg))).trans_eq (by rw [hvolB]; ring)
    have hB_two {ω : ℝ} (hω : ω ∈ B) :
        (((X ω).pts ∩ B).ncard : ℝ) * (((X ω).pts ∩ B).ncard - 1) = 2 := by
      have hmB : symMate ω ∈ B := by
        dsimp only [symMate, B] at hω ⊢
        rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [ite_eq_left_iff.mpr fun hc ↦ absurd (h2.trans hhalf_lt) hc]
          exact Or.inr ⟨by linarith, by linarith⟩
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_lt.mpr h1)]
          exact Or.inl ⟨by linarith, by linarith⟩
      have hmate_ne : symMate ω ≠ ω := by dsimp only [symMate]; split_ifs <;> linarith
      have hinter : (X ω).pts ∩ B = ↑({ω, symMate ω} : Finset ℝ) := by
        ext v; simp only [Finset.coe_insert, Finset.coe_singleton, mem_inter_iff,
          mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨hv, _⟩ ↦ (hpts ω v).mp hv,
          fun hv ↦ ⟨(hpts ω v).mpr hv, hv.elim (· ▸ hω) (· ▸ hmB)⟩⟩
      rw [hinter, Set.ncard_coe_finset, Finset.card_pair hmate_ne.symm]; norm_num
    have hlower : 2 / (k : ℝ) ≤
        ∫ ω, (((X ω).pts ∩ B).ncard : ℝ) * (((X ω).pts ∩ B).ncard - 1) ∂P := by
      have hnonneg (ω : ℝ) : 0 ≤ (((X ω).pts ∩ B).ncard : ℝ) * (((X ω).pts ∩ B).ncard - 1) := by
        rcases Nat.eq_zero_or_pos ((X ω).pts ∩ B).ncard with h0 | hpos
        · simp [h0]
        · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hpos))
      have hset : ∫ ω in B, (((X ω).pts ∩ B).ncard : ℝ) * (((X ω).pts ∩ B).ncard - 1) ∂P =
          2 / (k : ℝ) := by
        rw [setIntegral_congr_fun hBm fun ω hω ↦ hB_two hω, setIntegral_const, smul_eq_mul,
          show P.real B = volume.real B from by
            simp [P, measureReal_def, Measure.restrict_apply hBm, inter_eq_left.mpr hBA],
          hvolB]; ring
      exact hset ▸ setIntegral_le_integral hPair_int (Eventually.of_forall hnonneg)
    have hk_le : 2 * (k : ℝ) ≤ M₀ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right (hlower.trans hupper) (sq_nonneg (k : ℝ))
      rwa [show 2 / (k : ℝ) * (k : ℝ) ^ 2 = 2 * (k : ℝ) by field_simp,
        div_mul_cancel₀ _ (pow_ne_zero 2 hk_pos.ne')] at hmul
    have hk_gt : (n : ℝ) < (k : ℝ) := by
      exact_mod_cast (le_max_left n 2).trans_lt (Nat.lt_succ_self _)
    linarith
  have hComp (k : ℕ) (_ : 2 ≤ k) (i : Fin k) (u : ℝ) (_ : u ∈ A) (ω : ℝ) :
      ξ k i u ((X ω).window (A \ symPart k i)) =
        pplCompensator P lam (fun v ↦ (symPart k i).indicator (fun _ ↦ (1 : ℝ)) v)
          (fun ω' ↦ (X ω').window (A \ symPart k i))
          (fun ω' ↦ (X ω').window (symPart k i)) u ω := by
    have hXT_m : Measurable fun ω' ↦ (X ω').window (A \ symPart k i) :=
      (measurable_window_of_measurableSet (measurableSet_Ico.diff
        (measurableSet_symPart k i))).comp measurable_symPair
    have hW := pplWeight_eq_of_const_condIntensity P (ρ := fun _ ↦ (1 : ℝ))
      (fun v ↦ (symPart k i).indicator (fun _ ↦ (1 : ℝ)) v) hXT_m
      (fun ω' ↦ (X ω').window (symPart k i)) (u := u) one_ne_zero
    dsimp only [ξ]; rw [pplCompensator_def, congrFun hW ω, mul_one]
  have hLower (k : ℕ) (hk : 2 ≤ k) (ω : ℝ) (hω : ω ∈ A) :
      1 ≤ (∑ i : Fin k, predictionError volume (ξ k i) h A
        (blockCVSplit (symPart k i) ((X ω).window A)).val
        (blockCVSplit (symPart k i) ((X ω).window A)).train) -
        innovationError volume lam h A ((X ω).window A) := by
    have hk1 : 1 ≤ k := by omega
    have hmA : symMate ω ∈ A := by
      dsimp only [symMate, A]; rw [mem_Ico]
      split_ifs <;> exact ⟨by linarith [hω.1, hω.2], by linarith [hω.1, hω.2]⟩
    have hmemA {v : ℝ} (hv : v ∈ (X ω).pts) : v ∈ A := ((hpts ω v).mp hv).elim (· ▸ hω) (· ▸ hmA)
    have hwinA : (X ω).window A = X ω :=
      PointConfig.ext <| by rw [PointConfig.pts_window, inter_eq_left.mpr fun _ hv ↦ hmemA hv]
    have hmate_ne : symMate ω ≠ ω := by dsimp only [symMate]; split_ifs <;> linarith
    have hne (x : ℝ) : ((X ω).erasePt x).pts.Nonempty := by
      by_cases hxw : x = ω
      exacts [⟨symMate ω, by simp [PointConfig.pts_erasePt, (hpts ω _).mpr, hxw, hmate_ne]⟩,
        ⟨ω, by simp [PointConfig.pts_erasePt, (hpts ω ω).mpr, Ne.symm hxw]⟩]
    have hXne : (X ω).pts.Nonempty := ⟨ω, (hpts ω ω).mpr (Or.inl rfl)⟩
    have hInnov : innovationError volume lam h A ((X ω).window A) = 0 := by
      rw [innovationError_def, predictionError_def, hwinA, configWindowSum_congr (g := fun _ ↦ 0)
          fun x _ ↦ by
            dsimp only [h]; exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (hne x).ne_empty,
        configWindowSum_zero, zero_sub, neg_eq_zero]
      exact setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ by simp [h, hXne.ne_empty]
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (by rw [iUnion_symPart hk1]; exact hω)
    have hmi₀ : symMate ω ∈ symPart k i₀ := (symMate_mem_symPart k i₀ hω).mpr hi₀
    have hSum : (∑ i : Fin k, predictionError volume (ξ k i) h A
        (blockCVSplit (symPart k i) ((X ω).window A)).val
        (blockCVSplit (symPart k i) ((X ω).window A)).train) =
        2 - volume.real (symPart k i₀) := by
      rw [Finset.sum_eq_single i₀]
      · have hval : (blockCVSplit (symPart k i₀) ((X ω).window A)).val = X ω :=
          PointConfig.ext <| by rw [val_blockCVSplit, hwinA, PointConfig.pts_window,
            inter_eq_left.mpr fun v hv ↦ ((hpts ω v).mp hv).elim (· ▸ hi₀) (· ▸ hmi₀)]
        have htr : (blockCVSplit (symPart k i₀) ((X ω).window A)).train = PointConfig.empty :=
          PointConfig.ext <| by
            rw [train_blockCVSplit, hwinA, PointConfig.pts_window, PointConfig.pts_empty,
              eq_empty_iff_forall_notMem]
            exact fun v ⟨hv, hnot⟩ ↦ ((hpts ω v).mp hv).elim (fun e ↦ hnot (e ▸ hi₀))
              (fun e ↦ hnot (e ▸ hmi₀))
        have hcard : (X ω).windowFinset (Metric.isBounded_Ico 0 1) = ({ω, symMate ω} : Finset ℝ) :=
          Finset.ext fun v ↦ by
            simp only [PointConfig.mem_windowFinset, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨hv, _⟩ ↦ (hpts ω v).mp hv,
              fun hv ↦ ⟨(hpts ω v).mpr hv, hmemA ((hpts ω v).mpr hv)⟩⟩
        rw [predictionError_def, hval, htr,
          configWindowSum_eq_sum_windowFinset (Metric.isBounded_Ico 0 1), hcard,
          Finset.sum_pair hmate_ne.symm]
        simp_rw [show ∀ x, h x (PointConfig.empty.erasePt x) = 1 from fun _ ↦ by
            simp [h, PointConfig.pts_empty],
          show ∀ u, h u PointConfig.empty * ξ k i₀ u PointConfig.empty =
            (symPart k i₀).indicator (fun _ ↦ (1 : ℝ)) u from fun _ ↦ by
            simp [h, PointConfig.pts_empty, ξ]]
        rw [setIntegral_indicator (measurableSet_symPart k i₀),
          inter_eq_self_of_subset_right (symPart_subset i₀), setIntegral_const, smul_eq_mul,
          mul_one]; ring
      · intro i _ hne_i
        have hni : ω ∉ symPart k i := fun hc ↦ (pairwise_disjoint_symPart k hne_i).le_bot ⟨hc, hi₀⟩
        have hmni : symMate ω ∉ symPart k i :=
          fun hc ↦ (pairwise_disjoint_symPart k hne_i).le_bot ⟨hc, hmi₀⟩
        have hval : (blockCVSplit (symPart k i) ((X ω).window A)).val = PointConfig.empty :=
          PointConfig.ext <| by
            rw [val_blockCVSplit, hwinA, PointConfig.pts_window, PointConfig.pts_empty,
              eq_empty_iff_forall_notMem]
            exact fun v ⟨hv, hnot⟩ ↦ ((hpts ω v).mp hv).elim (fun e ↦ hni (e ▸ hnot))
              (fun e ↦ hmni (e ▸ hnot))
        have htr : (blockCVSplit (symPart k i) ((X ω).window A)).train = X ω :=
          PointConfig.ext <| by rw [train_blockCVSplit, hwinA, PointConfig.pts_window,
            inter_eq_left.mpr fun v hv ↦ ((hpts ω v).mp hv).elim (· ▸ hni) (· ▸ hmni)]
        rw [predictionError_def, hval, htr, configWindowSum_empty_config, zero_sub, neg_eq_zero]
        exact setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ by simp [h, hXne.ne_empty]
      · exact fun hi0 ↦ absurd (Finset.mem_univ i₀) hi0
    rw [hSum, hInnov, sub_zero]
    linarith [(volume_real_symPart_le hk1 i₀).trans
      (div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity))]
  refine ⟨hP, measurable_symPair, fun k _ ↦ measurableSet_symPart k,
    fun k _ ↦ pairwise_disjoint_symPart k, fun k hk ↦ iUnion_symPart (by omega),
    fun k hk ↦ symPart_refine (by omega), symPart_tendsto_zero, hNull, hDiffuse, hNotGNZ, hComp,
    hLower, fun htm ↦ ?_⟩
  have h1 : ∀ k ≥ 2, P {ω | (1 / 2 : ℝ) ≤ dist ((∑ i : Fin k, predictionError volume (ξ k i) h A
      (blockCVSplit (symPart k i) ((X ω).window A)).val
      (blockCVSplit (symPart k i) ((X ω).window A)).train) -
      innovationError volume lam h A ((X ω).window A)) 0} = 1 := fun k hk ↦
    le_antisymm prob_le_one (hPA.symm.trans_le <| measure_mono fun ω hω ↦ by
      change (1 / 2 : ℝ) ≤ dist _ 0; rw [Real.dist_eq, sub_zero]
      exact (by linarith [hLower k hk ω hω] : (1 / 2 : ℝ) ≤ _).trans (le_abs_self _))
  exact one_ne_zero (tendsto_nhds_unique ((tendsto_const_nhds (x := (1 : ℝ≥0∞))).congr'
    ((eventually_ge_atTop 2).mono fun k hk ↦ (h1 k hk).symm))
    ((tendstoInMeasure_iff_dist.mp htm) (1 / 2 : ℝ) (by norm_num)))

/-- **Erratum 4c (Theorem 3 conditional-expectation sum inequality)**:
`E[(∑_i E[g_i | ℱ_i])^2] ≤ E[(∑_i g_i)^2]` fails in general (`0 < 1` on `Bool` with `ℱ₁ = ⊤`,
`ℱ₂ = ⊥`, `g₁ = -g₂`). -/
theorem erratum_thm3_condExp_sum_l2_counterexample :
    let P := boolHalfMeasure
    let g₁ : Bool → ℝ := fun b ↦ if b then 1 else -1
    let g₂ : Bool → ℝ := fun b ↦ -g₁ b
    IsProbabilityMeasure P ∧
    (inferInstance : MeasurableSpace Bool) ≤ (inferInstance : MeasurableSpace Bool) ∧
    (⊥ : MeasurableSpace Bool) ≤ (inferInstance : MeasurableSpace Bool) ∧
    ∫ b, (g₁ b + g₂ b) ^ 2 ∂P = 0 ∧
    ∫ b, (P[g₁ | (inferInstance : MeasurableSpace Bool)] b + P[g₂ | ⊥] b) ^ 2 ∂P = 1 := by
  intro P g₁ g₂
  have h1 : P[g₁ | (inferInstance : MeasurableSpace Bool)] = g₁ := condExp_of_stronglyMeasurable
    le_rfl Measurable.of_discrete.stronglyMeasurable Integrable.of_finite
  have hg2_int : ∫ b, g₂ b ∂P = 0 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp [P, boolHalfMeasure_def, bernoulliMeasure_real_apply_of_mem_of_notMem,
      bernoulliMeasure_real_apply_of_notMem_of_mem, g₂, g₁]; norm_num
  refine ⟨inferInstance, le_rfl, bot_le, by simp [g₂], ?_⟩
  rw [h1, show P[g₂ | ⊥] = fun _ ↦ 0 by rw [condExp_bot, hg2_int]]; simp only [add_zero]
  rw [show (fun b : Bool ↦ g₁ b ^ 2) = fun _ ↦ (1 : ℝ) from funext fun b ↦ by
      cases b <;> norm_num [g₁], integral_const, probReal_univ, smul_eq_mul, mul_one]

end Theorem3Counterexamples
end Papers.arxiv_2405_19523
