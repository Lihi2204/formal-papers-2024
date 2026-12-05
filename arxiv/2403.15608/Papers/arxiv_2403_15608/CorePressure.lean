module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Elizabeth Sattler,
"Hausdorff and box dimension bounds for subfractals induced by $S$-gap shifts",
arXiv:2403.15608 (v1), https://arxiv.org/abs/2403.15608v1.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2403_15608.Pressure

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Climenhaga--Thompson Language Bounds, Local Pressure Equality, and Series Characterization

This module completes Section 3 of Elizabeth Sattler, *"Hausdorff and box dimension bounds for
subfractals induced by $S$-gap shifts"*, `arXiv:2403.15608v1`:

1. **Climenhaga--Thompson language and core bounds**:
   two-sided exponential bounds `exists_nhds_sGapPressureSum_bounds` on
   $\sum_{\omega \in \mathcal{L}_n(X_S)} c_\omega^t$ near $h$, uniform bounds at $h$ and $H$
   (`exists_sGapPressureSum_pressureZero_bounds`,
   `exists_sGapPressureSum_upperPressureZero_bounds`), bounded-lag core lower bounds
   `exists_nhds_coreSum_lower_bound`, and local equality $Q = P$ and $\bar{Q} = \bar{P}$ near $h$
   and $H$ (`corePressure_eventuallyEq_sGapPressure`,
   `corePressure_cBar_eventuallyEq_nhds_lowerZero`,
   `corePressure_cBar_eventuallyEq_nhds_upperZero`).
2. **Series characterization of core and topological pressure zeros**:
   `summable_sGap_block_rpow`, `tsum_coreSum_ennreal_eq`,
   `corePressure_eq_zero_iff_tsum_eq_one`, `sGapPressure_eq_zero_iff_tsum_eq_one`,
   `tsum_sGapPressureZero_eq_one`, `corePressure_cBar_eq_zero_iff_tsum_eq_one`, and
   `tsum_upper_sGapPressureZero_eq_one`.

## Main declarations

* `Papers.arxiv_2403_15608.exists_lang_upper_bound_of_log_lt`,
  `Papers.arxiv_2403_15608.exists_nhds_sGapPressureSum_bounds`,
  `Papers.arxiv_2403_15608.exists_sGapPressureSum_pressureZero_bounds`,
  `Papers.arxiv_2403_15608.exists_sGapPressureSum_upperPressureZero_bounds`,
  `Papers.arxiv_2403_15608.exists_nhds_coreSum_lower_bound`,
  `Papers.arxiv_2403_15608.corePressure_eventuallyEq_sGapPressure`,
  `Papers.arxiv_2403_15608.corePressure_sGapPressureZero`,
  `Papers.arxiv_2403_15608.corePressure_cBar_eventuallyEq_nhds_lowerZero`,
  `Papers.arxiv_2403_15608.corePressure_cBar_eventuallyEq_nhds_upperZero`.
* `Papers.arxiv_2403_15608.summable_sGap_block_rpow`,
  `Papers.arxiv_2403_15608.tsum_coreSum_ennreal_eq`,
  `Papers.arxiv_2403_15608.corePressure_eq_zero_iff_tsum_eq_one`,
  `Papers.arxiv_2403_15608.sGapPressure_eq_zero_iff_tsum_eq_one`,
  `Papers.arxiv_2403_15608.tsum_sGapPressureZero_eq_one`,
  `Papers.arxiv_2403_15608.corePressure_cBar_eq_zero_iff_tsum_eq_one`,
  `Papers.arxiv_2403_15608.tsum_upper_sGapPressureZero_eq_one`.

## Source correspondence

* Section 3 (`arXiv:2403.15608v1`, lines 186--323): `\label{langboundlemma}`, Propositions
  3.7--3.8, and `\label{compprop}`
  (Propositions 3.9--3.10).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Function Set SymbolicDynamics.FullShift
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2403_15608

/-! ### 1. Climenhaga--Thompson language and core bounds and local equality $Q = P$ -/

section LanguageAndCoreBounds
private theorem summable_succ_mul_exp_neg {ε : ℝ} (hε : 0 < ε) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (Real.exp (-ε)) ^ m) := by
  have hr : ‖Real.exp (-ε)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
  refine ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
    (summable_pow_mul_geometric_of_norm_lt_one 0 hr)).congr fun m ↦ ?_
  push_cast; ring

private theorem prefix_suffix_sum_le_exp_of_log_rpow_le (S : Set ℕ) {c : Bool → ℝ}
    (hc : ∀ i, 0 < c i) {t P ε : ℝ}
    (hf : Real.log (c false ^ t) ≤ P - ε) (ht : Real.log (c true ^ t) ≤ P - ε) (i k : ℕ) :
    (∑ u ∈ sGapPrefixFinset S i, Dynamics.wordProd c u ^ t) ≤ Real.exp ((i : ℝ) * (P - ε)) ∧
      (∑ z ∈ sGapSuffixFinset S k, Dynamics.wordProd c z ^ t) ≤ Real.exp ((k : ℝ) * (P - ε)) := by
  have hc₀_le : c false ^ t ≤ Real.exp (P - ε) :=
    (Real.exp_log (Real.rpow_pos_of_pos (hc false) t)).symm.trans_le (Real.exp_le_exp.mpr hf)
  have hc₁_le : c true ^ t ≤ Real.exp (P - ε) :=
    (Real.exp_log (Real.rpow_pos_of_pos (hc true) t)).symm.trans_le (Real.exp_le_exp.mpr ht)
  refine ⟨?_, ?_⟩
  · cases i with
    | zero => simp
    | succ m =>
      calc
        ∑ u ∈ sGapPrefixFinset S (m + 1), Dynamics.wordProd c u ^ t
            ≤ ∑ u ∈ ({List.replicate m false ++ [true]} : Finset (List Bool)),
                Dynamics.wordProd c u ^ t :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (by simpa using sGapPrefixFinset_subset_singleton (S := S) (Nat.succ_pos m))
            fun u _ _ ↦ Real.rpow_nonneg (Dynamics.wordProd_nonneg (fun j ↦ (hc j).le) u) t
        _ = (c false ^ t) ^ m * c true ^ t := by
          rw [Finset.sum_singleton, wordProd_rpow (fun j ↦ (hc j).le),
            Dynamics.wordProd_append, wordProd_replicate, Dynamics.wordProd_singleton]
        _ ≤ Real.exp (P - ε) ^ m * Real.exp (P - ε) :=
          mul_le_mul (pow_le_pow_left₀ (Real.rpow_nonneg (hc false).le t) hc₀_le m) hc₁_le
            (Real.rpow_nonneg (hc true).le t) (pow_nonneg (Real.exp_pos _).le m)
        _ = Real.exp (((m + 1 : ℕ) : ℝ) * (P - ε)) := by rw [← pow_succ, ← Real.exp_nat_mul]
  · calc
      ∑ z ∈ sGapSuffixFinset S k, Dynamics.wordProd c z ^ t
          ≤ ∑ z ∈ ({List.replicate k false} : Finset (List Bool)), Dynamics.wordProd c z ^ t :=
        Finset.sum_le_sum_of_subset_of_nonneg (sGapSuffixFinset_subset_singleton S k)
          fun z _ _ ↦ Real.rpow_nonneg (Dynamics.wordProd_nonneg (fun j ↦ (hc j).le) z) t
      _ = (c false ^ t) ^ k := by
        rw [Finset.sum_singleton, wordProd_rpow (fun j ↦ (hc j).le), wordProd_replicate]
      _ ≤ Real.exp (P - ε) ^ k := pow_le_pow_left₀ (Real.rpow_nonneg (hc false).le t) hc₀_le k
      _ = Real.exp ((k : ℝ) * (P - ε)) := (Real.exp_nat_mul (P - ε) k).symm

private theorem pressureSum_sGap_le_decomp_core (S : Set ℕ) {c : Bool → ℝ}
    (hc : ∀ i, 0 < c i) {t P ε : ℝ}
    (hf : Real.log (c false ^ t) ≤ P - ε) (ht : Real.log (c true ^ t) ≤ P - ε) (n : ℕ) :
    pressureSum (sGapSubshift S) c n t ≤
      ∑ m ∈ Finset.range (n + 1),
        ((m + 1 : ℕ) : ℝ) * Real.exp ((m : ℝ) * (P - ε)) * coreSum S c (n - m) t := by
  rw [pressureSum_def, ← sGapLangFinset_def]
  refine (sum_sGapLangFinset_le_decomp (S := S) n (f := fun w ↦ Dynamics.wordProd c w ^ t)
    (fun w ↦ Real.rpow_nonneg (Dynamics.wordProd_nonneg (fun j ↦ (hc j).le) w) t)
    (fun u v ↦ by rw [Dynamics.wordProd_append,
      Real.mul_rpow (Dynamics.wordProd_nonneg (fun j ↦ (hc j).le) u)
        (Dynamics.wordProd_nonneg (fun j ↦ (hc j).le) v)])).trans
    (Finset.sum_le_sum fun m _ ↦ ?_)
  have hinner : ∀ i ∈ Finset.range (m + 1),
      (∑ u ∈ sGapPrefixFinset S i, Dynamics.wordProd c u ^ t) *
        (∑ v ∈ sGapCoreFinset S (n - m), Dynamics.wordProd c v ^ t) *
        (∑ z ∈ sGapSuffixFinset S (m - i), Dynamics.wordProd c z ^ t) ≤
      Real.exp ((m : ℝ) * (P - ε)) * coreSum S c (n - m) t := fun i hi ↦ by
    have him : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    obtain ⟨hpre, hsuf⟩ := prefix_suffix_sum_le_exp_of_log_rpow_le S hc hf ht i (m - i)
    rw [← coreSum_def]
    calc
      (∑ u ∈ sGapPrefixFinset S i, Dynamics.wordProd c u ^ t) * coreSum S c (n - m) t *
          (∑ z ∈ sGapSuffixFinset S (m - i), Dynamics.wordProd c z ^ t)
          = ((∑ u ∈ sGapPrefixFinset S i, Dynamics.wordProd c u ^ t) *
              (∑ z ∈ sGapSuffixFinset S (m - i), Dynamics.wordProd c z ^ t)) *
              coreSum S c (n - m) t := by ring
      _ ≤ (Real.exp ((i : ℝ) * (P - ε)) * Real.exp (((m - i : ℕ) : ℝ) * (P - ε))) *
            coreSum S c (n - m) t :=
        mul_le_mul_of_nonneg_right (mul_le_mul hpre hsuf (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (Dynamics.wordProd_nonneg (fun j ↦ (hc j).le) _) t)
            (Real.exp_pos _).le) (coreSum_nonneg S (fun j ↦ (hc j).le) (n - m) t)
      _ = Real.exp ((m : ℝ) * (P - ε)) * coreSum S c (n - m) t := by
        rw [← Real.exp_add, Nat.cast_sub him]; congr 2; ring
  calc
    ∑ i ∈ Finset.range (m + 1),
        (∑ u ∈ sGapPrefixFinset S i, Dynamics.wordProd c u ^ t) *
          (∑ v ∈ sGapCoreFinset S (n - m), Dynamics.wordProd c v ^ t) *
          (∑ z ∈ sGapSuffixFinset S (m - i), Dynamics.wordProd c z ^ t)
        ≤ ∑ _i ∈ Finset.range (m + 1),
            Real.exp ((m : ℝ) * (P - ε)) * coreSum S c (n - m) t := Finset.sum_le_sum hinner
    _ = ((m + 1 : ℕ) : ℝ) * Real.exp ((m : ℝ) * (P - ε)) * coreSum S c (n - m) t := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

private theorem pressureSum_sGap_le_of_gap {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) {ε : ℝ} (hε : 0 < ε) {t : ℝ}
    (hf : Real.log (c false ^ t) ≤ sGapPressure S c t - ε)
    (ht : Real.log (c true ^ t) ≤ sGapPressure S c t - ε) (n : ℕ) :
    pressureSum (sGapSubshift S) c n t ≤
      (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * (Real.exp (-ε)) ^ m) *
        Real.exp ((n : ℝ) * sGapPressure S c t) := by
  let P : ℝ := sGapPressure S c t
  calc
    pressureSum (sGapSubshift S) c n t
        ≤ ∑ m ∈ Finset.range (n + 1),
            ((m + 1 : ℕ) : ℝ) * Real.exp ((m : ℝ) * (P - ε)) * coreSum S c (n - m) t :=
      pressureSum_sGap_le_decomp_core S hc hf ht n
    _ ≤ ∑ m ∈ Finset.range (n + 1),
          (((m + 1 : ℕ) : ℝ) * (Real.exp (-ε)) ^ m) * Real.exp ((n : ℝ) * P) := by
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
      calc
        ((m + 1 : ℕ) : ℝ) * Real.exp ((m : ℝ) * (P - ε)) * coreSum S c (n - m) t
            ≤ ((m + 1 : ℕ) : ℝ) * Real.exp ((m : ℝ) * (P - ε)) *
                Real.exp (((n - m : ℕ) : ℝ) * P) :=
          mul_le_mul_of_nonneg_left
            (coreSum_le_exp_mul_sGapPressure hS hc (n - m) t) (by positivity)
        _ = (((m + 1 : ℕ) : ℝ) * (Real.exp (-ε)) ^ m) * Real.exp ((n : ℝ) * P) := by
          rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul (-ε) m, mul_assoc, ← Real.exp_add,
            Nat.cast_sub hmn]; congr 2; ring
    _ = (∑ m ∈ Finset.range (n + 1), ((m + 1 : ℕ) : ℝ) * (Real.exp (-ε)) ^ m) *
          Real.exp ((n : ℝ) * P) := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * (Real.exp (-ε)) ^ m) * Real.exp ((n : ℝ) * P) :=
      mul_le_mul_of_nonneg_right ((summable_succ_mul_exp_neg hε).sum_le_tsum
        (Finset.range (n + 1)) fun m _ ↦ by positivity) (Real.exp_pos _).le

/-- Pointwise language upper bound whenever `Real.log (c i ^ t) < sGapPressure S c t` for both
symbols `i`. -/
theorem exists_lang_upper_bound_of_log_lt {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) {t : ℝ}
    (hf : Real.log (c false ^ t) < sGapPressure S c t)
    (ht : Real.log (c true ^ t) < sGapPressure S c t) :
    ∃ K₁ : ℝ, 1 ≤ K₁ ∧ ∀ n : ℕ,
      pressureSum (sGapSubshift S) c n t ≤ K₁ * Real.exp ((n : ℝ) * sGapPressure S c t) := by
  let ε : ℝ := sGapPressure S c t - max (Real.log (c false ^ t)) (Real.log (c true ^ t))
  have hε : 0 < ε := sub_pos.mpr (max_lt hf ht)
  refine ⟨∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * (Real.exp (-ε)) ^ m, ?_, fun n ↦ ?_⟩
  · simpa using (summable_succ_mul_exp_neg hε).sum_le_tsum ({0} : Finset ℕ) fun m _ ↦ by positivity
  · exact pressureSum_sGap_le_of_gap hS hc hε
      (by dsimp [ε]; linarith [le_max_left (Real.log (c false ^ t)) (Real.log (c true ^ t))])
      (by dsimp [ε]; linarith [le_max_right (Real.log (c false ^ t)) (Real.log (c true ^ t))]) n

private theorem exists_nhds_gap_of_log_lt {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) {t₀ : ℝ}
    (hf : Real.log (c false ^ t₀) < sGapPressure S c t₀)
    (ht : Real.log (c true ^ t₀) < sGapPressure S c t₀) :
    ∃ U ∈ 𝓝 t₀, ∃ ε > 0, ∀ t ∈ U,
      Real.log (c false ^ t) ≤ sGapPressure S c t - ε ∧
        Real.log (c true ^ t) ≤ sGapPressure S c t - ε := by
  let g : ℝ → ℝ := fun t ↦
    sGapPressure S c t - max (t * Real.log (c false)) (t * Real.log (c true))
  have hg_cont : Continuous g :=
    (continuous_subshiftPressure (sGapSubshift_nonempty hS) hc₀ hc₁).sub
      ((continuous_id.mul continuous_const).max (continuous_id.mul continuous_const))
  have hg₀ : 0 < g t₀ := by
    dsimp [g]; rw [← Real.log_rpow (hc₀ false), ← Real.log_rpow (hc₀ true)]
    exact sub_pos.mpr (max_lt hf ht)
  let ε : ℝ := g t₀ / 2
  refine ⟨g ⁻¹' Ioi ε, hg_cont.continuousAt.preimage_mem_nhds
    (Ioi_mem_nhds (by dsimp [ε]; linarith)), ε, half_pos hg₀, fun t htU ↦ ?_⟩
  have hgt : ε < g t := htU
  dsimp [g] at hgt; rw [Real.log_rpow (hc₀ false), Real.log_rpow (hc₀ true)]
  exact ⟨by linarith [le_max_left (t * Real.log (c false)) (t * Real.log (c true))],
    by linarith [le_max_right (t * Real.log (c false)) (t * Real.log (c true))]⟩

private theorem sGapPressure_log_lt_at_zero {S : Set ℕ} (hS : S.Nonempty) (hnt : S.Nontrivial)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    Real.log (c false ^ sGapPressureZero S c) < sGapPressure S c (sGapPressureZero S c) ∧
      Real.log (c true ^ sGapPressureZero S c) < sGapPressure S c (sGapPressureZero S c) := by
  have hh_pos := (sGapPressureZero_pos_iff_nontrivial hS hc₀ hc₁).mpr hnt
  have hP0 := sGapPressure_sGapPressureZero hS hc₀ hc₁
  refine ⟨?_, ?_⟩
  · rw [hP0, Real.log_rpow (hc₀ false)]
    exact mul_neg_of_pos_of_neg hh_pos (Real.log_neg (hc₀ false) (hc₁ false))
  · rw [hP0, Real.log_rpow (hc₀ true)]
    exact mul_neg_of_pos_of_neg hh_pos (Real.log_neg (hc₀ true) (hc₁ true))

private theorem exists_nhds_sGapPressureSum_bounds_singleton (s₀ : ℕ)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    ∃ U ∈ 𝓝 (sGapPressureZero {s₀} c), ∃ K₁ > 0, ∀ t ∈ U, ∀ n : ℕ,
      Real.exp ((n : ℝ) * sGapPressure {s₀} c t) ≤ pressureSum (sGapSubshift {s₀}) c n t ∧
        pressureSum (sGapSubshift {s₀}) c n t ≤
          K₁ * Real.exp ((n : ℝ) * sGapPressure {s₀} c t) := by
  let L : ℕ := s₀ + 1
  let cMin : ℝ := min (c false) (c true)
  have hcMin_pos : 0 < cMin := lt_min (hc₀ false) (hc₀ true)
  have hcMin_lt : cMin < 1 := (min_le_left _ _).trans_lt (hc₁ false)
  have hbase_pos : 0 < c false ^ s₀ * c true := mul_pos (pow_pos (hc₀ false) s₀) (hc₀ true)
  let A : ℝ := |Real.log (c false ^ s₀ * c true)|
  let K₁ : ℝ := (L : ℝ) ^ 2 * (cMin⁻¹) ^ s₀ * Real.exp A
  have hU : Ioo (-1 : ℝ) 1 ∈ 𝓝 (sGapPressureZero {s₀} c) := by
    rw [sGapPressureZero_singleton s₀ hc₀ hc₁]; exact Ioo_mem_nhds (by norm_num) (by norm_num)
  refine ⟨Ioo (-1 : ℝ) 1, hU, K₁, by positivity, fun t htU n ↦
    ⟨exp_mul_subshiftPressure_le_pressureSum
      (sGapSubshift_nonempty (singleton_nonempty s₀)) hc₀ n t, ?_⟩⟩
  let q : ℕ := n / L; let r : ℕ := n % L
  have hdiv : q * L + r = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n L
  have hr_le : r ≤ s₀ := Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos s₀))
  have hsubm : pressureSum (sGapSubshift {s₀}) c n t ≤
      pressureSum (sGapSubshift {s₀}) c (q * L) t * pressureSum (sGapSubshift {s₀}) c r t := by
    rw [← hdiv]
    exact pressureSum_add_le_mul (sGapSubshift {s₀}) (fun i ↦ (hc₀ i).le) (q * L) r t
  have hq_bound : pressureSum (sGapSubshift {s₀}) c (q * L) t ≤
      (L : ℝ) * Real.exp (((q * L : ℕ) : ℝ) * sGapPressure {s₀} c t) := by
    rw [pressureSum_def, ← sGapLangFinset_def]
    have hconst : ∀ w ∈ sGapLangFinset {s₀} (q * L),
        Dynamics.wordProd c w ^ t =
          Real.exp (((q * L : ℕ) : ℝ) * sGapPressure {s₀} c t) := fun w hw ↦ by
      rw [wordProd_eq_of_mem_sGapLangFinset_singleton hw c,
        Real.rpow_def_of_pos (pow_pos hbase_pos q), Real.log_pow, sGapPressure_singleton s₀ hc₀ t]
      congr 1; have hL_ne : ((s₀ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have : ((q * L : ℕ) : ℝ) = (q : ℝ) * ((s₀ + 1 : ℕ) : ℝ) := by simp [L]
      rw [this]; field_simp [hL_ne]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_sGapLangFinset_singleton_le s₀ (q * L)) (Real.exp_pos _).le
  have hr_bound : pressureSum (sGapSubshift {s₀}) c r t ≤ (L : ℝ) * (cMin⁻¹) ^ s₀ := by
    rw [pressureSum_def, ← sGapLangFinset_def]
    have hterm : ∀ w ∈ sGapLangFinset {s₀} r, Dynamics.wordProd c w ^ t ≤ (cMin⁻¹) ^ s₀ :=
      fun w hw ↦ by
        have hw_pos := Dynamics.wordProd_pos hc₀ w
        have hw_le1 : Dynamics.wordProd c w ≤ 1 :=
          (wordProd_le_max_pow (fun i ↦ (hc₀ i).le) w).trans <|
            pow_le_one₀ (le_trans (hc₀ false).le (le_max_left _ _))
              (max_lt (hc₁ false) (hc₁ true)).le
        have hw_ge : cMin ^ s₀ ≤ Dynamics.wordProd c w :=
          (pow_le_pow_of_le_one hcMin_pos.le hcMin_lt.le hr_le).trans
            (by rw [← (mem_sGapLangFinset_iff.mp hw).1]
                exact min_pow_le_wordProd (fun i ↦ (hc₀ i).le) w)
        calc
          Dynamics.wordProd c w ^ t ≤ Dynamics.wordProd c w ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hw_pos hw_le1 htU.1.le
          _ = (Dynamics.wordProd c w)⁻¹ := Real.rpow_neg_one _
          _ ≤ (cMin ^ s₀)⁻¹ := inv_anti₀ (pow_pos hcMin_pos s₀) hw_ge
          _ = (cMin⁻¹) ^ s₀ := (inv_pow cMin s₀).symm
    calc
      ∑ w ∈ sGapLangFinset {s₀} r, Dynamics.wordProd c w ^ t
          ≤ ∑ _w ∈ sGapLangFinset {s₀} r, (cMin⁻¹) ^ s₀ := Finset.sum_le_sum hterm
      _ = ((sGapLangFinset {s₀} r).card : ℝ) * (cMin⁻¹) ^ s₀ := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * (cMin⁻¹) ^ s₀ := mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_sGapLangFinset_singleton_le s₀ r) (by positivity)
  have hexp_rem : Real.exp (((q * L : ℕ) : ℝ) * sGapPressure {s₀} c t) ≤
      Real.exp A * Real.exp ((n : ℝ) * sGapPressure {s₀} c t) := by
    have hsub_eq : ((q * L : ℕ) : ℝ) * sGapPressure {s₀} c t =
        -(r : ℝ) * sGapPressure {s₀} c t + (n : ℝ) * sGapPressure {s₀} c t := by
      have hn_eq : (n : ℝ) = ((q * L : ℕ) : ℝ) + (r : ℝ) := by exact_mod_cast hdiv.symm
      rw [hn_eq]; ring
    rw [hsub_eq, Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    rw [sGapPressure_singleton s₀ hc₀ t]
    have hr_div : (r : ℝ) / ((s₀ + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast le_trans hr_le (Nat.le_succ s₀))
    calc
      -(r : ℝ) * (t * Real.log (c false ^ s₀ * c true) / ((s₀ + 1 : ℕ) : ℝ))
          ≤ |-(r : ℝ) * (t * Real.log (c false ^ s₀ * c true) / ((s₀ + 1 : ℕ) : ℝ))| :=
        le_abs_self _
      _ = ((r : ℝ) / ((s₀ + 1 : ℕ) : ℝ)) * |t| * A := by
        rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg r), abs_div, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < ((s₀ + 1 : ℕ) : ℝ))]; ring
      _ ≤ 1 * 1 * A := mul_le_mul_of_nonneg_right
          (mul_le_mul hr_div (abs_le.mpr ⟨htU.1.le, htU.2.le⟩) (abs_nonneg t) zero_le_one)
          (abs_nonneg _)
      _ = A := by ring
  calc
    pressureSum (sGapSubshift {s₀}) c n t
        ≤ ((L : ℝ) * Real.exp (((q * L : ℕ) : ℝ) * sGapPressure {s₀} c t)) *
            ((L : ℝ) * (cMin⁻¹) ^ s₀) :=
      hsubm.trans (mul_le_mul hq_bound hr_bound
        (pressureSum_nonneg _ (fun i ↦ (hc₀ i).le) r t) (by positivity))
    _ = (L : ℝ) ^ 2 * (cMin⁻¹) ^ s₀ * Real.exp (((q * L : ℕ) : ℝ) * sGapPressure {s₀} c t) := by
      ring
    _ ≤ (L : ℝ) ^ 2 * (cMin⁻¹) ^ s₀ *
          (Real.exp A * Real.exp ((n : ℝ) * sGapPressure {s₀} c t)) :=
      mul_le_mul_of_nonneg_left hexp_rem (by positivity)
    _ = K₁ * Real.exp ((n : ℝ) * sGapPressure {s₀} c t) := by dsimp [K₁]; ring

/-- **Two-sided exponential bounds on level-$n$ $S$-gap pressure sums near $h$**: for any nonempty
gap set `S` and contraction weights `0 < c i < 1`, there exist a neighborhood `U` of
`sGapPressureZero S c` and a constant `K₁ > 0` such that
`Real.exp (n * sGapPressure S c t) ≤ pressureSum (sGapSubshift S) c n t` and
`pressureSum (sGapSubshift S) c n t ≤ K₁ * Real.exp (n * sGapPressure S c t)`
for all `t ∈ U` and `n : ℕ`. -/
theorem exists_nhds_sGapPressureSum_bounds {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    ∃ U ∈ 𝓝 (sGapPressureZero S c), ∃ K₁ > 0, ∀ t ∈ U, ∀ n : ℕ,
      Real.exp ((n : ℝ) * sGapPressure S c t) ≤ pressureSum (sGapSubshift S) c n t ∧
        pressureSum (sGapSubshift S) c n t ≤ K₁ * Real.exp ((n : ℝ) * sGapPressure S c t) := by
  by_cases hnt : S.Nontrivial
  · obtain ⟨hf, ht⟩ := sGapPressure_log_lt_at_zero hS hnt hc₀ hc₁
    obtain ⟨U, hU, ε, hε, hgap⟩ := exists_nhds_gap_of_log_lt hS hc₀ hc₁ hf ht
    let K₁ : ℝ := ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * (Real.exp (-ε)) ^ m
    have hK₁ : 1 ≤ K₁ := by
      simpa [K₁] using (summable_succ_mul_exp_neg hε).sum_le_tsum ({0} : Finset ℕ)
        fun m _ ↦ by positivity
    refine ⟨U, hU, K₁, by linarith, fun t htU n ↦
      ⟨exp_mul_subshiftPressure_le_pressureSum (sGapSubshift_nonempty hS) hc₀ n t,
        pressureSum_sGap_le_of_gap hS hc₀ hε (hgap t htU).1 (hgap t htU).2 n⟩⟩
  · rcases hS with ⟨s₀, hs₀⟩
    have hsing : S = {s₀} := Subset.antisymm
      (fun s hs ↦ mem_singleton_iff.mpr ((not_nontrivial_iff.mp hnt) hs hs₀))
      (singleton_subset_iff.mpr hs₀)
    subst hsing; exact exists_nhds_sGapPressureSum_bounds_singleton s₀ hc₀ hc₁

/-- **Uniform bounds on level-$n$ pressure sums at the lower pressure zero $h$**: there exists
`K₂ ≥ 1` such that `1 ≤ pressureSum (sGapSubshift S) c n (sGapPressureZero S c) ≤ K₂` for all
`n : ℕ`. -/
theorem exists_sGapPressureSum_pressureZero_bounds {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    ∃ K₂ : ℝ, 1 ≤ K₂ ∧ ∀ n : ℕ,
      1 ≤ pressureSum (sGapSubshift S) c n (sGapPressureZero S c) ∧
        pressureSum (sGapSubshift S) c n (sGapPressureZero S c) ≤ K₂ := by
  obtain ⟨U, hU, K₁, _, hbounds⟩ := exists_nhds_sGapPressureSum_bounds hS hc₀ hc₁
  have h0 := hbounds (sGapPressureZero S c) (mem_of_mem_nhds hU)
  have hP0 := sGapPressure_sGapPressureZero hS hc₀ hc₁
  refine ⟨max 1 K₁, le_max_left 1 K₁, fun n ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := h0 n; rw [hP0, mul_zero, Real.exp_zero] at hlo hhi
  exact ⟨hlo, (hhi.trans_eq (mul_one K₁)).trans (le_max_right 1 K₁)⟩

/-- **Uniform bounds on level-$n$ upper pressure sums at $H$**: when `0 < c i ≤ cBar i < 1`, there
exists `L₂ ≥ 1` such that
`1 ≤ pressureSum (sGapSubshift S) cBar n (sGapPressureZero S cBar) ≤ L₂` for all `n : ℕ`. -/
theorem exists_sGapPressureSum_upperPressureZero_bounds {S : Set ℕ} (hS : S.Nonempty)
    {c cBar : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hle : ∀ i, c i ≤ cBar i)
    (hcBar₁ : ∀ i, cBar i < 1) :
    ∃ L₂ : ℝ, 1 ≤ L₂ ∧ ∀ n : ℕ,
      1 ≤ pressureSum (sGapSubshift S) cBar n (sGapPressureZero S cBar) ∧
        pressureSum (sGapSubshift S) cBar n (sGapPressureZero S cBar) ≤ L₂ :=
  exists_sGapPressureSum_pressureZero_bounds hS (fun i ↦ (hc₀ i).trans_le (hle i)) hcBar₁

private theorem exists_coreSum_lower_bound_of_gap {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₃ > 0, ∃ N : ℕ, 1 ≤ N ∧
      ∀ t : ℝ,
        Real.log (c false ^ t) ≤ sGapPressure S c t - ε →
        Real.log (c true ^ t) ≤ sGapPressure S c t - ε →
        ∀ n : ℕ, ∃ l : ℕ,
          (n : ℤ) - (N : ℤ) ≤ (l : ℤ) ∧ n - N ≤ l ∧ l ≤ n ∧
            K₃ * Real.exp ((l : ℝ) * sGapPressure S c t) ≤ coreSum S c l t := by
  let f : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ) * (Real.exp (-ε)) ^ m
  have hf_sum := summable_succ_mul_exp_neg hε
  have hf_nn : ∀ m, 0 ≤ f m := fun m ↦ by dsimp [f]; positivity
  let M : ℝ := ∑' m : ℕ, f m
  have hM_pos : 0 < M := zero_lt_one.trans_le <| by
    simpa [M, f] using hf_sum.sum_le_tsum ({0} : Finset ℕ) fun m _ ↦ hf_nn m
  have hev := hf_sum.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds (a := M - 1 / 2) (by linarith))
  rw [eventually_atTop] at hev; obtain ⟨N₀, hN₀⟩ := hev
  let N : ℕ := N₀ + 1; have hN1 : 1 ≤ N := Nat.succ_pos N₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_tail : M - ∑ m ∈ Finset.range N, f m < 1 / 2 := by
    have := hN₀ N (Nat.le_succ N₀); linarith
  let K₃ : ℝ := 1 / (2 * M * (N : ℝ))
  refine ⟨K₃, by positivity, N, hN1, fun t hf_gap ht_gap n ↦ ?_⟩
  let P : ℝ := sGapPressure S c t
  let a : ℕ → ℝ := fun j ↦ Real.exp (-(j : ℝ) * P) * coreSum S c j t
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦
    mul_nonneg (Real.exp_pos _).le (coreSum_nonneg S (fun i ↦ (hc i).le) j t)
  have ha_le1 : ∀ j, a j ≤ 1 := fun j ↦ by
    calc
      a j ≤ Real.exp (-(j : ℝ) * P) * Real.exp ((j : ℝ) * P) :=
        mul_le_mul_of_nonneg_left (coreSum_le_exp_mul_sGapPressure hS hc j t) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have h1_le : 1 ≤ ∑ m ∈ Finset.range (n + 1), f m * a (n - m) := by
    have hlo : Real.exp ((n : ℝ) * P) ≤ pressureSum (sGapSubshift S) c n t :=
      exp_mul_subshiftPressure_le_pressureSum (sGapSubshift_nonempty hS) hc n t
    have hmul := mul_le_mul_of_nonneg_left
      (hlo.trans (pressureSum_sGap_le_decomp_core S hc hf_gap ht_gap n))
      (Real.exp_pos (-(n : ℝ) * P)).le
    have h1 : Real.exp (-(n : ℝ) * P) * Real.exp ((n : ℝ) * P) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    rw [h1, Finset.mul_sum] at hmul
    refine hmul.trans_eq (Finset.sum_congr rfl fun m hm ↦ ?_)
    have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    dsimp [f, a, P]
    have hexp_eq : Real.exp (-(n : ℝ) * sGapPressure S c t) *
        Real.exp ((m : ℝ) * (sGapPressure S c t - ε)) =
        (Real.exp (-ε)) ^ m * Real.exp (-((n - m : ℕ) : ℝ) * sGapPressure S c t) := by
      rw [← Real.exp_add, ← Real.exp_nat_mul (-ε) m, ← Real.exp_add, Nat.cast_sub hmn]
      congr 1; ring
    calc
      Real.exp (-(n : ℝ) * sGapPressure S c t) *
          (((m + 1 : ℕ) : ℝ) * Real.exp ((m : ℝ) * (sGapPressure S c t - ε)) *
            coreSum S c (n - m) t)
          = ((m + 1 : ℕ) : ℝ) * (Real.exp (-(n : ℝ) * sGapPressure S c t) *
              Real.exp ((m : ℝ) * (sGapPressure S c t - ε))) * coreSum S c (n - m) t := by ring
      _ = ((m + 1 : ℕ) : ℝ) * (Real.exp (-ε)) ^ m *
            (Real.exp (-((n - m : ℕ) : ℝ) * sGapPressure S c t) * coreSum S c (n - m) t) := by
          rw [hexp_eq]; ring
  let B : ℕ := min (n + 1) N
  have hpart : Finset.range (n + 1) = Finset.range B ∪ Finset.Ico N (n + 1) := by
    ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, B, lt_min_iff]; omega
  have hdisj : Disjoint (Finset.range B) (Finset.Ico N (n + 1)) :=
    Finset.disjoint_left.mpr fun m h₁ h₂ ↦
      by have := (lt_min_iff.mp (Finset.mem_range.mp h₁)).2; have := (Finset.mem_Ico.mp h₂).1; omega
  have htail_le : ∑ m ∈ Finset.Ico N (n + 1), f m * a (n - m) ≤ 1 / 2 := by
    have hunion_le : ∑ m ∈ Finset.range N, f m + ∑ m ∈ Finset.Ico N (n + 1), f m ≤ M := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun m h₁ h₂ ↦
        not_le_of_gt (Finset.mem_range.mp h₁) (Finset.mem_Ico.mp h₂).1)]
      exact hf_sum.sum_le_tsum _ fun m _ ↦ hf_nn m
    linarith [Finset.sum_le_sum (s := Finset.Ico N (n + 1))
      fun m _ ↦ mul_le_of_le_one_right (hf_nn m) (ha_le1 (n - m))]
  have hhead_ge : 1 / 2 ≤ ∑ m ∈ Finset.range B, M * a (n - m) := by
    rw [hpart, Finset.sum_union hdisj] at h1_le
    have hhead_le : ∑ m ∈ Finset.range B, f m * a (n - m) ≤ ∑ m ∈ Finset.range B, M * a (n - m) :=
      Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
        (by simpa [M] using hf_sum.sum_le_tsum ({m} : Finset ℕ) fun k _ ↦ hf_nn k) (ha_nn _)
    linarith
  have hex_m : ∃ m ∈ Finset.range B, K₃ ≤ a (n - m) := by
    by_contra! hall
    have hstrict := Finset.sum_lt_sum_of_nonempty
      (Finset.nonempty_range_iff.mpr (lt_min (Nat.succ_pos n) hN1).ne')
      fun m hm ↦ mul_lt_mul_of_pos_left (hall m hm) hM_pos
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hstrict
    have hB_le : (B : ℝ) ≤ (N : ℝ) := by exact_mod_cast min_le_right (n + 1) N
    have hprod_le : (B : ℝ) * (M * K₃) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right hB_le (by positivity)).trans_eq
        (by dsimp [K₃]; field_simp [hM_pos.ne', hN_pos.ne'])
    linarith
  obtain ⟨m, hmB, hm_ge⟩ := hex_m
  have hm_lt : m < n + 1 ∧ m < N := lt_min_iff.mp (Finset.mem_range.mp hmB)
  refine ⟨n - m, by omega, by omega, Nat.sub_le n m, ?_⟩
  have hmul := mul_le_mul_of_nonneg_right hm_ge (Real.exp_pos (((n - m : ℕ) : ℝ) * P)).le
  refine hmul.trans_eq ?_; dsimp [a, P]
  calc
    Real.exp (-((n - m : ℕ) : ℝ) * sGapPressure S c t) * coreSum S c (n - m) t *
        Real.exp (((n - m : ℕ) : ℝ) * sGapPressure S c t)
        = coreSum S c (n - m) t * (Real.exp (-((n - m : ℕ) : ℝ) * sGapPressure S c t) *
            Real.exp (((n - m : ℕ) : ℝ) * sGapPressure S c t)) := by ring
    _ = coreSum S c (n - m) t := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

/-- **Bounded-lag exponential lower bound on core sums near $h$**: for any nonempty gap set `S` and
contraction weights `0 < c i < 1`, there exist a neighborhood `U` of `sGapPressureZero S c`, a
constant `K₃ > 0`, and `N ≥ 1` such that for every `t ∈ U` and `n : ℕ`, some `l : ℕ` with
`(n : ℤ) - (N : ℤ) ≤ (l : ℤ)` (`n - N ≤ l ≤ n`) satisfies
`K₃ * Real.exp (l * sGapPressure S c t) ≤ coreSum S c l t`. -/
theorem exists_nhds_coreSum_lower_bound {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    ∃ U ∈ 𝓝 (sGapPressureZero S c), ∃ K₃ > 0, ∃ N : ℕ, 1 ≤ N ∧
      ∀ t ∈ U, ∀ n : ℕ, ∃ l : ℕ,
        (n : ℤ) - (N : ℤ) ≤ (l : ℤ) ∧ n - N ≤ l ∧ l ≤ n ∧
          K₃ * Real.exp ((l : ℝ) * sGapPressure S c t) ≤ coreSum S c l t := by
  by_cases hnt : S.Nontrivial
  · obtain ⟨hf, ht⟩ := sGapPressure_log_lt_at_zero hS hnt hc₀ hc₁
    obtain ⟨U, hU, ε, hε, hgap⟩ := exists_nhds_gap_of_log_lt hS hc₀ hc₁ hf ht
    obtain ⟨K₃, hK₃, N, hN1, hcore⟩ := exists_coreSum_lower_bound_of_gap hS hc₀ hε
    exact ⟨U, hU, K₃, hK₃, N, hN1, fun t htU n ↦ hcore t (hgap t htU).1 (hgap t htU).2 n⟩
  · rcases hS with ⟨s₀, hs₀⟩
    have hsing : S = {s₀} := Subset.antisymm
      (fun s hs ↦ mem_singleton_iff.mpr ((not_nontrivial_iff.mp hnt) hs hs₀))
      (singleton_subset_iff.mpr hs₀)
    subst hsing; let N : ℕ := s₀ + 1
    have hbase_pos : 0 < c false ^ s₀ * c true := mul_pos (pow_pos (hc₀ false) s₀) (hc₀ true)
    refine ⟨Set.univ, univ_mem, 1, zero_lt_one, N, Nat.succ_pos s₀, fun t _ n ↦ ?_⟩
    let q : ℕ := n / N; let l : ℕ := q * N
    have hdiv : l + n % N = n := by dsimp [l, q]; rw [Nat.mul_comm]; exact Nat.div_add_mod n N
    have hmod : n % N < N := Nat.mod_lt n (Nat.succ_pos s₀)
    refine ⟨l, by omega, by omega, by omega, ?_⟩; rw [one_mul]
    have hval : Real.exp ((l : ℝ) * sGapPressure {s₀} c t) =
        Dynamics.wordProd c (sGapCoreWord (List.replicate q s₀)) ^ t := by
      rw [wordProd_sGapCoreWord_replicate, Real.rpow_def_of_pos (pow_pos hbase_pos q),
        Real.log_pow, sGapPressure_singleton s₀ hc₀ t]
      congr 1; have hN_ne : ((s₀ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hl_eq : (l : ℝ) = (q : ℝ) * ((s₀ + 1 : ℕ) : ℝ) := by simp [l, N]
      rw [hl_eq]; field_simp [hN_ne]
    rw [hval, coreSum_def]
    exact Finset.single_le_sum
      (fun ω _ ↦ Real.rpow_nonneg (Dynamics.wordProd_nonneg (fun i ↦ (hc₀ i).le) ω) t)
      (sGapCoreWord_replicate_mem_sGapCoreFinset (mem_singleton s₀) q)

private theorem corePressure_eq_sGapPressure_of_lag_lower_bound {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) {t K₃ : ℝ} (hK₃ : 0 < K₃) {N : ℕ}
    (hlag : ∀ n : ℕ, ∃ l : ℕ, n - N ≤ l ∧ l ≤ n ∧
      K₃ * Real.exp ((l : ℝ) * sGapPressure S c t) ≤ coreSum S c l t) :
    corePressure S c t = sGapPressure S c t := by
  apply le_antisymm (corePressure_le_sGapPressure hS hc t)
  suffices h : ∀ δ > 0, sGapPressure S c t - δ ≤ corePressure S c t from
    le_of_forall_pos_lt_add fun δ hδ ↦ by linarith [h (δ / 2) (half_pos hδ)]
  intro δ hδ; obtain ⟨M₀, hM₀⟩ := exists_nat_gt (|Real.log K₃| / δ)
  have hfreq : ∃ᶠ l : ℕ in atTop, (((sGapPressure S c t - δ : ℝ)) : EReal) ≤
      (if coreSum S c l t ≤ 0 then (⊥ : EReal)
        else ((Real.log (coreSum S c l t) / (l : ℝ) : ℝ) : EReal)) := by
    rw [frequently_atTop]; intro A; let B : ℕ := max A (M₀ + 1)
    obtain ⟨l, hl_ge, _, hl_core⟩ := hlag (B + N)
    have hlB : B ≤ l := by omega
    have hl1 : 1 ≤ l := le_trans (le_trans (Nat.succ_pos M₀) (le_max_right A (M₀ + 1))) hlB
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl1
    refine ⟨l, le_trans (le_max_left A (M₀ + 1)) hlB, ?_⟩
    rw [ite_eq_right (not_le_of_gt ((mul_pos hK₃ (Real.exp_pos _)).trans_le hl_core))]
    refine EReal.coe_le_coe_iff.mpr ?_
    have hlog : Real.log K₃ + (l : ℝ) * sGapPressure S c t ≤ Real.log (coreSum S c l t) := by
      have := Real.log_le_log (mul_pos hK₃ (Real.exp_pos _)) hl_core
      rwa [Real.log_mul hK₃.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    have hdiv : Real.log K₃ / (l : ℝ) + sGapPressure S c t ≤
        Real.log (coreSum S c l t) / (l : ℝ) := by
      have := div_le_div_of_nonneg_right hlog hl_pos.le
      rwa [add_div, mul_div_cancel_left₀ _ hl_pos.ne'] at this
    have hl_gt : |Real.log K₃| / δ < (l : ℝ) :=
      hM₀.trans_le (by exact_mod_cast (Nat.le_succ M₀).trans ((le_max_right A (M₀ + 1)).trans hlB))
    have habs_div : |Real.log K₃| / (l : ℝ) < δ := by
      rw [div_lt_iff₀ hl_pos]; have := (div_lt_iff₀ hδ).mp hl_gt; linarith
    have hneg_δ : -δ ≤ Real.log K₃ / (l : ℝ) := by
      have h1 : -(|Real.log K₃| / (l : ℝ)) ≤ Real.log K₃ / (l : ℝ) := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le _) hl_pos.le
      linarith
    linarith
  have hle_er : (((sGapPressure S c t - δ : ℝ)) : EReal) ≤ corePressureEReal S c t := by
    rw [corePressureEReal_def]; refine le_limsup_of_le (by isBoundedDefault) fun b hb ↦ ?_
    obtain ⟨l, hl₁, hl₂⟩ := (hfreq.and_eventually hb).exists; exact hl₁.trans hl₂
  rwa [← coe_corePressure hS hc t, EReal.coe_le_coe_iff] at hle_er

/-- **Local equality of core pressure and topological pressure near $h$**: for a nonempty gap set
`S` and contraction weights `0 < c i < 1`, `corePressure S c` agrees with `sGapPressure S c` on a
neighborhood of `sGapPressureZero S c`. -/
theorem corePressure_eventuallyEq_sGapPressure {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    corePressure S c =ᶠ[𝓝 (sGapPressureZero S c)] sGapPressure S c := by
  obtain ⟨U, hU, K₃, hK₃, N, _, hcore⟩ := exists_nhds_coreSum_lower_bound hS hc₀ hc₁
  filter_upwards [hU] with t htU
  exact corePressure_eq_sGapPressure_of_lag_lower_bound hS hc₀ hK₃
    fun n ↦ let ⟨l, _, hge, hle, hbd⟩ := hcore t htU n; ⟨l, hge, hle, hbd⟩

/-- At `sGapPressureZero S c`, `corePressure S c (sGapPressureZero S c) = 0`. -/
@[simp] theorem corePressure_sGapPressureZero {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    corePressure S c (sGapPressureZero S c) = 0 :=
  (corePressure_eventuallyEq_sGapPressure hS hc₀ hc₁).eq_of_nhds.trans
    (sGapPressure_sGapPressureZero hS hc₀ hc₁)

/-- **Local equality $\bar{Q} = \bar{P}$ in a neighborhood of $h$**: when `0 < c i ≤ cBar i < 1`,
`corePressure S cBar` agrees with `sGapPressure S cBar` on a neighborhood of the lower pressure
zero `sGapPressureZero S c`. -/
theorem corePressure_cBar_eventuallyEq_nhds_lowerZero {S : Set ℕ} (hS : S.Nonempty)
    {c cBar : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hle : ∀ i, c i ≤ cBar i)
    (hcBar₁ : ∀ i, cBar i < 1) :
    corePressure S cBar =ᶠ[𝓝 (sGapPressureZero S c)] sGapPressure S cBar := by
  have hc₁ : ∀ i, c i < 1 := fun i ↦ (hle i).trans_lt (hcBar₁ i)
  have hcBar₀ : ∀ i, 0 < cBar i := fun i ↦ (hc₀ i).trans_le (hle i)
  by_cases hnt : S.Nontrivial
  · have hh_pos := (sGapPressureZero_pos_iff_nontrivial hS hc₀ hc₁).mpr hnt
    have hPbar_nn : 0 ≤ sGapPressure S cBar (sGapPressureZero S c) := by
      rw [← sGapPressure_sGapPressureZero hS hcBar₀ hcBar₁]
      exact (strictAnti_subshiftPressure (sGapSubshift_nonempty hS) hcBar₀ hcBar₁).antitone
        (sGapPressureZero_mono hS hc₀ hle hcBar₁)
    have hf : Real.log (cBar false ^ sGapPressureZero S c) <
        sGapPressure S cBar (sGapPressureZero S c) := by
      rw [Real.log_rpow (hcBar₀ false)]
      exact (mul_neg_of_pos_of_neg hh_pos
        (Real.log_neg (hcBar₀ false) (hcBar₁ false))).trans_le hPbar_nn
    have ht : Real.log (cBar true ^ sGapPressureZero S c) <
        sGapPressure S cBar (sGapPressureZero S c) := by
      rw [Real.log_rpow (hcBar₀ true)]
      exact (mul_neg_of_pos_of_neg hh_pos
        (Real.log_neg (hcBar₀ true) (hcBar₁ true))).trans_le hPbar_nn
    obtain ⟨U, hU, ε, hε, hgap⟩ := exists_nhds_gap_of_log_lt hS hcBar₀ hcBar₁ hf ht
    obtain ⟨K₃, hK₃, N, _, hcore⟩ := exists_coreSum_lower_bound_of_gap hS hcBar₀ hε
    filter_upwards [hU] with t htU
    exact corePressure_eq_sGapPressure_of_lag_lower_bound hS hcBar₀ hK₃
      fun n ↦ let ⟨l, _, hge, hle', hbd⟩ := hcore t (hgap t htU).1 (hgap t htU).2 n
        ⟨l, hge, hle', hbd⟩
  · rcases hS with ⟨s₀, hs₀⟩
    have hsing : S = {s₀} := Subset.antisymm
      (fun s hs ↦ mem_singleton_iff.mpr ((not_nontrivial_iff.mp hnt) hs hs₀))
      (singleton_subset_iff.mpr hs₀)
    subst hsing; exact Eventually.of_forall (corePressure_singleton s₀ hcBar₀)

/-- **Local equality $\bar{Q} = \bar{P}$ in a neighborhood of $H$**: when `0 < c i ≤ cBar i < 1`,
`corePressure S cBar` agrees with `sGapPressure S cBar` on a neighborhood of
`sGapPressureZero S cBar`. -/
theorem corePressure_cBar_eventuallyEq_nhds_upperZero {S : Set ℕ} (hS : S.Nonempty)
    {c cBar : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hle : ∀ i, c i ≤ cBar i)
    (hcBar₁ : ∀ i, cBar i < 1) :
    corePressure S cBar =ᶠ[𝓝 (sGapPressureZero S cBar)] sGapPressure S cBar :=
  corePressure_eventuallyEq_sGapPressure hS (fun i ↦ (hc₀ i).trans_le (hle i)) hcBar₁
end LanguageAndCoreBounds

/-! ### 2. Series characterization of core and topological pressure zeros -/

section SeriesCharacterization
private theorem exists_left_lt_of_continuousAt {f : ℝ → ℝ} {h b : ℝ}
    (hf : ContinuousAt f h) (hh : 0 < h) (hf_lt : f h < b) :
    ∃ t : ℝ, 0 < t ∧ t < h ∧ f t < b := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf (b - f h) (sub_pos.mpr hf_lt)
  let t : ℝ := max (h / 2) (h - δ / 2)
  refine ⟨t, lt_of_lt_of_le (half_pos hh) (le_max_left _ _),
    max_lt (half_lt_self hh) (by linarith), ?_⟩
  have hdist : dist t h < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    have h1 : h - δ / 2 ≤ t := le_max_right _ _
    have h2 : t ≤ h := max_le (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩
  have := Real.dist_eq (f t) (f h) ▸ hball hdist; linarith [(abs_lt.mp this).2]

private theorem exists_right_gt_of_continuousAt {f : ℝ → ℝ} {h a : ℝ}
    (hf : ContinuousAt f h) (hh : 0 < h) (ha_lt : a < f h) :
    ∃ t : ℝ, 0 < t ∧ h < t ∧ a < f t := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hf (f h - a) (sub_pos.mpr ha_lt)
  let t : ℝ := h + δ / 2
  refine ⟨t, by dsimp [t]; linarith, by dsimp [t]; linarith, ?_⟩
  have hdist : dist t h < δ := by
    rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> dsimp [t] <;> linarith
  have := Real.dist_eq (f t) (f h) ▸ hball hdist; linarith [(abs_lt.mp this).1]

/-- For any gap set `S ⊆ ℕ`, contraction weights `0 < c i < 1`, and `0 < t`, the block-weight
series `fun s : S ↦ c false ^ (s * t) * c true ^ t` is summable. -/
theorem summable_sGap_block_rpow (S : Set ℕ) {c : Bool → ℝ}
    (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) {t : ℝ} (ht : 0 < t) :
    Summable (fun s : S ↦ c false ^ ((s.1 : ℝ) * t) * c true ^ t) := by
  have hnat : Summable (fun n : ℕ ↦ (c false ^ t) ^ n * c true ^ t) :=
    (summable_geometric_of_lt_one (Real.rpow_nonneg (hc₀ false).le t)
      (Real.rpow_lt_one (hc₀ false).le (hc₁ false) ht)).mul_right (c true ^ t)
  refine (hnat.comp_injective Subtype.val_injective).congr fun s ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← Real.rpow_natCast (c false ^ t) s.1, ← Real.rpow_mul (hc₀ false).le, mul_comm t]

private theorem tsum_ennreal_fin_pi_pow {α : Type*} (b : α → ℝ≥0∞) (k : ℕ) :
    ∑' f : Fin k → α, ∏ i : Fin k, b (f i) = (∑' a : α, b a) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let e : α × (Fin k → α) ≃ (Fin (k + 1) → α) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun f ↦ (f 0, Fin.tail f),
        left_inv := fun _ ↦ Prod.ext rfl (by ext; rfl), right_inv := Fin.cons_self_tail }
    rw [← tsum_comp_eq_tsum_of_equiv e]
    simp_rw [show ∀ p : α × (Fin k → α),
      ∏ i : Fin (k + 1), b (e p i) = b p.1 * ∏ i : Fin k, b (p.2 i) from fun p ↦
      by rw [Fin.prod_univ_succ]; rfl]
    rw [tsum_prod (f := fun a (g : Fin k → α) ↦ b a * ∏ i : Fin k, b (g i))]
    have hmul_r : ∀ a : α, (∑' g : Fin k → α, b a * ∏ i : Fin k, b (g i)) =
        b a * (∑' g : Fin k → α, ∏ i : Fin k, b (g i)) := fun _ ↦ ENNReal.tsum_mul_left
    simp_rw [hmul_r, ih, ENNReal.tsum_mul_right, pow_succ']

private theorem prod_fin_rpow {k : ℕ} (u : Fin k → ℝ) (hu : ∀ i, 0 < u i) (t : ℝ) :
    (∏ i : Fin k, u i) ^ t = ∏ i : Fin k, u i ^ t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ,
      Real.mul_rpow (hu 0).le (Finset.prod_nonneg fun i _ ↦ (hu i.succ).le),
      ih (fun i ↦ u i.succ) (fun i ↦ hu i.succ)]

private theorem tsum_coreSum_ennreal_eq_aux (S : Set ℕ) {c : Bool → ℝ} (hc : ∀ i, 0 < c i) (t : ℝ) :
    ∑' n : {n : ℕ // 1 ≤ n}, ENNReal.ofReal (coreSum S c n.1 t) =
      ∑' p : (Σ k : {k : ℕ // 1 ≤ k}, (Fin k.1 → S)),
        ∏ i : Fin p.1.1, ENNReal.ofReal (c false ^ (((p.2 i).1 : ℝ) * t) * c true ^ t) := by
  let b : S → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (c false ^ ((s.1 : ℝ) * t) * c true ^ t)
  let W₁ := {w : List Bool // 1 ≤ w.length ∧ w ∈ sGapCoreLang S}
  let ψ : (Σ k : {k : ℕ // 1 ≤ k}, (Fin k.1 → S)) → W₁ := fun y ↦
    let gs : List ℕ := List.ofFn fun i : Fin y.1.1 ↦ (y.2 i).1
    ⟨sGapCoreWord gs,
      Nat.pos_of_ne_zero (List.length_pos_iff.mpr (by
        rw [ne_eq, sGapCoreWord_eq_nil_iff, List.ofFn_eq_nil_iff]; exact Nat.ne_of_gt y.1.2)).ne',
      gs, fun s hs ↦ by rcases List.mem_ofFn.mp hs with ⟨i, rfl⟩; exact (y.2 i).2, rfl⟩
  have hψ_bij : Bijective ψ := by
    refine ⟨fun y₁ y₂ heq ↦ ?_, fun ⟨w, hw1, gs, hgs, hw_eq⟩ ↦ ?_⟩
    · have hgs_eq := sGapCoreWord_injective (congrArg Subtype.val heq)
      have hk_eq : y₁.1.1 = y₂.1.1 := by simpa using congrArg List.length hgs_eq
      rcases y₁ with ⟨⟨k₁, hk₁⟩, f₁⟩; rcases y₂ with ⟨⟨k₂, hk₂⟩, f₂⟩
      dsimp only at hk_eq hgs_eq; subst hk_eq
      have hf_eq : f₁ = f₂ := funext fun i ↦ Subtype.ext (congrFun (List.ofFn_injective hgs_eq) i)
      subst hf_eq; rfl
    · have hk : 1 ≤ gs.length := List.length_pos_iff.mpr fun hnil ↦ by
        subst hnil; rw [sGapCoreWord_nil] at hw_eq; subst hw_eq; exact Nat.not_succ_le_zero 0 hw1
      refine ⟨⟨⟨gs.length, hk⟩, fun i ↦ ⟨gs[i.1], hgs gs[i.1] (List.getElem_mem _)⟩⟩,
        Subtype.ext ?_⟩
      change sGapCoreWord (List.ofFn fun i ↦ gs[i.1]) = w; rw [List.ofFn_getElem, ← hw_eq]
  let g₁ : W₁ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Dynamics.wordProd c x.1 ^ t)
  have hg_eq : ∀ y : (Σ k : {k : ℕ // 1 ≤ k}, (Fin k.1 → S)),
      g₁ (ψ y) = ∏ i : Fin y.1.1, b (y.2 i) := fun y ↦ by
    dsimp [g₁, ψ, b]; rw [wordProd_sGapCoreWord, List.map_ofFn, List.prod_ofFn]
    have hcomp : (∏ i : Fin y.1.1, ((fun s ↦ c false ^ s * c true) ∘ fun i ↦ (y.2 i).1) i) ^ t =
        ∏ i : Fin y.1.1, (c false ^ (((y.2 i).1 : ℝ) * t) * c true ^ t) := by
      calc
        (∏ i : Fin y.1.1, ((fun s ↦ c false ^ s * c true) ∘ fun i ↦ (y.2 i).1) i) ^ t
            = ∏ i : Fin y.1.1, (c false ^ (y.2 i).1 * c true) ^ t :=
          prod_fin_rpow (fun i ↦ c false ^ (y.2 i).1 * c true)
            (fun i ↦ mul_pos (pow_pos (hc false) _) (hc true)) t
        _ = ∏ i : Fin y.1.1, (c false ^ (((y.2 i).1 : ℝ) * t) * c true ^ t) :=
          Finset.prod_congr rfl fun i _ ↦ by
            rw [Real.mul_rpow (pow_pos (hc false) _).le (hc true).le,
              ← Real.rpow_natCast (c false) (y.2 i).1, ← Real.rpow_mul (hc false).le]
    rw [hcomp]
    exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      mul_nonneg (Real.rpow_nonneg (hc false).le _) (Real.rpow_nonneg (hc true).le _)
  let T₁ := Σ n : {n : ℕ // 1 ≤ n}, {w : List Bool // w ∈ sGapCoreFinset S n.1}
  let χ : T₁ → W₁ := fun x ↦
    ⟨x.2.1, (mem_sGapCoreFinset_iff.mp x.2.2).1.symm ▸ x.1.2, (mem_sGapCoreFinset_iff.mp x.2.2).2⟩
  have hχ_bij : Bijective χ := by
    refine ⟨fun x₁ x₂ heq ↦ ?_, fun ⟨w, hw1, hwc⟩ ↦
      ⟨⟨⟨w.length, hw1⟩, ⟨w, mem_sGapCoreFinset_iff.mpr ⟨rfl, hwc⟩⟩⟩, rfl⟩⟩
    have hw_eq : x₁.2.1 = x₂.2.1 := congrArg Subtype.val heq
    have hn_eq : x₁.1.1 = x₂.1.1 := by
      rw [← (mem_sGapCoreFinset_iff.mp x₁.2.2).1, ← (mem_sGapCoreFinset_iff.mp x₂.2.2).1, hw_eq]
    rcases x₁ with ⟨⟨n₁, hn₁⟩, ⟨w₁, hw₁⟩⟩; rcases x₂ with ⟨⟨n₂, hn₂⟩, ⟨w₂, hw₂⟩⟩
    dsimp only at hw_eq hn_eq; subst hn_eq; subst hw_eq; rfl
  have hT₁ : ∑' n : {n : ℕ // 1 ≤ n}, ENNReal.ofReal (coreSum S c n.1 t) = ∑' x : W₁, g₁ x := by
    calc
      ∑' n : {n : ℕ // 1 ≤ n}, ENNReal.ofReal (coreSum S c n.1 t)
          = ∑' n : {n : ℕ // 1 ≤ n}, ∑' w : {w : List Bool // w ∈ sGapCoreFinset S n.1},
              ENNReal.ofReal (Dynamics.wordProd c w.1 ^ t) := tsum_congr fun n ↦ by
            rw [coreSum_def, ENNReal.ofReal_sum_of_nonneg fun ω _ ↦
              Real.rpow_nonneg (Dynamics.wordProd_nonneg (fun i ↦ (hc i).le) ω) t,
              tsum_fintype, ← Finset.sum_attach (sGapCoreFinset S n.1)]; rfl
      _ = ∑' x : T₁, g₁ (χ x) := (tsum_sigma' (fun x : T₁ ↦ g₁ (χ x))).symm
      _ = ∑' x : W₁, g₁ x := tsum_comp_eq_tsum_of_bijective hχ_bij g₁
  rw [hT₁, ← tsum_comp_eq_tsum_of_bijective hψ_bij g₁]; exact tsum_congr hg_eq

/-- **Extended-nonnegative-real block-power identity for core sums**: for any `S : Set ℕ`,
positive weights `c`, and `t : ℝ`,
$\sum_{n \ge 1} \sum_{\omega \in \mathcal{G}_n(S)} c_\omega^t =
\sum_{k \ge 1} (\sum_{s \in S} c_0^{s t} c_1^t)^k$ in `ℝ≥0∞`. -/
theorem tsum_coreSum_ennreal_eq (S : Set ℕ) {c : Bool → ℝ} (hc : ∀ i, 0 < c i) (t : ℝ) :
    ∑' n : {n : ℕ // 1 ≤ n}, ENNReal.ofReal (coreSum S c n.1 t) =
      ∑' k : {k : ℕ // 1 ≤ k},
        (∑' s : S, ENNReal.ofReal (c false ^ ((s.1 : ℝ) * t) * c true ^ t)) ^ k.1 := by
  let b : S → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (c false ^ ((s.1 : ℝ) * t) * c true ^ t)
  rw [tsum_coreSum_ennreal_eq_aux S hc t,
    tsum_sigma' (f := fun p : (Σ k : {k : ℕ // 1 ≤ k}, Fin k.1 → S) ↦ ∏ i : Fin p.1.1, b (p.2 i))]
  exact tsum_congr fun k ↦ tsum_ennreal_fin_pi_pow b k.1

private theorem tsum_coreSum_lt_top_of_corePressure_neg {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) {t : ℝ} (hq : corePressure S c t < 0) :
    (∑' n : {n : ℕ // 1 ≤ n}, ENNReal.ofReal (coreSum S c n.1 t)) < ⊤ := by
  let r : ℝ := Real.exp (corePressure S c t / 2)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hlimsup : Filter.limsup (fun n : ℕ ↦ coreSum S c n t ^ (1 / (n : ℝ))) atTop < r := by
    rw [← exp_corePressure_eq_limsup_rpow hS hc t]
    exact Real.exp_strictMono (by linarith)
  have hev := eventually_lt_of_limsup_lt hlimsup (coreSum_rpow_isBoundedUnder hS hc t)
  rw [eventually_atTop] at hev; obtain ⟨N₀, hN₀⟩ := hev
  have hsum_nat : Summable (fun n : ℕ ↦ coreSum S c n t) := by
    refine Summable.of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt) ?_
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (le_max_right N₀ 1).trans hn
    have hcs_nn : 0 ≤ coreSum S c n t := coreSum_nonneg S (fun i ↦ (hc i).le) n t
    rw [Real.norm_of_nonneg hcs_nn]
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hcs_nn _)
      (hN₀ n ((le_max_left N₀ 1).trans hn)).le (Nat.cast_nonneg n)
    rwa [← Real.rpow_mul hcs_nn, one_div_mul_cancel hn_pos.ne', Real.rpow_one, Real.rpow_natCast]
      at hpow
  exact (hsum_nat.comp_injective Subtype.val_injective).tsum_ofReal_lt_top

private theorem tsum_coreSum_eq_top_of_corePressure_pos {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc : ∀ i, 0 < c i) {t : ℝ} (hq : 0 < corePressure S c t) :
    (∑' n : {n : ℕ // 1 ≤ n}, ENNReal.ofReal (coreSum S c n.1 t)) = ⊤ := by
  have hexp_gt : 1 < Filter.limsup (fun n : ℕ ↦ coreSum S c n t ^ (1 / (n : ℝ))) atTop := by
    rw [← exp_corePressure_eq_limsup_rpow hS hc t]; exact Real.one_lt_exp_iff.mpr hq
  have hv_cobdd : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ coreSum S c n t ^ (1 / (n : ℝ))) :=
    ⟨0, fun _ ha ↦ by obtain ⟨n, hn⟩ := (eventually_map.mp ha).exists; exact
      (Real.rpow_nonneg (coreSum_nonneg S (fun i ↦ (hc i).le) n t) _).trans hn⟩
  have hfreq := frequently_lt_of_lt_limsup hv_cobdd hexp_gt
  by_contra hne_top
  let f : {n : ℕ // 1 ≤ n} → ℝ := fun n ↦ coreSum S c n.1 t
  let g : {n : ℕ // 1 ≤ n} → ℝ≥0 := fun n ↦ ⟨f n, coreSum_nonneg S (fun i ↦ (hc i).le) n.1 t⟩
  have hg_sum : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.mp <| by
    have : (∑' n : {n : ℕ // 1 ≤ n}, (g n : ℝ≥0∞)) =
        ∑' n : {n : ℕ // 1 ≤ n}, ENNReal.ofReal (coreSum S c n.1 t) :=
      tsum_congr fun n ↦ (ENNReal.ofReal_eq_coe_nnreal _).symm
    exact this ▸ hne_top
  have hcof : ∀ᶠ n : {n : ℕ // 1 ≤ n} in cofinite, f n < 1 :=
    (NNReal.summable_coe.mpr hg_sum).tendsto_cofinite_zero (Iio_mem_nhds zero_lt_one)
  rw [Filter.eventually_cofinite] at hcof
  have hfin : ({n : ℕ | 1 ≤ n ∧ 1 ≤ coreSum S c n t}).Finite := by
    have himg : (Subtype.val '' {n : {n : ℕ // 1 ≤ n} | ¬ f n < 1}) =
        {n : ℕ | 1 ≤ n ∧ 1 ≤ coreSum S c n t} := by
      ext n; exact ⟨by rintro ⟨⟨m, hm1⟩, hm2, rfl⟩; exact ⟨hm1, not_lt.mp hm2⟩,
        by rintro ⟨hn1, hn2⟩; exact ⟨⟨n, hn1⟩, not_lt.mpr hn2, rfl⟩⟩
    rw [← himg]; exact hcof.image _
  obtain ⟨B, hB⟩ := hfin.bddAbove
  have hfreq1 : ∃ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1 < coreSum S c n t ^ (1 / (n : ℝ)) := by
    rw [frequently_atTop] at hfreq ⊢
    intro M; obtain ⟨n, hmn, hn⟩ := hfreq (max M 1)
    exact ⟨n, (le_max_left M 1).trans hmn, (le_max_right M 1).trans hmn, hn⟩
  obtain ⟨n, ⟨hn1, hpow⟩, hnB⟩ := (hfreq1.and_eventually (eventually_gt_atTop B)).exists
  have hge1 : 1 ≤ coreSum S c n t := by
    have := Real.rpow_le_rpow zero_le_one hpow.le (Nat.cast_nonneg n)
    rwa [Real.one_rpow, ← Real.rpow_mul (coreSum_nonneg S (fun i ↦ (hc i).le) n t),
      one_div_mul_cancel (by exact_mod_cast hn1 : (0 : ℝ) < (n : ℝ)).ne', Real.rpow_one] at this
  have : n ≤ B := hB ⟨hn1, hge1⟩; omega

private theorem tsum_ennreal_pow_ge_one_lt_top_iff (r : ℝ≥0∞) :
    (∑' k : {k : ℕ // 1 ≤ k}, r ^ k.1) < ⊤ ↔ r < 1 := by
  let e : ℕ ≃ {k : ℕ // 1 ≤ k} :=
    { toFun := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩, invFun := fun k ↦ k.1 - 1,
      left_inv := fun _ ↦ Nat.add_sub_cancel _ 1,
      right_inv := fun k ↦ Subtype.ext (Nat.sub_add_cancel k.2) }
  rw [← tsum_comp_eq_tsum_of_equiv e]
  change (∑' k : ℕ, r ^ (k + 1)) < ⊤ ↔ r < 1; simp_rw [pow_succ']
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ⟨fun hlt ↦ ?_, fun hr1 ↦ ENNReal.mul_lt_top (hr1.trans_le le_top)
    (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hr1))⟩
  · by_contra! h1
    rw [tsub_eq_zero_iff_le.mpr h1, ENNReal.inv_zero,
      ENNReal.mul_top (zero_lt_one.trans_le h1).ne'] at hlt
    exact (lt_irrefl ⊤) hlt

private theorem tsum_coreSum_ennreal_eq_tsum_block_sum (S : Set ℕ) {c : Bool → ℝ}
    (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) {t : ℝ} (ht : 0 < t) :
    ∑' n : {n : ℕ // 1 ≤ n}, ENNReal.ofReal (coreSum S c n.1 t) =
      ∑' k : {k : ℕ // 1 ≤ k},
        (ENNReal.ofReal (∑' s : S, c false ^ ((s.1 : ℝ) * t) * c true ^ t)) ^ k.1 := by
  rw [tsum_coreSum_ennreal_eq S hc₀ t, ← ENNReal.ofReal_tsum_of_nonneg (fun s ↦ mul_nonneg
    (Real.rpow_nonneg (hc₀ false).le _) (Real.rpow_nonneg (hc₀ true).le _))
    (summable_sGap_block_rpow S hc₀ hc₁ ht)]

private theorem tsum_sGap_block_rpow_strictAnti (S : Set ℕ) (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    StrictAntiOn (fun t : ℝ ↦ ∑' s : S, c false ^ ((s.1 : ℝ) * t) * c true ^ t) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt; rcases hS with ⟨s₀, hs₀⟩; let s₀' : S := ⟨s₀, hs₀⟩
  exact (summable_sGap_block_rpow S hc₀ hc₁ ht₂).tsum_lt_tsum
    (fun s ↦ mul_le_mul (Real.rpow_le_rpow_of_exponent_ge (hc₀ false) (hc₁ false).le
        (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg s.1)))
      (Real.rpow_le_rpow_of_exponent_ge (hc₀ true) (hc₁ true).le hlt.le)
      (Real.rpow_nonneg (hc₀ true).le _) (Real.rpow_nonneg (hc₀ false).le _))
    (mul_lt_mul_of_le_of_lt_of_pos_of_nonneg
      (Real.rpow_le_rpow_of_exponent_ge (hc₀ false) (hc₁ false).le
        (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg s₀'.1)))
      (Real.rpow_lt_rpow_of_exponent_gt (hc₀ true) (hc₁ true) hlt)
      (Real.rpow_pos_of_pos (hc₀ false) _) (Real.rpow_nonneg (hc₀ true).le _))
    (summable_sGap_block_rpow S hc₀ hc₁ ht₁)

private theorem tsum_lt_one_of_corePressure_neg {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) {t : ℝ} (ht : 0 < t)
    (hq : corePressure S c t < 0) :
    ∑' s : S, c false ^ ((s.1 : ℝ) * t) * c true ^ t < 1 := by
  have h1 := tsum_coreSum_lt_top_of_corePressure_neg hS hc₀ hq
  rw [tsum_coreSum_ennreal_eq_tsum_block_sum S hc₀ hc₁ ht,
    tsum_ennreal_pow_ge_one_lt_top_iff] at h1
  rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at h1

private theorem one_le_tsum_of_corePressure_pos {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) {t : ℝ} (ht : 0 < t)
    (hq : 0 < corePressure S c t) :
    1 ≤ ∑' s : S, c false ^ ((s.1 : ℝ) * t) * c true ^ t := by
  have hnot : ¬ (∑' n : {n : ℕ // 1 ≤ n}, ENNReal.ofReal (coreSum S c n.1 t)) < ⊤ := by
    rw [tsum_coreSum_eq_top_of_corePressure_pos hS hc₀ hq]; exact lt_irrefl ⊤
  rw [tsum_coreSum_ennreal_eq_tsum_block_sum S hc₀ hc₁ ht,
    tsum_ennreal_pow_ge_one_lt_top_iff, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hnot
  exact not_lt.mp hnot

private theorem continuousOn_sGap_block_rpow_sum (S : Set ℕ) {c : Bool → ℝ}
    (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ ↦ ∑' s : S, c false ^ ((s.1 : ℝ) * t) * c true ^ t) (Ici a) := by
  refine continuousOn_tsum (u := fun s : S ↦ c false ^ ((s.1 : ℝ) * a) * c true ^ a)
    (fun s ↦ ((continuous_const.rpow (continuous_const.mul continuous_id)
      fun _ ↦ Or.inl (hc₀ false).ne').mul
        (continuous_const.rpow continuous_id fun _ ↦ Or.inl (hc₀ true).ne')).continuousOn)
    (summable_sGap_block_rpow S hc₀ hc₁ ha) fun s t ht ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hc₀ false).le _)
    (Real.rpow_nonneg (hc₀ true).le _))]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge (hc₀ false) (hc₁ false).le
      (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg s.1)))
    (Real.rpow_le_rpow_of_exponent_ge (hc₀ true) (hc₁ true).le ht)
    (Real.rpow_nonneg (hc₀ true).le _) (Real.rpow_nonneg (hc₀ false).le _)

/-- **Series characterization of `corePressure S c h = 0`**: for a nonempty gap set `S`,
contraction weights `0 < c i < 1`, and `0 < h`,
`corePressure S c h = 0 ↔ ∑' s : S, c false ^ (s * h) * c true ^ h = 1`. -/
theorem corePressure_eq_zero_iff_tsum_eq_one {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) {h : ℝ} (hh : 0 < h) :
    corePressure S c h = 0 ↔ ∑' s : S, c false ^ ((s.1 : ℝ) * h) * c true ^ h = 1 := by
  let F : ℝ → ℝ := fun t ↦ ∑' s : S, c false ^ ((s.1 : ℝ) * t) * c true ^ t
  have hF_anti := tsum_sGap_block_rpow_strictAnti S hS hc₀ hc₁
  have hq_anti := strictAnti_corePressure hS hc₀ hc₁
  have hq_cont := continuous_corePressure hS hc₀ hc₁
  have hF_cont := continuousOn_sGap_block_rpow_sum S hc₀ hc₁ (half_pos hh)
  refine ⟨fun hq0 ↦ ?_, fun hF1 ↦ ?_⟩
  · by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨t, ht_pos, ht_lt_h, hFt_lt1⟩ := exists_left_lt_of_continuousAt
        (hF_cont.continuousAt (Ici_mem_nhds (half_lt_self hh))) hh hlt
      linarith [one_le_tsum_of_corePressure_pos hS hc₀ hc₁ ht_pos (hq0 ▸ hq_anti ht_lt_h)]
    · obtain ⟨t, ht_pos, hh_lt_t, hFt_gt1⟩ := exists_right_gt_of_continuousAt
        (hF_cont.continuousAt (Ici_mem_nhds (half_lt_self hh))) hh hgt
      linarith [tsum_lt_one_of_corePressure_neg hS hc₀ hc₁ ht_pos (hq0 ▸ hq_anti hh_lt_t)]
  · rcases lt_trichotomy (corePressure S c h) 0 with hneg | h0 | hpos
    · obtain ⟨t, ht_pos, ht_lt_h, hqt_neg⟩ :=
        exists_left_lt_of_continuousAt hq_cont.continuousAt hh hneg
      have h1 := tsum_lt_one_of_corePressure_neg hS hc₀ hc₁ ht_pos hqt_neg
      linarith [hF_anti ht_pos hh ht_lt_h]
    · exact h0
    · obtain ⟨t, ht_pos, hh_lt_t, hqt_pos⟩ :=
        exists_right_gt_of_continuousAt hq_cont.continuousAt hh hpos
      have h1 := one_le_tsum_of_corePressure_pos hS hc₀ hc₁ ht_pos hqt_pos
      linarith [hF_anti hh ht_pos hh_lt_t]

/-- **Series characterization of `sGapPressure S c h = 0` for `h > 0`**: for a nonempty gap set
`S`, contraction weights `0 < c i < 1`, and `0 < h`,
`sGapPressure S c h = 0 ↔ ∑' s : S, c false ^ (s * h) * c true ^ h = 1`. -/
theorem sGapPressure_eq_zero_iff_tsum_eq_one {S : Set ℕ} (hS : S.Nonempty)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) {h : ℝ} (hh : 0 < h) :
    sGapPressure S c h = 0 ↔ ∑' s : S, c false ^ ((s.1 : ℝ) * h) * c true ^ h = 1 := by
  refine ⟨fun hp0 ↦ ?_, fun hsum ↦ ?_⟩
  · have hh_eq : h = sGapPressureZero S c :=
      (eq_pressureZero_iff (sGapSubshift_nonempty hS) hc₀ hc₁).mpr hp0
    exact (corePressure_eq_zero_iff_tsum_eq_one hS hc₀ hc₁ hh).mp
      (hh_eq ▸ corePressure_sGapPressureZero hS hc₀ hc₁)
  · have hq0 := (corePressure_eq_zero_iff_tsum_eq_one hS hc₀ hc₁ hh).mpr hsum
    have hh_eq := (strictAnti_corePressure hS hc₀ hc₁).injective
      (hq0.trans (corePressure_sGapPressureZero hS hc₀ hc₁).symm)
    rw [hh_eq]; exact sGapPressure_sGapPressureZero hS hc₀ hc₁

/-- **Explicit series equation at `sGapPressureZero` for nontrivial `S`**: whenever `S.Nontrivial`
and `0 < c i < 1`, the lower pressure zero $h = \mathrm{sGapPressureZero}\ S\ c$ satisfies
$\sum_{s \in S} c_0^{s h} c_1^h = 1$. -/
theorem tsum_sGapPressureZero_eq_one {S : Set ℕ} (hS : S.Nontrivial)
    {c : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hc₁ : ∀ i, c i < 1) :
    ∑' s : S, c false ^ ((s.1 : ℝ) * sGapPressureZero S c) * c true ^ sGapPressureZero S c = 1 :=
  (corePressure_eq_zero_iff_tsum_eq_one hS.nonempty hc₀ hc₁
    ((sGapPressureZero_pos_iff_nontrivial hS.nonempty hc₀ hc₁).mpr hS)).mp
    (corePressure_sGapPressureZero hS.nonempty hc₀ hc₁)

/-- **Series characterization of `corePressure S cBar H = 0`**: for a nonempty gap set `S`,
weights `0 < c i ≤ cBar i < 1`, and `0 < H`,
`corePressure S cBar H = 0 ↔ ∑' s : S, cBar false ^ (s * H) * cBar true ^ H = 1`. -/
theorem corePressure_cBar_eq_zero_iff_tsum_eq_one {S : Set ℕ} (hS : S.Nonempty)
    {c cBar : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hle : ∀ i, c i ≤ cBar i)
    (hcBar₁ : ∀ i, cBar i < 1) {H : ℝ} (hH : 0 < H) :
    corePressure S cBar H = 0 ↔
      ∑' s : S, cBar false ^ ((s.1 : ℝ) * H) * cBar true ^ H = 1 :=
  corePressure_eq_zero_iff_tsum_eq_one hS (fun i ↦ (hc₀ i).trans_le (hle i)) hcBar₁ hH

/-- **Explicit series equation at the upper pressure zero $H$ for nontrivial `S`**: whenever
`S.Nontrivial` and `0 < c i ≤ cBar i < 1`, $H = \mathrm{sGapPressureZero}\ S\ \bar{c}$ satisfies
$\sum_{s \in S} \bar{c}_0^{s H} \bar{c}_1^H = 1$. -/
theorem tsum_upper_sGapPressureZero_eq_one {S : Set ℕ} (hS : S.Nontrivial)
    {c cBar : Bool → ℝ} (hc₀ : ∀ i, 0 < c i) (hle : ∀ i, c i ≤ cBar i)
    (hcBar₁ : ∀ i, cBar i < 1) :
    ∑' s : S,
      cBar false ^ ((s.1 : ℝ) * sGapPressureZero S cBar) *
        cBar true ^ sGapPressureZero S cBar = 1 :=
  tsum_sGapPressureZero_eq_one hS (fun i ↦ (hc₀ i).trans_le (hle i)) hcBar₁
end SeriesCharacterization

end Papers.arxiv_2403_15608
