module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Forest fire model on $\\mathbb{Z}_+$ with delays", arXiv:2411.13419v2,
   https://arxiv.org/abs/2411.13419v2, DOI: https://doi.org/10.1017/jpr.2025.10040. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_13419.ForestFire
public import Papers.arxiv_2411_13419.ForestFireOccupancy
public import Papers.arxiv_2411_13419.IndependenceBridge

import Mathlib.Analysis.PSeries
import Papers.arxiv_2411_13419.AnalyticEstimates
import Papers.arxiv_2411_13419.DoublyExponentialGrowth
import Papers.arxiv_2411_13419.InfiniteFireExistence
import Papers.arxiv_2411_13419.InstantSpread
import Papers.arxiv_2411_13419.ProbabilisticLemmas
import Papers.arxiv_2411_13419.SuperPolynomialGrowth

/-!
# Conditional Logarithmic Scaling under `SecondBurnLogConjecture` (`Δ = 0`, constant `θ₀ > 0`)

Formalization of Conjecture 4.4 (`\label{conj1}`), Lemma 4.6(b) (`\label{lem_mlam}`), and
Theorem 4.5 (`\label{Theorem 6}`) for the instantaneous-spread forest fire model (`Δ = 0`,
constant `θ = θ₀ > 0`) on `ℕ`:

1. `SecondBurnLogConjectureFor` and `SecondBurnLogConjecture`: open conjecture asserting that
   there exists `c ≥ 1` such that almost surely `siteFireTime · m_i 1 ≤ c * log m_i` eventually.
2. `ae_eventually_recordMax_succ_le_rpow_of_secondBurnLogConjecture`: conditional on
   `SecondBurnLogConjectureFor · c`, for every `ε > 0`, almost surely `m_{i + 1} ≤ m_i ^ (c + ε)`
   eventually.
3. `ae_exists_pos_eventually_siteFireTime_le_mul_log_of_secondBurnLogConjecture`: conditional on
   `SecondBurnLogConjecture`, there exists `M > 0` such that almost surely
   `siteFireTime · n 0 ≤ M * log n` for all sufficiently large sites `n`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `SecondBurnLogConjectureFor`, `secondBurnLogConjectureFor_def`
* `SecondBurnLogConjecture`, `secondBurnLogConjecture_def`
* `ae_eventually_recordMax_succ_le_rpow_of_secondBurnLogConjecture`
* `ae_exists_pos_eventually_siteFireTime_le_mul_log_of_secondBurnLogConjecture`

## Source correspondence

`revision1__1_.tex` (Section 4, lines 533–706):
* `\label{conj1}`, `\label{eqconj}` (lines 534–539):
  `SecondBurnLogConjectureFor`, `SecondBurnLogConjecture`.
* `\label{Theorem 6}` (lines 542–546, 700–706):
  `ae_exists_pos_eventually_siteFireTime_le_mul_log_of_secondBurnLogConjecture`.
* `\label{lem_mlam}` part (b) (lines 553, 638–698):
  `ae_eventually_recordMax_succ_le_rpow_of_secondBurnLogConjecture`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_13419

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function NNReal Topology

section ConditionalLogScaling

private lemma strictMono_toNat_of_lt_top {f : ℕ → ℕ∞} (hm : StrictMono f) (hf : ∀ i, f i < ⊤) :
    StrictMono fun i ↦ (f i).toNat := fun a b hab ↦ by
  have hlt := hm hab
  rw [← ENat.natCast_toNat (hf a).ne, ← ENat.natCast_toNat (hf b).ne] at hlt
  exact Nat.cast_lt.mp hlt

private lemma measureReal_iUnion_disjoint_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {E : ℕ → Set Ω}
    (hd : Pairwise (Disjoint on E)) (hm : ∀ m, MeasurableSet (E m)) :
    Summable (fun m ↦ P.real (E m)) ∧ (∑' m : ℕ, P.real (E m)) ≤ 1 := by
  have hne : (∑' m, P (E m)) ≠ ⊤ := by rw [← measure_iUnion hd hm]; exact measure_ne_top P _
  refine ⟨by simpa only [measureReal_def] using ENNReal.summable_toReal hne, ?_⟩
  have hle : P.real (⋃ m, E m) ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rwa [measureReal_def, measure_iUnion hd hm,
    ENNReal.tsum_toReal_eq fun m ↦ measure_ne_top P (E m)] at hle

private lemma measureReal_iUnion_le_tsum_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E : ℕ → Set Ω} {b : ℕ → ℝ} (hb : Summable b)
    (hle : ∀ m, P.real (E m) ≤ b m) : P.real (⋃ m : ℕ, E m) ≤ ∑' m : ℕ, b m := by
  have hsumE : Summable fun m ↦ P.real (E m) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hle hb
  have htsum_le : (∑' m, P (E m)) ≤ ENNReal.ofReal (∑' m, b m) := by
    have heq : (fun m ↦ P (E m)) = fun m ↦ ENNReal.ofReal (P.real (E m)) :=
      funext fun _ ↦ (ofReal_measureReal (measure_ne_top P _)).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsumE]
    exact ENNReal.ofReal_le_ofReal (hsumE.tsum_le_tsum hle hb)
  exact ENNReal.toReal_le_of_le_ofReal
    (tsum_nonneg fun m ↦ measureReal_nonneg.trans (hle m)) ((measure_iUnion_le E).trans htsum_le)

private lemma ae_eventually_notMem_of_summable_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : ℕ → Set Ω} {b : ℕ → ℝ}
    (hb : Summable b) (hle : ∀ᶠ n in atTop, P.real (s n) ≤ b n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ s n := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hle
  have hsum_shift : Summable fun k ↦ P.real (s (k + N₀)) :=
    Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun k ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k)) ((summable_nat_add_iff N₀).mpr hb)
  have htsum_ne : (∑' k, P (s (k + N₀))) ≠ ⊤ := by
    have heq : (fun k ↦ P (s (k + N₀))) = fun k ↦ ENNReal.ofReal (P.real (s (k + N₀))) :=
      funext fun _ ↦ (ofReal_measureReal (measure_ne_top P _)).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_shift]
    exact ENNReal.ofReal_ne_top
  filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne] with ω hω
  obtain ⟨K, hK⟩ := eventually_atTop.mp hω
  exact eventually_atTop.mpr ⟨K + N₀, fun n hn ↦ by
    simpa [Nat.sub_add_cancel (by omega : N₀ ≤ n)] using hK (n - N₀) (by omega)⟩

/-- Open conjecture predicate for a fixed constant `c ≥ 1`: almost surely
`siteFireTime · (recordMax · i).toNat 1 ≤ c * log (recordMax · i).toNat` for all sufficiently
large record indices `i`. -/
def SecondBurnLogConjectureFor {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (c : ℝ) : Prop :=
  1 ≤ c ∧ ∀ᵐ ω ∂P, ∀ᶠ i : ℕ in atTop,
    siteFireTime (ξ ω) (θ ω) (Δ ω) (recordMax (ξ ω) (θ ω) (Δ ω) i).toNat 1 ≤
      c * Real.log ((recordMax (ξ ω) (θ ω) (Δ ω) i).toNat : ℝ)

/-- Definitional expansion of `SecondBurnLogConjectureFor`. -/
theorem secondBurnLogConjectureFor_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ θ Δ : Ω → ℕ → ℕ → ℝ) (c : ℝ) :
    SecondBurnLogConjectureFor P ξ θ Δ c ↔
      1 ≤ c ∧ ∀ᵐ ω ∂P, ∀ᶠ i : ℕ in atTop,
        siteFireTime (ξ ω) (θ ω) (Δ ω) (recordMax (ξ ω) (θ ω) (Δ ω) i).toNat 1 ≤
          c * Real.log ((recordMax (ξ ω) (θ ω) (Δ ω) i).toNat : ℝ) := by
  unfold SecondBurnLogConjectureFor; rfl

/-- Open conjecture predicate asserting existence of a constant `c ≥ 1` satisfying
`SecondBurnLogConjectureFor P ξ θ Δ c`. -/
def SecondBurnLogConjecture {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ θ Δ : Ω → ℕ → ℕ → ℝ) : Prop :=
  ∃ c : ℝ, SecondBurnLogConjectureFor P ξ θ Δ c

/-- Definitional expansion of `SecondBurnLogConjecture`. -/
theorem secondBurnLogConjecture_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ξ θ Δ : Ω → ℕ → ℕ → ℝ) :
    SecondBurnLogConjecture P ξ θ Δ ↔ ∃ c : ℝ, SecondBurnLogConjectureFor P ξ θ Δ c := by
  unfold SecondBurnLogConjecture; rfl

private lemma stretchStartTime_le_add_mul {ξ : ℕ → ℕ → ℝ} {θ₀ : ℝ} {m j : ℕ}
    (hact : stretchActive ξ (fun _ _ ↦ θ₀) m j) :
    stretchStartTime ξ (fun _ _ ↦ θ₀) m j ≤ siteFireTime ξ (fun _ _ ↦ θ₀) 0 (m + 1) 0 +
      (j : ℝ) * θ₀ := by
  induction j with
  | zero => simp [stretchStartTime_zero]
  | succ j ih =>
    rw [stretchStartTime_succ]
    have h1 := ih ((stretchActive_succ ξ (fun _ _ ↦ θ₀) m j).mp hact).1
    push_cast; linarith [((stretchActive_succ ξ (fun _ _ ↦ θ₀) m j).mp hact).2.2.2]

private lemma cond_rpow_step_G_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Ω → ℕ → ℕ → ℝ} {θ₀ c ε c₁ r : ℝ} (hθ₀ : 0 < θ₀)
    (h : IsIndepForestFire P ξ (fun _ _ _ ↦ θ₀) 0) (hc1 : 1 ≤ c) (hε : 0 < ε) (hc₁_pos : 0 < c₁)
    {i : ℕ} (hi2 : 2 ≤ i) (hir4_ge2 : (2 : ℝ) ≤ (i : ℝ) ^ (r * (ε / 4)))
    (hc₁_pow : ∀ i : ℕ, 2 ≤ i → (1 - Real.exp (-θ₀)) ^ ⌊c₁ * Real.log (i : ℝ)⌋₊ ≤ 1 / (i : ℝ) ^ 2) :
    let θ : Ω → ℕ → ℕ → ℝ := fun _ _ _ ↦ θ₀
    P.real {ω | ∃ m : ℕ, recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞) ∧ (i : ℝ) ^ r ≤ (m : ℝ) ∧
        2 ≤ m ∧ siteFireTime (ξ ω) (θ ω) 0 (m + 1) 0 ≤ c * Real.log (m : ℝ) + θ₀ ∧
        (stretchActive (ξ ω) (θ ω) m ⌊c₁ * Real.log (i : ℝ)⌋₊ ∨
          ∃ j ∈ Finset.range ⌊c₁ * Real.log (i : ℝ)⌋₊, stretchActive (ξ ω) (θ ω) m j ∧
            ⌊(m : ℝ) ^ (c + ε / 2)⌋₊ ≤
              stretchEndSite (ξ ω) (θ ω) m j - stretchStartSite (ξ ω) (θ ω) m j)} ≤
      1 / (i : ℝ) ^ 2 + (c₁ * Real.log (i : ℝ)) *
        Real.exp (-((i : ℝ) ^ (r * (ε / 4))) / ((i : ℝ) ^ (c₁ * θ₀))) := by
  intro θ
  have := h.isProbabilityMeasure
  have hident : ∀ x, IdentDistrib (fun ω ↦ θ ω x 0) (fun ω ↦ θ ω 0 0) P P :=
    fun _ ↦ IdentDistrib.refl aemeasurable_const
  set K : ℕ := ⌊c₁ * Real.log (i : ℝ)⌋₊
  let S₁ : ℕ → Set Ω := fun m ↦
    {ω | recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞) ∧ (i : ℝ) ^ r ≤ (m : ℝ) ∧ 2 ≤ m ∧
      siteFireTime (ξ ω) (θ ω) 0 (m + 1) 0 ≤ c * Real.log (m : ℝ) + θ₀}
  have hS₁_rec : ∀ m, MeasurableSet[recordSpatialSigma ξ θ 0 m] (S₁ m) := fun m ↦ by
    rw [show S₁ m = {ω | recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞)} ∩
        ({_ω | (i : ℝ) ^ r ≤ (m : ℝ) ∧ 2 ≤ m} ∩
          {ω | siteFireTime (ξ ω) (θ ω) 0 (m + 1) 0 ≤ c * Real.log (m : ℝ) + θ₀}) by
      ext ω; simp [S₁, and_assoc]]
    let _ : MeasurableSpace Ω := recordSpatialSigma ξ θ 0 m
    exact (measurableSet_recordMax_eq_coe_recordSpatialSigma ξ θ 0 i m).inter
      ((MeasurableSet.const _).inter
        (measurableSet_le (measurable_siteFireTime_succ_zero_recordSpatialSigma ξ θ 0 m)
          measurable_const))
  let F_m : ℕ → Set Ω := fun m ↦ S₁ m ∩ {ω | stretchActive (ξ ω) (θ ω) m K}
  let G_m : ℕ → ℕ → Set Ω := fun j m ↦ S₁ m ∩
    {ω | stretchActive (ξ ω) (θ ω) m j ∧
      ⌊(m : ℝ) ^ (c + ε / 2)⌋₊ ≤
        stretchEndSite (ξ ω) (θ ω) m j - stretchStartSite (ξ ω) (θ ω) m j}
  have hBad_sub : {ω | ∃ m : ℕ, recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞) ∧ (i : ℝ) ^ r ≤ (m : ℝ) ∧
      2 ≤ m ∧ siteFireTime (ξ ω) (θ ω) 0 (m + 1) 0 ≤ c * Real.log (m : ℝ) + θ₀ ∧
      (stretchActive (ξ ω) (θ ω) m K ∨
        ∃ j ∈ Finset.range K, stretchActive (ξ ω) (θ ω) m j ∧
          ⌊(m : ℝ) ^ (c + ε / 2)⌋₊ ≤
            stretchEndSite (ξ ω) (θ ω) m j - stretchStartSite (ξ ω) (θ ω) m j)} ⊆
      (⋃ m : ℕ, F_m m) ∪ ⋃ j ∈ Finset.range K, ⋃ m : ℕ, G_m j m := by
    rintro ω ⟨m, hrec, hr, hm2, hsft, hactK | ⟨j, hj, hactj, hLj⟩⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨m, ⟨hrec, hr, hm2, hsft⟩, hactK⟩)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, Set.mem_iUnion.mpr ⟨m, ⟨hrec, hr, hm2, hsft⟩,
        hactj, hLj⟩⟩)
  have hFib_disj :
      Pairwise (Disjoint on fun m : ℕ ↦ {ω | recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞)}) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (Nat.cast_injective (h₁.symm.trans h₂))
  have hFib_meas : ∀ m : ℕ, MeasurableSet {ω | recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞)} := fun m ↦
    measurableSet_eq_fun (measurable_recordMax h.measurable_xi h.measurable_theta
      h.measurable_delta i) measurable_const
  obtain ⟨hsumm_fib, hsum_fib⟩ := measureReal_iUnion_disjoint_le_one (P := P) hFib_disj hFib_meas
  have hF_term : ∀ m, P.real (F_m m) ≤
      (1 / (i : ℝ) ^ 2) * P.real {ω | recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞)} := fun m ↦ by
    have hm_eq := measureReal_inter_stretchActive h hident (hS₁_rec m) K
    have hprob_K : (1 - instantStopProb P θ) ^ K ≤ 1 / (i : ℝ) ^ 2 := by
      simpa [θ, K] using hc₁_pow i hi2
    calc P.real (F_m m) = (1 - instantStopProb P θ) ^ K * P.real (S₁ m) := hm_eq
      _ ≤ (1 / (i : ℝ) ^ 2) * P.real (S₁ m) := mul_le_mul_of_nonneg_right hprob_K measureReal_nonneg
      _ ≤ (1 / (i : ℝ) ^ 2) * P.real {ω | recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞)} :=
          mul_le_mul_of_nonneg_left (measureReal_mono fun _ hω ↦ hω.1) (by positivity)
  have hF_sum : P.real (⋃ m : ℕ, F_m m) ≤ 1 / (i : ℝ) ^ 2 :=
    (measureReal_iUnion_le_tsum_of_le (hsumm_fib.mul_left _) hF_term).trans <| by
      rw [tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left hsum_fib (by positivity)).trans_eq (mul_one _)
  have hG_term : ∀ j ∈ Finset.range K, ∀ m, P.real (G_m j m) ≤
      Real.exp (-((i : ℝ) ^ (r * (ε / 4))) / ((i : ℝ) ^ (c₁ * θ₀))) *
        P.real {ω | recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞)} := fun j hj m ↦ by
    by_cases hm_cond : (i : ℝ) ^ r ≤ (m : ℝ) ∧ 2 ≤ m
    · have hjK : j < K := Finset.mem_range.mp hj
      set B : ℝ := c * Real.log (m : ℝ) + (K : ℝ) * θ₀
      have hm2_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_cond.2
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hi_pos : (0 : ℝ) < (i : ℝ) := by positivity
      have hB_nn : 0 ≤ B := add_nonneg
        (mul_nonneg (by linarith) (Real.log_nonneg (by linarith)))
        (mul_nonneg (Nat.cast_nonneg _) hθ₀.le)
      have h_start_le : ∀ ω ∈ S₁ m, stretchActive (ξ ω) (θ ω) m j →
          stretchStartTime (ξ ω) (θ ω) m j ≤ B := fun ω hωS hact ↦ by
        have h1 := stretchStartTime_le_add_mul hact
        have hj_le_K : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hjK
        nlinarith [hωS.2.2.2, hθ₀]
      have h_tail_m := measureReal_inter_stretchActive_and_le_sub_le h
        (L := ⌊(m : ℝ) ^ (c + ε / 2)⌋₊) hB_nn (hS₁_rec m) h_start_le
      set L : ℕ := ⌊(m : ℝ) ^ (c + ε / 2)⌋₊
      have h_1_sub : (1 - Real.exp (-B)) ^ L ≤ Real.exp (-(Real.exp (-B) * (L : ℝ))) := by
        have hq0 : 0 ≤ 1 - Real.exp (-B) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hB_nn))
        have hq_exp : 1 - Real.exp (-B) ≤ Real.exp (-Real.exp (-B)) :=
          (Real.add_one_le_exp (-Real.exp (-B))).trans_eq' (by ring)
        have h1 := pow_le_pow_left₀ hq0 hq_exp L
        rw [← Real.exp_nat_mul, mul_comm (L : ℝ) (-Real.exp (-B)), neg_mul] at h1; exact h1
      have hK_le : (K : ℝ) ≤ c₁ * Real.log (i : ℝ) := Nat.floor_le
        (mul_nonneg hc₁_pos.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ i))))
      have h_expB : (m : ℝ) ^ (-c) / ((i : ℝ) ^ (c₁ * θ₀)) ≤ Real.exp (-B) := by
        have hB_le : B ≤ c * Real.log (m : ℝ) + c₁ * Real.log (i : ℝ) * θ₀ := by
          dsimp [B]; nlinarith [hθ₀]
        rw [div_eq_mul_inv, Real.rpow_neg hm_pos.le, Real.rpow_def_of_pos hm_pos,
          ← Real.exp_neg, Real.rpow_def_of_pos hi_pos, ← Real.exp_neg, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have h_L_ge : (1 / 2 : ℝ) * (m : ℝ) ^ (c + ε / 2) ≤ (L : ℝ) := by
        have h_m_half : (2 : ℝ) ≤ (m : ℝ) ^ (c + ε / 2) :=
          (show (2 : ℝ) ≤ (m : ℝ) ^ (1 : ℝ) by simpa using hm2_real).trans
            (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
        linarith [(Nat.sub_one_lt_floor ((m : ℝ) ^ (c + ε / 2))).le]
      have h_prod_ge : (i : ℝ) ^ (r * (ε / 4)) / ((i : ℝ) ^ (c₁ * θ₀)) ≤
          Real.exp (-B) * (L : ℝ) := by
        have h_i_le_m : (i : ℝ) ^ (r * (ε / 4)) ≤ (m : ℝ) ^ (ε / 4) := by
          rw [Real.rpow_mul hi_pos.le r (ε / 4)]
          exact Real.rpow_le_rpow (by positivity) hm_cond.1 (by positivity)
        have h_half_m : (m : ℝ) ^ (ε / 4) ≤ (1 / 2 : ℝ) * (m : ℝ) ^ (ε / 2) := by
          have h_m_eps4 : (2 : ℝ) ≤ (m : ℝ) ^ (ε / 4) := hir4_ge2.trans h_i_le_m
          have hsq : (m : ℝ) ^ (ε / 2) = (m : ℝ) ^ (ε / 4) * (m : ℝ) ^ (ε / 4) := by
            rw [← Real.rpow_add hm_pos]; congr 1; ring
          nlinarith [Real.rpow_nonneg hm_pos.le (ε / 4)]
        have h_mc : (m : ℝ) ^ (-c) * ((1 / 2 : ℝ) * (m : ℝ) ^ (c + ε / 2)) =
            (1 / 2 : ℝ) * (m : ℝ) ^ (ε / 2) := by
          have hadd : (m : ℝ) ^ (-c) * (m : ℝ) ^ (c + ε / 2) = (m : ℝ) ^ (ε / 2) := by
            rw [← Real.rpow_add hm_pos]; congr 1; ring
          linarith
        have hmul1 : ((m : ℝ) ^ (-c) / ((i : ℝ) ^ (c₁ * θ₀))) *
            ((1 / 2 : ℝ) * (m : ℝ) ^ (c + ε / 2)) ≤ Real.exp (-B) * (L : ℝ) :=
          mul_le_mul h_expB h_L_ge (by positivity) (Real.exp_pos _).le
        rw [div_mul_eq_mul_div, h_mc] at hmul1
        exact (div_le_div_of_nonneg_right (h_i_le_m.trans h_half_m) (by positivity)).trans hmul1
      calc P.real (G_m j m)
          ≤ (1 - Real.exp (-B)) ^ L * P.real (S₁ m ∩ {ω | stretchActive (ξ ω) (θ ω) m j}) :=
            h_tail_m
        _ ≤ Real.exp (-(Real.exp (-B) * (L : ℝ))) *
              P.real {ω | recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞)} :=
            mul_le_mul h_1_sub (measureReal_mono fun _ hω ↦ hω.1.1)
              measureReal_nonneg (Real.exp_pos _).le
        _ ≤ Real.exp (-((i : ℝ) ^ (r * (ε / 4))) / ((i : ℝ) ^ (c₁ * θ₀))) *
              P.real {ω | recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞)} :=
            mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg h_prod_ge)) measureReal_nonneg
    · have hemp : G_m j m = ∅ := Set.eq_empty_of_forall_notMem fun ω ⟨⟨_, h1, h2, _⟩, _⟩ ↦
        hm_cond ⟨h1, h2⟩
      rw [hemp, measureReal_empty]; positivity
  have hG_sum : P.real (⋃ j ∈ Finset.range K, ⋃ m : ℕ, G_m j m) ≤ (c₁ * Real.log (i : ℝ)) *
      Real.exp (-((i : ℝ) ^ (r * (ε / 4))) / ((i : ℝ) ^ (c₁ * θ₀))) := by
    have hterm_j : ∀ j ∈ Finset.range K, P.real (⋃ m : ℕ, G_m j m) ≤
        Real.exp (-((i : ℝ) ^ (r * (ε / 4))) / ((i : ℝ) ^ (c₁ * θ₀))) := fun j hj ↦
      (measureReal_iUnion_le_tsum_of_le (hsumm_fib.mul_left _) (hG_term j hj)).trans <| by
        rw [tsum_mul_left]
        exact (mul_le_mul_of_nonneg_left hsum_fib (Real.exp_pos _).le).trans_eq (mul_one _)
    refine (measureReal_biUnion_finset_le (μ := P) (Finset.range K) _).trans ?_
    calc ∑ j ∈ Finset.range K, P.real (⋃ m : ℕ, G_m j m)
        ≤ ∑ _j ∈ Finset.range K,
            Real.exp (-((i : ℝ) ^ (r * (ε / 4))) / ((i : ℝ) ^ (c₁ * θ₀))) :=
          Finset.sum_le_sum hterm_j
      _ = (K : ℝ) * Real.exp (-((i : ℝ) ^ (r * (ε / 4))) / ((i : ℝ) ^ (c₁ * θ₀))) := by simp
      _ ≤ (c₁ * Real.log (i : ℝ)) *
            Real.exp (-((i : ℝ) ^ (r * (ε / 4))) / ((i : ℝ) ^ (c₁ * θ₀))) :=
          mul_le_mul_of_nonneg_right
            (Nat.floor_le (mul_nonneg hc₁_pos.le
              (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ i)))))
            (Real.exp_pos _).le
  exact (measureReal_mono hBad_sub).trans
    ((measureReal_union_le _ _).trans (add_le_add hF_sum hG_sum))

private lemma cond_rpow_step_poly_alg {i m j₀ : ℕ} {c ε c₁ r : ℝ} (hc1 : 1 ≤ c) (hε : 0 < ε)
    (hc₁_pos : 0 < c₁) (hi : 2 ≤ i) (hm : 2 ≤ m)
    (hir : (i : ℝ) ^ r ≤ (m : ℝ)) (hj₀ : j₀ < ⌊c₁ * Real.log (i : ℝ)⌋₊)
    (hpoly : 4 * c₁ + 4 ≤ (i : ℝ) ^ (r * (ε / 2) - 1)) :
    (m : ℝ) + ((j₀ + 1 : ℕ) : ℝ) * (m : ℝ) ^ (c + ε / 2) ≤ (m : ℝ) ^ (c + ε) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hi_ge1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 1 ≤ i)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hj0_le : ((j₀ + 1 : ℕ) : ℝ) ≤ c₁ * Real.log (i : ℝ) + 1 := by
    have h1 : (j₀ : ℝ) ≤ (⌊c₁ * Real.log (i : ℝ)⌋₊ : ℝ) := by exact_mod_cast hj₀.le
    have h2 : (⌊c₁ * Real.log (i : ℝ)⌋₊ : ℝ) ≤ c₁ * Real.log (i : ℝ) :=
      Nat.floor_le (mul_nonneg hc₁_pos.le (Real.log_nonneg hi_ge1))
    push_cast; linarith
  have h_log_i_le : c₁ * Real.log (i : ℝ) + 1 ≤ (i : ℝ) ^ (r * (ε / 2)) / 2 := by
    have hlogi : Real.log (i : ℝ) ≤ (i : ℝ) := Real.log_le_self hi_pos.le
    have h1 : c₁ * Real.log (i : ℝ) + 1 ≤ (2 * c₁ + 2) * (i : ℝ) := by
      nlinarith [Real.log_nonneg hi_ge1]
    have hsplit : (i : ℝ) ^ (r * (ε / 2)) = (i : ℝ) * (i : ℝ) ^ (r * (ε / 2) - 1) := by
      calc (i : ℝ) ^ (r * (ε / 2)) = (i : ℝ) ^ ((1 : ℝ) + (r * (ε / 2) - 1)) := by congr 1; ring
        _ = (i : ℝ) ^ (1 : ℝ) * (i : ℝ) ^ (r * (ε / 2) - 1) := Real.rpow_add hi_pos _ _
        _ = (i : ℝ) * (i : ℝ) ^ (r * (ε / 2) - 1) := by rw [Real.rpow_one]
    exact h1.trans (by nlinarith)
  have h_m_eps2 : (i : ℝ) ^ (r * (ε / 2)) ≤ (m : ℝ) ^ (ε / 2) := by
    rw [Real.rpow_mul hi_pos.le r (ε / 2)]
    exact Real.rpow_le_rpow (by positivity) hir (by positivity)
  have hadd : (m : ℝ) ^ (c + ε) = (m : ℝ) ^ (c + ε / 2) * (m : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add hm_pos]; congr 1; ring
  have hm_ge_two : (2 : ℝ) ≤ (m : ℝ) ^ (ε / 2) := by
    have h1 : (2 : ℝ) ≤ (i : ℝ) ^ (r * (ε / 2) - 1) := by linarith [hc₁_pos]
    have h2 : (i : ℝ) ^ (r * (ε / 2) - 1) ≤ (i : ℝ) ^ (r * (ε / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hi_ge1 (by linarith)
    exact (h1.trans h2).trans h_m_eps2
  have hm_pow_nn : 0 ≤ (m : ℝ) ^ (c + ε / 2) := Real.rpow_nonneg hm_pos.le _
  have h_m_add : (m : ℝ) ≤ (1 / 2 : ℝ) * (m : ℝ) ^ (c + ε) := by
    have hpow1 : (m : ℝ) ≤ (m : ℝ) ^ (c + ε / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hm_ge1 (by linarith : (1 : ℝ) ≤ c + ε / 2)
    have hle1 : (m : ℝ) ^ (c + ε / 2) * 1 ≤ (m : ℝ) ^ (c + ε / 2) * ((m : ℝ) ^ (ε / 2) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hm_pow_nn
    linarith [hpow1, hle1, hadd]
  have h_m_prod :
      ((j₀ + 1 : ℕ) : ℝ) * (m : ℝ) ^ (c + ε / 2) ≤ (1 / 2 : ℝ) * (m : ℝ) ^ (c + ε) := by
    have h_j_bound : ((j₀ + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ (ε / 2) / 2 :=
      hj0_le.trans (h_log_i_le.trans (div_le_div_of_nonneg_right h_m_eps2 zero_le_two))
    calc ((j₀ + 1 : ℕ) : ℝ) * (m : ℝ) ^ (c + ε / 2)
        ≤ ((m : ℝ) ^ (ε / 2) / 2) * (m : ℝ) ^ (c + ε / 2) :=
          mul_le_mul_of_nonneg_right h_j_bound hm_pow_nn
      _ = (1 / 2 : ℝ) * ((m : ℝ) ^ (c + ε / 2) * (m : ℝ) ^ (ε / 2)) := by ring
      _ = (1 / 2 : ℝ) * (m : ℝ) ^ (c + ε) := by rw [← hadd]
  linarith [h_m_add, h_m_prod]

/-- Conditional polynomial upper bound on consecutive record maxima: under `Δ = 0`, constant
`θ₀ > 0`, and `SecondBurnLogConjectureFor P ξ θ 0 c`, for every `ε > 0`, almost surely
`(recordMax · (i + 1)).toNat ≤ (recordMax · i).toNat ^ (c + ε)` for all sufficiently large `i`. -/
theorem ae_eventually_recordMax_succ_le_rpow_of_secondBurnLogConjecture {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → ℕ → ℕ → ℝ} {θ₀ c ε : ℝ} (hθ₀ : 0 < θ₀)
    (h : IsIndepForestFire P ξ (fun _ _ _ ↦ θ₀) 0)
    (hconj : SecondBurnLogConjectureFor P ξ (fun _ _ _ ↦ θ₀) 0 c) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ i : ℕ in atTop,
      ((recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 (i + 1)).toNat : ℝ) ≤
        ((recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 i).toNat : ℝ) ^ (c + ε) := by
  have := h.isProbabilityMeasure
  let θ : Ω → ℕ → ℕ → ℝ := fun _ _ _ ↦ θ₀
  have hident : ∀ x, IdentDistrib (fun ω ↦ θ ω x 0) (fun ω ↦ θ ω 0 0) P P :=
    fun _ ↦ IdentDistrib.refl aemeasurable_const
  obtain ⟨hc1, hconj_ev⟩ := (secondBurnLogConjectureFor_def P ξ θ 0 c).mp hconj
  obtain ⟨c₁, hc₁_pos, hc₁_pow⟩ := exists_pow_one_sub_exp_neg_floor_mul_log_le hθ₀
  set r : ℝ := (c₁ * θ₀ + 3) / (ε / 4)
  have hr_pos : 0 < r := by positivity
  have h_log_tendsto : Tendsto (fun i : ℕ ↦ c₁ * Real.log (i : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc₁_pos
  have h_tail_poly : Tendsto (fun i : ℕ ↦ (i : ℝ) ^ (r * (ε / 2) - 1)) atTop atTop := by
    have hexp_pos : 0 < r * (ε / 2) - 1 := by
      have hr2 : r * (ε / 2) = 2 * (c₁ * θ₀ + 3) := by
        dsimp [r]; rw [show ε / 2 = 2 * (ε / 4) by ring]; field_simp
      nlinarith [mul_pos hc₁_pos hθ₀]
    exact (tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
  let Bad : ℕ → Set Ω := fun i ↦
    {ω | ∃ m : ℕ, recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞) ∧ (i : ℝ) ^ r ≤ (m : ℝ) ∧ 2 ≤ m ∧
      siteFireTime (ξ ω) (θ ω) 0 (m + 1) 0 ≤ c * Real.log (m : ℝ) + θ₀ ∧
      (stretchActive (ξ ω) (θ ω) m ⌊c₁ * Real.log (i : ℝ)⌋₊ ∨
        ∃ j ∈ Finset.range ⌊c₁ * Real.log (i : ℝ)⌋₊, stretchActive (ξ ω) (θ ω) m j ∧
          ⌊(m : ℝ) ^ (c + ε / 2)⌋₊ ≤
            stretchEndSite (ξ ω) (θ ω) m j - stretchStartSite (ξ ω) (θ ω) m j)}
  have hsum_b : Summable fun i : ℕ ↦ 1 / (i : ℝ) ^ 2 + (c₁ * Real.log (i : ℝ)) *
      Real.exp (-((i : ℝ) ^ (r * (ε / 4))) / ((i : ℝ) ^ (c₁ * θ₀))) := by
    have hr_gt : (c₁ * θ₀ + 2) / (ε / 4) < r := by
      dsimp [r]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hc₁_pos hθ₀]
    have hs1 : Summable fun i : ℕ ↦ 1 / (i : ℝ) ^ 2 := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr one_lt_two
    have hs2 : Summable fun i : ℕ ↦ (c₁ * Real.log (i : ℝ)) *
        Real.exp (-((i : ℝ) ^ (r * (ε / 4))) / ((i : ℝ) ^ (c₁ * θ₀))) := by
      simpa only [mul_assoc] using
        (summable_log_mul_exp_neg_rpow_div_rpow (by positivity) hr_gt).mul_left c₁
    exact hs1.add hs2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 2).and
      ((h_log_tendsto.eventually (eventually_ge_atTop 1)).and
        ((h_tail_poly.eventually (eventually_ge_atTop (4 * c₁ + 4))).and
          (((tendsto_rpow_atTop (by positivity : 0 < r * (ε / 4))).comp
            tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)))))
  have hBad_le : ∀ᶠ i : ℕ in atTop, P.real (Bad i) ≤ 1 / (i : ℝ) ^ 2 + (c₁ * Real.log (i : ℝ)) *
      Real.exp (-((i : ℝ) ^ (r * (ε / 4))) / ((i : ℝ) ^ (c₁ * θ₀))) :=
    eventually_atTop.mpr ⟨N₀, fun i hi ↦
      cond_rpow_step_G_bound hθ₀ h hc1 hε hc₁_pos (hN₀ i hi).1 (hN₀ i hi).2.2.2 hc₁_pow⟩
  filter_upwards [ae_eventually_notMem_of_summable_measureReal hsum_b hBad_le,
    ae_eventually_rpow_le_recordMax hθ₀ h r,
    ae_eventually_siteFireTime_succ_zero_le_siteFireTime_one_add hθ₀ h,
    hconj_ev, ae_strictMono_recordMax_zero_delta h hident,
    ae_forall_fireReach_lt_top_zero_delta h hident,
    ae_all_iff.mpr fun z ↦ ae_all_iff.mpr fun j ↦ h.ae_xi_pos z j,
    ae_all_iff.mpr fun z ↦ ae_all_iff.mpr fun j ↦ h.ae_theta_nonneg z j,
    ae_forall_strictMono_and_tendsto_siteFireTime h.toIsForestFireProcess,
    ae_forall_exists_lt_xi_zero h]
    with ω hev_bad hev_r hev_cap hev_conj ⟨hmono, hfin_rec, _⟩ hfin_reach hξω hθω hsite hstop
  have hunb : ∀ x : ℕ, ∃ k, (x : ℕ∞) ≤ fireReach (ξ ω) (θ ω) 0 k := fun x ↦ by
    obtain ⟨k, _, hk⟩ := (hsite x).2.2.2.2.2 0; exact ⟨k, hk⟩
  filter_upwards [hev_bad, hev_r, hev_cap, hev_conj, eventually_ge_atTop N₀,
    (strictMono_toNat_of_lt_top hmono hfin_rec).tendsto_atTop.eventually (eventually_ge_atTop 2)]
    with i hnot_bad hir hcap hconj_i hiN₀ hm2
  set m := (recordMax (ξ ω) (θ ω) 0 i).toNat
  have hrec_eq : recordMax (ξ ω) (θ ω) 0 i = (m : ℕ∞) := (ENat.natCast_toNat (hfin_rec i).ne).symm
  have hsft_m1 : siteFireTime (ξ ω) (θ ω) 0 (m + 1) 0 ≤ c * Real.log (m : ℝ) + θ₀ :=
    hcap.2.trans (add_le_add hconj_i le_rfl)
  have h_not_act : ¬ stretchActive (ξ ω) (θ ω) m ⌊c₁ * Real.log (i : ℝ)⌋₊ := fun hactK ↦
    hnot_bad ⟨m, hrec_eq, hir, hm2, hsft_m1, Or.inl hactK⟩
  have h_len_lt : ∀ j ∈ Finset.range ⌊c₁ * Real.log (i : ℝ)⌋₊, stretchActive (ξ ω) (θ ω) m j →
      stretchEndSite (ξ ω) (θ ω) m j - stretchStartSite (ξ ω) (θ ω) m j <
        ⌊(m : ℝ) ^ (c + ε / 2)⌋₊ := fun j hj hactj ↦ by
    by_contra! hge; exact hnot_bad ⟨m, hrec_eq, hir, hm2, hsft_m1, Or.inr ⟨j, hj, hactj, hge⟩⟩
  obtain ⟨hc_k₁, hr_k₁⟩ :=
    recordFireIdx_succ_first_at_succ (fun k ↦ (hfin_reach k).ne) hunb hrec_eq
  have hstop_m : ∀ j < ⌊c₁ * Real.log (i : ℝ)⌋₊, stretchActive (ξ ω) (θ ω) m j →
      stretchStartTime (ξ ω) (θ ω) m j < ξ ω (stretchEndSite (ξ ω) (θ ω) m j + 1) 0 := by
    intro j _ _
    have hlt := (exists_lt_xi_iff_lt_xi_stretchExtra (ξ ω)
      (stretchStartSite (ξ ω) (θ ω) m j) (stretchStartTime (ξ ω) (θ ω) m j)).mp (hstop _ _)
    have heq : stretchStartSite (ξ ω) (θ ω) m j + 1 +
        stretchExtra (ξ ω) (stretchStartSite (ξ ω) (θ ω) m j)
          (stretchStartTime (ξ ω) (θ ω) m j) = stretchEndSite (ξ ω) (θ ω) m j + 1 := by
      rw [stretchEndSite_def]; omega
    rwa [heq] at hlt
  obtain ⟨j₀, hj₀, hact_j₀, _, hreach_eq, _⟩ :=
    exists_lt_stretchActive_and_fireReach_eq_of_not_stretchActive hξω hθω hc_k₁ hr_k₁ hstop_m
      h_not_act
  have hm1_eq : (recordMax (ξ ω) (θ ω) 0 (i + 1)).toNat = stretchEndSite (ξ ω) (θ ω) m j₀ := by
    change (recordMax (ξ ω) (fun _ _ ↦ θ₀) 0 (i + 1)).toNat =
      stretchEndSite (ξ ω) (fun _ _ ↦ θ₀) m j₀
    rw [recordMax_def, hreach_eq]; simp
  have h_sum_le : stretchEndSite (ξ ω) (θ ω) m j₀ - m ≤
      (j₀ + 1) * ⌊(m : ℝ) ^ (c + ε / 2)⌋₊ := by
    rw [stretchEndSite_sub_eq_sum (ξ ω) (θ ω) m j₀]
    calc ∑ j ∈ Finset.range (j₀ + 1),
          (stretchEndSite (ξ ω) (θ ω) m j - stretchStartSite (ξ ω) (θ ω) m j + 1)
        ≤ ∑ _j ∈ Finset.range (j₀ + 1), ⌊(m : ℝ) ^ (c + ε / 2)⌋₊ :=
          Finset.sum_le_sum fun j hj ↦ h_len_lt j
            (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hj₀))
            (stretchActive_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hact_j₀)
      _ = (j₀ + 1) * ⌊(m : ℝ) ^ (c + ε / 2)⌋₊ := by simp
  have hm_ge_start : m ≤ stretchEndSite (ξ ω) (θ ω) m j₀ := by
    have := stretchStartSite_le_stretchEndSite (ξ ω) (θ ω) m j₀
    have := add_le_stretchStartSite (ξ ω) (θ ω) m j₀; omega
  have hm1_real : ((recordMax (ξ ω) (θ ω) 0 (i + 1)).toNat : ℝ) ≤
      (m : ℝ) + ((j₀ + 1 : ℕ) : ℝ) * (m : ℝ) ^ (c + ε / 2) := by
    rw [hm1_eq]
    have h1 : (stretchEndSite (ξ ω) (θ ω) m j₀ : ℝ) ≤
        (m : ℝ) + ((j₀ + 1 : ℕ) : ℝ) * (⌊(m : ℝ) ^ (c + ε / 2)⌋₊ : ℝ) := by
      exact_mod_cast (by omega : stretchEndSite (ξ ω) (θ ω) m j₀ ≤
        m + (j₀ + 1) * ⌊(m : ℝ) ^ (c + ε / 2)⌋₊)
    have hfl : (⌊(m : ℝ) ^ (c + ε / 2)⌋₊ : ℝ) ≤ (m : ℝ) ^ (c + ε / 2) :=
      Nat.floor_le (by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) (j₀ + 1)]
  obtain ⟨hi2, _, hpoly_i, _⟩ := hN₀ i hiN₀
  exact hm1_real.trans (cond_rpow_step_poly_alg hc1 hε hc₁_pos hi2 hm2 hir hj₀ hpoly_i)

/-- Conditional logarithmic scaling of first-burn times: under `Δ = 0`, constant `θ₀ > 0`, and
`SecondBurnLogConjecture P ξ (fun _ _ _ ↦ θ₀) 0`, there exists `M > 0` such that almost surely
`siteFireTime · n 0 ≤ M * log n` for all sufficiently large sites `n`. -/
theorem ae_exists_pos_eventually_siteFireTime_le_mul_log_of_secondBurnLogConjecture {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → ℕ → ℕ → ℝ} {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (h : IsIndepForestFire P ξ (fun _ _ _ ↦ θ₀) 0)
    (hconj : SecondBurnLogConjecture P ξ (fun _ _ _ ↦ θ₀) 0) :
    ∃ M > 0, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      siteFireTime (ξ ω) (fun _ _ ↦ θ₀) 0 n 0 ≤ M * Real.log (n : ℝ) := by
  let θ : Ω → ℕ → ℕ → ℝ := fun _ _ _ ↦ θ₀
  have hident : ∀ x, IdentDistrib (fun ω ↦ θ ω x 0) (fun ω ↦ θ ω 0 0) P P :=
    fun _ ↦ IdentDistrib.refl aemeasurable_const
  obtain ⟨c, hc⟩ := (secondBurnLogConjecture_def P ξ θ 0).mp hconj
  have hc1 : 1 ≤ c := ((secondBurnLogConjectureFor_def P ξ θ 0 c).mp hc).1
  refine ⟨2 * (c + 1), by positivity, ?_⟩
  filter_upwards [ae_eventually_recordMax_succ_le_rpow_of_secondBurnLogConjecture hθ₀ h hc
      zero_lt_one,
    ae_eventually_siteFireTime_recordMax_lt_mul_log h hident zero_lt_one,
    ae_strictMono_recordMax_zero_delta h hident,
    ae_all_iff.mpr fun z ↦ ae_all_iff.mpr fun j ↦ h.ae_xi_pos z j,
    ae_all_iff.mpr fun z ↦ ae_all_iff.mpr fun j ↦ h.ae_theta_nonneg z j,
    ae_forall_strictMono_and_tendsto_siteFireTime h.toIsForestFireProcess]
    with ω hev_rec hev_log ⟨hmono, hfin_rec, hrec_unb⟩ hξω hθω hsite
  have htoNat_mono := strictMono_toNat_of_lt_top hmono hfin_rec
  obtain ⟨I₀, hI₀⟩ := eventually_atTop.mp
    ((hev_rec.and hev_log).and (htoNat_mono.tendsto_atTop.eventually (eventually_ge_atTop 2)))
  let M₀ : ℕ := (recordMax (ξ ω) (θ ω) 0 I₀).toNat
  refine eventually_atTop.mpr ⟨M₀, fun n hn ↦ ?_⟩
  have hex_i : ∃ i, n ≤ (recordMax (ξ ω) (θ ω) 0 i).toNat := by
    obtain ⟨i, hi⟩ := hrec_unb n
    rw [← ENat.natCast_toNat (hfin_rec i).ne] at hi; exact ⟨i, Nat.cast_le.mp hi⟩
  let J := Nat.find hex_i
  have hJ_ge : n ≤ (recordMax (ξ ω) (θ ω) 0 J).toNat := Nat.find_spec hex_i
  have hI₀_le_J : I₀ ≤ J := by
    by_contra! hJ_lt
    have hlt_M₀ : (recordMax (ξ ω) (θ ω) 0 J).toNat < M₀ := htoNat_mono hJ_lt; omega
  rcases eq_or_lt_of_le hI₀_le_J with hJI | hI₀_lt
  · have hJ_eq : (recordMax (ξ ω) (θ ω) 0 J).toNat = M₀ := by rw [← hJI]
    have hn_eq : n = M₀ := le_antisymm (hJ_eq ▸ hJ_ge) hn
    have h_log_M₀ := (hI₀ I₀ le_rfl).1.2
    have hM₀_ge2 : 2 ≤ M₀ := (hI₀ I₀ le_rfl).2
    have hlog_nn : 0 ≤ Real.log (M₀ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M₀))
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h_log_M₀; rw [hn_eq]
    exact h_log_M₀.le.trans (mul_le_mul_of_nonneg_right (by linarith) hlog_nn)
  · obtain ⟨i, hi_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
    have hi_ge : I₀ ≤ i := by omega
    have hi_lt : (recordMax (ξ ω) (θ ω) 0 i).toNat < n :=
      not_le.mp (Nat.find_min hex_i (by omega : i < J))
    have hn_le_succ : n ≤ (recordMax (ξ ω) (θ ω) 0 (i + 1)).toNat := by
      rw [show i + 1 = Nat.succ i from rfl, ← hi_eq]; exact hJ_ge
    have h_rec_step := (hI₀ i hi_ge).1.1
    have h_log_step := (hI₀ (i + 1) (by omega)).1.2
    have hm_ge2 : 2 ≤ (recordMax (ξ ω) (θ ω) 0 i).toNat := (hI₀ i hi_ge).2
    have hm1_ge2 : 2 ≤ (recordMax (ξ ω) (θ ω) 0 (i + 1)).toNat := (hI₀ (i + 1) (by omega)).2
    have hm_pos : (0 : ℝ) < ((recordMax (ξ ω) (θ ω) 0 i).toNat : ℝ) := by positivity
    have h_sft_mono : siteFireTime (ξ ω) (θ ω) 0 n 0 ≤
        siteFireTime (ξ ω) (θ ω) 0 (recordMax (ξ ω) (θ ω) 0 (i + 1)).toNat 0 :=
      siteFireTime_mono_left_zero_delta hξω hθω hn_le_succ ((hsite _).1 0)
    have h_log_pow : Real.log ((recordMax (ξ ω) (θ ω) 0 (i + 1)).toNat : ℝ) ≤
        (c + 1) * Real.log ((recordMax (ξ ω) (θ ω) 0 i).toNat : ℝ) := by
      have h1 := Real.log_le_log (by positivity) h_rec_step; rwa [Real.log_rpow hm_pos] at h1
    have h_log_n : Real.log ((recordMax (ξ ω) (θ ω) 0 i).toNat : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hm_pos (by exact_mod_cast hi_lt.le)
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h_log_step
    calc siteFireTime (ξ ω) (θ ω) 0 n 0
        ≤ siteFireTime (ξ ω) (θ ω) 0 (recordMax (ξ ω) (θ ω) 0 (i + 1)).toNat 0 := h_sft_mono
      _ ≤ 2 * Real.log ((recordMax (ξ ω) (θ ω) 0 (i + 1)).toNat : ℝ) := h_log_step.le
      _ ≤ 2 * ((c + 1) * Real.log ((recordMax (ξ ω) (θ ω) 0 i).toNat : ℝ)) := by linarith
      _ = 2 * (c + 1) * Real.log ((recordMax (ξ ω) (θ ω) 0 i).toNat : ℝ) := by ring
      _ ≤ 2 * (c + 1) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left h_log_n (by positivity)

end ConditionalLogScaling

end Papers.arxiv_2411_13419
