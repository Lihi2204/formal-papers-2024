module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elfiatoure, Mohammadali Mohammadi,
   Hien Quoc Ngo, Hyundong Shin, Michail Matthaiou, "Multiple-Target Detection in Cell-Free
   Massive MIMO-Assisted ISAC", arXiv:2404.17263 (v2), https://arxiv.org/abs/2404.17263.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# System Model Definitions for Cell-Free Massive MIMO-Assisted ISAC

Core deterministic definitions, UE grouping rules, precoding indicators, closed-form SINR/SE,
transmit spatial power patterns, MASR metric, and per-AP power constraints from Section II and
Section IV of the paper.

## Main declarations

- `Papers.arxiv_2404_17263.ulaResponse`, `Papers.arxiv_2404_17263.losChannel`: uniform linear
  array steering vector and LoS sensing channel vector.
- `Papers.arxiv_2404_17263.mmseGain`: MMSE channel-estimate variance `γ_{mk}`.
- `Papers.arxiv_2404_17263.IsUEPartition`, `Papers.arxiv_2404_17263.pzfStrongSet`,
  `Papers.arxiv_2404_17263.pzfWeakSet`: strong/weak UE partition and cumulative gain rule.
- `Papers.arxiv_2404_17263.δStrong`, `Papers.arxiv_2404_17263.δWeak`,
  `Papers.arxiv_2404_17263.ζZ`, `Papers.arxiv_2404_17263.ζM`,
  `Papers.arxiv_2404_17263.νCoeff`, `Papers.arxiv_2404_17263.fCoeff`,
  `Papers.arxiv_2404_17263.ϱPaperCoeff`, `Papers.arxiv_2404_17263.ϱTrueCoeff`:
  PZF group indicators and interference variance coefficients.
- `Papers.arxiv_2404_17263.sinrTrue`, `Papers.arxiv_2404_17263.sinrPaper`,
  `Papers.arxiv_2404_17263.spectralEfficiency`, `Papers.arxiv_2404_17263.pAveComClosed`,
  `Papers.arxiv_2404_17263.pAveSenDS`, `Papers.arxiv_2404_17263.pAveSenDST`,
  `Papers.arxiv_2404_17263.masrClosed`, `Papers.arxiv_2404_17263.IsPowerFeasible`.

## Source correspondence

- `Final.tex` (`arXiv:2404.17263v2`):
  - Eq. `(1)`–`(2)`: `losChannel`, `ulaResponse`.
  - Section II-A (`L502`): `mmseGain`.
  - Eq. `(6)`, `(18)`, `(25)`: `pzfStrongSet`, `pzfWeakSet`.
  - Eq. `(16)`, `(19)`, `(24)`–`(28)`: `spectralEfficiency`, `sinrPaper`, `sinrTrue`,
    `pAveComClosed`, `pAveSenDS`, `pAveSenDST`, `masrClosed`.
  - Eq. `(39c)`–`(39d)`: `IsPowerFeasible`.

## Formalization Notes

- Eq. `(19)` (`\label{eq:dLSNIRf}`, `figure*` float) uses receiver-index indicators
  `ζ_m^{Z_k}, ζ_m^{M_k}` in the `k'`-sum instead of transmitter-index indicators
  `δ_{k'}^{S_m}, δ_{k'}^{W_m}` (`sinrTrue` vs `sinrPaper`). Eq. `(28)` (`\label{eq:MASR1}`,
  `figure*` float) has a transpose typo `a_N^†(θ_{t,ml'})` instead of `a_N(θ_{t,ml'})` in the
  sidelobe inner product.
-/

public section

namespace Papers.arxiv_2404_17263

open scoped BigOperators

/-! ### Section 1: Uniform Linear Array Steering Vector and LoS Channel -/

/-- Uniform linear array steering vector `a_N(θ)` with `n`-th entry
`exp(I * (2 * π * d / lam * n * sin θ))` (`0`-indexed `n : Fin N`). -/
noncomputable def ulaResponse (d lam θ : ℝ) (N : ℕ) : Fin N → ℂ :=
  fun n : Fin N ↦
    Complex.exp (Complex.I * ((2 * Real.pi * d / lam * (n : ℝ) * Real.sin θ : ℝ) : ℂ))

lemma ulaResponse_def (d lam θ : ℝ) (N : ℕ) :
    ulaResponse d lam θ N = fun n : Fin N ↦
      Complex.exp (Complex.I * ((2 * Real.pi * d / lam * (n : ℝ) * Real.sin θ : ℝ) : ℂ)) :=
  (rfl)

lemma ulaResponse_apply (d lam θ : ℝ) (N : ℕ) (n : Fin N) :
    ulaResponse d lam θ N n =
      Complex.exp (Complex.I * ((2 * Real.pi * d / lam * (n : ℝ) * Real.sin θ : ℝ) : ℂ)) :=
  (rfl)

/-- Every entry of `ulaResponse d lam θ N` has unit complex modulus. -/
@[simp]
theorem norm_ulaResponse_apply (d lam θ : ℝ) (N : ℕ) (n : Fin N) :
    ‖ulaResponse d lam θ N n‖ = 1 := by
  rw [ulaResponse_apply, mul_comm Complex.I]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Squared Euclidean norm of `ulaResponse d lam θ N` equals the antenna count `N`. -/
theorem sum_norm_sq_ulaResponse (d lam θ : ℝ) (N : ℕ) :
    ∑ n : Fin N, ‖ulaResponse d lam θ N n‖ ^ 2 = (N : ℝ) := by
  simp_rw [norm_ulaResponse_apply, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Hermitian inner product of `ulaResponse d lam θ N` with itself equals `N`. -/
@[simp]
theorem star_ulaResponse_dotProduct_self (d lam θ : ℝ) (N : ℕ) :
    star (ulaResponse d lam θ N) ⬝ᵥ ulaResponse d lam θ N = (N : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  have hterm (n : Fin N) :
      (starRingEnd ℂ) (ulaResponse d lam θ N n) * ulaResponse d lam θ N n = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ulaResponse_apply]
    simp
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Cross-beam inner product norm between two ULA steering vectors is bounded by `N`. -/
theorem norm_dotProduct_ulaResponse_le (d lam θ₁ θ₂ : ℝ) (N : ℕ) :
    ‖star (ulaResponse d lam θ₁ N) ⬝ᵥ ulaResponse d lam θ₂ N‖ ≤ (N : ℝ) := by
  calc
    ‖star (ulaResponse d lam θ₁ N) ⬝ᵥ ulaResponse d lam θ₂ N‖
        = ‖∑ n : Fin N, star (ulaResponse d lam θ₁ N n) * ulaResponse d lam θ₂ N n‖ := rfl
    _ ≤ ∑ n : Fin N, ‖star (ulaResponse d lam θ₁ N n) * ulaResponse d lam θ₂ N n‖ :=
        norm_sum_le _ _
    _ = ∑ _n : Fin N, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [norm_mul, norm_star, norm_ulaResponse_apply, norm_ulaResponse_apply, mul_one]
    _ = (N : ℝ) := by simp

/-- LoS sensing channel vector `ḡ_{ml} = √ζ_{ml} a_N(θ_{t,ml})`. -/
noncomputable def losChannel (ζ d lam θ : ℝ) (N : ℕ) : Fin N → ℂ :=
  (Real.sqrt ζ : ℂ) • ulaResponse d lam θ N

lemma losChannel_def (ζ d lam θ : ℝ) (N : ℕ) :
    losChannel ζ d lam θ N = (Real.sqrt ζ : ℂ) • ulaResponse d lam θ N :=
  (rfl)

@[simp]
lemma losChannel_apply (ζ d lam θ : ℝ) (N : ℕ) (n : Fin N) :
    losChannel ζ d lam θ N n = (Real.sqrt ζ : ℂ) * ulaResponse d lam θ N n :=
  (rfl)

/-! ### Section 2: MMSE Channel Estimation Variance -/

/-- MMSE channel-estimate variance `γ_{mk} = τ_t ρ_t β_{mk}² / (τ_t ρ_t β_{mk} + 1)`. -/
noncomputable def mmseGain (τt ρt β : ℝ) : ℝ :=
  τt * ρt * β ^ 2 / (τt * ρt * β + 1)

lemma mmseGain_def (τt ρt β : ℝ) :
    mmseGain τt ρt β = τt * ρt * β ^ 2 / (τt * ρt * β + 1) :=
  (rfl)

/-- Nonnegativity of `mmseGain` under nonnegative pilot and channel-gain parameters. -/
theorem mmseGain_nonneg {τt ρt β : ℝ} (hτ : 0 ≤ τt) (hρ : 0 ≤ ρt) (hβ : 0 ≤ β) :
    0 ≤ mmseGain τt ρt β := by
  rw [mmseGain_def]
  positivity

/-- Strict positivity of `mmseGain` under positive pilot and channel-gain parameters. -/
theorem mmseGain_pos {τt ρt β : ℝ} (hτ : 0 < τt) (hρ : 0 < ρt) (hβ : 0 < β) :
    0 < mmseGain τt ρt β := by
  rw [mmseGain_def]
  positivity

/-- Estimation error variance `β - γ` equals `β / (τ_t ρ_t β + 1)`. -/
theorem sub_mmseGain_eq {τt ρt β : ℝ} (hden : τt * ρt * β + 1 ≠ 0) :
    β - mmseGain τt ρt β = β / (τt * ρt * β + 1) := by
  rw [mmseGain_def, eq_div_iff hden, sub_mul, div_mul_cancel₀ _ hden]
  ring

/-- Upper bound `γ ≤ β` under nonnegative parameters. -/
theorem mmseGain_le {τt ρt β : ℝ} (hτ : 0 ≤ τt) (hρ : 0 ≤ ρt) (hβ : 0 ≤ β) :
    mmseGain τt ρt β ≤ β := by
  have hden : 0 < τt * ρt * β + 1 := by positivity
  have hdiff : 0 ≤ β - mmseGain τt ρt β := by
    rw [sub_mmseGain_eq hden.ne']
    positivity
  linarith

/-- Strict bound `γ < β` when `τ_t, ρ_t, β > 0`. -/
theorem mmseGain_lt {τt ρt β : ℝ} (hτ : 0 < τt) (hρ : 0 < ρt) (hβ : 0 < β) :
    mmseGain τt ρt β < β := by
  have hden : 0 < τt * ρt * β + 1 := by positivity
  have hdiff : 0 < β - mmseGain τt ρt β := by
    rw [sub_mmseGain_eq hden.ne']
    positivity
  linarith

/-! ### Section 3: Strong/Weak UE Grouping and Indicators -/

/-- Valid per-AP partition of UEs into strong (`S m`) and weak (`W m`) disjoint subsets
covering all UEs `Finset.univ`. -/
def IsUEPartition {M K : ℕ} (S W : Fin M → Finset (Fin K)) : Prop :=
  ∀ m : Fin M, Disjoint (S m) (W m) ∧ S m ∪ W m = Finset.univ

lemma isUEPartition_def {M K : ℕ} (S W : Fin M → Finset (Fin K)) :
    IsUEPartition S W ↔ ∀ m : Fin M, Disjoint (S m) (W m) ∧ S m ∪ W m = Finset.univ :=
  (Iff.rfl)

theorem isUEPartition_iff {M K : ℕ} {S W : Fin M → Finset (Fin K)} :
    IsUEPartition S W ↔ ∀ m : Fin M, Disjoint (S m) (W m) ∧ S m ∪ W m = Finset.univ :=
  (Iff.rfl)

/-- Under `IsUEPartition`, membership in `W m` is equivalent to non-membership in `S m`. -/
theorem IsUEPartition.mem_weak_iff {M K : ℕ} {S W : Fin M → Finset (Fin K)}
    (hP : IsUEPartition S W) (m : Fin M) (k : Fin K) : k ∈ W m ↔ k ∉ S m := by
  obtain ⟨hdisj, hunion⟩ := (isUEPartition_iff.mp hP) m
  constructor
  · intro hkW hkS
    exact Finset.disjoint_left.mp hdisj hkS hkW
  · intro hkS
    have hkU : k ∈ S m ∪ W m := hunion ▸ Finset.mem_univ k
    exact (Finset.mem_union.mp hkU).resolve_left hkS

/-- Under `IsUEPartition`, `(S m).card + (W m).card = K`. -/
theorem IsUEPartition.card_add_card {M K : ℕ} {S W : Fin M → Finset (Fin K)}
    (hP : IsUEPartition S W) (m : Fin M) : (S m).card + (W m).card = K := by
  obtain ⟨hdisj, hunion⟩ := (isUEPartition_iff.mp hP) m
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Cumulative large-scale fading ratio `(∑ k ∈ S, β k) / ∑ k, β k`. -/
noncomputable def cumulativeGainRatio {K : ℕ} (βm : Fin K → ℝ) (S : Finset (Fin K)) : ℝ :=
  (∑ k ∈ S, βm k) / ∑ t : Fin K, βm t

lemma cumulativeGainRatio_def {K : ℕ} (βm : Fin K → ℝ) (S : Finset (Fin K)) :
    cumulativeGainRatio βm S = (∑ k ∈ S, βm k) / ∑ t : Fin K, βm t :=
  (rfl)

/-- Descending list of UE indices sorted by channel gain `βm` (with index tie-breaking). -/
noncomputable def sortedUEList (K : ℕ) (βm : Fin K → ℝ) : List (Fin K) :=
  (List.finRange K).mergeSort (fun i j ↦ @decide (βm j ≤ βm i) (Classical.propDecidable _))

private lemma sortedUEList_sorted {K : ℕ} (βm : Fin K → ℝ) :
    (sortedUEList K βm).Pairwise (fun i j ↦ βm j ≤ βm i) := by
  have hp : (sortedUEList K βm).Pairwise
      (fun i j ↦ @decide (βm j ≤ βm i) (Classical.propDecidable _) = true) := by
    refine List.pairwise_mergeSort ?_ ?_ (List.finRange K)
    · intro a b c hab hbc
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hbc hab
    · intro a b
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (βm b) (βm a)
  exact hp.imp fun h ↦ decide_eq_true_eq.mp h

private lemma mem_sortedUEList {K : ℕ} (βm : Fin K → ℝ) (k : Fin K) :
    k ∈ sortedUEList K βm := by
  have hperm := List.mergeSort_perm (List.finRange K)
    (fun i j ↦ @decide (βm j ≤ βm i) (Classical.propDecidable _))
  exact hperm.mem_iff.mpr (List.mem_finRange k)

/-- Strong UE set selected by taking the smallest prefix of descending channel gains
contributing at least `ϱ%` (`ϱ / 100`) of the total channel gain at AP `m`. -/
noncomputable def pzfStrongSet {K : ℕ} (βm : Fin K → ℝ) (ϱ : ℝ) : Finset (Fin K) :=
  let L := sortedUEList K βm
  let pref := fun r : ℕ ↦ (L.take r).toFinset
  @dite (Finset (Fin K)) (∃ r ≤ L.length, ϱ / 100 ≤ cumulativeGainRatio βm (pref r))
    (Classical.propDecidable _)
    (fun h ↦ pref (@Nat.find (fun r ↦ r ≤ L.length ∧ ϱ / 100 ≤ cumulativeGainRatio βm (pref r))
      (Classical.decPred _) h))
    (fun _ ↦ Finset.univ)

lemma pzfStrongSet_def {K : ℕ} (βm : Fin K → ℝ) (ϱ : ℝ) :
    pzfStrongSet βm ϱ =
      let L := sortedUEList K βm
      let pref := fun r : ℕ ↦ (L.take r).toFinset
      @dite (Finset (Fin K)) (∃ r ≤ L.length, ϱ / 100 ≤ cumulativeGainRatio βm (pref r))
        (Classical.propDecidable _)
        (fun h ↦
          pref (@Nat.find (fun r ↦ r ≤ L.length ∧ ϱ / 100 ≤ cumulativeGainRatio βm (pref r))
            (Classical.decPred _) h))
        (fun _ ↦ Finset.univ) :=
  (rfl)

/-- Weak UE set complementary to `pzfStrongSet`. -/
noncomputable def pzfWeakSet {K : ℕ} (βm : Fin K → ℝ) (ϱ : ℝ) : Finset (Fin K) :=
  Finset.univ \ pzfStrongSet βm ϱ

lemma pzfWeakSet_def {K : ℕ} (βm : Fin K → ℝ) (ϱ : ℝ) :
    pzfWeakSet βm ϱ = Finset.univ \ pzfStrongSet βm ϱ :=
  (rfl)

/-- Per-AP families `(pzfStrongSet (β m) ϱ, pzfWeakSet (β m) ϱ)` form a valid `IsUEPartition`. -/
theorem isUEPartition_pzfStrongSet {M K : ℕ} (β : Fin M → Fin K → ℝ) (ϱ : ℝ) :
    IsUEPartition (fun m ↦ pzfStrongSet (β m) ϱ) (fun m ↦ pzfWeakSet (β m) ϱ) := by
  rw [isUEPartition_iff]
  intro m
  rw [pzfWeakSet_def]
  exact ⟨disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ _)⟩

/-- For positive total channel gain and `ϱ ≤ 100`, `pzfStrongSet` achieves
`cumulativeGainRatio ≥ ϱ / 100`. -/
theorem cumulativeGainRatio_pzfStrongSet_ge {K : ℕ} {βm : Fin K → ℝ} {ϱ : ℝ}
    (hsum : 0 < ∑ t : Fin K, βm t) (hϱ : ϱ ≤ 100) :
    ϱ / 100 ≤ cumulativeGainRatio βm (pzfStrongSet βm ϱ) := by
  rw [pzfStrongSet_def]
  dsimp only
  set L := sortedUEList K βm
  have hfull : (L.take L.length).toFinset = Finset.univ := by
    ext k
    simp [L, mem_sortedUEList]
  have h1 : cumulativeGainRatio βm (L.take L.length).toFinset = 1 := by
    rw [hfull, cumulativeGainRatio_def, div_self hsum.ne']
  have hex : ∃ r ≤ L.length, ϱ / 100 ≤ cumulativeGainRatio βm (L.take r).toFinset :=
    ⟨L.length, le_rfl, h1.symm ▸ by linarith⟩
  split_ifs
  exact (@Nat.find_spec _ (Classical.decPred _) hex).2

/-- Every strong UE in `pzfStrongSet` has channel gain at least as large as every weak UE. -/
theorem le_of_mem_pzfStrongSet_of_not_mem {K : ℕ} (βm : Fin K → ℝ) (ϱ : ℝ)
    {k k' : Fin K} (hk : k ∈ pzfStrongSet βm ϱ) (hk' : k' ∉ pzfStrongSet βm ϱ) :
    βm k' ≤ βm k := by
  rw [pzfStrongSet_def] at hk hk'
  dsimp only at hk hk'
  set L := sortedUEList K βm
  split_ifs at hk hk' with hex
  · set r := @Nat.find _ (Classical.decPred _) hex
    rw [List.mem_toFinset] at hk hk'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hk
    have hi_min : i < min r L.length := by rwa [← List.length_take]
    have hi_len : i < L.length := lt_of_lt_of_le hi_min (Nat.min_le_right r L.length)
    have hik : i < r := lt_of_lt_of_le hi_min (Nat.min_le_left r L.length)
    have hmem_k' : k' ∈ L := mem_sortedUEList βm k'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem_k'
    have hjr : r ≤ j := by
      by_contra hlt
      push Not at hlt
      apply hk'
      rw [List.mem_iff_getElem]
      refine ⟨j, ?_, ?_⟩
      · rw [List.length_take]
        exact lt_min hlt hj
      · exact List.getElem_take
    have hij : i < j := lt_of_lt_of_le hik hjr
    simpa [List.getElem_take] using
      (List.pairwise_iff_getElem.mp (sortedUEList_sorted βm)) i j hi_len hj hij
  · exact absurd (Finset.mem_univ k') hk'

/-- Indicator `δ_k^{S_m}` (`1` if `k ∈ S m`, `0` otherwise). -/
noncomputable def δStrong {M K : ℕ} (S : Fin M → Finset (Fin K)) (m : Fin M) (k : Fin K) : ℝ :=
  @ite ℝ (k ∈ S m) (Classical.propDecidable _) 1 0

lemma δStrong_def {M K : ℕ} (S : Fin M → Finset (Fin K)) (m : Fin M) (k : Fin K) :
    δStrong S m k = @ite ℝ (k ∈ S m) (Classical.propDecidable _) 1 0 :=
  (rfl)

/-- Indicator `δ_k^{W_m}` (`1` if `k ∈ W m`, `0` otherwise). -/
noncomputable def δWeak {M K : ℕ} (W : Fin M → Finset (Fin K)) (m : Fin M) (k : Fin K) : ℝ :=
  @ite ℝ (k ∈ W m) (Classical.propDecidable _) 1 0

lemma δWeak_def {M K : ℕ} (W : Fin M → Finset (Fin K)) (m : Fin M) (k : Fin K) :
    δWeak W m k = @ite ℝ (k ∈ W m) (Classical.propDecidable _) 1 0 :=
  (rfl)

/-- Indicator `ζ_m^{Z_k}` (`1` if `m ∈ Z_k`, i.e., `k ∈ S m`, `0` otherwise). -/
noncomputable def ζZ {M K : ℕ} (S : Fin M → Finset (Fin K)) (k : Fin K) (m : Fin M) : ℝ :=
  δStrong S m k

lemma ζZ_def {M K : ℕ} (S : Fin M → Finset (Fin K)) (k : Fin K) (m : Fin M) :
    ζZ S k m = δStrong S m k :=
  (rfl)

/-- Indicator `ζ_m^{M_k}` (`1` if `m ∈ M_k`, i.e., `k ∈ W m`, `0` otherwise). -/
noncomputable def ζM {M K : ℕ} (W : Fin M → Finset (Fin K)) (k : Fin K) (m : Fin M) : ℝ :=
  δWeak W m k

lemma ζM_def {M K : ℕ} (W : Fin M → Finset (Fin K)) (k : Fin K) (m : Fin M) :
    ζM W k m = δWeak W m k :=
  (rfl)

@[simp]
lemma δStrong_of_mem {M K : ℕ} {S : Fin M → Finset (Fin K)} {m : Fin M} {k : Fin K}
    (hk : k ∈ S m) : δStrong S m k = 1 := by
  simp [δStrong_def, hk]

@[simp]
lemma δStrong_of_not_mem {M K : ℕ} {S : Fin M → Finset (Fin K)} {m : Fin M} {k : Fin K}
    (hk : k ∉ S m) : δStrong S m k = 0 := by
  simp [δStrong_def, hk]

@[simp]
lemma δWeak_of_mem {M K : ℕ} {W : Fin M → Finset (Fin K)} {m : Fin M} {k : Fin K}
    (hk : k ∈ W m) : δWeak W m k = 1 := by
  simp [δWeak_def, hk]

@[simp]
lemma δWeak_of_not_mem {M K : ℕ} {W : Fin M → Finset (Fin K)} {m : Fin M} {k : Fin K}
    (hk : k ∉ W m) : δWeak W m k = 0 := by
  simp [δWeak_def, hk]

@[simp]
lemma ζZ_eq_δStrong {M K : ℕ} (S : Fin M → Finset (Fin K)) (k : Fin K) (m : Fin M) :
    ζZ S k m = δStrong S m k :=
  (rfl)

@[simp]
lemma ζM_eq_δWeak {M K : ℕ} (W : Fin M → Finset (Fin K)) (k : Fin K) (m : Fin M) :
    ζM W k m = δWeak W m k :=
  (rfl)

lemma δStrong_nonneg {M K : ℕ} (S : Fin M → Finset (Fin K)) (m : Fin M) (k : Fin K) :
    0 ≤ δStrong S m k := by
  rw [δStrong_def]
  split_ifs <;> norm_num

lemma δWeak_nonneg {M K : ℕ} (W : Fin M → Finset (Fin K)) (m : Fin M) (k : Fin K) :
    0 ≤ δWeak W m k := by
  rw [δWeak_def]
  split_ifs <;> norm_num

lemma δStrong_le_one {M K : ℕ} (S : Fin M → Finset (Fin K)) (m : Fin M) (k : Fin K) :
    δStrong S m k ≤ 1 := by
  rw [δStrong_def]
  split_ifs <;> norm_num

lemma δWeak_le_one {M K : ℕ} (W : Fin M → Finset (Fin K)) (m : Fin M) (k : Fin K) :
    δWeak W m k ≤ 1 := by
  rw [δWeak_def]
  split_ifs <;> norm_num

lemma IsUEPartition.δStrong_add_δWeak {M K : ℕ} {S W : Fin M → Finset (Fin K)}
    (hP : IsUEPartition S W) (m : Fin M) (k : Fin K) :
    δStrong S m k + δWeak W m k = 1 := by
  by_cases hk : k ∈ S m
  · have hW : k ∉ W m := by rw [hP.mem_weak_iff]; exact not_not.mpr hk
    simp [hk, hW]
  · have hW : k ∈ W m := (hP.mem_weak_iff m k).mpr hk
    simp [hk, hW]

lemma IsUEPartition.δStrong_mul_δWeak {M K : ℕ} {S W : Fin M → Finset (Fin K)}
    (hP : IsUEPartition S W) (m : Fin M) (k : Fin K) :
    δStrong S m k * δWeak W m k = 0 := by
  by_cases hk : k ∈ S m
  · have hW : k ∉ W m := by rw [hP.mem_weak_iff]; exact not_not.mpr hk
    simp [hk, hW]
  · simp [hk]

/-- Power scaling factor `ν_{mk} = δ_k^{S_m} / (N - |S_m|) + N δ_k^{W_m}`. -/
noncomputable def νCoeff {M K : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (m : Fin M) (k : Fin K) : ℝ :=
  δStrong S m k / ((N : ℝ) - ((S m).card : ℝ)) + (N : ℝ) * δWeak W m k

lemma νCoeff_def {M K : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ) (m : Fin M) (k : Fin K) :
    νCoeff S W N m k =
      δStrong S m k / ((N : ℝ) - ((S m).card : ℝ)) + (N : ℝ) * δWeak W m k :=
  (rfl)

/-- Signal-gain multiplier `f_{mk} = ζ_m^{Z_k} + N ζ_m^{M_k}`. -/
noncomputable def fCoeff {M K : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (m : Fin M) (k : Fin K) : ℝ :=
  ζZ S k m + (N : ℝ) * ζM W k m

lemma fCoeff_def {M K : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ) (m : Fin M) (k : Fin K) :
    fCoeff S W N m k = ζZ S k m + (N : ℝ) * ζM W k m :=
  (rfl)

/-- Paper's interference variance factor `ϱ_{mk}` from Eq. `(19)` / `(42a)`. -/
noncomputable def ϱPaperCoeff {M K : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (β γ : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K) : ℝ :=
  ζZ S k m * ((β m k - γ m k) / ((N : ℝ) - ((S m).card : ℝ))) + ζM W k m * ((N : ℝ) * β m k)

lemma ϱPaperCoeff_def {M K : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (β γ : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K) :
    ϱPaperCoeff S W N β γ m k =
      ζZ S k m * ((β m k - γ m k) / ((N : ℝ) - ((S m).card : ℝ))) +
        ζM W k m * ((N : ℝ) * β m k) :=
  (rfl)

/-- Repaired exact PZF interference variance factor depending on both receiver `k` and
precoded UE `k'`. -/
noncomputable def ϱTrueCoeff {M K : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (β γ : Fin M → Fin K → ℝ) (m : Fin M) (k k' : Fin K) : ℝ :=
  δStrong S m k' * ((β m k - δStrong S m k * γ m k) / ((N : ℝ) - ((S m).card : ℝ))) +
    δWeak W m k' * ((N : ℝ) * β m k)

lemma ϱTrueCoeff_def {M K : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (β γ : Fin M → Fin K → ℝ) (m : Fin M) (k k' : Fin K) :
    ϱTrueCoeff S W N β γ m k k' =
      δStrong S m k' * ((β m k - δStrong S m k * γ m k) / ((N : ℝ) - ((S m).card : ℝ))) +
        δWeak W m k' * ((N : ℝ) * β m k) :=
  (rfl)

theorem νCoeff_nonneg {M K : ℕ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    (hN : ∀ m, (S m).card < N) (m : Fin M) (k : Fin K) : 0 ≤ νCoeff S W N m k := by
  rw [νCoeff_def]
  have hsub : (0 : ℝ) < (N : ℝ) - ((S m).card : ℝ) := by
    have : ((S m).card : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (hN m)
    linarith
  have h1 := δStrong_nonneg S m k
  have h2 := δWeak_nonneg W m k
  positivity

theorem fCoeff_pos {M K : ℕ} {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W)
    {N : ℕ} (hN : 0 < N) (m : Fin M) (k : Fin K) : 0 < fCoeff S W N m k := by
  rw [fCoeff_def, ζZ_eq_δStrong, ζM_eq_δWeak]
  by_cases hk : k ∈ S m
  · have hW : k ∉ W m := by rw [hP.mem_weak_iff]; exact not_not.mpr hk
    simp [hk, hW]
  · have hW : k ∈ W m := (hP.mem_weak_iff m k).mpr hk
    simp only [δStrong_of_not_mem hk, δWeak_of_mem hW, mul_one, zero_add]
    exact Nat.cast_pos.mpr hN

theorem ϱTrueCoeff_nonneg {M K : ℕ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    (hN : ∀ m, (S m).card < N) {β γ : Fin M → Fin K → ℝ}
    (hβ : ∀ m k, 0 ≤ β m k) (hγ : ∀ m k, γ m k ≤ β m k)
    (m : Fin M) (k k' : Fin K) : 0 ≤ ϱTrueCoeff S W N β γ m k k' := by
  rw [ϱTrueCoeff_def]
  have hsub : (0 : ℝ) < (N : ℝ) - ((S m).card : ℝ) := by
    have : ((S m).card : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (hN m)
    linarith
  have hnum : 0 ≤ β m k - δStrong S m k * γ m k := by
    by_cases hk : k ∈ S m
    · simp [hk, hγ m k]
    · simp [hk, hβ m k]
  have h1 := δStrong_nonneg S m k'
  have h2 := δWeak_nonneg W m k'
  have hβmk := hβ m k
  positivity

/-! ### Section 4: Closed-Form SINR, Spectral Efficiency, Power Patterns, and MASR -/

/-- Closed-form effective downlink SINR parameterized by interference coefficients `ϱ`. -/
noncomputable def sinrFromCoeff {M K L : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ρ : ℝ) (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (k : Fin K) : ℝ :=
  (ρ * (∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2) /
    (ρ * ∑ m : Fin M, ∑ k' : Fin K, a m * ηc m k' * γ m k' * ϱ m k k' +
      ρ * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * (1 - a m) * β m k + 1)

lemma sinrFromCoeff_def {M K L : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ρ : ℝ) (β γ : Fin M → Fin K → ℝ) (ϱ : Fin M → Fin K → Fin K → ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (k : Fin K) :
    sinrFromCoeff S W N ρ β γ ϱ a ηc ηs k =
      (ρ * (∑ m : Fin M, Real.sqrt (a m * ηc m k) * γ m k * fCoeff S W N m k) ^ 2) /
        (ρ * ∑ m : Fin M, ∑ k' : Fin K, a m * ηc m k' * γ m k' * ϱ m k k' +
          ρ * ∑ m : Fin M, ∑ l : Fin L, ηs m l * (N : ℝ) * (1 - a m) * β m k + 1) :=
  (rfl)

/-- Exact (repaired) closed-form downlink SINR for UE `k` under PZF precoding. -/
noncomputable def sinrTrue {M K L : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ρ : ℝ) (β γ : Fin M → Fin K → ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (k : Fin K) : ℝ :=
  sinrFromCoeff S W N ρ β γ (ϱTrueCoeff S W N β γ) a ηc ηs k

lemma sinrTrue_def {M K L : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ρ : ℝ) (β γ : Fin M → Fin K → ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (k : Fin K) :
    sinrTrue S W N ρ β γ a ηc ηs k =
      sinrFromCoeff S W N ρ β γ (ϱTrueCoeff S W N β γ) a ηc ηs k :=
  (rfl)

/-- Paper's Eq. `(19)` closed-form downlink SINR expression using `ϱPaperCoeff`. -/
noncomputable def sinrPaper {M K L : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ρ : ℝ) (β γ : Fin M → Fin K → ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (k : Fin K) : ℝ :=
  sinrFromCoeff S W N ρ β γ (fun m k _ ↦ ϱPaperCoeff S W N β γ m k) a ηc ηs k

lemma sinrPaper_def {M K L : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ρ : ℝ) (β γ : Fin M → Fin K → ℝ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (ηs : Fin M → Fin L → ℝ) (k : Fin K) :
    sinrPaper S W N ρ β γ a ηc ηs k =
      sinrFromCoeff S W N ρ β γ (fun m k _ ↦ ϱPaperCoeff S W N β γ m k) a ηc ηs k :=
  (rfl)

/-- Downlink spectral efficiency `(1 - τ_t / τ) * log₂(1 + SINR_k)` from Eq. `(16)`. -/
noncomputable def spectralEfficiency (τ τt sinr : ℝ) : ℝ :=
  (1 - τt / τ) * Real.logb 2 (1 + sinr)

lemma spectralEfficiency_def (τ τt sinr : ℝ) :
    spectralEfficiency τ τt sinr = (1 - τt / τ) * Real.logb 2 (1 + sinr) :=
  (rfl)

/-- Nonnegativity of `spectralEfficiency` when `τ_t ≤ τ` (`0 < τ`) and `0 ≤ sinr`. -/
theorem spectralEfficiency_nonneg {τ τt sinr : ℝ} (hτ : 0 < τ) (hτt : τt ≤ τ)
    (hsinr : 0 ≤ sinr) : 0 ≤ spectralEfficiency τ τt sinr := by
  rw [spectralEfficiency_def]
  have h1 : 0 ≤ 1 - τt / τ := sub_nonneg.mpr ((div_le_one hτ).mpr hτt)
  have h2 : 0 ≤ Real.logb 2 (1 + sinr) := Real.logb_nonneg (by norm_num) (by linarith)
  exact mul_nonneg h1 h2

/-- Closed-form average communication transmit power pattern `P^{ave}_{Com}` from Eq. `(24)`. -/
noncomputable def pAveComClosed {M K : ℕ} (ρ : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (γ : Fin M → Fin K → ℝ) : ℝ :=
  ρ * ∑ m : Fin M, ∑ k : Fin K, a m * ηc m k * γ m k * νCoeff S W N m k

lemma pAveComClosed_def {M K : ℕ} (ρ : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ) (γ : Fin M → Fin K → ℝ) :
    pAveComClosed ρ S W N a ηc γ =
      ρ * ∑ m : Fin M, ∑ k : Fin K, a m * ηc m k * γ m k * νCoeff S W N m k :=
  (rfl)

/-- Closed-form desired sensing power pattern `P^{ave}_{Sen,DS}(θ_{t,ml})` from Eq. `(27)`. -/
noncomputable def pAveSenDS {M L : ℕ} (ρ : ℝ) (N : ℕ)
    (a : Fin M → ℝ) (ηs : Fin M → Fin L → ℝ) (l : Fin L) : ℝ :=
  ρ * (N : ℝ) ^ 2 * ∑ m : Fin M, (1 - a m) * ηs m l

lemma pAveSenDS_def {M L : ℕ} (ρ : ℝ) (N : ℕ)
    (a : Fin M → ℝ) (ηs : Fin M → Fin L → ℝ) (l : Fin L) :
    pAveSenDS ρ N a ηs l = ρ * (N : ℝ) ^ 2 * ∑ m : Fin M, (1 - a m) * ηs m l :=
  (rfl)

/-- Closed-form sensing distortion pattern `P^{ave}_{Sen,DST}(θ_{t,ml})` from Eq. `(27)`. -/
noncomputable def pAveSenDST {M L : ℕ} (ρ d lam : ℝ) (N : ℕ) (θ : Fin M → Fin L → ℝ)
    (a : Fin M → ℝ) (ηs : Fin M → Fin L → ℝ) (l : Fin L) : ℝ :=
  ρ * ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
    (1 - a m) * ηs m l' * ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ
      ulaResponse d lam (θ m l') N‖ ^ 2

lemma pAveSenDST_def {M L : ℕ} (ρ d lam : ℝ) (N : ℕ) (θ : Fin M → Fin L → ℝ)
    (a : Fin M → ℝ) (ηs : Fin M → Fin L → ℝ) (l : Fin L) :
    pAveSenDST ρ d lam N θ a ηs l =
      ρ * ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
        (1 - a m) * ηs m l' * ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ
          ulaResponse d lam (θ m l') N‖ ^ 2 :=
  (rfl)

/-- Closed-form mainlobe-to-average-sidelobe ratio `MASR_l` from Eq. `(28)` (with `a_N(θ_{t,ml'})`
conjugation typo repaired). -/
noncomputable def masrClosed {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (l : Fin L) : ℝ :=
  (∑ m : Fin M, (1 - a m) * (N : ℝ) ^ 2 * ηs m l) /
    (∑ m : Fin M, ∑ k : Fin K, a m * ηc m k * γ m k * νCoeff S W N m k +
      ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
        (1 - a m) * ηs m l' * ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ
          ulaResponse d lam (θ m l') N‖ ^ 2)

lemma masrClosed_def {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (l : Fin L) :
    masrClosed d lam S W N θ a ηc ηs γ l =
      (∑ m : Fin M, (1 - a m) * (N : ℝ) ^ 2 * ηs m l) /
        (∑ m : Fin M, ∑ k : Fin K, a m * ηc m k * γ m k * νCoeff S W N m k +
          ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
            (1 - a m) * ηs m l' * ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ
              ulaResponse d lam (θ m l') N‖ ^ 2) :=
  (rfl)

/-- Normalized C-AP power sum `∑_{k ∈ K} η^c_{mk} γ_{mk} ν_{mk}` at AP `m`. -/
noncomputable def cAPPowerSum {M K : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ηc : Fin M → Fin K → ℝ) (γ : Fin M → Fin K → ℝ) (m : Fin M) : ℝ :=
  ∑ k : Fin K, ηc m k * γ m k * νCoeff S W N m k

lemma cAPPowerSum_def {M K : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (ηc : Fin M → Fin K → ℝ) (γ : Fin M → Fin K → ℝ) (m : Fin M) :
    cAPPowerSum S W N ηc γ m = ∑ k : Fin K, ηc m k * γ m k * νCoeff S W N m k :=
  (rfl)

/-- Normalized S-AP power sum `∑_{l ∈ L} η^s_{ml}` at AP `m`. -/
def sAPPowerSum {M L : ℕ} (ηs : Fin M → Fin L → ℝ) (m : Fin M) : ℝ :=
  ∑ l : Fin L, ηs m l

lemma sAPPowerSum_def {M L : ℕ} (ηs : Fin M → Fin L → ℝ) (m : Fin M) :
    sAPPowerSum ηs m = ∑ l : Fin L, ηs m l :=
  (rfl)

/-- Per-AP transmit power constraints Eqs. `(39c)`–`(39d)`. -/
def IsPowerFeasible {M K L : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (γ : Fin M → Fin K → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) : Prop :=
  (∀ m : Fin M, cAPPowerSum S W N ηc γ m ≤ a m) ∧
    (∀ m : Fin M, sAPPowerSum ηs m ≤ (1 - a m) / (N : ℝ))

lemma isPowerFeasible_def {M K L : ℕ} (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (γ : Fin M → Fin K → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) :
    IsPowerFeasible S W N γ a ηc ηs ↔
      (∀ m : Fin M, cAPPowerSum S W N ηc γ m ≤ a m) ∧
        (∀ m : Fin M, sAPPowerSum ηs m ≤ (1 - a m) / (N : ℝ)) :=
  (Iff.rfl)

theorem isPowerFeasible_iff {M K L : ℕ} {S W : Fin M → Finset (Fin K)} {N : ℕ}
    {γ : Fin M → Fin K → ℝ} {a : Fin M → ℝ} {ηc : Fin M → Fin K → ℝ}
    {ηs : Fin M → Fin L → ℝ} :
    IsPowerFeasible S W N γ a ηc ηs ↔
      (∀ m : Fin M, cAPPowerSum S W N ηc γ m ≤ a m) ∧
        (∀ m : Fin M, sAPPowerSum ηs m ≤ (1 - a m) / (N : ℝ)) :=
  (Iff.rfl)

/-! ### Section 5: Intended-Domain Non-Vacuity Witness -/

/-- Non-degenerate `M = 2, K = 2, L = 2, N = 3` witness with `0 < |S_0| < K`, one C-AP (`a 0 = 1`),
one S-AP (`a 1 = 0`), positive SINR, and positive MASR. -/
theorem exists_isacSystem_nonvacuity_witness :
    ∃ (β : Fin 2 → Fin 2 → ℝ) (θ : Fin 2 → Fin 2 → ℝ) (S W : Fin 2 → Finset (Fin 2))
      (a : Fin 2 → ℝ) (ηc ηs : Fin 2 → Fin 2 → ℝ),
      (∀ m k, 0 < β m k) ∧
      IsUEPartition S W ∧
      (0 < (S 0).card ∧ (S 0).card < 2) ∧
      (∀ m, (S m).card < 3) ∧
      IsPowerFeasible S W 3 (fun m k ↦ mmseGain 4 1 (β m k)) a ηc ηs ∧
      (∀ k, 0 < sinrTrue S W 3 1 β (fun m k ↦ mmseGain 4 1 (β m k)) a ηc ηs k) ∧
      (∀ l, 0 < masrClosed 1 2 S W 3 θ a ηc ηs (fun m k ↦ mmseGain 4 1 (β m k)) l) := by
  let β : Fin 2 → Fin 2 → ℝ := fun _ k ↦ if k = 0 then 2 else 1 / 2
  let θ : Fin 2 → Fin 2 → ℝ := fun _ l ↦ if l = 0 then 0 else Real.pi / 2
  let S : Fin 2 → Finset (Fin 2) := fun _ ↦ {0}
  let W : Fin 2 → Finset (Fin 2) := fun _ ↦ {1}
  let a : Fin 2 → ℝ := ![1, 0]
  let ηc : Fin 2 → Fin 2 → ℝ := fun m _ ↦ if m = 0 then 1 / 12 else 0
  let ηs : Fin 2 → Fin 2 → ℝ := fun m _ ↦ if m = 1 then 1 / 6 else 0
  refine ⟨β, θ, S, W, a, ηc, ηs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m k; fin_cases k <;> simp [β]
  · rw [isUEPartition_iff]; intro m; constructor <;> decide
  · decide
  · intro m; decide
  · rw [isPowerFeasible_iff]
    constructor
    · intro m
      fin_cases m
      · simp [cAPPowerSum_def, νCoeff_def, β, S, W, a, ηc, mmseGain_def]; norm_num
      · simp [cAPPowerSum_def, νCoeff_def, β, S, W, a, ηc, mmseGain_def]
    · intro m
      fin_cases m
      · simp [sAPPowerSum_def, a, ηs]
      · simp [sAPPowerSum_def, a, ηs]; norm_num
  · intro k
    have hγ0 : 0 < mmseGain 4 1 (β 0 0) := mmseGain_pos (by norm_num) (by norm_num) (by simp [β])
    have hγ1 : 0 < mmseGain 4 1 (β 0 1) := mmseGain_pos (by norm_num) (by norm_num) (by simp [β])
    have hγ0le : mmseGain 4 1 (β 0 0) ≤ β 0 0 :=
      mmseGain_le (by norm_num) (by norm_num) (by simp [β])
    have hγ1le : mmseGain 4 1 (β 0 1) ≤ β 0 1 :=
      mmseGain_le (by norm_num) (by norm_num) (by simp [β])
    have hϱ (m k₁ k₂ : Fin 2) :
        0 ≤ ϱTrueCoeff S W 3 β (fun m k ↦ mmseGain 4 1 (β m k)) m k₁ k₂ :=
      ϱTrueCoeff_nonneg (fun _ ↦ by decide) (fun _ j ↦ by fin_cases j <;> simp [β])
        (fun _ j ↦ mmseGain_le (by norm_num) (by norm_num) (by fin_cases j <;> simp [β]))
        m k₁ k₂
    rw [sinrTrue_def, sinrFromCoeff_def]
    refine div_pos ?_ ?_
    · fin_cases k
      · have hs : 0 < ∑ m : Fin 2, Real.sqrt (a m * ηc m 0) * mmseGain 4 1 (β m 0) *
            fCoeff S W 3 m 0 := by
          simp only [Fin.sum_univ_two, Fin.isValue]
          have ha0 : a 0 = 1 := rfl
          have ha1 : a 1 = 0 := rfl
          have hηc0 : ηc 0 0 = 1 / 12 := rfl
          have hηc1 : ηc 1 0 = 0 := rfl
          have hf0 : fCoeff S W 3 0 0 = 1 := by simp [fCoeff_def, S, W]
          rw [ha0, ha1, hηc0, hηc1, hf0]
          have hz : Real.sqrt (0 * (0 : ℝ)) = 0 := by norm_num
          rw [hz, zero_mul, zero_mul, add_zero]
          exact mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hγ0) (by norm_num)
        change 0 < (1 : ℝ) * (∑ m : Fin 2, Real.sqrt (a m * ηc m 0) * mmseGain 4 1 (β m 0) *
            fCoeff S W 3 m 0) ^ 2
        exact mul_pos one_pos (sq_pos_of_pos hs)
      · have hs : 0 < ∑ m : Fin 2, Real.sqrt (a m * ηc m 1) * mmseGain 4 1 (β m 1) *
            fCoeff S W 3 m 1 := by
          simp only [Fin.sum_univ_two, Fin.isValue]
          have ha0 : a 0 = 1 := rfl
          have ha1 : a 1 = 0 := rfl
          have hηc0 : ηc 0 1 = 1 / 12 := rfl
          have hηc1 : ηc 1 1 = 0 := rfl
          have hf0 : fCoeff S W 3 0 1 = 3 := by simp [fCoeff_def, S, W]
          rw [ha0, ha1, hηc0, hηc1, hf0]
          have hz : Real.sqrt (0 * (0 : ℝ)) = 0 := by norm_num
          rw [hz, zero_mul, zero_mul, add_zero]
          exact mul_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hγ1) (by norm_num)
        change 0 < (1 : ℝ) * (∑ m : Fin 2, Real.sqrt (a m * ηc m 1) * mmseGain 4 1 (β m 1) *
            fCoeff S W 3 m 1) ^ 2
        exact mul_pos one_pos (sq_pos_of_pos hs)
    · have hc : 0 ≤ ∑ m : Fin 2, ∑ k' : Fin 2, a m * ηc m k' * mmseGain 4 1 (β m k') *
          ϱTrueCoeff S W 3 β (fun m k ↦ mmseGain 4 1 (β m k)) m k k' := by
        refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun k' _ ↦ ?_
        have ha : 0 ≤ a m := by fin_cases m <;> norm_num [a]
        have hη : 0 ≤ ηc m k' := by fin_cases m <;> norm_num [ηc]
        have hγ : 0 ≤ mmseGain 4 1 (β m k') :=
          mmseGain_nonneg (by norm_num) (by norm_num) (by fin_cases k' <;> simp [β])
        exact mul_nonneg (mul_nonneg (mul_nonneg ha hη) hγ) (hϱ m k k')
      have hs : 0 ≤ ∑ m : Fin 2, ∑ l : Fin 2, ηs m l * (3 : ℝ) * (1 - a m) * β m k := by
        refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun l _ ↦ ?_
        have ha : 0 ≤ 1 - a m := by fin_cases m <;> norm_num [a]
        have hη : 0 ≤ ηs m l := by fin_cases m <;> norm_num [ηs]
        have hβ : 0 ≤ β m k := by fin_cases k <;> simp [β]
        positivity
      push_cast
      linarith
  · intro l
    have hγ0 : 0 < mmseGain 4 1 (β 0 0) := mmseGain_pos (by norm_num) (by norm_num) (by simp [β])
    have hγ1 : 0 < mmseGain 4 1 (β 0 1) := mmseGain_pos (by norm_num) (by norm_num) (by simp [β])
    rw [masrClosed_def]
    refine div_pos ?_ ?_
    · fin_cases l <;> simp [a, ηs]
    · have hν0 : 0 < νCoeff S W 3 0 0 := by simp [νCoeff_def, S, W]
      have hν1 : 0 < νCoeff S W 3 0 1 := by simp [νCoeff_def, S, W]
      have hcom : 0 < ∑ m : Fin 2, ∑ k : Fin 2,
          a m * ηc m k * mmseGain 4 1 (β m k) * νCoeff S W 3 m k := by
        simp only [Fin.sum_univ_two, Fin.isValue]
        have ha0 : a 0 = 1 := rfl
        have ha1 : a 1 = 0 := rfl
        have hηc0 : ∀ k, ηc 0 k = 1 / 12 := fun _ ↦ rfl
        have hηc1 : ∀ k, ηc 1 k = 0 := fun _ ↦ rfl
        rw [ha0, ha1]
        simp only [hηc0, hηc1]
        nlinarith [hγ0, hγ1, hν0, hν1]
      have hsdl : 0 ≤ ∑ m : Fin 2, ∑ l' ∈ Finset.univ.erase l,
          (1 - a m) * ηs m l' *
            ‖star (ulaResponse 1 2 (θ m l) 3) ⬝ᵥ ulaResponse 1 2 (θ m l') 3‖ ^ 2 := by
        refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun l' _ ↦ ?_
        have ha : 0 ≤ 1 - a m := by fin_cases m <;> norm_num [a]
        have hη : 0 ≤ ηs m l' := by fin_cases m <;> norm_num [ηs]
        positivity
      linarith

end Papers.arxiv_2404_17263
