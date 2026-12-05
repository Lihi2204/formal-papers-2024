module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milad Abolpour, MohammadJavad Salehi, Soheil Mohajer, Seyed Pooya Shariatpanahi, and Antti Tölli,
"Coded Multi-User Information Retrieval with a Multi-Antenna Helper Node", arXiv:2402.00465 (v1),
https://arxiv.org/abs/2402.00465v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2402_00465/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2402_00465.Defs

/-!
# High-SNR Normalized Delivery Time Limit and Reference Strategies A and B

This module formalizes the high-SNR asymptotic limit derivation of normalized delivery time (NDT)
(`\label{eq: TUL highSNR def.}` to `\label{eq: T UL def.}`) and the baseline Reference Strategies A
and B, together with strict and non-strict
NDT comparisons against the proposed joint spatial-multiplexing and coded-caching UL-DL scheme
(including the `K = 10`, `L = 4` regime plotted in Fig. 2) for Abolpour, Salehi, Mohajer,
Shariatpanahi, and Tölli, *Coded Multi-User Information Retrieval with a Multi-Antenna Helper Node*
(`arXiv:2402.00465v1`), proved under standard Lean axioms.

## Main declarations

* High-SNR asymptotic limit:
  `tendsto_highSNR_ndt`.
* Reference Strategy A (pure spatial multiplexing in UL):
  `strategyAUlNdt`, `strategyAUlNdt_def`, `strategyAUlNdt_eq`, `strategyADlNdt`,
  `strategyADlNdt_eq`.
* Reference Strategy B (pure coded caching over-the-air addition in UL):
  `strategyBUlNdt`, `strategyBUlNdt_def`, `strategyBUlNdt_eq`, `strategyBDlNdt`,
  `strategyBDlNdt_eq`.
* NDT comparisons against the proposed scheme:
  `ndt_lt_strategyAUlNdt`, `ndt_le_strategyBUlNdt`, `ndt_lt_strategyBUlNdt`,
  `ndt_comparison_fig2_example`.

## Source correspondence

* `SysModel-MJ.tex` (`arXiv:2402.00465v1`, lines 93–118):
  `tendsto_highSNR_ndt`.
* `main.tex` (`arXiv:2402.00465v1`, lines 300–330, and `\label{fig: load}`, lines 466–476):
  `strategyAUlNdt`, `strategyAUlNdt_eq`, `strategyADlNdt`, `strategyADlNdt_eq`,
  `strategyBUlNdt`, `strategyBUlNdt_eq`, `strategyBDlNdt`, `strategyBDlNdt_eq`,
  `ndt_lt_strategyAUlNdt`, `ndt_le_strategyBUlNdt`, `ndt_lt_strategyBUlNdt`,
  `ndt_comparison_fig2_example`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_00465

/-! ### 1. High-SNR asymptotic limit derivation of NDT -/

section HighSNRLimit

private lemma tendsto_sum_finset_const {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {c : ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds c)) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) Filter.atTop (nhds ((s.card : ℝ) * c)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hhead := hf a (Finset.mem_insert_self a s)
    have htail := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := hhead.add htail
    have hgoal : c + (s.card : ℝ) * c = ((insert a s).card : ℝ) * c := by
      rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      ring
    rw [hgoal] at hadd
    exact hadd.congr fun x ↦ (Finset.sum_insert ha).symm

/-- High-SNR asymptotic limit derivation of `ndt`: when each transmission `i : Fin N` achieves
rate `R i snr` satisfying `R i snr / (d * Real.log snr) → 1` as `snr → ∞` (for file size `0 < F`
and per-user DoF `0 < d`), the normalized delivery time converges to `ndt K t L N = N * Q`. -/
theorem tendsto_highSNR_ndt {K t L N : ℕ} {F d : ℝ} (hF : 0 < F) (hd : 0 < d)
    {R : Fin N → ℝ → ℝ}
    (hR : ∀ i : Fin N,
      Filter.Tendsto (fun snr : ℝ ↦ R i snr / (d * Real.log snr)) Filter.atTop (nhds 1)) :
    Filter.Tendsto
      (fun snr : ℝ ↦
        ∑ i : Fin N, ((F * subpacketFraction K t L / R i snr) * d) / (F / Real.log snr))
      Filter.atTop (nhds (ndt K t L N)) := by
  have hterm : ∀ i : Fin N,
      Filter.Tendsto
        (fun snr : ℝ ↦ ((F * subpacketFraction K t L / R i snr) * d) / (F / Real.log snr))
        Filter.atTop (nhds (subpacketFraction K t L)) := by
    intro i
    have hinv :
        Filter.Tendsto (fun snr : ℝ ↦ (R i snr / (d * Real.log snr))⁻¹)
          Filter.atTop (nhds (1 : ℝ)⁻¹) :=
      (hR i).inv₀ one_ne_zero
    have hmul :
        Filter.Tendsto
          (fun snr : ℝ ↦ subpacketFraction K t L * (R i snr / (d * Real.log snr))⁻¹)
          Filter.atTop (nhds (subpacketFraction K t L * (1 : ℝ)⁻¹)) :=
      tendsto_const_nhds.mul hinv
    rw [inv_one, mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with snr hsnr
    have hlog : 0 < Real.log snr := Real.log_pos hsnr
    have hF0 : F ≠ 0 := ne_of_gt hF
    have hd0 : d ≠ 0 := ne_of_gt hd
    have hlog0 : Real.log snr ≠ 0 := ne_of_gt hlog
    rw [inv_div]
    field_simp
  have hsum := tendsto_sum_finset_const (Finset.univ : Finset (Fin N)) fun i _ ↦ hterm i
  simpa [ndt_def, Finset.card_fin] using hsum

end HighSNRLimit

/-! ### 2. Reference Strategies A and B and NDT comparisons -/

section ReferenceStrategies

/-- Uplink NDT expression of Reference Strategy A. -/
noncomputable def strategyAUlNdt (K t L : ℕ) : ℝ :=
  ((K : ℝ) * (1 - cachingFraction K t) * (K.choose t : ℝ) * (numSubpacketsPerPacket K t L : ℝ)) /
    ((L : ℝ) * (K.choose t : ℝ) * (numSubpacketsPerPacket K t L : ℝ))

/-- Definitional expansion of `strategyAUlNdt`. -/
theorem strategyAUlNdt_def (K t L : ℕ) :
    strategyAUlNdt K t L =
      ((K : ℝ) * (1 - cachingFraction K t) * (K.choose t : ℝ) *
        (numSubpacketsPerPacket K t L : ℝ)) /
      ((L : ℝ) * (K.choose t : ℝ) * (numSubpacketsPerPacket K t L : ℝ)) := by
  rfl

/-- Closed-form simplification `T^A_UL = (K - t) / L` for Reference Strategy A. -/
theorem strategyAUlNdt_eq {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K) :
    strategyAUlNdt K t L = ((K - t : ℕ) : ℝ) / (L : ℝ) := by
  have hK : 1 ≤ K := by omega
  have htK : t ≤ K := by omega
  have hsub0 : (K.choose t : ℝ) * (numSubpacketsPerPacket K t L : ℝ) ≠ 0 := by
    rw [← Nat.cast_mul, ← subpacketsPerFile_def]
    exact Nat.cast_ne_zero.mpr (ne_of_gt (subpacketsPerFile_pos hL hKL))
  have hKγ : (K : ℝ) * (1 - cachingFraction K t) = ((K - t : ℕ) : ℝ) := by
    rw [mul_sub, mul_one, mul_cachingFraction_eq hK, Nat.cast_sub htK]
  rw [strategyAUlNdt_def, mul_assoc ((K : ℝ) * (1 - cachingFraction K t)),
    mul_assoc (L : ℝ), mul_div_mul_right _ _ hsub0, hKγ]

/-- Downlink NDT of Reference Strategy A (`main.tex`, line 312). -/
noncomputable def strategyADlNdt (K t L : ℕ) : ℝ :=
  ndt K t L (totalTransmissions K t L)

/-- Definitional expansion of `strategyADlNdt`. -/
theorem strategyADlNdt_def (K t L : ℕ) :
    strategyADlNdt K t L = ndt K t L (totalTransmissions K t L) := by
  rfl

/-- Closed-form DL NDT `T^A_DL = (K - t) / (t + L)` for Reference Strategy A. -/
theorem strategyADlNdt_eq {K t L : ℕ} (ht : 1 ≤ t) (hL : 1 ≤ L) (hKL : t + L ≤ K) :
    strategyADlNdt K t L = ((K - t : ℕ) : ℝ) / ((t + L : ℕ) : ℝ) := by
  rw [strategyADlNdt_def, ndt_totalTransmissions_eq ht hL hKL]

/-- Uplink NDT expression of Reference Strategy B (`main.tex`, line 321). -/
noncomputable def strategyBUlNdt (K t L : ℕ) : ℝ :=
  ((K : ℝ) * (1 - cachingFraction K t) * (K.choose t : ℝ) * (numSubpacketsPerPacket K t L : ℝ)) /
    (((t + 1 : ℕ) : ℝ) * (K.choose t : ℝ) * (numSubpacketsPerPacket K t L : ℝ))

/-- Definitional expansion of `strategyBUlNdt`. -/
theorem strategyBUlNdt_def (K t L : ℕ) :
    strategyBUlNdt K t L =
      ((K : ℝ) * (1 - cachingFraction K t) * (K.choose t : ℝ) *
        (numSubpacketsPerPacket K t L : ℝ)) /
      (((t + 1 : ℕ) : ℝ) * (K.choose t : ℝ) * (numSubpacketsPerPacket K t L : ℝ)) := by
  rfl

/-- Closed-form simplification `T^B_UL = (K - t) / (t + 1)` for Reference Strategy B. -/
theorem strategyBUlNdt_eq {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K) :
    strategyBUlNdt K t L = ((K - t : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) := by
  have hK : 1 ≤ K := by omega
  have htK : t ≤ K := by omega
  have hsub0 : (K.choose t : ℝ) * (numSubpacketsPerPacket K t L : ℝ) ≠ 0 := by
    rw [← Nat.cast_mul, ← subpacketsPerFile_def]
    exact Nat.cast_ne_zero.mpr (ne_of_gt (subpacketsPerFile_pos hL hKL))
  have hKγ : (K : ℝ) * (1 - cachingFraction K t) = ((K - t : ℕ) : ℝ) := by
    rw [mul_sub, mul_one, mul_cachingFraction_eq hK, Nat.cast_sub htK]
  rw [strategyBUlNdt_def, mul_assoc ((K : ℝ) * (1 - cachingFraction K t)),
    mul_assoc ((t + 1 : ℕ) : ℝ), mul_div_mul_right _ _ hsub0, hKγ]

/-- Downlink NDT of Reference Strategy B (`main.tex`, line 327): for each stage `T` of size `t + L`,
the BS broadcasts `(t + L - 1).choose t` linear combinations across `K.choose (t + L)` stages. -/
noncomputable def strategyBDlNdt (K t L : ℕ) : ℝ :=
  ndt K t L (totalTransmissions K t L)

/-- Definitional expansion of `strategyBDlNdt`. -/
theorem strategyBDlNdt_def (K t L : ℕ) :
    strategyBDlNdt K t L = ndt K t L (totalTransmissions K t L) := by
  rfl

/-- Closed-form DL NDT `T^B_DL = (K - t) / (t + L)` for Reference Strategy B. -/
theorem strategyBDlNdt_eq {K t L : ℕ} (ht : 1 ≤ t) (hL : 1 ≤ L) (hKL : t + L ≤ K) :
    strategyBDlNdt K t L = ((K - t : ℕ) : ℝ) / ((t + L : ℕ) : ℝ) := by
  rw [strategyBDlNdt_def, ndt_totalTransmissions_eq ht hL hKL]

/-- The proposed UL strategy achieves strictly smaller NDT than Reference Strategy A whenever
`1 ≤ t`, `1 ≤ L`, and `t + L ≤ K`. -/
theorem ndt_lt_strategyAUlNdt {K t L : ℕ} (ht : 1 ≤ t) (hL : 1 ≤ L) (hKL : t + L ≤ K) :
    ndt K t L (totalTransmissions K t L) < strategyAUlNdt K t L := by
  rw [ndt_totalTransmissions_eq ht hL hKL, strategyAUlNdt_eq hL hKL]
  have hKt : (0 : ℝ) < ((K - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : (L : ℝ) < ((t + L : ℕ) : ℝ) := by exact_mod_cast (by omega : L < t + L)
  exact div_lt_div_of_pos_left hKt hLpos hlt

/-- The proposed UL strategy achieves NDT at most that of Reference Strategy B whenever
`1 ≤ t`, `1 ≤ L`, and `t + L ≤ K`. -/
theorem ndt_le_strategyBUlNdt {K t L : ℕ} (ht : 1 ≤ t) (hL : 1 ≤ L) (hKL : t + L ≤ K) :
    ndt K t L (totalTransmissions K t L) ≤ strategyBUlNdt K t L := by
  rw [ndt_totalTransmissions_eq ht hL hKL, strategyBUlNdt_eq hL hKL]
  have hKt : (0 : ℝ) ≤ ((K - t : ℕ) : ℝ) := Nat.cast_nonneg _
  have htpos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle : ((t + 1 : ℕ) : ℝ) ≤ ((t + L : ℕ) : ℝ) := by exact_mod_cast (by omega : t + 1 ≤ t + L)
  exact div_le_div_of_nonneg_left hKt htpos hle

/-- In the multi-antenna regime `2 ≤ L`, the proposed UL strategy achieves strictly smaller NDT
than Reference Strategy B. -/
theorem ndt_lt_strategyBUlNdt {K t L : ℕ} (ht : 1 ≤ t) (hL : 2 ≤ L) (hKL : t + L ≤ K) :
    ndt K t L (totalTransmissions K t L) < strategyBUlNdt K t L := by
  have hL1 : 1 ≤ L := by omega
  rw [ndt_totalTransmissions_eq ht hL1 hKL, strategyBUlNdt_eq hL1 hKL]
  have hKt : (0 : ℝ) < ((K - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have htpos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt : ((t + 1 : ℕ) : ℝ) < ((t + L : ℕ) : ℝ) := by exact_mod_cast (by omega : t + 1 < t + L)
  exact div_lt_div_of_pos_left hKt htpos hlt

/-- Concrete verification of the Fig. 2 comparison (`K = 10`, `L = 4`) across `1 ≤ t ≤ 6`:
the proposed UL NDT `(10 - t) / (t + 4)` strictly beats both Reference Strategy A (`(10 - t) / 4`)
and Reference Strategy B (`(10 - t) / (t + 1)`). -/
theorem ndt_comparison_fig2_example {t : ℕ} (ht1 : 1 ≤ t) (ht6 : t ≤ 6) :
    ndt 10 t 4 (totalTransmissions 10 t 4) = ((10 - t : ℕ) : ℝ) / ((t + 4 : ℕ) : ℝ) ∧
      ndt 10 t 4 (totalTransmissions 10 t 4) < strategyAUlNdt 10 t 4 ∧
      ndt 10 t 4 (totalTransmissions 10 t 4) < strategyBUlNdt 10 t 4 :=
  ⟨ndt_totalTransmissions_eq ht1 (by omega) (by omega),
    ndt_lt_strategyAUlNdt ht1 (by omega) (by omega),
    ndt_lt_strategyBUlNdt ht1 (by omega) (by omega)⟩

end ReferenceStrategies

end Papers.arxiv_2402_00465
