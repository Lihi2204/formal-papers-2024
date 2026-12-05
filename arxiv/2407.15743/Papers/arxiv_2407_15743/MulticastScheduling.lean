module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Cache-Aided MIMO Communications: DoF Analysis and Transmitter
   Optimization", arXiv:2407.15743 (v3), https://arxiv.org/abs/2407.15743. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.BaranyaiRegular
public import Papers.arxiv_2407_15743.GenericChannelZf
public import Papers.arxiv_2407_15743.SystemModel
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Multicast Transmission Schemes and Scheduling for MIMO-CC

This module formalizes Section IV of *Cache-Aided MIMO Communications:
DoF Analysis and Transmitter Optimization* (`arXiv:2407.15743v3`) under standard Lean axioms:

1. **Multi-Server (MS) baseline (`\eqref{sigconst_dof_loss}`)**: multicast codeword index set
   `msCodewordGroups U t = U.powersetCard (t + 1)`, transmit vector `msTxSignal`, received signal
   splitting, and proof that each user `k ∈ U` receives `Nat.choose (#U - 1) t` intended streams.
2. **Base scheduling parameters and Lemma 3**: `baseBeta`, `baseGroupCount`, and `baseSlotCount`,
   Bézout identity `bezout_slotCount_eq`, and divisibility `lemma_multicast_divisibility`.
3. **Theorem 3**: existence of a `β₀`-regular partition of
   `U.powersetCard (t + 1)` into `S₀` spanning slots of size `B₀` (`thm_base_scheduling`) via
   Baranyai's hypergraph factorization (`Hypergraph.baranyai_factorization_finset`), the `β₀ = 1`
   special case (`thm_base_scheduling_oneFactor`), and base-scheduling signal `baseSchedTxSignal`.
4. **Theorem 4 (`\label{Th:Scheduling Mechanism}`, Fig. 3, `\eqref{eq:lin_fullmc_mac}`,
   `\eqref{sig_model_mc}`)**: table concatenation and re-partitioning (`schedBlock`), exact block
   size `η * B₀`, exact per-user stream symmetry `η * β₀`, sharp packet-index multiplicity bound
   `⌈η / S₀⌉`, exact delivery completeness (`δ` transmissions per group across `(δ * S₀) / η`
   blocks), feasible stream set `feasibleMulticastStreams` with exact algebraic equivalences,
   minimal subpacketization multiplier `δ`, compatibility with Theorem 1's DoF bound, equivalent
   interference channel `mcEquivInterfChannel`, rank-nullity bound, post-combining linear stream
   separation `exists_multicast_linear_decoder`, and generic-channel linear ZF decodability across
   all scheduled blocks (`thm_multicast_scheduling`).
5. **Example 4 scheduling examples (`\label{Example_subsection}`, `K ≥ 10, t = 1, L = 10,
   G = 3`)**: exact parameter and feasible-set characterizations for `Ω ∈ {2, 4, 5, 7}`, explicit
   factorizations for `Ω = 4` (`\eqref{eq:sample_trans_omega4}`) and `Ω = 5`, the `Ω = 5` multicast
   vs. unicast DoF gap (`10` vs. `15`), emptiness for `Ω = 7`, and a user-distinct full-rank
   unit-gain linear decoding instantiation on `CacheNetwork.schedBenchmarkNetwork 4`.

## Main declarations

- `Papers.arxiv_2407_15743.msCodewordGroups`, `Papers.arxiv_2407_15743.msUserCodewordGroups`,
  `Papers.arxiv_2407_15743.msTxSignal`, `Papers.arxiv_2407_15743.card_msUserCodewordGroups`
- `Papers.arxiv_2407_15743.baseBeta`, `Papers.arxiv_2407_15743.baseGroupCount`,
  `Papers.arxiv_2407_15743.baseSlotCount`, `Papers.arxiv_2407_15743.bezout_slotCount_eq`,
  `Papers.arxiv_2407_15743.lemma_multicast_divisibility`
- `Papers.arxiv_2407_15743.thm_base_scheduling`,
  `Papers.arxiv_2407_15743.thm_base_scheduling_oneFactor`,
  `Papers.arxiv_2407_15743.baseSchedTxSignal`
- `Papers.arxiv_2407_15743.schedBlock`, `Papers.arxiv_2407_15743.schedTxSignal`,
  `Papers.arxiv_2407_15743.card_schedBlock`,
  `Papers.arxiv_2407_15743.card_schedBlock_user_streams`,
  `Papers.arxiv_2407_15743.card_schedBlock_group_le`,
  `Papers.arxiv_2407_15743.card_schedBlock_packet_le`,
  `Papers.arxiv_2407_15743.exists_schedBlock_group_eq_ceil`,
  `Papers.arxiv_2407_15743.sum_card_schedBlock_group_eq`
- `Papers.arxiv_2407_15743.feasibleMulticastStreams`,
  `Papers.arxiv_2407_15743.multicast_ceil_bound_equiv`,
  `Papers.arxiv_2407_15743.minimal_delta_dvd`,
  `Papers.arxiv_2407_15743.mem_feasibleMulticastStreams_iff_nat`,
  `Papers.arxiv_2407_15743.feasibleMulticastStreams_dof_compatible`
- `Papers.arxiv_2407_15743.mcEquivInterfChannel`,
  `Papers.arxiv_2407_15743.finrank_ker_mcEquivInterfChannel_ge`,
  `Papers.arxiv_2407_15743.rxSignal_schedTxSignal_zf_cancel`,
  `Papers.arxiv_2407_15743.exists_multicast_linear_decoder`,
  `Papers.arxiv_2407_15743.thm_multicast_scheduling`
- `Papers.arxiv_2407_15743.schedExample_omega2_feasible`,
  `Papers.arxiv_2407_15743.omega4BasePartition_valid`,
  `Papers.arxiv_2407_15743.schedExample_omega4_feasible`,
  `Papers.arxiv_2407_15743.omega5BasePartition_valid`,
  `Papers.arxiv_2407_15743.schedExample_omega5_feasible`,
  `Papers.arxiv_2407_15743.schedExample_omega5_dof_gap`,
  `Papers.arxiv_2407_15743.schedExample_omega7_feasible`,
  `Papers.arxiv_2407_15743.schedBenchmark_omega4_nonvacuity`

## Source correspondence

- `LinearAchievableTransmissionSchemes.tex`
  (Section IV `\label{section:DoF_MC}`, Eq. `\eqref{sigconst_dof_loss}`, Lemma 3, Theorem 3
  `\label{Th:Base_scheduling}`, Theorem 4 `\label{Th:Scheduling Mechanism}`, Eq.
  `\eqref{eq:lin_fullmc_mac}`, Eq. `\eqref{sig_model_mc}`, Figure 3
  `Figs/TH2_fig_scheduling3.pdf`, and Example 4 `\label{Example_subsection}`,
  Eq. `\eqref{eq:sample_trans_omega4}`).
-/

public section

namespace Papers.arxiv_2407_15743

/-! ### 1. Multi-Server (MS) Baseline -/

section MSBaseline

open Finset
open scoped Matrix

/-- Superset `S^K = {T ⊆ U | |T| = t + 1}` of requested multicast codeword index sets in the
multi-server (MS) baseline. -/
def msCodewordGroups {K : ℕ} (U : Finset (Fin K)) (t : ℕ) : Finset (Finset (Fin K)) :=
  U.powersetCard (t + 1)

/-- Definitional unfolding of `msCodewordGroups`. -/
lemma msCodewordGroups_def {K : ℕ} (U : Finset (Fin K)) (t : ℕ) :
    msCodewordGroups U t = U.powersetCard (t + 1) := by rfl

/-- Membership characterization for `msCodewordGroups`. -/
@[grind =]
lemma mem_msCodewordGroups_iff {K : ℕ} {U : Finset (Fin K)} {t : ℕ} {T : Finset (Fin K)} :
    T ∈ msCodewordGroups U t ↔ T ⊆ U ∧ #T = t + 1 := by
  simp [msCodewordGroups]

/-- Total number of multicast codeword groups in `msCodewordGroups U t`. -/
theorem card_msCodewordGroups {K : ℕ} (U : Finset (Fin K)) (t : ℕ) :
    #(msCodewordGroups U t) = Nat.choose (#U) (t + 1) := by
  rw [msCodewordGroups_def, Finset.card_powersetCard]

/-- Intended multicast codeword groups containing user `k` in the MS baseline. -/
def msUserCodewordGroups {K : ℕ} (U : Finset (Fin K)) (t : ℕ) (k : Fin K) :
    Finset (Finset (Fin K)) :=
  (msCodewordGroups U t).filter (k ∈ ·)

/-- Definitional unfolding of `msUserCodewordGroups`. -/
lemma msUserCodewordGroups_def {K : ℕ} (U : Finset (Fin K)) (t : ℕ) (k : Fin K) :
    msUserCodewordGroups U t k = (msCodewordGroups U t).filter (k ∈ ·) := by rfl

/-- Membership characterization for `msUserCodewordGroups`. -/
@[grind =]
lemma mem_msUserCodewordGroups_iff {K : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K}
    {T : Finset (Fin K)} :
    T ∈ msUserCodewordGroups U t k ↔ T ⊆ U ∧ #T = t + 1 ∧ k ∈ T := by
  simp [msUserCodewordGroups, mem_msCodewordGroups_iff, and_assoc]

/-- Multi-server transmit vector `x_MS = ∑ T ∈ S^K, x T • w T`. -/
def msTxSignal {K L : ℕ} (U : Finset (Fin K)) (t : ℕ)
    (w : Finset (Fin K) → Fin L → ℂ) (x : Finset (Fin K) → ℂ) : Fin L → ℂ :=
  ∑ T ∈ msCodewordGroups U t, x T • w T

/-- Definitional unfolding of `msTxSignal`. -/
lemma msTxSignal_def {K L : ℕ} (U : Finset (Fin K)) (t : ℕ)
    (w : Finset (Fin K) → Fin L → ℂ) (x : Finset (Fin K) → ℂ) :
    msTxSignal U t w x = ∑ T ∈ msCodewordGroups U t, x T • w T := by rfl

/-- `msTxSignal` specializes `unicastTxSignal` to `msCodewordGroups U t`. -/
lemma msTxSignal_eq_unicastTxSignal {K L : ℕ} (U : Finset (Fin K)) (t : ℕ)
    (w : Finset (Fin K) → Fin L → ℂ) (x : Finset (Fin K) → ℂ) :
    msTxSignal U t w x = unicastTxSignal w x (msCodewordGroups U t) := by rfl

/-- In the multi-server baseline, each user `k ∈ U` receives exactly `Nat.choose (#U - 1) t`
intended parallel multicast streams. -/
theorem card_msUserCodewordGroups {K : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K}
    (hk : k ∈ U) :
    #(msUserCodewordGroups U t k) = Nat.choose (#U - 1) t := by
  have himg : msUserCodewordGroups U t k = ((U.erase k).powersetCard t).image (insert k) := by
    ext T
    simp only [mem_msUserCodewordGroups_iff, Finset.mem_image, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hTU, hcard, hkT⟩
      refine ⟨T.erase k, ⟨fun x hx ↦ ?_, by rw [Finset.card_erase_of_mem hkT, hcard]; rfl⟩,
        Finset.insert_erase hkT⟩
      rcases Finset.mem_erase.mp hx with ⟨hxk, hxT⟩
      exact Finset.mem_erase.mpr ⟨hxk, hTU hxT⟩
    · rintro ⟨P, ⟨hPU, hcard⟩, rfl⟩
      have hkP : k ∉ P := fun hmem ↦ (Finset.mem_erase.mp (hPU hmem)).1 rfl
      exact ⟨Finset.insert_subset_iff.mpr ⟨hk, hPU.trans (Finset.erase_subset k U)⟩,
        by rw [Finset.card_insert_of_notMem hkP, hcard], Finset.mem_insert_self k P⟩
  rw [himg, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, Finset.card_erase_of_mem hk]
  · intro P₁ hP₁ P₂ hP₂ heq
    have hk₁ : k ∉ P₁ := fun h ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hP₁).1 h)).1 rfl
    have hk₂ : k ∉ P₂ := fun h ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hP₂).1 h)).1 rfl
    simpa [Finset.erase_insert hk₁, Finset.erase_insert hk₂] using
      congrArg (fun S : Finset (Fin K) ↦ S.erase k) heq

/-- Received MIMO signal decomposition for `msTxSignal` into intended (`k ∈ T`) and interfering
(`k ∉ T`) multicast streams at user `k`. -/
theorem rxSignal_msTxSignal_decomp {K G L : ℕ} (U : Finset (Fin K)) (t : ℕ) (k : Fin K)
    (H : Matrix (Fin G) (Fin L) ℂ) (w : Finset (Fin K) → Fin L → ℂ)
    (x : Finset (Fin K) → ℂ) (z : Fin G → ℂ) :
    rxSignal H (msTxSignal U t w x) z =
      (∑ T ∈ msUserCodewordGroups U t k, x T • (H *ᵥ w T)) +
        (∑ T ∈ (msCodewordGroups U t).filter (k ∉ ·), x T • (H *ᵥ w T)) + z := by
  rw [msTxSignal_eq_unicastTxSignal, rxSignal_unicast_decomp, msUserCodewordGroups_def,
    Finset.sum_filter_add_sum_filter_not]

end MSBaseline

/-! ### 2. Base Scheduling Parameters and Lemma 3 -/

section BaseParameters

/-- Minimum base number of parallel streams per user, `β₀ = (t + 1) / gcd(t + 1, Ω)`. -/
def baseBeta (t Ω : ℕ) : ℕ := (t + 1) / Nat.gcd (t + 1) Ω

/-- Definitional unfolding of `baseBeta`. -/
lemma baseBeta_def (t Ω : ℕ) : baseBeta t Ω = (t + 1) / Nat.gcd (t + 1) Ω := by rfl

/-- Number of multicast codeword groups per base slot, `B₀ = Ω / gcd(t + 1, Ω)`. -/
def baseGroupCount (t Ω : ℕ) : ℕ := Ω / Nat.gcd (t + 1) Ω

/-- Definitional unfolding of `baseGroupCount`. -/
lemma baseGroupCount_def (t Ω : ℕ) : baseGroupCount t Ω = Ω / Nat.gcd (t + 1) Ω := by rfl

/-- Number of base transmission slots per `Ω`-user subset, `S₀ = choose Ω (t + 1) / B₀`. -/
def baseSlotCount (t Ω : ℕ) : ℕ := Nat.choose Ω (t + 1) / baseGroupCount t Ω

/-- Definitional unfolding of `baseSlotCount`. -/
lemma baseSlotCount_def (t Ω : ℕ) :
    baseSlotCount t Ω = Nat.choose Ω (t + 1) / baseGroupCount t Ω := by rfl

/-- Positivity of `baseBeta t Ω`. -/
lemma baseBeta_pos (t Ω : ℕ) : 1 ≤ baseBeta t Ω := by
  rw [baseBeta_def]
  exact Nat.div_pos (Nat.gcd_le_left Ω (Nat.succ_pos t))
    (Nat.gcd_pos_of_pos_left Ω (Nat.succ_pos t))

/-- Positivity of `baseGroupCount t Ω` for `t + 1 ≤ Ω`. -/
lemma baseGroupCount_pos {t Ω : ℕ} (hΩ : t + 1 ≤ Ω) : 1 ≤ baseGroupCount t Ω := by
  rw [baseGroupCount_def]
  exact Nat.div_pos (Nat.gcd_le_right (t + 1) (by omega))
    (Nat.gcd_pos_of_pos_left Ω (Nat.succ_pos t))

/-- Handshaking parameter identity `β₀ * Ω = (t + 1) * B₀`. -/
lemma baseBeta_mul_omega_eq (t Ω : ℕ) : baseBeta t Ω * Ω = (t + 1) * baseGroupCount t Ω := by
  rw [baseBeta_def, baseGroupCount_def]
  set g := Nat.gcd (t + 1) Ω
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left Ω (Nat.succ_pos t))
  calc g * ((t + 1) / g * Ω)
      = (g * ((t + 1) / g)) * Ω := by ring
    _ = (t + 1) * Ω := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    _ = (t + 1) * (g * (Ω / g)) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    _ = g * ((t + 1) * (Ω / g)) := by ring

/-- Exact Bézout identity expression for `baseSlotCount t Ω`: with
`gcd(Ω, t + 1) = a * Ω + b * (t + 1)`, the integer quotient `S₀ = choose Ω (t + 1) / B₀` equals
`a * choose Ω (t + 1) + b * choose (Ω - 1) t`. -/
theorem bezout_slotCount_eq {t Ω : ℕ} (hΩ : t + 1 ≤ Ω) :
    (baseSlotCount t Ω : ℤ) =
      Nat.gcdA Ω (t + 1) * (Nat.choose Ω (t + 1) : ℤ) +
        Nat.gcdB Ω (t + 1) * (Nat.choose (Ω - 1) t : ℤ) := by
  set g := Nat.gcd Ω (t + 1)
  have hg_comm : Nat.gcd (t + 1) Ω = g := Nat.gcd_comm (t + 1) Ω
  have hg_pos : (0 : ℤ) < (g : ℤ) := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_right Ω (Nat.succ_pos t))
  have hB₀_pos : (0 : ℤ) < (baseGroupCount t Ω : ℤ) := Nat.cast_pos.mpr (baseGroupCount_pos hΩ)
  have hB₀_mul : (g : ℤ) * (baseGroupCount t Ω : ℤ) = (Ω : ℤ) := by
    rw [baseGroupCount_def, hg_comm]
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left Ω (t + 1))
  have habs : (Ω : ℤ) * (Nat.choose (Ω - 1) t : ℤ) = (t + 1 : ℤ) * (Nat.choose Ω (t + 1) : ℤ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ Ω)
    have hnat : (m + 1) * Nat.choose m t = (t + 1) * Nat.choose (m + 1) (t + 1) := by
      linarith [Nat.add_one_mul_choose_eq m t]
    simpa [Nat.add_one_sub_one] using congrArg (Nat.cast (R := ℤ)) hnat
  have hbez : (g : ℤ) = (Ω : ℤ) * Nat.gcdA Ω (t + 1) + (t + 1 : ℤ) * Nat.gcdB Ω (t + 1) := by
    simpa [g] using Nat.gcd_eq_gcd_ab Ω (t + 1)
  set q : ℤ := Nat.gcdA Ω (t + 1) * (Nat.choose Ω (t + 1) : ℤ) +
    Nat.gcdB Ω (t + 1) * (Nat.choose (Ω - 1) t : ℤ)
  have hmul_g :
      (g : ℤ) * ((baseGroupCount t Ω : ℤ) * q) = (g : ℤ) * (Nat.choose Ω (t + 1) : ℤ) := by
    calc (g : ℤ) * ((baseGroupCount t Ω : ℤ) * q)
        = ((g : ℤ) * (baseGroupCount t Ω : ℤ)) * q := by ring
      _ = (Ω : ℤ) * q := by rw [hB₀_mul]
      _ = (Ω : ℤ) * Nat.gcdA Ω (t + 1) * (Nat.choose Ω (t + 1) : ℤ) +
            Nat.gcdB Ω (t + 1) * ((Ω : ℤ) * (Nat.choose (Ω - 1) t : ℤ)) := by
            dsimp only [q]; ring
      _ = ((Ω : ℤ) * Nat.gcdA Ω (t + 1) + (t + 1 : ℤ) * Nat.gcdB Ω (t + 1)) *
            (Nat.choose Ω (t + 1) : ℤ) := by rw [habs]; ring
      _ = (g : ℤ) * (Nat.choose Ω (t + 1) : ℤ) := by rw [← hbez]
  have hmul : (baseGroupCount t Ω : ℤ) * q = (Nat.choose Ω (t + 1) : ℤ) :=
    mul_left_cancel₀ hg_pos.ne' hmul_g
  have hdvd : baseGroupCount t Ω ∣ Nat.choose Ω (t + 1) := by
    rw [baseGroupCount_def, hg_comm]
    exact Hypergraph.dvd_choose_div_gcd (Nat.succ_pos t) hΩ
  have hnat_mul :
      (baseGroupCount t Ω : ℤ) * (baseSlotCount t Ω : ℤ) = (Nat.choose Ω (t + 1) : ℤ) := by
    rw [baseSlotCount_def]
    exact_mod_cast Nat.mul_div_cancel' hdvd
  exact mul_left_cancel₀ hB₀_pos.ne' (hnat_mul.trans hmul.symm)

/-- Divisibility of multicast base-scheduling parameters: for `t + 1 ≤ Ω`,
`B₀ ∣ choose Ω (t + 1)`, `β₀ ∣ choose (Ω - 1) t`, and both integer quotients equal
`baseSlotCount t Ω`. -/
theorem lemma_multicast_divisibility {t Ω : ℕ} (hΩ : t + 1 ≤ Ω) :
    baseGroupCount t Ω ∣ Nat.choose Ω (t + 1) ∧
      baseBeta t Ω ∣ Nat.choose (Ω - 1) t ∧
      Nat.choose Ω (t + 1) / baseGroupCount t Ω = Nat.choose (Ω - 1) t / baseBeta t Ω := by
  have hg_comm : Nat.gcd (t + 1) Ω = Nat.gcd Ω (t + 1) := Nat.gcd_comm (t + 1) Ω
  refine ⟨?_, ?_, ?_⟩
  · rw [baseGroupCount_def, hg_comm]
    exact Hypergraph.dvd_choose_div_gcd (Nat.succ_pos t) hΩ
  · rw [baseBeta_def, hg_comm]
    simpa [Nat.add_one_sub_one] using
      Hypergraph.dvd_choose_sub_one_div_gcd (n := Ω) (h := t + 1) (Nat.succ_pos t) hΩ
  · rw [baseGroupCount_def, baseBeta_def, hg_comm]
    simpa [Nat.add_one_sub_one] using
      Hypergraph.choose_div_eq_choose_sub_one_div (n := Ω) (h := t + 1) (Nat.succ_pos t) hΩ

/-- Exact product identity `S₀ * B₀ = choose Ω (t + 1)` for `t + 1 ≤ Ω`. -/
lemma baseSlotCount_mul_baseGroupCount {t Ω : ℕ} (hΩ : t + 1 ≤ Ω) :
    baseSlotCount t Ω * baseGroupCount t Ω = Nat.choose Ω (t + 1) :=
  Nat.div_mul_cancel (lemma_multicast_divisibility hΩ).1

/-- Exact product identity `S₀ * β₀ = choose (Ω - 1) t` for `t + 1 ≤ Ω`. -/
lemma baseSlotCount_mul_baseBeta {t Ω : ℕ} (hΩ : t + 1 ≤ Ω) :
    baseSlotCount t Ω * baseBeta t Ω = Nat.choose (Ω - 1) t := by
  have hlem := lemma_multicast_divisibility hΩ
  rw [baseSlotCount_def, hlem.2.2]
  exact Nat.div_mul_cancel hlem.2.1

/-- Positivity of `baseSlotCount t Ω` for `t + 1 ≤ Ω`. -/
lemma baseSlotCount_pos {t Ω : ℕ} (hΩ : t + 1 ≤ Ω) : 1 ≤ baseSlotCount t Ω := by
  have hmul := baseSlotCount_mul_baseGroupCount hΩ
  have hpos : 0 < Nat.choose Ω (t + 1) := Nat.choose_pos hΩ
  by_contra h0; have hs0 : baseSlotCount t Ω = 0 := by omega
  rw [hs0, zero_mul] at hmul; omega

end BaseParameters

/-! ### 3. Theorem 3: Base Multicast Scheduling via Baranyai Factorization -/

section BaseScheduling

open Finset Function

/-- Base multicast scheduling via Baranyai factorization: for any active user subset
`U : Finset (Fin K)` with `t + 1 ≤ #U`, letting `Ω := #U`, `B₀ := baseGroupCount t Ω`,
`β₀ := baseBeta t Ω`, and `S₀ := baseSlotCount t Ω`, `U.powersetCard (t + 1)` partitions into
`S₀` pairwise disjoint supersets `E s` of cardinality `B₀`, each spanning `U` and `β₀`-regular
on `U`. -/
theorem thm_base_scheduling {K : ℕ} (U : Finset (Fin K)) {t : ℕ} (hU : t + 1 ≤ #U) :
    let Ω := #U
    let B₀ := baseGroupCount t Ω
    let β₀ := baseBeta t Ω
    let S₀ := baseSlotCount t Ω
    ∃ E : Fin S₀ → Finset (Finset (Fin K)),
      U.powersetCard (t + 1) = Finset.univ.biUnion E ∧
        Pairwise (Disjoint on E) ∧
        (∀ s, #(E s) = B₀) ∧
        (∀ s, (E s).biUnion id = U) ∧
        (∀ s, Hypergraph.IsRegularOn (E s) U β₀) := by
  intro Ω B₀ β₀ S₀
  have hfact := Hypergraph.baranyai_factorization_finset U (Nat.succ_pos t) hU; dsimp only at hfact
  have hg_comm : Nat.gcd (#U) (t + 1) = Nat.gcd (t + 1) (#U) := Nat.gcd_comm (#U) (t + 1)
  have hB₀ : #U / Nat.gcd (#U) (t + 1) = B₀ := by simp only [B₀, Ω, baseGroupCount_def, hg_comm]
  have hβ₀ : (t + 1) / Nat.gcd (#U) (t + 1) = β₀ := by simp only [β₀, Ω, baseBeta_def, hg_comm]
  have hS₀ : Nat.choose (#U) (t + 1) / (#U / Nat.gcd (#U) (t + 1)) = S₀ := by
    simp only [S₀, Ω, baseSlotCount_def, baseGroupCount_def, hg_comm]
  rw [hS₀, hB₀, hβ₀] at hfact
  obtain ⟨E, hunion, hdisj, hcard, hreg, hspan⟩ := hfact
  exact ⟨E, hunion, hdisj, hcard, hspan, hreg⟩

/-- Special case of base multicast scheduling when `t + 1 ∣ #U` (`β₀ = 1`): Baranyai's
`1`-factorization decomposes `U.powersetCard (t + 1)` into `1`-factors of size `#U / (t + 1)`. -/
theorem thm_base_scheduling_oneFactor {K : ℕ} (U : Finset (Fin K)) {t : ℕ} (hU : t + 1 ≤ #U)
    (hdvd : t + 1 ∣ #U) :
    baseBeta t #U = 1 ∧
      baseGroupCount t #U = #U / (t + 1) ∧
      ∃ E : Fin (baseSlotCount t #U) → Finset (Finset (Fin K)),
        U.powersetCard (t + 1) = Finset.univ.biUnion E ∧
          Pairwise (Disjoint on E) ∧
          (∀ s, #(E s) = #U / (t + 1)) ∧
          (∀ s, (E s).biUnion id = U) ∧
          (∀ s, Hypergraph.IsRegularOn (E s) U 1) := by
  have hgcd : Nat.gcd (t + 1) #U = t + 1 := Nat.gcd_eq_left hdvd
  have hβ : baseBeta t #U = 1 := by rw [baseBeta_def, hgcd, Nat.div_self (Nat.succ_pos t)]
  have hB : baseGroupCount t #U = #U / (t + 1) := by rw [baseGroupCount_def, hgcd]
  obtain ⟨E, hunion, hdisj, hcard, hspan, hreg⟩ := thm_base_scheduling U hU
  rw [hB] at hcard; rw [hβ] at hreg
  exact ⟨hβ, hB, E, hunion, hdisj, hcard, hspan, hreg⟩

/-- Base-scheduling transmit signal `x(s) = ∑ T ∈ E s, x T • w T`. -/
def baseSchedTxSignal {K L S₀ : ℕ} (E : Fin S₀ → Finset (Finset (Fin K)))
    (w : Finset (Fin K) → Fin L → ℂ) (x : Finset (Fin K) → ℂ) (s : Fin S₀) : Fin L → ℂ :=
  unicastTxSignal w x (E s)

/-- Definitional unfolding of `baseSchedTxSignal`. -/
lemma baseSchedTxSignal_def {K L S₀ : ℕ} (E : Fin S₀ → Finset (Finset (Fin K)))
    (w : Finset (Fin K) → Fin L → ℂ) (x : Finset (Fin K) → ℂ) (s : Fin S₀) :
    baseSchedTxSignal E w x s = ∑ T ∈ E s, x T • w T := by rfl

end BaseScheduling

/-! ### 4. Theorem 4: Table Concatenation, Feasible Stream Set, and Linear Decodability -/

section SchedulingMechanism

open Finset Function
open scoped Matrix

/-! #### 4a. Table Concatenation and Re-Partitioning (Figure 3) -/

/-- Scheduled multi-superset `\hat{S}^K(\hat{s})` for transmission block `s_hat` formed by
concatenating `δ` copies of the `B₀ × S₀` base table `E` and re-partitioning into `(δ * S₀) / η`
blocks of `η` consecutive columns. -/
def schedBlock {K S₀ : ℕ} (E : Fin S₀ → Finset (Finset (Fin K))) (hS₀ : 1 ≤ S₀)
    (δ η : ℕ) (s_hat : Fin ((δ * S₀) / η)) : Finset (Fin η × Finset (Fin K)) :=
  Finset.univ.biUnion fun j : Fin η ↦
    (E ⟨(s_hat.1 * η + j.1) % S₀, Nat.mod_lt _ hS₀⟩).map
      ⟨fun T ↦ (j, T), fun _ _ h ↦ (Prod.mk.inj h).2⟩

/-- Definitional unfolding of `schedBlock`. -/
lemma schedBlock_def {K S₀ : ℕ} (E : Fin S₀ → Finset (Finset (Fin K))) (hS₀ : 1 ≤ S₀)
    (δ η : ℕ) (s_hat : Fin ((δ * S₀) / η)) :
    schedBlock E hS₀ δ η s_hat =
      Finset.univ.biUnion fun j : Fin η ↦
        (E ⟨(s_hat.1 * η + j.1) % S₀, Nat.mod_lt _ hS₀⟩).map
          ⟨fun T ↦ (j, T), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by rfl

/-- Membership characterization for `schedBlock`. -/
@[simp, grind =]
lemma mem_schedBlock_iff {K S₀ : ℕ} {E : Fin S₀ → Finset (Finset (Fin K))} {hS₀ : 1 ≤ S₀}
    {δ η : ℕ} {s_hat : Fin ((δ * S₀) / η)} {p : Fin η × Finset (Fin K)} :
    p ∈ schedBlock E hS₀ δ η s_hat ↔
      p.2 ∈ E ⟨(s_hat.1 * η + p.1.1) % S₀, Nat.mod_lt _ hS₀⟩ := by
  simp only [schedBlock_def, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, true_and]
  exact ⟨fun ⟨_, _, hT, hEq⟩ ↦ by cases hEq; exact hT, fun h ↦ ⟨p.1, p.2, h, by cases p; rfl⟩⟩

/-- Scheduled multicast transmit vector `x(\hat{s}) = ∑ p ∈ S, x p • w p`. -/
def schedTxSignal {K L η : ℕ} (S : Finset (Fin η × Finset (Fin K)))
    (w : Fin η × Finset (Fin K) → Fin L → ℂ) (x : Fin η × Finset (Fin K) → ℂ) : Fin L → ℂ :=
  unicastTxSignal w x S

/-- Definitional unfolding of `schedTxSignal`. -/
lemma schedTxSignal_def {K L η : ℕ} (S : Finset (Fin η × Finset (Fin K)))
    (w : Fin η × Finset (Fin K) → Fin L → ℂ) (x : Fin η × Finset (Fin K) → ℂ) :
    schedTxSignal S w x = ∑ p ∈ S, x p • w p := by rfl

/-- Exact block size: each block `schedBlock E hS₀ δ η s_hat` schedules `η * B₀` streams. -/
theorem card_schedBlock {K S₀ B₀ : ℕ} {E : Fin S₀ → Finset (Finset (Fin K))} (hS₀ : 1 ≤ S₀)
    (hcard : ∀ s, #(E s) = B₀) (δ η : ℕ) (s_hat : Fin ((δ * S₀) / η)) :
    #(schedBlock E hS₀ δ η s_hat) = η * B₀ := by
  rw [schedBlock_def, Finset.card_biUnion]
  · simp only [Finset.card_map, hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  · intro j₁ _ j₂ _ hne; rw [onFun, Finset.disjoint_left]; intro p hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp₁; obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hp₂
    exact hne (Prod.mk.inj hEq).1.symm

/-- Exact per-user stream symmetry: every user `k ∈ U` receives exactly `η * β₀` streams per block.
-/
theorem card_schedBlock_user_streams {K S₀ β₀ : ℕ} {U : Finset (Fin K)}
    {E : Fin S₀ → Finset (Finset (Fin K))} (hS₀ : 1 ≤ S₀)
    (hreg : ∀ s, Hypergraph.IsRegularOn (E s) U β₀) (δ η : ℕ) (s_hat : Fin ((δ * S₀) / η))
    {k : Fin K} (hk : k ∈ U) :
    #((schedBlock E hS₀ δ η s_hat).filter (fun p ↦ k ∈ p.2)) = η * β₀ := by
  have hfilt : (schedBlock E hS₀ δ η s_hat).filter (fun p ↦ k ∈ p.2) =
      Finset.univ.biUnion fun j : Fin η ↦
        ((E ⟨(s_hat.1 * η + j.1) % S₀, Nat.mod_lt _ hS₀⟩).filter (k ∈ ·)).map
          ⟨fun T ↦ (j, T), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨j, T⟩
    simp only [Finset.mem_filter, mem_schedBlock_iff, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_map, true_and]
    exact ⟨fun ⟨hT, hkT⟩ ↦ ⟨j, T, ⟨hT, hkT⟩, rfl⟩,
      fun ⟨_, _, ⟨hT', hkT'⟩, hEq⟩ ↦ by rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩; exact ⟨hT', hkT'⟩⟩
  rw [hfilt, Finset.card_biUnion]
  · have hdeg : ∀ j : Fin η,
        #((E ⟨(s_hat.1 * η + j.1) % S₀, Nat.mod_lt _ hS₀⟩).filter (k ∈ ·)) = β₀ := fun j ↦
      Hypergraph.isRegularOn_iff.mp (hreg _) k hk
    simp only [Finset.card_map, hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  · intro j₁ _ j₂ _ hne; rw [onFun, Finset.disjoint_left]; intro p hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp₁; obtain ⟨_, _, hEq⟩ := Finset.mem_map.mp hp₂
    exact hne (Prod.mk.inj hEq).1.symm

private lemma nat_ceil_div_eq {η S₀ : ℕ} (hS₀ : 1 ≤ S₀) :
    Nat.ceil ((η : ℚ) / (S₀ : ℚ)) = (η + S₀ - 1) / S₀ := by
  rcases Nat.eq_zero_or_pos η with rfl | hη
  · simp [Nat.div_eq_of_lt (by omega : S₀ - 1 < S₀)]
  · set q := (η + S₀ - 1) / S₀
    have hq_pos : 1 ≤ q := Nat.div_pos (by omega) hS₀
    have hS₀_pos : (0 : ℚ) < (S₀ : ℚ) := Nat.cast_pos.mpr hS₀
    rw [Nat.ceil_eq_iff (by omega : q ≠ 0)]
    have hle1 : q * S₀ ≤ η + S₀ - 1 := Nat.div_mul_le_self (η + S₀ - 1) S₀
    have hlt2 : η + S₀ - 1 < (q + 1) * S₀ := by
      have h := Nat.lt_mul_div_succ (η + S₀ - 1) hS₀; rwa [mul_comm] at h
    have hlow : (q - 1) * S₀ < η := by
      have hsub : (q - 1) * S₀ + S₀ = q * S₀ := by
        calc (q - 1) * S₀ + S₀ = (q - 1 + 1) * S₀ := by ring
          _ = q * S₀ := by rw [Nat.sub_add_cancel hq_pos]
      omega
    have hhigh : η ≤ q * S₀ := by
      have : (q + 1) * S₀ = q * S₀ + S₀ := by ring
      omega
    exact ⟨(lt_div_iff₀ hS₀_pos).mpr (by exact_mod_cast hlow),
      (div_le_iff₀ hS₀_pos).mpr (by exact_mod_cast hhigh)⟩

private lemma mod_eq_of_add_mod_eq {a x y S₀ : ℕ} (hS₀ : 1 ≤ S₀)
    (h : (a + x) % S₀ = (a + y) % S₀) : x % S₀ = y % S₀ := by
  rw [Nat.add_mod a x S₀, Nat.add_mod a y S₀] at h
  have ha : a % S₀ < S₀ := Nat.mod_lt a hS₀
  have hx : x % S₀ < S₀ := Nat.mod_lt x hS₀
  have hy : y % S₀ < S₀ := Nat.mod_lt y hS₀
  have hred : ∀ u < S₀, (a % S₀ + u) % S₀ =
      if a % S₀ + u < S₀ then a % S₀ + u else a % S₀ + u - S₀ := fun u _ ↦ by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hred (x % S₀) hx, hred (y % S₀) hy] at h; split_ifs at h <;> omega

/-- Any block of `η` consecutive integers hits any residue class mod `S₀ ≥ 1` at most `⌈η / S₀⌉`
times. -/
lemma card_filter_add_mod_eq_le {S₀ : ℕ} (hS₀ : 1 ≤ S₀) (a η r : ℕ) :
    #(Finset.univ.filter (fun j : Fin η ↦ (a + j.1) % S₀ = r)) ≤
      Nat.ceil ((η : ℚ) / (S₀ : ℚ)) := by
  rw [nat_ceil_div_eq hS₀]
  rcases Nat.eq_zero_or_pos η with rfl | hη
  · simp
  · have hcard : #(Finset.univ.filter (fun j : Fin η ↦ (a + j.1) % S₀ = r)) ≤
        #(Finset.range ((η + S₀ - 1) / S₀)) := by
      refine Finset.card_le_card_of_injOn (fun j : Fin η ↦ j.1 / S₀) (fun j _ ↦ ?_) ?_
      · rw [Finset.mem_coe, Finset.mem_range]
        have hd : j.1 / S₀ * S₀ ≤ j.1 := Nat.div_mul_le_self j.1 S₀
        have hj : j.1 + 1 ≤ η := j.2
        have : (j.1 / S₀ + 1) * S₀ = j.1 / S₀ * S₀ + S₀ := by ring
        have hmul : (j.1 / S₀ + 1) * S₀ ≤ η + S₀ - 1 := by omega
        exact (Nat.le_div_iff_mul_le hS₀).mpr hmul
      · intro j₁ hj₁ j₂ hj₂ hdiv; rw [Finset.mem_coe, Finset.mem_filter] at hj₁ hj₂
        dsimp only at hdiv; have hmod := mod_eq_of_add_mod_eq hS₀ (hj₁.2.trans hj₂.2.symm)
        apply Fin.ext
        have h1 := Nat.div_add_mod j₁.1 S₀; have h2 := Nat.div_add_mod j₂.1 S₀
        rw [hdiv, hmod] at h1; omega
    simpa [Finset.card_range] using hcard

/-- Starting at residue `a % S₀`, `η` consecutive integers hit `a % S₀` exactly `⌈η / S₀⌉` times. -/
lemma card_filter_add_mod_eq_self {S₀ : ℕ} (hS₀ : 1 ≤ S₀) (a η : ℕ) :
    #(Finset.univ.filter (fun j : Fin η ↦ (a + j.1) % S₀ = a % S₀)) =
      Nat.ceil ((η : ℚ) / (S₀ : ℚ)) := by
  apply le_antisymm (card_filter_add_mod_eq_le hS₀ a η (a % S₀)); rw [nat_ceil_div_eq hS₀]
  rcases Nat.eq_zero_or_pos η with rfl | hη
  · simp [Nat.div_eq_of_lt (by omega : S₀ - 1 < S₀)]
  · have hlt_of_mem : ∀ m ∈ Finset.range ((η + S₀ - 1) / S₀), m * S₀ < η := fun m hm ↦ by
      have h1 : (m + 1) * S₀ ≤ η + S₀ - 1 := by
        simpa [Nat.succ_eq_add_one] using (Nat.le_div_iff_mul_le hS₀).mp (Finset.mem_range.mp hm)
      have : (m + 1) * S₀ = m * S₀ + S₀ := by ring
      omega
    have hcard : #(Finset.range ((η + S₀ - 1) / S₀)) ≤
        #(Finset.univ.filter (fun j : Fin η ↦ (a + j.1) % S₀ = a % S₀)) := by
      refine Finset.card_le_card_of_injOn
        (fun m : ℕ ↦ (⟨if h : m * S₀ < η then m * S₀ else 0,
          by split_ifs with h <;> assumption⟩ : Fin η))
        (fun m hm ↦ by simp [hlt_of_mem m hm, Nat.add_mul_mod_self_right]) fun m₁ hm₁ m₂ hm₂ hEq ↦
        Nat.eq_of_mul_eq_mul_right hS₀
          (by simpa [hlt_of_mem m₁ hm₁, hlt_of_mem m₂ hm₂] using congrArg Fin.val hEq)
    simpa [Finset.card_range] using hcard

private lemma card_schedBlock_filter_group_of_mem {K S₀ : ℕ}
    {E : Fin S₀ → Finset (Finset (Fin K))} (hS₀ : 1 ≤ S₀)
    (hdisj : Pairwise (Disjoint on E)) (δ η : ℕ) (s_hat : Fin ((δ * S₀) / η))
    {s₀ : Fin S₀} {T : Finset (Fin K)} (hs₀ : T ∈ E s₀) :
    #((schedBlock E hS₀ δ η s_hat).filter (fun p ↦ p.2 = T)) =
      #(Finset.univ.filter (fun j : Fin η ↦ (s_hat.1 * η + j.1) % S₀ = s₀.1)) := by
  have huniq : ∀ s : Fin S₀, T ∈ E s ↔ s = s₀ := fun s ↦
    ⟨fun hs ↦ by by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) hs hs₀,
      fun hEq ↦ hEq ▸ hs₀⟩
  have hfilt : (schedBlock E hS₀ δ η s_hat).filter (fun p ↦ p.2 = T) =
      (Finset.univ.filter (fun j : Fin η ↦ (s_hat.1 * η + j.1) % S₀ = s₀.1)).map
        ⟨fun j ↦ (j, T), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
    ext ⟨j, T'⟩
    simp only [Finset.mem_filter, mem_schedBlock_iff, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨hmem, rfl⟩; exact ⟨j, congrArg Fin.val ((huniq _).mp hmem), rfl⟩,
      by rintro ⟨j', hmod, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
         exact ⟨(huniq _).mpr (Fin.ext hmod), rfl⟩⟩
  rw [hfilt, Finset.card_map]

/-- Exact group multiplicity bound: in every block `s_hat`, each codeword group `T` occurs at most
`⌈η / S₀⌉` times in `schedBlock E hS₀ δ η s_hat`. -/
theorem card_schedBlock_group_le {K S₀ : ℕ} {E : Fin S₀ → Finset (Finset (Fin K))} (hS₀ : 1 ≤ S₀)
    (hdisj : Pairwise (Disjoint on E)) (δ η : ℕ) (s_hat : Fin ((δ * S₀) / η))
    (T : Finset (Fin K)) :
    #((schedBlock E hS₀ δ η s_hat).filter (fun p ↦ p.2 = T)) ≤
      Nat.ceil ((η : ℚ) / (S₀ : ℚ)) := by
  by_cases hex : ∃ s₀ : Fin S₀, T ∈ E s₀
  · obtain ⟨s₀, hs₀⟩ := hex; rw [card_schedBlock_filter_group_of_mem hS₀ hdisj δ η s_hat hs₀]
    exact card_filter_add_mod_eq_le hS₀ (s_hat.1 * η) η s₀.1
  · push Not at hex
    have hempty : (schedBlock E hS₀ δ η s_hat).filter (fun p ↦ p.2 = T) = ∅ := by
      ext ⟨j, T'⟩
      simp only [Finset.mem_filter, mem_schedBlock_iff, Finset.notMem_empty, iff_false, not_and]
      rintro hmem rfl; exact hex _ hmem
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _

/-- Packet-index multiplicity bound: for every user `k` and packet index `P` (`k ∉ P`), the number
of subpackets with packet index `P` delivered to user `k` in block `s_hat` is at most
`⌈η / S₀⌉`. -/
theorem card_schedBlock_packet_le {K S₀ : ℕ} {E : Fin S₀ → Finset (Finset (Fin K))} (hS₀ : 1 ≤ S₀)
    (hdisj : Pairwise (Disjoint on E)) (δ η : ℕ) (s_hat : Fin ((δ * S₀) / η))
    {k : Fin K} {P : Finset (Fin K)} (hkP : k ∉ P) :
    #((schedBlock E hS₀ δ η s_hat).filter (fun p ↦ k ∈ p.2 ∧ p.2.erase k = P)) ≤
      Nat.ceil ((η : ℚ) / (S₀ : ℚ)) := by
  have heq : (schedBlock E hS₀ δ η s_hat).filter (fun p ↦ k ∈ p.2 ∧ p.2.erase k = P) =
      (schedBlock E hS₀ δ η s_hat).filter (fun p ↦ p.2 = insert k P) := by
    ext p; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hp, hk, he⟩ ↦ ⟨hp, by rw [← he, Finset.insert_erase hk]⟩,
      fun ⟨hp, hT⟩ ↦ by rw [hT]; exact ⟨hp, Finset.mem_insert_self k P, Finset.erase_insert hkP⟩⟩
  rw [heq]; exact card_schedBlock_group_le hS₀ hdisj δ η s_hat (insert k P)

/-- Sharpness of the `⌈η / S₀⌉` multiplicity bound: in every block `s_hat`, for every user `k ∈ U`,
some codeword group `T` containing `k` occurs exactly `⌈η / S₀⌉` times. -/
theorem exists_schedBlock_group_eq_ceil {K S₀ β₀ : ℕ} {U : Finset (Fin K)}
    {E : Fin S₀ → Finset (Finset (Fin K))} (hS₀ : 1 ≤ S₀)
    (hdisj : Pairwise (Disjoint on E)) (hreg : ∀ s, Hypergraph.IsRegularOn (E s) U β₀)
    (hβ₀ : 1 ≤ β₀) (δ η : ℕ) (s_hat : Fin ((δ * S₀) / η)) {k : Fin K} (hk : k ∈ U) :
    ∃ T ∈ E ⟨(s_hat.1 * η) % S₀, Nat.mod_lt _ hS₀⟩,
      k ∈ T ∧
        #((schedBlock E hS₀ δ η s_hat).filter (fun p ↦ p.2 = T)) =
          Nat.ceil ((η : ℚ) / (S₀ : ℚ)) := by
  let s₀ : Fin S₀ := ⟨(s_hat.1 * η) % S₀, Nat.mod_lt _ hS₀⟩
  have hpos : 0 < #((E s₀).filter (k ∈ ·)) := by
    rw [Hypergraph.isRegularOn_iff.mp (hreg s₀) k hk]; exact hβ₀
  obtain ⟨T, hT⟩ := Finset.card_pos.mp hpos; rcases Finset.mem_filter.mp hT with ⟨hTE, hkT⟩
  refine ⟨T, hTE, hkT, ?_⟩; rw [card_schedBlock_filter_group_of_mem hS₀ hdisj δ η s_hat hTE]
  exact card_filter_add_mod_eq_self hS₀ (s_hat.1 * η) η

/-- Exact delivery completeness across all `M = (δ * S₀) / η` transmission blocks: every codeword
group `T ∈ U.powersetCard (t + 1)` is delivered exactly `δ` times. -/
theorem sum_card_schedBlock_group_eq {K S₀ t : ℕ} {U : Finset (Fin K)}
    {E : Fin S₀ → Finset (Finset (Fin K))} (hS₀ : 1 ≤ S₀)
    (hunion : U.powersetCard (t + 1) = Finset.univ.biUnion E)
    (hdisj : Pairwise (Disjoint on E)) {δ η : ℕ} (hdiv : η ∣ δ * S₀)
    {T : Finset (Fin K)} (hT : T ∈ U.powersetCard (t + 1)) :
    ∑ s_hat : Fin ((δ * S₀) / η),
        #((schedBlock E hS₀ δ η s_hat).filter (fun p ↦ p.2 = T)) = δ := by
  obtain ⟨s₀, -, hs₀⟩ := Finset.mem_biUnion.mp (hunion ▸ hT)
  simp_rw [fun s_hat ↦ card_schedBlock_filter_group_of_mem hS₀ hdisj δ η s_hat hs₀,
    Finset.card_filter]; rw [← Fintype.sum_prod_type']
  let e1 : Fin ((δ * S₀) / η) × Fin η ≃ Fin (δ * S₀) :=
    finProdFinEquiv.trans (finCongr (Nat.div_mul_cancel hdiv))
  have hsum1 : (∑ p : Fin ((δ * S₀) / η) × Fin η,
      if (p.1.1 * η + p.2.1) % S₀ = s₀.1 then 1 else 0) =
      ∑ c : Fin (δ * S₀), if c.1 % S₀ = s₀.1 then 1 else 0 := by
    refine Fintype.sum_equiv e1 _ _ fun p ↦ ?_
    have hval : (e1 p).1 = p.1.1 * η + p.2.1 := by simp [e1, finProdFinEquiv]; ring
    rw [hval]
  rw [hsum1, ← Finset.card_filter]
  let f : Fin δ → Fin (δ * S₀) := fun d ↦ ⟨d.1 * S₀ + s₀.1, by
    have hd : (d.1 + 1) * S₀ ≤ δ * S₀ := Nat.mul_le_mul_right S₀ d.2
    have : (d.1 + 1) * S₀ = d.1 * S₀ + S₀ := by ring
    have hs : s₀.1 < S₀ := s₀.2; omega⟩
  have hf : Function.Injective f := fun d₁ d₂ hEq ↦ by
    have hv : d₁.1 * S₀ + s₀.1 = d₂.1 * S₀ + s₀.1 := congrArg Fin.val hEq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hS₀ (by omega))
  have hbij : Finset.univ.filter (fun c : Fin (δ * S₀) ↦ c.1 % S₀ = s₀.1) =
      (Finset.univ : Finset (Fin δ)).map ⟨f, hf⟩ := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun hmod ↦ ⟨⟨c.1 / S₀, (Nat.div_lt_iff_lt_mul hS₀).mpr c.2⟩, Fin.ext ?_⟩, ?_⟩
    · change c.1 / S₀ * S₀ + s₀.1 = c.1
      have hdm := Nat.div_add_mod c.1 S₀; rw [hmod] at hdm; linarith
    · rintro ⟨d, hEq⟩; have hv : c.1 = d.1 * S₀ + s₀.1 := (congrArg Fin.val hEq).symm
      rw [hv, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt s₀.2]
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-! #### 4b. Feasible Stream Set `B_Ω` (`\eqref{eq:lin_fullmc_mac}`) and Equivalences -/

/-- Feasible multicast stream-count set `B_Ω` for transmitter antennas `L`, receiver antennas `G`,
coded caching gain `t`, and active user count `Ω`. -/
def feasibleMulticastStreams (L G t Ω : ℕ) : Set ℕ :=
  {β | ∃ η δ : ℕ, 1 ≤ η ∧ 1 ≤ δ ∧ η ∣ δ * baseSlotCount t Ω ∧
    β = η * baseBeta t Ω ∧ η * baseBeta t Ω ≤ G ∧
    (η : ℝ) ≤ ((L * baseSlotCount t Ω : ℕ) : ℝ) /
      ((1 + (Ω - t - 1) * baseSlotCount t Ω * baseBeta t Ω : ℕ) : ℝ)}

/-- Definitional unfolding of `feasibleMulticastStreams`. -/
lemma feasibleMulticastStreams_def (L G t Ω : ℕ) :
    feasibleMulticastStreams L G t Ω =
      {β | ∃ η δ : ℕ, 1 ≤ η ∧ 1 ≤ δ ∧ η ∣ δ * baseSlotCount t Ω ∧
        β = η * baseBeta t Ω ∧ η * baseBeta t Ω ≤ G ∧
        (η : ℝ) ≤ ((L * baseSlotCount t Ω : ℕ) : ℝ) /
          ((1 + (Ω - t - 1) * baseSlotCount t Ω * baseBeta t Ω : ℕ) : ℝ)} := by rfl

/-- Membership characterization for `feasibleMulticastStreams`. -/
@[grind =]
lemma mem_feasibleMulticastStreams_iff {L G t Ω β : ℕ} :
    β ∈ feasibleMulticastStreams L G t Ω ↔
      ∃ η δ : ℕ, 1 ≤ η ∧ 1 ≤ δ ∧ η ∣ δ * baseSlotCount t Ω ∧
        β = η * baseBeta t Ω ∧ η * baseBeta t Ω ≤ G ∧
        (η : ℝ) ≤ ((L * baseSlotCount t Ω : ℕ) : ℝ) /
          ((1 + (Ω - t - 1) * baseSlotCount t Ω * baseBeta t Ω : ℕ) : ℝ) := by rfl

/-- Algebraic equivalences for the multicast scheduling nullspace bound: the ceiling inequality
`⌈η / S₀⌉ ≤ L - (Ω - t - 1) * (η * β₀)` is equivalent to
`η * (1 + (Ω - t - 1) * S₀ * β₀) ≤ L * S₀`, the integer floor bound
`η ≤ (L * S₀) / (1 + (Ω - t - 1) * S₀ * β₀)`, and the real ratio bound in
`feasibleMulticastStreams`. -/
theorem multicast_ceil_bound_equiv {L t Ω η : ℕ} (hΩ : t + 1 ≤ Ω) :
    let S₀ := baseSlotCount t Ω
    let β₀ := baseBeta t Ω
    (((Nat.ceil ((η : ℚ) / (S₀ : ℚ)) : ℕ) : ℤ) ≤
        (L : ℤ) - ((Ω - t - 1 : ℕ) : ℤ) * ((η * β₀ : ℕ) : ℤ) ↔
      η * (1 + (Ω - t - 1) * S₀ * β₀) ≤ L * S₀) ∧
    (η * (1 + (Ω - t - 1) * S₀ * β₀) ≤ L * S₀ ↔
      η ≤ (L * S₀) / (1 + (Ω - t - 1) * S₀ * β₀)) ∧
    (η * (1 + (Ω - t - 1) * S₀ * β₀) ≤ L * S₀ ↔
      (η : ℝ) ≤ ((L * S₀ : ℕ) : ℝ) / ((1 + (Ω - t - 1) * S₀ * β₀ : ℕ) : ℝ)) := by
  intro S₀ β₀
  have hS₀Q : (0 : ℚ) < (S₀ : ℚ) := Nat.cast_pos.mpr (baseSlotCount_pos hΩ)
  have hden_pos : 0 < 1 + (Ω - t - 1) * S₀ * β₀ := by omega
  have hdenR : (0 : ℝ) < ((1 + (Ω - t - 1) * S₀ * β₀ : ℕ) : ℝ) := Nat.cast_pos.mpr hden_pos
  refine ⟨?_, (Nat.le_div_iff_mul_le hden_pos).symm, ?_⟩
  · constructor
    · intro hceil
      have hceilQ : ((Nat.ceil ((η : ℚ) / (S₀ : ℚ)) : ℕ) : ℚ) ≤
          (L : ℚ) - ((Ω - t - 1 : ℕ) : ℚ) * ((η * β₀ : ℕ) : ℚ) := by exact_mod_cast hceil
      have hmulQ := (div_le_iff₀ hS₀Q).mp ((Nat.le_ceil _).trans hceilQ)
      have hrearrQ : ((η * (1 + (Ω - t - 1) * S₀ * β₀) : ℕ) : ℚ) ≤ ((L * S₀ : ℕ) : ℚ) := by
        push_cast at hmulQ ⊢
        linarith
      exact_mod_cast hrearrQ
    · intro hmul
      have hmulQ : ((η * (1 + (Ω - t - 1) * S₀ * β₀) : ℕ) : ℚ) ≤ ((L * S₀ : ℕ) : ℚ) := by
        exact_mod_cast hmul
      have hdivQ : (η : ℚ) / (S₀ : ℚ) ≤
          (L : ℚ) - ((Ω - t - 1 : ℕ) : ℚ) * ((η : ℚ) * (β₀ : ℚ)) := by
        rw [div_le_iff₀ hS₀Q]
        push_cast at hmulQ
        linarith
      have hnonneg : (0 : ℚ) ≤ (L : ℚ) - ((Ω - t - 1 : ℕ) : ℚ) * ((η : ℚ) * (β₀ : ℚ)) :=
        (div_nonneg (Nat.cast_nonneg _) hS₀Q.le).trans hdivQ
      have hle_L : (Ω - t - 1) * (η * β₀) ≤ L := by
        have hQ : (((Ω - t - 1) * (η * β₀) : ℕ) : ℚ) ≤ (L : ℚ) := by push_cast; linarith
        exact_mod_cast hQ
      have hnat_ceil : Nat.ceil ((η : ℚ) / (S₀ : ℚ)) ≤ L - (Ω - t - 1) * (η * β₀) := by
        rw [Nat.ceil_le, Nat.cast_sub hle_L]
        push_cast
        exact hdivQ
      have hZ : ((Nat.ceil ((η : ℚ) / (S₀ : ℚ)) : ℕ) : ℤ) ≤
          ((L - (Ω - t - 1) * (η * β₀) : ℕ) : ℤ) := by exact_mod_cast hnat_ceil
      rwa [Nat.cast_sub hle_L, Nat.cast_mul] at hZ
  · exact ⟨fun h ↦ (le_div_iff₀ hdenR).mpr (by exact_mod_cast h),
      fun h ↦ by exact_mod_cast (le_div_iff₀ hdenR).mp h⟩

/-- Minimal subpacketization factor `δ = η / gcd(η, S₀)`: for any `1 ≤ η` and `S₀ : ℕ`, this `δ`
is positive, satisfies `η ∣ δ * S₀`, and divides every `δ'` with `η ∣ δ' * S₀`. -/
theorem minimal_delta_dvd {η : ℕ} (hη : 1 ≤ η) (S₀ : ℕ) :
    let δ := η / Nat.gcd η S₀
    1 ≤ δ ∧ η ∣ δ * S₀ ∧ ∀ δ' : ℕ, η ∣ δ' * S₀ → δ ∣ δ' := by
  intro δ
  set g := Nat.gcd η S₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left S₀ hη
  have hη_eq : g * δ = η := Nat.mul_div_cancel' (Nat.gcd_dvd_left η S₀)
  have hS₀_eq : g * (S₀ / g) = S₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_right η S₀)
  refine ⟨Nat.div_pos (Nat.gcd_le_left S₀ hη) hg_pos, ⟨S₀ / g, ?_⟩, fun δ' ⟨k, hk⟩ ↦ ?_⟩
  · calc δ * S₀ = δ * (g * (S₀ / g)) := by rw [hS₀_eq]
      _ = (g * δ) * (S₀ / g) := by ring
      _ = η * (S₀ / g) := by rw [hη_eq]
  · have hmul : g * (δ' * (S₀ / g)) = g * (δ * k) := by
      calc g * (δ' * (S₀ / g)) = δ' * (g * (S₀ / g)) := by ring
        _ = δ' * S₀ := by rw [hS₀_eq]
        _ = (g * δ) * k := by rw [hk, ← hη_eq]
        _ = g * (δ * k) := by ring
    exact (Nat.coprime_div_gcd_div_gcd hg_pos).dvd_of_dvd_mul_right
      ⟨k, Nat.eq_of_mul_eq_mul_left hg_pos hmul⟩

/-- Purely natural-number characterization of `feasibleMulticastStreams L G t Ω` for `t + 1 ≤ Ω`,
eliminating the existential subpacketization multiplier `δ` via `minimal_delta_dvd`. -/
theorem mem_feasibleMulticastStreams_iff_nat {L G t Ω β : ℕ} (hΩ : t + 1 ≤ Ω) :
    β ∈ feasibleMulticastStreams L G t Ω ↔
      ∃ η : ℕ, 1 ≤ η ∧ β = η * baseBeta t Ω ∧ η * baseBeta t Ω ≤ G ∧
        η * (1 + (Ω - t - 1) * baseSlotCount t Ω * baseBeta t Ω) ≤ L * baseSlotCount t Ω := by
  have heq := fun η : ℕ ↦ (multicast_ceil_bound_equiv (L := L) (η := η) hΩ).2.2
  refine ⟨?_, ?_⟩
  · rintro ⟨η, _, hη, -, -, hβ, hG, hR⟩; exact ⟨η, hη, hβ, hG, (heq η).mpr hR⟩
  · rintro ⟨η, hη, hβ, hG, hnat⟩
    obtain ⟨hδ_pos, hdiv, -⟩ := minimal_delta_dvd hη (baseSlotCount t Ω)
    exact ⟨η, η / Nat.gcd η (baseSlotCount t Ω), hη, hδ_pos, hdiv, hβ, hG, (heq η).mp hnat⟩

/-- Compatibility with the unicast DoF bound: every `β ∈ feasibleMulticastStreams L G t Ω`
(with `t + 1 ≤ Ω`) satisfies `1 ≤ β ≤ G` and
`β + (Ω - t - 1) * β * choose (Ω - 1) t ≤ L * choose (Ω - 1) t`. -/
theorem feasibleMulticastStreams_dof_compatible {L G t Ω β : ℕ} (hΩ : t + 1 ≤ Ω)
    (hβ : β ∈ feasibleMulticastStreams L G t Ω) :
    1 ≤ β ∧ β ≤ G ∧
      β + (Ω - t - 1) * β * Nat.choose (Ω - 1) t ≤ L * Nat.choose (Ω - 1) t := by
  obtain ⟨η, hη, rfl, hG, hnat⟩ := (mem_feasibleMulticastStreams_iff_nat hΩ).mp hβ
  refine ⟨Nat.mul_pos hη (baseBeta_pos t Ω), hG, ?_⟩
  have hmul := Nat.mul_le_mul_right (baseBeta t Ω) hnat
  have hprod := baseSlotCount_mul_baseBeta hΩ
  calc η * baseBeta t Ω + (Ω - t - 1) * (η * baseBeta t Ω) * Nat.choose (Ω - 1) t
      = η * baseBeta t Ω +
          (Ω - t - 1) * (η * baseBeta t Ω) * (baseSlotCount t Ω * baseBeta t Ω) := by rw [hprod]
    _ = η * (1 + (Ω - t - 1) * baseSlotCount t Ω * baseBeta t Ω) * baseBeta t Ω := by ring
    _ ≤ L * baseSlotCount t Ω * baseBeta t Ω := hmul
    _ = L * Nat.choose (Ω - 1) t := by rw [mul_assoc, hprod]

/-! #### 4c. Equivalent Interference Channel, Nullity, and Linear Decodability -/

/-- Equivalent interference channel linear map `\bar{H}_T : ℂ^L → ℂ^{|U \ T| × β}` for multicast
group `T`, stacking the effective receive-processed channels `U_{k'}^H H_{k'}` across all
non-intended users `k' ∈ U \ T`. -/
def mcEquivInterfChannel {K L G β : ℕ} (U T : Finset (Fin K))
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ) :
    (Fin L → ℂ) →ₗ[ℂ] (↥(U \ T) × Fin β → ℂ) where
  toFun w p := ((U_rx p.1.1)ᴴ *ᵥ (H p.1.1 *ᵥ w)) p.2
  map_add' w₁ w₂ := by ext p; simp [Matrix.mulVec_add]
  map_smul' c w := by ext p; simp [Matrix.mulVec_smul]

/-- Pointwise evaluation of `mcEquivInterfChannel`. -/
@[simp]
lemma mcEquivInterfChannel_apply {K L G β : ℕ} (U T : Finset (Fin K))
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ)
    (w : Fin L → ℂ) (p : ↥(U \ T) × Fin β) :
    mcEquivInterfChannel U T H U_rx w p = ((U_rx p.1.1)ᴴ *ᵥ (H p.1.1 *ᵥ w)) p.2 := by rfl

/-- Kernel characterization: `w ∈ ker (mcEquivInterfChannel U T H U_rx)` iff `w` nulls the
receive-processed interference `(U_rx k')ᴴ *ᵥ (H k' *ᵥ w)` at every non-intended user `k' ∈ U \ T`.
-/
theorem mem_ker_mcEquivInterfChannel_iff {K L G β : ℕ} {U T : Finset (Fin K)}
    {H : Fin K → Matrix (Fin G) (Fin L) ℂ} {U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ}
    {w : Fin L → ℂ} :
    w ∈ LinearMap.ker (mcEquivInterfChannel U T H U_rx) ↔
      ∀ k' ∈ U \ T, (U_rx k')ᴴ *ᵥ (H k' *ᵥ w) = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun hw k' hk' ↦ funext fun i ↦ by
      simpa [mcEquivInterfChannel_apply] using congrFun hw (⟨k', hk'⟩, i),
    fun hnull ↦ funext fun ⟨⟨k', hk'⟩, i⟩ ↦ by simp [mcEquivInterfChannel_apply, hnull k' hk']⟩

/-- Rank-nullity lower bound on the ZF nullspace dimension: for `T ∈ U.powersetCard (t + 1)`,
`L - (#U - t - 1) * β ≤ Module.finrank ℂ (ker (mcEquivInterfChannel U T H U_rx))`. -/
theorem finrank_ker_mcEquivInterfChannel_ge {K L G t β : ℕ} {U T : Finset (Fin K)}
    (hT : T ∈ U.powersetCard (t + 1))
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ) :
    L - (#U - t - 1) * β ≤
      Module.finrank ℂ (LinearMap.ker (mcEquivInterfChannel U T H U_rx)) := by
  rcases Finset.mem_powersetCard.mp hT with ⟨hTU, hTcard⟩
  have hsdiff : #(U \ T) = #U - t - 1 := by
    rw [Finset.card_sdiff_of_subset hTU, hTcard, Nat.sub_sub]
  have hrn := LinearMap.finrank_range_add_finrank_ker (mcEquivInterfChannel U T H U_rx)
  have hcod : Module.finrank ℂ (↥(U \ T) × Fin β → ℂ) = (#U - t - 1) * β := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
      hsdiff]
  have hrange : Module.finrank ℂ (LinearMap.range (mcEquivInterfChannel U T H U_rx)) ≤
      (#U - t - 1) * β := hcod ▸ Submodule.finrank_le _
  rw [Module.finrank_fin_fun] at hrn
  omega

/-- Exact rank-nullity equality when `mcEquivInterfChannel U T H U_rx` has full row rank. -/
theorem finrank_ker_mcEquivInterfChannel_eq_of_surjective {K L G t β : ℕ} {U T : Finset (Fin K)}
    (hT : T ∈ U.powersetCard (t + 1))
    {H : Fin K → Matrix (Fin G) (Fin L) ℂ} {U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ}
    (hsurj : Function.Surjective (mcEquivInterfChannel U T H U_rx)) :
    Module.finrank ℂ (LinearMap.ker (mcEquivInterfChannel U T H U_rx)) =
      L - (#U - t - 1) * β := by
  rcases Finset.mem_powersetCard.mp hT with ⟨hTU, hTcard⟩
  have hsdiff : #(U \ T) = #U - t - 1 := by
    rw [Finset.card_sdiff_of_subset hTU, hTcard, Nat.sub_sub]
  have hrn := LinearMap.finrank_range_add_finrank_ker (mcEquivInterfChannel U T H U_rx)
  rw [Module.finrank_fin_fun, LinearMap.range_eq_top.mpr hsurj, finrank_top,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
    hsdiff] at hrn
  omega

/-- Zero-forcing interference nulling at linear receivers: if every scheduled beamformer `w p` lies
in the ZF nullspace for `U \ p.2`, then after receive filtering by `(U_rx k)ᴴ`, every user `k ∈ U`
observes strictly its intended multicast streams (`k ∈ p.2`) plus filtered noise. -/
theorem rxSignal_schedTxSignal_zf_cancel {K L G η β : ℕ} {U : Finset (Fin K)}
    (S : Finset (Fin η × Finset (Fin K)))
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ)
    (w : Fin η × Finset (Fin K) → Fin L → ℂ)
    (x : Fin η × Finset (Fin K) → ℂ)
    (z : Fin K → Fin G → ℂ)
    (hzf : ∀ p ∈ S, ∀ k' ∈ U \ p.2, (U_rx k')ᴴ *ᵥ (H k' *ᵥ w p) = 0)
    {k : Fin K} (hk : k ∈ U) :
    (U_rx k)ᴴ *ᵥ rxSignal (H k) (schedTxSignal S w x) (z k) =
      (∑ p ∈ S.filter (fun p ↦ k ∈ p.2), x p • ((U_rx k)ᴴ *ᵥ (H k *ᵥ w p))) +
        (U_rx k)ᴴ *ᵥ z k := by
  rw [schedTxSignal, rxSignal_unicast_decomp, Matrix.mulVec_add, Matrix.mulVec_sum]
  refine congrArg (· + (U_rx k)ᴴ *ᵥ z k) ?_
  have hsmul : ∀ p ∈ S, (U_rx k)ᴴ *ᵥ (x p • (H k *ᵥ w p)) = x p • ((U_rx k)ᴴ *ᵥ (H k *ᵥ w p)) :=
    fun p _ ↦ Matrix.mulVec_smul (U_rx k)ᴴ (x p) (H k *ᵥ w p)
  rw [Finset.sum_congr rfl hsmul, ← Finset.sum_filter_add_sum_filter_not S (fun p ↦ k ∈ p.2)]
  have hzero : ∑ p ∈ S.filter (fun p ↦ ¬ k ∈ p.2), x p • ((U_rx k)ᴴ *ᵥ (H k *ᵥ w p)) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨hpS, hk_not⟩
    rw [hzf p hpS k (Finset.mem_sdiff.mpr ⟨hk, hk_not⟩), smul_zero]
  rw [hzero, add_zero]

/-- Linear multicast stream separation via post-combining: given zero-forcing transmit beamformers
`w` on a scheduled block `B` whose effective received vectors under `U_rx` are linearly independent
at every active user `k ∈ U`, post-multiplying `U_rx k` by `((eff k hk)⁻¹)ᴴ` yields linear receive
decoders `U_dec` preserving all inter-user ZF nulling conditions and separating all `β` intended
multicast streams at every `k ∈ U` with exact unit gain. -/
theorem exists_multicast_linear_decoder {K L G η β : ℕ}
    (U : Finset (Fin K)) (B : Finset (Fin η × Finset (Fin K)))
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ)
    (e : ∀ k ∈ U, Fin β ≃ {p // p ∈ B.filter (fun p ↦ k ∈ p.2)})
    (w : Fin η × Finset (Fin K) → Fin L → ℂ)
    (hzf : ∀ p ∈ B, ∀ k' ∈ U \ p.2, (U_rx k')ᴴ *ᵥ (H k' *ᵥ w p) = 0)
    (hli : ∀ k (hk : k ∈ U),
      LinearIndependent ℂ fun j : Fin β ↦ (U_rx k)ᴴ *ᵥ (H k *ᵥ w (e k hk j).val)) :
    ∃ U_dec : Fin K → Matrix (Fin G) (Fin β) ℂ,
      (∀ p ∈ B, ∀ k' ∈ U \ p.2, (U_dec k')ᴴ *ᵥ (H k' *ᵥ w p) = 0) ∧
      (∀ (x : Fin η × Finset (Fin K) → ℂ) (z : Fin K → Fin G → ℂ)
        (k : Fin K) (hk : k ∈ U) (j : Fin β),
        ((U_dec k)ᴴ *ᵥ rxSignal (H k) (schedTxSignal B w x) (z k)) j =
          x (e k hk j).val + ((U_dec k)ᴴ *ᵥ z k) j) := by
  classical
  let eff : ∀ k (hk : k ∈ U), Matrix (Fin β) (Fin β) ℂ := fun k hk ↦
    Matrix.of fun i j ↦ ((U_rx k)ᴴ *ᵥ (H k *ᵥ w (e k hk j).val)) i
  have heff_unit : ∀ k (hk : k ∈ U), IsUnit (eff k hk) := fun k hk ↦ by
    have hcol : (eff k hk).col =
        fun j : Fin β ↦ (U_rx k)ᴴ *ᵥ (H k *ᵥ w (e k hk j).val) := by ext j i; rfl
    exact Matrix.linearIndependent_col_iff_isUnit.mp (hcol.symm ▸ hli k hk)
  let C : Fin K → Matrix (Fin β) (Fin β) ℂ := fun k ↦
    if hk : k ∈ U then (eff k hk)⁻¹ else 1
  let U_dec : Fin K → Matrix (Fin G) (Fin β) ℂ := fun k ↦ U_rx k * (C k)ᴴ
  have hzf_dec : ∀ p ∈ B, ∀ k' ∈ U \ p.2, (U_dec k')ᴴ *ᵥ (H k' *ᵥ w p) = 0 := by
    intro p hp k' hk'
    simp only [U_dec, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mulVec_mulVec, hzf p hp k' hk', Matrix.mulVec_zero]
  refine ⟨U_dec, hzf_dec, fun x z k hk j ↦ ?_⟩
  rw [rxSignal_schedTxSignal_zf_cancel B H U_dec w x z hzf_dec hk]
  simp only [Pi.add_apply]; congr 1
  have hU_conj : (U_dec k)ᴴ = (eff k hk)⁻¹ * (U_rx k)ᴴ := by
    simp only [U_dec, C, hk, ↓reduceDIte, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hsum_eq :
      (∑ p ∈ B.filter (fun p ↦ k ∈ p.2), x p • ((U_dec k)ᴴ *ᵥ (H k *ᵥ w p))) =
        ∑ m : Fin β, x (e k hk m).val • ((eff k hk)⁻¹ *ᵥ (eff k hk).col m) := by
    rw [← Finset.sum_coe_sort (B.filter (fun p ↦ k ∈ p.2))]
    refine Fintype.sum_equiv (e k hk).symm _ _ fun p ↦ ?_
    have heq : (e k hk ((e k hk).symm p)).val = p.val :=
      congrArg Subtype.val ((e k hk).apply_symm_apply p)
    have hcol_m : (U_rx k)ᴴ *ᵥ (H k *ᵥ w p.val) = (eff k hk).col ((e k hk).symm p) := by
      ext i; simp only [Matrix.col, Matrix.transpose_apply, eff, Matrix.of_apply, heq]
    rw [heq, hU_conj, ← Matrix.mulVec_mulVec, hcol_m]
  rw [hsum_eq, Finset.sum_apply]
  have hinv_mul : (eff k hk)⁻¹ * eff k hk = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (heff_unit k hk))
  have hcol_id : ∀ m : Fin β, ((eff k hk)⁻¹ *ᵥ (eff k hk).col m) j = if j = m then 1 else 0 := by
    intro m
    have h1 : ((eff k hk)⁻¹ *ᵥ (eff k hk).col m) j = ((eff k hk)⁻¹ * eff k hk) j m := by
      simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.col]
    rw [h1, hinv_mul, Matrix.one_apply]
  simp only [Pi.smul_apply, smul_eq_mul, hcol_id, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Multicast scheduling mechanism and generic-channel linear ZF stream decodability: for every
`β ∈ feasibleMulticastStreams L G t #U`, there exist table parameters `η, δ ≥ 1` with
`η ∣ δ * S₀` and `β = η * β₀ ≤ G`, a Baranyai base partition `E`, per-user stream indexings `e`,
and an open, dense, Gaussian- and Lebesgue-almost-sure MIMO channel set `𝒰` such that:
1. every transmission block `s_hat` schedules `η * B₀` multicast streams and delivers exactly `β`
   intended streams to every user `k ∈ U`,
2. across all `(δ * S₀) / η` blocks every codeword group `T ∈ U.powersetCard (t + 1)` is delivered
   exactly `δ` times,
3. in every block `s_hat`, every group `T` has multiplicity `≤ ⌈η / S₀⌉ ≤ L - (#U - t - 1) * β`,
4. for every `H ∈ 𝒰`, there exist per-block ZF transmit beamformers `w` and linear receive decoders
   `U_dec` achieving zero inter-user interference and exact unit-gain separation of all `β`
   intended multicast streams at every user `k ∈ U`. -/
theorem thm_multicast_scheduling {K L G t : ℕ} (U : Finset (Fin K)) (hU : t + 1 ≤ #U)
    {β : ℕ} (hβ : β ∈ feasibleMulticastStreams L G t #U) :
    let Ω := #U
    let B₀ := baseGroupCount t Ω
    let β₀ := baseBeta t Ω
    let S₀ := baseSlotCount t Ω
    ∃ (η δ : ℕ) (_hη : 1 ≤ η) (_hδ : 1 ≤ δ) (_hdiv : η ∣ δ * S₀)
      (E : Fin S₀ → Finset (Finset (Fin K)))
      (e : ∀ (s_hat : Fin ((δ * S₀) / η)) (k : Fin K), k ∈ U →
        Fin β ≃ {p // p ∈ (schedBlock E (baseSlotCount_pos hU) δ η s_hat).filter
          (fun p ↦ k ∈ p.2)})
      (𝒰 : Set (Fin K → Matrix (Fin G) (Fin L) ℂ)),
      β = η * β₀ ∧
      β ≤ G ∧
      (∀ s_hat : Fin ((δ * S₀) / η),
        #(schedBlock E (baseSlotCount_pos hU) δ η s_hat) = η * B₀) ∧
      (∀ s_hat : Fin ((δ * S₀) / η), ∀ k ∈ U,
        #((schedBlock E (baseSlotCount_pos hU) δ η s_hat).filter (fun p ↦ k ∈ p.2)) = β) ∧
      (∀ T ∈ U.powersetCard (t + 1),
        ∑ s_hat : Fin ((δ * S₀) / η),
          #((schedBlock E (baseSlotCount_pos hU) δ η s_hat).filter (fun p ↦ p.2 = T)) = δ) ∧
      (∀ s_hat : Fin ((δ * S₀) / η), ∀ T ∈ U.powersetCard (t + 1),
        #((schedBlock E (baseSlotCount_pos hU) δ η s_hat).filter (fun p ↦ p.2 = T)) ≤
          Nat.ceil ((η : ℚ) / (S₀ : ℚ)) ∧
        Nat.ceil ((η : ℚ) / (S₀ : ℚ)) ≤ L - (Ω - t - 1) * β) ∧
      IsOpen 𝒰 ∧ Dense 𝒰 ∧
      (∀ᵐ H ∂iidComplexGaussianChannelMeasure K G L, H ∈ 𝒰) ∧
      (∀ᵐ H ∂(MeasureTheory.volume :
          MeasureTheory.Measure (Fin K → Matrix (Fin G) (Fin L) ℂ)), H ∈ 𝒰) ∧
      ∀ H ∈ 𝒰,
        ∃ (w : Fin ((δ * S₀) / η) → Fin η × Finset (Fin K) → Fin L → ℂ)
          (U_dec : Fin ((δ * S₀) / η) → Fin K → Matrix (Fin G) (Fin β) ℂ),
          (∀ s_hat : Fin ((δ * S₀) / η),
            ∀ p ∈ schedBlock E (baseSlotCount_pos hU) δ η s_hat,
            ∀ k' ∈ U \ p.2, (U_dec s_hat k')ᴴ *ᵥ (H k' *ᵥ w s_hat p) = 0) ∧
          (∀ (s_hat : Fin ((δ * S₀) / η)) (x : Fin η × Finset (Fin K) → ℂ)
            (z : Fin K → Fin G → ℂ) (k : Fin K) (hk : k ∈ U) (j : Fin β),
            ((U_dec s_hat k)ᴴ *ᵥ rxSignal (H k)
                (schedTxSignal (schedBlock E (baseSlotCount_pos hU) δ η s_hat)
                  (w s_hat) x) (z k)) j =
              x (e s_hat k hk j).val + ((U_dec s_hat k)ᴴ *ᵥ z k) j) := by
  classical
  intro Ω B₀ β₀ S₀
  obtain ⟨η, δ, hη, hδ, hdiv, hβ_eq, hβ_G_raw, hη_R⟩ := mem_feasibleMulticastStreams_iff.mp hβ
  have hβG : β ≤ G := hβ_eq ▸ hβ_G_raw
  have hS₀ : 1 ≤ S₀ := baseSlotCount_pos hU
  obtain ⟨E, hunion, hdisj, hcard, _hspan, hreg⟩ := thm_base_scheduling U hU
  have hequiv := multicast_ceil_bound_equiv (L := L) (η := η) hU
  have hceilZ : ((Nat.ceil ((η : ℚ) / (S₀ : ℚ)) : ℕ) : ℤ) ≤
      (L : ℤ) - ((Ω - t - 1 : ℕ) : ℤ) * ((η * β₀ : ℕ) : ℤ) :=
    hequiv.1.mpr (hequiv.2.2.mpr hη_R)
  have hm : (Ω - t - 1) * β ≤ L := by rw [hβ_eq]; dsimp only [Ω, S₀, β₀] at hceilZ ⊢; omega
  have hceil_nat : Nat.ceil ((η : ℚ) / (S₀ : ℚ)) ≤ L - (Ω - t - 1) * β := by
    rw [hβ_eq]; dsimp only [Ω, S₀, β₀] at hceilZ ⊢; omega
  have huser_card : ∀ s_hat : Fin ((δ * S₀) / η), ∀ k ∈ U,
      #((schedBlock E hS₀ δ η s_hat).filter (fun p ↦ k ∈ p.2)) = β :=
    fun s_hat k hk ↦ by rw [card_schedBlock_user_streams hS₀ hreg δ η s_hat hk, hβ_eq]
  let e : ∀ (s_hat : Fin ((δ * S₀) / η)) (k : Fin K), k ∈ U →
      Fin β ≃ {p // p ∈ (schedBlock E hS₀ δ η s_hat).filter (fun p ↦ k ∈ p.2)} :=
    fun s_hat k hk ↦
      (((schedBlock E hS₀ δ η s_hat).filter (fun p ↦ k ∈ p.2)).equivFinOfCardEq
        (huser_card s_hat k hk)).symm
  have hgrp : ∀ s_hat : Fin ((δ * S₀) / η), ∀ p ∈ schedBlock E hS₀ δ η s_hat,
      p.2 ∈ U.powersetCard (t + 1) := fun s_hat p hp ↦ by
    rw [hunion]
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, mem_schedBlock_iff.mp hp⟩
  have hI_cap : ∀ s_hat : Fin ((δ * S₀) / η), ∀ k ∈ U, ∀ T ∈ U.powersetCard (t + 1),
      #(((schedBlock E hS₀ δ η s_hat).filter (fun p ↦ k ∈ p.2)).filter (fun p ↦ p.2 = T)) ≤
        L - (Ω - t - 1) * β := fun s_hat k _ T _ ↦
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
      ((card_schedBlock_group_le hS₀ hdisj δ η s_hat T).trans hceil_nat)
  obtain ⟨𝒰, hOpen, hDense, hGauss, hVol, hH_dec⟩ :=
    exists_generic_channel_set_zf_blocks_decodable U rfl hU hβG hm
      (fun s_hat ↦ schedBlock E hS₀ δ η s_hat) Prod.snd
      (fun s_hat k ↦ (schedBlock E hS₀ δ η s_hat).filter (fun p ↦ k ∈ p.2))
      hgrp (fun _ _ _ ↦ Finset.filter_subset _ _)
      (fun _ _ _ _ hp ↦ (Finset.mem_filter.mp hp).2) huser_card hI_cap
  refine ⟨η, δ, hη, hδ, hdiv, E, e, 𝒰, hβ_eq, hβG,
    fun s_hat ↦ card_schedBlock hS₀ hcard δ η s_hat, huser_card,
    fun T hT ↦ sum_card_schedBlock_group_eq hS₀ hunion hdisj hdiv hT,
    fun s_hat T _ ↦ ⟨card_schedBlock_group_le hS₀ hdisj δ η s_hat T, hceil_nat⟩,
    hOpen, hDense, hGauss, hVol, fun H hH ↦ ?_⟩
  obtain ⟨w, hzf_rx, hli_rx⟩ := hH_dec H hH
  let U_rx : Fin K → Matrix (Fin G) (Fin β) ℂ := fun _ ↦ stdRxCombiner G β hβG
  have hdec_ex : ∀ s_hat : Fin ((δ * S₀) / η),
      ∃ U_dec_s : Fin K → Matrix (Fin G) (Fin β) ℂ,
        (∀ p ∈ schedBlock E hS₀ δ η s_hat,
          ∀ k' ∈ U \ p.2, (U_dec_s k')ᴴ *ᵥ (H k' *ᵥ w s_hat p) = 0) ∧
        (∀ (x : Fin η × Finset (Fin K) → ℂ) (z : Fin K → Fin G → ℂ)
          (k : Fin K) (hk : k ∈ U) (j : Fin β),
          ((U_dec_s k)ᴴ *ᵥ rxSignal (H k)
              (schedTxSignal (schedBlock E hS₀ δ η s_hat) (w s_hat) x) (z k)) j =
            x (e s_hat k hk j).val + ((U_dec_s k)ᴴ *ᵥ z k) j) := fun s_hat ↦
    exists_multicast_linear_decoder U (schedBlock E hS₀ δ η s_hat) H U_rx (e s_hat) (w s_hat)
      (hzf_rx s_hat) (fun k hk ↦ (hli_rx s_hat k hk).comp (e s_hat k hk) (e s_hat k hk).injective)
  choose U_dec hU_dec using hdec_ex
  exact ⟨w, U_dec, fun s_hat ↦ (hU_dec s_hat).1, fun s_hat ↦ (hU_dec s_hat).2⟩

end SchedulingMechanism

/-! ### 5. Example 4: Scheduling Examples (`K ≥ 10, t = 1, L = 10, G = 3`) -/

section SchedulingExamples

open Finset Function
open scoped Matrix

/-- Benchmark `Ω = 2` (`t = 1, L = 10, G = 3`): `β₀ = B₀ = S₀ = 1`. -/
theorem schedExample_omega2_params :
    baseBeta 1 2 = 1 ∧ baseGroupCount 1 2 = 1 ∧ baseSlotCount 1 2 = 1 := by decide

/-- Benchmark `Ω = 2` (`t = 1, L = 10, G = 3`): `B_{Ω=2} = {1, 2, 3}`. -/
theorem schedExample_omega2_feasible :
    feasibleMulticastStreams 10 3 1 2 = {1, 2, 3} := by
  ext β; rw [mem_feasibleMulticastStreams_iff_nat (by omega)]
  simp only [schedExample_omega2_params.1, schedExample_omega2_params.2.2,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨η, hη, rfl, hG, _⟩; omega, by
    rintro (rfl | rfl | rfl); exacts [⟨1, by omega, rfl, by omega, by omega⟩,
      ⟨2, by omega, rfl, by omega, by omega⟩, ⟨3, by omega, rfl, by omega, by omega⟩]⟩

/-- Benchmark `Ω = 2`: achievable multicast DoF values `{2 * β | β ∈ B_{Ω=2}} = {2, 4, 6}`. -/
theorem schedExample_omega2_dofs :
    {d : ℕ | ∃ β ∈ feasibleMulticastStreams 10 3 1 2, d = 2 * β} = {2, 4, 6} := by
  rw [schedExample_omega2_feasible]; ext d
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨β, rfl | rfl | rfl, rfl⟩ <;> omega,
    by rintro (rfl | rfl | rfl); exacts [⟨1, Or.inl rfl, rfl⟩,
      ⟨2, Or.inr (Or.inl rfl), rfl⟩, ⟨3, Or.inr (Or.inr rfl), rfl⟩]⟩

/-- Benchmark `Ω = 2` with `η = δ = 2`: `2 ∣ 2 * S₀`, `M = 1`, and `2 ∈ B_{Ω=2}`. -/
theorem schedExample_omega2_eta2 :
    2 ∣ 2 * baseSlotCount 1 2 ∧ (2 * baseSlotCount 1 2) / 2 = 1 ∧
      2 ∈ feasibleMulticastStreams 10 3 1 2 :=
  ⟨by decide, by decide, by rw [schedExample_omega2_feasible]; simp⟩

/-- Benchmark `Ω = 4` (`t = 1, L = 10, G = 3`): `β₀ = 1, B₀ = 2, S₀ = 3`. -/
theorem schedExample_omega4_params :
    baseBeta 1 4 = 1 ∧ baseGroupCount 1 4 = 2 ∧ baseSlotCount 1 4 = 3 := by decide

/-- Explicit `1`-factorization of `K_4^2`: slot 0: `{{0, 1}, {2, 3}}`,
slot 1: `{{0, 2}, {1, 3}}`, slot 2: `{{0, 3}, {1, 2}}`. -/
def omega4BasePartition : Fin 3 → Finset (Finset (Fin 4))
  | ⟨0, _⟩ => {{0, 1}, {2, 3}}
  | ⟨1, _⟩ => {{0, 2}, {1, 3}}
  | ⟨2, _⟩ => {{0, 3}, {1, 2}}

/-- Verification of all base-scheduling partition and `1`-regularity properties for
`omega4BasePartition`. -/
theorem omega4BasePartition_valid :
    (Finset.univ : Finset (Fin 4)).powersetCard 2 = Finset.univ.biUnion omega4BasePartition ∧
      Pairwise (Disjoint on omega4BasePartition) ∧
      (∀ s, #(omega4BasePartition s) = 2) ∧
      (∀ s, (omega4BasePartition s).biUnion id = Finset.univ) ∧
      (∀ s, Hypergraph.IsRegularOn (omega4BasePartition s) Finset.univ 1) := by
  refine ⟨by decide, fun i j ↦ ?_, by decide, by decide, fun s ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> decide
  · rw [Hypergraph.isRegularOn_iff]; fin_cases s <;> decide

/-- Benchmark `Ω = 4` (`t = 1, L = 10, G = 3`): `B_{Ω=4} = {1, 2, 3}`. -/
theorem schedExample_omega4_feasible :
    feasibleMulticastStreams 10 3 1 4 = {1, 2, 3} := by
  ext β; rw [mem_feasibleMulticastStreams_iff_nat (by omega)]
  simp only [schedExample_omega4_params.1, schedExample_omega4_params.2.2,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨η, hη, rfl, hG, _⟩; omega, by
    rintro (rfl | rfl | rfl); exacts [⟨1, by omega, rfl, by omega, by omega⟩,
      ⟨2, by omega, rfl, by omega, by omega⟩, ⟨3, by omega, rfl, by omega, by omega⟩]⟩

/-- Benchmark `Ω = 4`: achievable multicast DoF values `{4 * β | β ∈ B_{Ω=4}} = {4, 8, 12}`. -/
theorem schedExample_omega4_dofs :
    {d : ℕ | ∃ β ∈ feasibleMulticastStreams 10 3 1 4, d = 4 * β} = {4, 8, 12} := by
  rw [schedExample_omega4_feasible]; ext d
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨β, rfl | rfl | rfl, rfl⟩ <;> omega,
    by rintro (rfl | rfl | rfl); exacts [⟨1, Or.inl rfl, rfl⟩,
      ⟨2, Or.inr (Or.inl rfl), rfl⟩, ⟨3, Or.inr (Or.inr rfl), rfl⟩]⟩

/-- Benchmark `Ω = 4` with `η = 3, δ = 1`: all `3` slots of `omega4BasePartition` are superposed
into one block (`M = 1`) of `6` streams, delivering `3` streams per user without extra
subpacketization (`δ = 1`). -/
theorem schedExample_omega4_eta3_delta1 :
    3 ∣ 1 * 3 ∧
      (1 * 3) / 3 = 1 ∧
      #(schedBlock omega4BasePartition (by omega) 1 3 ⟨0, by decide⟩) = 6 ∧
      ∀ k : Fin 4,
        #((schedBlock omega4BasePartition (by omega) 1 3 ⟨0, by decide⟩).filter
          (fun p ↦ k ∈ p.2)) = 3 :=
  ⟨dvd_refl 3, by decide,
    card_schedBlock (by omega) omega4BasePartition_valid.2.2.1 1 3 ⟨0, by decide⟩,
    fun k ↦ by
      simpa using card_schedBlock_user_streams (by omega) omega4BasePartition_valid.2.2.2.2
        1 3 ⟨0, by decide⟩ (Finset.mem_univ k)⟩

/-- Benchmark `Ω = 5` (`t = 1, L = 10, G = 3`): `β₀ = 2, B₀ = 5, S₀ = 2`. -/
theorem schedExample_omega5_params :
    baseBeta 1 5 = 2 ∧ baseGroupCount 1 5 = 5 ∧ baseSlotCount 1 5 = 2 := by decide

/-- Explicit `2`-factorization of `K_5^2` into two Hamiltonian `5`-cycles:
slot 0: `{{0, 1}, {1, 2}, {2, 3}, {3, 4}, {0, 4}}`,
slot 1: `{{0, 2}, {1, 3}, {2, 4}, {0, 3}, {1, 4}}`. -/
def omega5BasePartition : Fin 2 → Finset (Finset (Fin 5))
  | ⟨0, _⟩ => {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {0, 4}}
  | ⟨1, _⟩ => {{0, 2}, {1, 3}, {2, 4}, {0, 3}, {1, 4}}

/-- Verification of all base-scheduling partition and `2`-regularity properties for
`omega5BasePartition`. -/
theorem omega5BasePartition_valid :
    (Finset.univ : Finset (Fin 5)).powersetCard 2 = Finset.univ.biUnion omega5BasePartition ∧
      Pairwise (Disjoint on omega5BasePartition) ∧
      (∀ s, #(omega5BasePartition s) = 5) ∧
      (∀ s, (omega5BasePartition s).biUnion id = Finset.univ) ∧
      (∀ s, Hypergraph.IsRegularOn (omega5BasePartition s) Finset.univ 2) := by
  refine ⟨by decide, fun i j ↦ ?_, by decide, by decide, fun s ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> decide
  · rw [Hypergraph.isRegularOn_iff]; fin_cases s <;> decide

/-- Benchmark `Ω = 5` (`t = 1, L = 10, G = 3`): `B_{Ω=5} = {2}` (DoF `10`). -/
theorem schedExample_omega5_feasible :
    feasibleMulticastStreams 10 3 1 5 = {2} := by
  ext β; rw [mem_feasibleMulticastStreams_iff_nat (by omega)]
  simp only [schedExample_omega5_params.1, schedExample_omega5_params.2.2, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨η, hη, rfl, hG, hnat⟩; omega,
    by rintro rfl; exact ⟨1, by omega, rfl, by omega, by omega⟩⟩

/-- Multicast vs. unicast DoF gap for `Ω = 5, t = 1, L = 10, G = 3`: linear multicast scheduling
achieves only `β = 2` (DoF `10`) and excludes `β = 3`, whereas the unicast feasibility bound is
satisfied by `β = 3` (achieving DoF `15`). -/
theorem schedExample_omega5_dof_gap :
    2 ∈ feasibleMulticastStreams 10 3 1 5 ∧
      3 ∉ feasibleMulticastStreams 10 3 1 5 ∧
      5 * 2 = 10 ∧
      (3 ≤ 3 ∧ 3 + (5 - 1 - 1) * 3 * Nat.choose (5 - 1) 1 ≤ 10 * Nat.choose (5 - 1) 1 ∧
        5 * 3 = 15) := by
  rw [schedExample_omega5_feasible]
  exact ⟨rfl, by simp, rfl, le_rfl, by decide, rfl⟩

/-- Benchmark `Ω = 7` (`t = 1, L = 10, G = 3`): `β₀ = 2, B₀ = 7, S₀ = 3`. -/
theorem schedExample_omega7_params :
    baseBeta 1 7 = 2 ∧ baseGroupCount 1 7 = 7 ∧ baseSlotCount 1 7 = 3 := by decide

/-- Benchmark `Ω = 7` (`t = 1, L = 10, G = 3`): `B_{Ω=7} = ∅` (no linear multicast scheduling
exists). -/
theorem schedExample_omega7_feasible :
    feasibleMulticastStreams 10 3 1 7 = ∅ := by
  ext β; rw [mem_feasibleMulticastStreams_iff_nat (by omega)]
  simp only [schedExample_omega7_params.1, schedExample_omega7_params.2.2,
    Set.mem_empty_iff_false, iff_false, not_exists]
  intro η; omega

/-- Lifted `1`-factorization of `{0, 1, 2, 3}.powersetCard 2` inside `Fin 10` corresponding to
`omega4BasePartition`. -/
def omega4LiftedPartition : Fin 3 → Finset (Finset (Fin 10))
  | ⟨0, _⟩ => {{0, 1}, {2, 3}}
  | ⟨1, _⟩ => {{0, 2}, {1, 3}}
  | ⟨2, _⟩ => {{0, 3}, {1, 2}}

/-- User-distinct full-rank `3 × 10` complex MIMO channels for the `Ω = 4` benchmark
(`K = 10, L = 10, G = 3`), selecting antenna triples `(0, 1, 2)`, `(0, 3, 4)`, `(1, 3, 5)`, and
`(2, 4, 5)` for active users `0, 1, 2, 3`. -/
def omega4Channel (k : Fin 10) : Matrix (Fin 3) (Fin 10) ℂ :=
  Matrix.of fun i j ↦
    if k = 0 then (match i.1, j.1 with | 0, 0 | 1, 1 | 2, 2 => 1 | _, _ => 0)
    else if k = 1 then (match i.1, j.1 with | 0, 0 | 1, 3 | 2, 4 => 1 | _, _ => 0)
    else if k = 2 then (match i.1, j.1 with | 0, 1 | 1, 3 | 2, 5 => 1 | _, _ => 0)
    else if k = 3 then (match i.1, j.1 with | 0, 2 | 1, 4 | 2, 5 => 1 | _, _ => 0)
    else if i.1 = j.1 then 1 else 0

/-- Standard-basis multicast transmit beamformers `w : Fin 3 × Finset (Fin 10) → Fin 10 → ℂ` for
the `Ω = 4` benchmark, assigning `e₀, e₁, e₂, e₃, e₄, e₅` to the six user pairs
`{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}`. -/
def omega4Beamformer (p : Fin 3 × Finset (Fin 10)) : Fin 10 → ℂ :=
  if p.2 = {0, 1} then Pi.single 0 1
  else if p.2 = {0, 2} then Pi.single 1 1
  else if p.2 = {0, 3} then Pi.single 2 1
  else if p.2 = {1, 2} then Pi.single 3 1
  else if p.2 = {1, 3} then Pi.single 4 1
  else if p.2 = {2, 3} then Pi.single 5 1
  else 0

private def omega4RxIdx (k : Fin 10) (p : Fin 3 × Finset (Fin 10)) : Fin 3 :=
  if k = 0 then p.1
  else if k = 1 then (if p.1 = 0 then 0 else if p.1 = 2 then 1 else 2)
  else if k = 2 then (if p.1 = 1 then 0 else if p.1 = 2 then 1 else 2)
  else (if p.1 = 2 then 0 else if p.1 = 1 then 1 else 2)

private lemma omega4Channel_mulVec (v : Fin 10 → ℂ) :
    omega4Channel 0 *ᵥ v = ![v 0, v 1, v 2] ∧
    omega4Channel 1 *ᵥ v = ![v 0, v 3, v 4] ∧
    omega4Channel 2 *ᵥ v = ![v 1, v 3, v 5] ∧
    omega4Channel 3 *ᵥ v = ![v 2, v 4, v 5] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;> simp [omega4Channel, Matrix.mulVec, dotProduct, Fin.sum_univ_succ])

private lemma linearIndependent_of_stdBasis {α : Type*} {S : Finset α}
    (v : α → Fin 3 → ℂ) (idx : α → Fin 3)
    (hvec : ∀ p ∈ S, v p = Pi.single (idx p) 1)
    (hinj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, idx p₁ = idx p₂ → p₁ = p₂) :
    LinearIndependent ℂ (fun p : ↥S ↦ v p.1) := by
  rw [linearIndependent_iff']
  intro s g hg p₀ hp₀
  have hval := congrFun hg (idx p₀.1)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
  rw [Finset.sum_eq_single p₀] at hval
  · simpa [hvec p₀.1 p₀.2] using hval
  · intro p _ hpne
    have hne : idx p.1 ≠ idx p₀.1 := fun heq ↦ hpne (Subtype.ext (hinj p.1 p.2 p₀.1 p₀.2 heq))
    simp [hvec p.1 p.2, Pi.single_eq_of_ne' hne]
  · intro hnot; exact absurd hp₀ hnot

private lemma omega4Beamformer_eval (j : Fin 3) :
    omega4Beamformer (j, {0, 1}) = Pi.single 0 1 ∧
    omega4Beamformer (j, {0, 2}) = Pi.single 1 1 ∧
    omega4Beamformer (j, {0, 3}) = Pi.single 2 1 ∧
    omega4Beamformer (j, {1, 2}) = Pi.single 3 1 ∧
    omega4Beamformer (j, {1, 3}) = Pi.single 4 1 ∧
    omega4Beamformer (j, {2, 3}) = Pi.single 5 1 := by
  have ne (A B : Finset (Fin 10)) (x : Fin 10) (hA : x ∈ A) (hB : x ∉ B) : A ≠ B :=
    fun h ↦ hB (h ▸ hA)
  exact ⟨by simp [omega4Beamformer],
    by simp [omega4Beamformer, ne {0, 2} {0, 1} 2 (by simp) (by simp)],
    by simp [omega4Beamformer, ne {0, 3} {0, 1} 3 (by simp) (by simp),
      ne {0, 3} {0, 2} 3 (by simp) (by simp)],
    by simp [omega4Beamformer, ne {1, 2} {0, 1} 2 (by simp) (by simp),
      ne {1, 2} {0, 2} 1 (by simp) (by simp), ne {1, 2} {0, 3} 1 (by simp) (by simp)],
    by simp [omega4Beamformer, ne {1, 3} {0, 1} 3 (by simp) (by simp),
      ne {1, 3} {0, 2} 3 (by simp) (by simp), ne {1, 3} {0, 3} 1 (by simp) (by simp),
      ne {1, 3} {1, 2} 3 (by simp) (by simp)],
    by simp [omega4Beamformer, ne {2, 3} {0, 1} 2 (by simp) (by simp),
      ne {2, 3} {0, 2} 3 (by simp) (by simp), ne {2, 3} {0, 3} 2 (by simp) (by simp),
      ne {2, 3} {1, 2} 3 (by simp) (by simp), ne {2, 3} {1, 3} 2 (by simp) (by simp)]⟩

private lemma mem_omega4_schedBlock_iff (p : Fin 3 × Finset (Fin 10)) :
    p ∈ schedBlock omega4LiftedPartition (by omega) 1 3 ⟨0, by decide⟩ ↔
      p = (0, {0, 1}) ∨ p = (0, {2, 3}) ∨ p = (1, {0, 2}) ∨
        p = (1, {1, 3}) ∨ p = (2, {0, 3}) ∨ p = (2, {1, 2}) := by
  rcases p with ⟨j, T⟩; rw [mem_schedBlock_iff]
  fin_cases j <;> simp [omega4LiftedPartition, Prod.ext_iff]

private lemma sum_three_pairs {M : Type*} [AddCommMonoid M]
    (f : Fin 3 × Finset (Fin 10) → M)
    {j₁ j₂ j₃ : Fin 3} (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃)
    (T₁ T₂ T₃ : Finset (Fin 10)) :
    ∑ p ∈ ({(j₁, T₁), (j₂, T₂), (j₃, T₃)} : Finset (Fin 3 × Finset (Fin 10))), f p =
      f (j₁, T₁) + f (j₂, T₂) + f (j₃, T₃) := by
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
  · simp [Prod.ext_iff, h23]
  · simp [Prod.ext_iff, h12, h13]

private lemma omega4_intended_eval :
    (∀ p ∈ schedBlock omega4LiftedPartition (by omega) 1 3 ⟨0, by decide⟩,
      ∀ k' ∈ ({0, 1, 2, 3} : Finset (Fin 10)) \ p.2,
        omega4Channel k' *ᵥ omega4Beamformer p = 0) ∧
    (∀ k ∈ ({0, 1, 2, 3} : Finset (Fin 10)),
      ∀ p ∈ (schedBlock omega4LiftedPartition (by omega) 1 3 ⟨0, by decide⟩).filter
          (fun p ↦ k ∈ p.2),
        omega4Channel k *ᵥ omega4Beamformer p = Pi.single (omega4RxIdx k p) 1) := by
  have hm := omega4Channel_mulVec
  obtain ⟨w01_0, _, _, _, _, w23_0⟩ := omega4Beamformer_eval 0
  obtain ⟨_, w02_1, _, _, w13_1, _⟩ := omega4Beamformer_eval 1
  obtain ⟨_, _, w03_2, w12_2, _, _⟩ := omega4Beamformer_eval 2
  refine ⟨fun p hp k' hk' ↦ ?_, fun k hk p hp ↦ ?_⟩
  · rw [mem_omega4_schedBlock_iff] at hp
    have hk_mem : k' ∈ ({0, 1, 2, 3} : Finset (Fin 10)) ∧ k' ∉ p.2 := Finset.mem_sdiff.mp hk'
    have hk_cases : k' = 0 ∨ k' = 1 ∨ k' = 2 ∨ k' = 3 := by simpa using hk_mem.1
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hk_cases with rfl | rfl | rfl | rfl <;>
      (try { simp at hk_mem }) <;>
      simp only [w01_0, w23_0, w02_1, w13_1, w03_2, w12_2] <;>
      (first | rw [(hm _).1] | rw [(hm _).2.1] | rw [(hm _).2.2.1] | rw [(hm _).2.2.2]) <;>
      (ext i; fin_cases i <;> simp)
  · rcases Finset.mem_filter.mp hp with ⟨hpB, hkP⟩
    rw [mem_omega4_schedBlock_iff] at hpB
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simpa using hk
    rcases hpB with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hk_cases with rfl | rfl | rfl | rfl <;>
      (try { simp at hkP }) <;>
      simp only [w01_0, w23_0, w02_1, w13_1, w03_2, w12_2] <;>
      (first | rw [(hm _).1] | rw [(hm _).2.1] | rw [(hm _).2.2.1] | rw [(hm _).2.2.2]) <;>
      (ext i; fin_cases i <;> simp [omega4RxIdx])

/-- Concrete non-degenerate instantiation on `CacheNetwork.schedBenchmarkNetwork 4`
(`K = 10, L = 10, G = 3, t = 1, Ω = 4`, `U = {0, 1, 2, 3}`, `β = 3, η = 3, δ = 1`) with
pairwise-distinct full-rank `3 × 10` complex MIMO channels `omega4Channel`, standard-basis ZF
transmit beamformers `omega4Beamformer`, unit receive combiners `U_dec`, linearly independent
nonzero effective received vectors, and exact interference-free unit-gain linear decoding of all
`3` intended multicast codewords at every active user. -/
theorem schedBenchmark_omega4_nonvacuity :
    let net := CacheNetwork.schedBenchmarkNetwork 4 (by omega) (by omega)
    let U : Finset (Fin 10) := {0, 1, 2, 3}
    let H := omega4Channel
    let w := omega4Beamformer
    let U_dec : Fin 10 → Matrix (Fin 3) (Fin 3) ℂ := fun _ ↦ 1
    let B := schedBlock omega4LiftedPartition (by omega) 1 3 ⟨0, by decide⟩
    (net.K = 10 ∧ net.L = 10 ∧ net.G = 3 ∧ net.t = 1 ∧ #U = net.Ω ∧
      3 ∈ feasibleMulticastStreams net.L net.G net.t #U) ∧
    ((∀ k₁ ∈ U, ∀ k₂ ∈ U, k₁ ≠ k₂ → H k₁ ≠ H k₂) ∧
      ∀ k ∈ U, Function.Surjective (H k).mulVec) ∧
    (∀ p ∈ B, ∀ k' ∈ U \ p.2, (U_dec k')ᴴ *ᵥ (H k' *ᵥ w p) = 0) ∧
    (∀ k ∈ U,
      LinearIndependent ℂ
        (fun p : ↥(B.filter (fun p ↦ k ∈ p.2)) ↦ (U_dec k)ᴴ *ᵥ (H k *ᵥ w p.1)) ∧
      ∀ p ∈ B.filter (fun p ↦ k ∈ p.2), (U_dec k)ᴴ *ᵥ (H k *ᵥ w p) ≠ 0) ∧
    (∀ (x : Fin 3 × Finset (Fin 10) → ℂ) (z : Fin 10 → Fin 3 → ℂ),
      (U_dec 0)ᴴ *ᵥ rxSignal (H 0) (schedTxSignal B w x) (z 0) =
        ![x (0, {0, 1}), x (1, {0, 2}), x (2, {0, 3})] + z 0 ∧
      (U_dec 1)ᴴ *ᵥ rxSignal (H 1) (schedTxSignal B w x) (z 1) =
        ![x (0, {0, 1}), x (2, {1, 2}), x (1, {1, 3})] + z 1 ∧
      (U_dec 2)ᴴ *ᵥ rxSignal (H 2) (schedTxSignal B w x) (z 2) =
        ![x (1, {0, 2}), x (2, {1, 2}), x (0, {2, 3})] + z 2 ∧
      (U_dec 3)ᴴ *ᵥ rxSignal (H 3) (schedTxSignal B w x) (z 3) =
        ![x (2, {0, 3}), x (1, {1, 3}), x (0, {2, 3})] + z 3) := by
  intro net U H w U_dec B
  have hcard : #U = 4 := by decide
  have hU_one (k : Fin 10) (v : Fin 3 → ℂ) : (U_dec k)ᴴ *ᵥ v = v := by simp [U_dec]
  obtain ⟨hzf_raw, hint_raw⟩ := omega4_intended_eval
  have hzf : ∀ p ∈ B, ∀ k' ∈ U \ p.2, (U_dec k')ᴴ *ᵥ (H k' *ᵥ w p) = 0 := fun p hp k' hk' ↦ by
    rw [hU_one k']; exact hzf_raw p hp k' hk'
  have hfilt {k : Fin 10} {S : Finset (Fin 3 × Finset (Fin 10))}
      (h1 : ∀ p, p ∈ B → k ∈ p.2 → p ∈ S) (h2 : ∀ p ∈ S, p ∈ B ∧ k ∈ p.2) :
      B.filter (fun p ↦ k ∈ p.2) = S := by
    ext p; exact ⟨fun hp ↦ h1 p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2,
      fun hp ↦ Finset.mem_filter.mpr (h2 p hp)⟩
  have hf_all :
      B.filter (fun p ↦ (0 : Fin 10) ∈ p.2) = {(0, {0, 1}), (1, {0, 2}), (2, {0, 3})} ∧
      B.filter (fun p ↦ (1 : Fin 10) ∈ p.2) = {(0, {0, 1}), (2, {1, 2}), (1, {1, 3})} ∧
      B.filter (fun p ↦ (2 : Fin 10) ∈ p.2) = {(1, {0, 2}), (2, {1, 2}), (0, {2, 3})} ∧
      B.filter (fun p ↦ (3 : Fin 10) ∈ p.2) = {(2, {0, 3}), (1, {1, 3}), (0, {2, 3})} := by
    refine ⟨hfilt ?_ ?_, hfilt ?_ ?_, hfilt ?_ ?_, hfilt ?_ ?_⟩ <;>
      first
      | (intro p hp hk; rcases (mem_omega4_schedBlock_iff p).mp hp with
           rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hk ⊢)
      | (intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp;
         rcases hp with rfl | rfl | rfl <;>
           exact ⟨(mem_omega4_schedBlock_iff _).mpr (by simp), by simp⟩)
  obtain ⟨hf0, hf1, hf2, hf3⟩ := hf_all
  refine ⟨⟨rfl, rfl, rfl, rfl, hcard, ?_⟩, ⟨?_, ?_⟩, hzf, ?_, ?_⟩
  · change 3 ∈ feasibleMulticastStreams 10 3 1 #U
    rw [hcard, schedExample_omega4_feasible]; simp
  · intro k₁ hk₁ k₂ hk₂ hne heq
    have h1 : k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2 ∨ k₁ = 3 := by simpa [U] using hk₁
    have h2 : k₂ = 0 ∨ k₂ = 1 ∨ k₂ = 2 ∨ k₂ = 3 := by simpa [U] using hk₂
    have hφ := congrArg (fun M ↦ (M 0 0, M 0 1, M 1 1)) heq
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
      simp [H, omega4Channel] at hφ hne
  · intro k hk y
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simpa [U] using hk
    rcases hk_cases with rfl | rfl | rfl | rfl
    · refine ⟨fun l ↦ match l.1 with | 0 => y 0 | 1 => y 1 | 2 => y 2 | _ => 0, ?_⟩
      rw [(omega4Channel_mulVec _).1]; ext i; fin_cases i <;> rfl
    · refine ⟨fun l ↦ match l.1 with | 0 => y 0 | 3 => y 1 | 4 => y 2 | _ => 0, ?_⟩
      rw [(omega4Channel_mulVec _).2.1]; ext i; fin_cases i <;> rfl
    · refine ⟨fun l ↦ match l.1 with | 1 => y 0 | 3 => y 1 | 5 => y 2 | _ => 0, ?_⟩
      rw [(omega4Channel_mulVec _).2.2.1]; ext i; fin_cases i <;> rfl
    · refine ⟨fun l ↦ match l.1 with | 2 => y 0 | 4 => y 1 | 5 => y 2 | _ => 0, ?_⟩
      rw [(omega4Channel_mulVec _).2.2.2]; ext i; fin_cases i <;> rfl
  · intro k hk
    refine ⟨linearIndependent_of_stdBasis (fun p ↦ (U_dec k)ᴴ *ᵥ (H k *ᵥ w p)) (omega4RxIdx k)
      (fun p hp ↦ by rw [hU_one k]; exact hint_raw k hk p hp) ?_,
      fun p hp h0 ↦ by
        rw [hU_one k, hint_raw k hk p hp] at h0
        have h1 := congrFun h0 (omega4RxIdx k p); simp at h1⟩
    intro p₁ hp₁ p₂ hp₂ h
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simpa [U] using hk
    rcases hk_cases with rfl | rfl | rfl | rfl <;>
      (first | rw [hf0] at hp₁ hp₂ | rw [hf1] at hp₁ hp₂
             | rw [hf2] at hp₁ hp₂ | rw [hf3] at hp₁ hp₂) <;>
      (simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂;
       rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl <;>
         simp [omega4RxIdx] at h ⊢)
  · intro x z
    have hstd (a b c : ℂ) :
        a • (Pi.single 0 1 : Fin 3 → ℂ) + b • Pi.single 1 1 + c • Pi.single 2 1 = ![a, b, c] := by
      ext i; fin_cases i <;> simp
    have h0 : (0 : Fin 10) ∈ U := by decide
    have h1 : (1 : Fin 10) ∈ U := by decide
    have h2 : (2 : Fin 10) ∈ U := by decide
    have h3 : (3 : Fin 10) ∈ U := by decide
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rxSignal_schedTxSignal_zf_cancel B H U_dec w x z hzf h0, hU_one 0]; congr 1
      rw [Finset.sum_congr rfl fun p hp ↦ by rw [hU_one 0, hint_raw 0 h0 p hp], hf0,
        sum_three_pairs _ (by decide) (by decide) (by decide)]
      simpa [omega4RxIdx] using hstd (x (0, {0, 1})) (x (1, {0, 2})) (x (2, {0, 3}))
    · rw [rxSignal_schedTxSignal_zf_cancel B H U_dec w x z hzf h1, hU_one 1]; congr 1
      rw [Finset.sum_congr rfl fun p hp ↦ by rw [hU_one 1, hint_raw 1 h1 p hp], hf1,
        sum_three_pairs _ (by decide) (by decide) (by decide)]
      simpa [omega4RxIdx] using hstd (x (0, {0, 1})) (x (2, {1, 2})) (x (1, {1, 3}))
    · rw [rxSignal_schedTxSignal_zf_cancel B H U_dec w x z hzf h2, hU_one 2]; congr 1
      rw [Finset.sum_congr rfl fun p hp ↦ by rw [hU_one 2, hint_raw 2 h2 p hp], hf2,
        sum_three_pairs _ (by decide) (by decide) (by decide)]
      simpa [omega4RxIdx] using hstd (x (1, {0, 2})) (x (2, {1, 2})) (x (0, {2, 3}))
    · rw [rxSignal_schedTxSignal_zf_cancel B H U_dec w x z hzf h3, hU_one 3]; congr 1
      rw [Finset.sum_congr rfl fun p hp ↦ by rw [hU_one 3, hint_raw 3 h3 p hp], hf3,
        sum_three_pairs _ (by decide) (by decide) (by decide)]
      simpa [omega4RxIdx] using hstd (x (2, {0, 3})) (x (1, {1, 3})) (x (0, {2, 3}))

end SchedulingExamples

end Papers.arxiv_2407_15743
