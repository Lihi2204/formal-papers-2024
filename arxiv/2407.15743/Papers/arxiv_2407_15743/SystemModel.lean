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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs

/-!
# System Model for Cache-Aided MIMO Communications

This module formalizes Section II of *Cache-Aided MIMO Communications: DoF Analysis and
Transmitter Optimization* (`arXiv:2407.15743v3`):

1. **MIMO-CC network parameters (`CacheNetwork`)**: single base station with `L ≥ 1` transmit
   antennas serving `K` users each with `G ≥ 1` receive antennas, coded caching gain
   `t = K * M / N` with `t + 1 ≤ K`, and per-transmission served user count `Ω` with
   `t + 1 ≤ Ω ≤ K`, instantiated on the paper's benchmark networks.
2. **Uncoded symmetric cache placement**: splitting each file into `Nat.choose K t` packets
   indexed by `t`-subsets `packetIndices K t`, storing packet `P` at user `k` iff `k ∈ P`
   (`cachedPackets K t k`), proving `#(cachedPackets K t k) = Nat.choose (K - 1) (t - 1)` and
   memory fraction `t / K`, and verifying cache-aided interference availability.
3. **Bit-domain XOR multicasting and MIMO received signal model**: bitwise XOR codeword formation
   `multicastXor`, exact cache-aided XOR decoding over characteristic-2 bit vectors, complex
   baseband received signal `rxSignal H x z = H *ᵥ x + z`, and unicast cache cancellation.
4. **Subpacketization, transmission duration, and symmetric rate**: `intervalTime`,
   `totalDeliveryTime`, and `symmetricRate`, including the factored sum-of-reciprocals identity.

## Main declarations

- `Papers.arxiv_2407_15743.CacheNetwork`
- `Papers.arxiv_2407_15743.packetIndices`, `Papers.arxiv_2407_15743.cachedPackets`
- `Papers.arxiv_2407_15743.card_packetIndices`, `Papers.arxiv_2407_15743.card_cachedPackets`,
  `Papers.arxiv_2407_15743.cacheFraction_eq`,
  `Papers.arxiv_2407_15743.erase_mem_cachedPackets`
- `Papers.arxiv_2407_15743.multicastXor`, `Papers.arxiv_2407_15743.multicastXor_decode`
- `Papers.arxiv_2407_15743.rxSignal`, `Papers.arxiv_2407_15743.unicastTxSignal`,
  `Papers.arxiv_2407_15743.rxSignal_unicast_decomp`,
  `Papers.arxiv_2407_15743.cancelCachedInterference`
- `Papers.arxiv_2407_15743.intervalTime`, `Papers.arxiv_2407_15743.totalDeliveryTime`,
  `Papers.arxiv_2407_15743.symmetricRate`,
  `Papers.arxiv_2407_15743.symmetricRate_eq_mul_div_sum_inv`

## Source correspondence

- `SystemModel.tex` (`\label{section:sys_model}`, Eq.
  `\eqref{eq:RX_signal}`, and Figure 1 `Figs/SYSTEM_MODEL_LAST_J3.JPG`).
-/

public section

namespace Papers.arxiv_2407_15743

/-! ### 1. MIMO Coded Caching Network Parameters -/

/-- Parameters of a downlink cache-aided MIMO broadcast network: `K` users each with `G ≥ 1`
receive antennas, a base station with `L ≥ 1` transmit antennas, integer coded caching gain `t`
with `t + 1 ≤ K`, and per-transmission target user count `Ω` satisfying `t + 1 ≤ Ω ≤ K`. -/
@[ext]
structure CacheNetwork where
  /-- Number of cache-enabled users in the cell. -/
  K : ℕ
  /-- Number of transmit antennas (spatial multiplexing gain) at the base station. -/
  L : ℕ
  /-- Number of receive antennas (spatial multiplexing gain) at each user. -/
  G : ℕ
  /-- Integer coded caching gain `t = K * M / N`. -/
  t : ℕ
  /-- Number of target users served in each transmission interval. -/
  Ω : ℕ
  /-- At least one transmit antenna at the base station. -/
  hL : 1 ≤ L
  /-- At least one receive antenna per user. -/
  hG : 1 ≤ G
  /-- Strictly more users than the coded caching gain `t`. -/
  hK : t + 1 ≤ K
  /-- Each transmission serves at least `t + 1` users. -/
  hΩ_lower : t + 1 ≤ Ω
  /-- Each transmission serves at most all `K` users. -/
  hΩ_upper : Ω ≤ K

namespace CacheNetwork

/-- Number of base transmission intervals per `Ω`-user subset, `S = Nat.choose (Ω - 1) t`. -/
@[expose] def baseSlots (net : CacheNetwork) : ℕ := Nat.choose (net.Ω - 1) net.t

/-- Definitional unfolding of `CacheNetwork.baseSlots`. -/
lemma baseSlots_def (net : CacheNetwork) :
    net.baseSlots = Nat.choose (net.Ω - 1) net.t := rfl

/-- The number of users `K` is strictly positive. -/
lemma k_pos (net : CacheNetwork) : 1 ≤ net.K :=
  le_trans (Nat.succ_pos net.t) net.hK

/-- The served user count `Ω` is strictly positive. -/
lemma omega_pos (net : CacheNetwork) : 1 ≤ net.Ω :=
  le_trans (Nat.succ_pos net.t) net.hΩ_lower

/-- Total number of uncoded placement packets per file, `Nat.choose K t`. -/
@[expose] def placementPacketCount (net : CacheNetwork) : ℕ := Nat.choose net.K net.t

/-- Definitional unfolding of `CacheNetwork.placementPacketCount`. -/
lemma placementPacketCount_def (net : CacheNetwork) :
    net.placementPacketCount = Nat.choose net.K net.t := rfl

/-- Total number of `Ω`-user delivery subsets, `Nat.choose K Ω`. -/
@[expose] def deliverySubsetCount (net : CacheNetwork) : ℕ := Nat.choose net.K net.Ω

/-- Definitional unfolding of `CacheNetwork.deliverySubsetCount`. -/
lemma deliverySubsetCount_def (net : CacheNetwork) :
    net.deliverySubsetCount = Nat.choose net.K net.Ω := rfl

/-- Each `Ω`-user delivery subset has at least one multicast group per user (`1 ≤ baseSlots`). -/
lemma baseSlots_pos (net : CacheNetwork) : 1 ≤ net.baseSlots := by
  rw [baseSlots_def]
  exact Nat.choose_pos (Nat.le_sub_one_of_lt net.hΩ_lower)

/-- There is at least one placement packet per file (`1 ≤ placementPacketCount`). -/
lemma placementPacketCount_pos (net : CacheNetwork) : 1 ≤ net.placementPacketCount := by
  rw [placementPacketCount_def]
  exact Nat.choose_pos (Nat.le_of_succ_le net.hK)

/-- Benchmark network from the `K = 3, L = 3, G = 2, t = 1, Ω = 3` DoF example. -/
@[expose] def threeUserExmpNetwork : CacheNetwork where
  K := 3
  L := 3
  G := 2
  t := 1
  Ω := 3
  hL := by omega
  hG := by omega
  hK := by omega
  hΩ_lower := by omega
  hΩ_upper := by omega

/-- Benchmark network from the `K = 10, L = 6, G = 4, t = 1, Ω = 3` DoF example. -/
@[expose] def tenUserExmpNetwork : CacheNetwork where
  K := 10
  L := 6
  G := 4
  t := 1
  Ω := 3
  hL := by omega
  hG := by omega
  hK := by omega
  hΩ_lower := by omega
  hΩ_upper := by omega

/-- Benchmark network from the `K = 5, L = 4, G = 2, t = 1` system diagram with `Ω ∈ [2, 5]`. -/
@[expose] def fiveUserDiagramNetwork (Ω : ℕ) (hΩ1 : 2 ≤ Ω) (hΩ2 : Ω ≤ 5) : CacheNetwork where
  K := 5
  L := 4
  G := 2
  t := 1
  Ω := Ω
  hL := by omega
  hG := by omega
  hK := by omega
  hΩ_lower := hΩ1
  hΩ_upper := hΩ2

/-- Benchmark network from the `K = 10, L = 10, G = 3, t = 1` multicast scheduling examples. -/
@[expose] def schedBenchmarkNetwork (Ω : ℕ) (hΩ1 : 2 ≤ Ω) (hΩ2 : Ω ≤ 10) : CacheNetwork where
  K := 10
  L := 10
  G := 3
  t := 1
  Ω := Ω
  hL := by omega
  hG := by omega
  hK := by omega
  hΩ_lower := hΩ1
  hΩ_upper := hΩ2

end CacheNetwork

/-! ### 2. Uncoded Symmetric Cache Placement -/

section CachePlacement

open Finset

/-- Superset of all `t`-element subsets of `Fin K` indexing the uncoded packets of each file. -/
@[expose] def packetIndices (K t : ℕ) : Finset (Finset (Fin K)) :=
  (Finset.univ : Finset (Fin K)).powersetCard t

/-- Definitional unfolding of `packetIndices`. -/
lemma packetIndices_def (K t : ℕ) :
    packetIndices K t = (Finset.univ : Finset (Fin K)).powersetCard t := rfl

/-- Membership characterization for `packetIndices`. -/
@[simp, grind =]
lemma mem_packetIndices_iff {K t : ℕ} {P : Finset (Fin K)} :
    P ∈ packetIndices K t ↔ #P = t := by
  simp [packetIndices]

/-- Each file is split into `Nat.choose K t` packets during uncoded cache placement. -/
theorem card_packetIndices (K t : ℕ) :
    #(packetIndices K t) = Nat.choose K t := by
  rw [packetIndices_def, Finset.card_powersetCard, Finset.card_fin]

/-- Subset of packet index sets cached in user `k`'s memory (`P ∈ packetIndices K t` with
`k ∈ P`). -/
@[expose] def cachedPackets (K t : ℕ) (k : Fin K) : Finset (Finset (Fin K)) :=
  (packetIndices K t).filter (k ∈ ·)

/-- Definitional unfolding of `cachedPackets`. -/
lemma cachedPackets_def (K t : ℕ) (k : Fin K) :
    cachedPackets K t k = (packetIndices K t).filter (k ∈ ·) := rfl

/-- Membership characterization for `cachedPackets`. -/
@[simp, grind =]
lemma mem_cachedPackets_iff {K t : ℕ} {k : Fin K} {P : Finset (Fin K)} :
    P ∈ cachedPackets K t k ↔ #P = t ∧ k ∈ P := by
  simp [cachedPackets]

/-- For `1 ≤ t`, `cachedPackets K t k` is the image of `(Finset.univ.erase k).powersetCard (t - 1)`
under `insert k`. -/
theorem cachedPackets_eq_image_insert {K t : ℕ} (ht : 1 ≤ t) (k : Fin K) :
    cachedPackets K t k =
      ((Finset.univ.erase k).powersetCard (t - 1)).image (insert k) := by
  ext P
  simp only [mem_cachedPackets_iff, Finset.mem_image, Finset.mem_powersetCard,
    Finset.subset_iff, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨hcard, hk⟩
    refine ⟨P.erase k, ⟨fun x hx ↦ (Finset.mem_erase.mp hx).1, ?_⟩,
      Finset.insert_erase hk⟩
    rw [Finset.card_erase_of_mem hk, hcard]
  · rintro ⟨Q, ⟨hkQ, hcard⟩, rfl⟩
    have hk_not : k ∉ Q := fun hmem ↦ (hkQ hmem) rfl
    refine ⟨?_, Finset.mem_insert_self k Q⟩
    rw [Finset.card_insert_of_notMem hk_not, hcard, Nat.sub_add_cancel ht]

/-- Each user stores `Nat.choose (K - 1) (t - 1)` packets of every library file when `1 ≤ t`. -/
theorem card_cachedPackets {K t : ℕ} (ht : 1 ≤ t) (k : Fin K) :
    #(cachedPackets K t k) = Nat.choose (K - 1) (t - 1) := by
  rw [cachedPackets_eq_image_insert ht k, Finset.card_image_of_injOn]
  · rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
  · intro Q₁ hQ₁ Q₂ hQ₂ heq
    have hk₁ : k ∉ Q₁ := fun h ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hQ₁).1 h)).1 rfl
    have hk₂ : k ∉ Q₂ := fun h ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hQ₂).1 h)).1 rfl
    have h1 := congrArg (fun S : Finset (Fin K) ↦ S.erase k) heq
    simpa [Finset.erase_insert hk₁, Finset.erase_insert hk₂] using h1

/-- When `t = 0` (zero cache memory `M = 0`), every user caches `0` packets
(`cachedPackets K 0 k = ∅`). -/
theorem card_cachedPackets_zero (K : ℕ) (k : Fin K) :
    #(cachedPackets K 0 k) = 0 := by
  have heq : cachedPackets K 0 k = ∅ := by
    ext P
    simp only [mem_cachedPackets_iff, Finset.card_eq_zero, Finset.notMem_empty, iff_false,
      not_and]
    rintro rfl
    exact Finset.notMem_empty k
  rw [heq, Finset.card_empty]

/-- The ratio of cached packets per user to total packets per file equals `t / K` for all
`t ≤ K`, matching the coded caching relation `t = K * M / N`. -/
theorem cacheFraction_eq {K t : ℕ} (hK : t ≤ K) (k : Fin K) :
    (#(cachedPackets K t k) : ℚ) / (#(packetIndices K t) : ℚ) = (t : ℚ) / (K : ℚ) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [card_cachedPackets_zero, card_packetIndices]
  · rw [card_cachedPackets ht k, card_packetIndices]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (ht.trans_le hK)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ht
    have hmul : (m + 1) * Nat.choose m r = Nat.choose (m + 1) (r + 1) * (r + 1) :=
      Nat.add_one_mul_choose_eq m r
    have hm_pos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
    have hch_pos : (0 : ℚ) < (Nat.choose (m + 1) (r + 1) : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    simp only [Nat.add_one_sub_one]
    rw [div_eq_div_iff hch_pos.ne' hm_pos.ne']
    have hmul' : Nat.choose m r * (m + 1) = (r + 1) * Nat.choose (m + 1) (r + 1) := by
      linarith [hmul]
    exact_mod_cast hmul'

/-- If `T ⊆ Finset.univ` has cardinality `t + 1` and `k, j ∈ T` with `k ≠ j`, then the packet
index `T.erase j` belongs to user `k`'s cache `cachedPackets K t k`. -/
theorem erase_mem_cachedPackets {K t : ℕ} {T : Finset (Fin K)} (hT : #T = t + 1)
    {k j : Fin K} (hk : k ∈ T) (hj : j ∈ T) (hkj : k ≠ j) :
    T.erase j ∈ cachedPackets K t k := by
  rw [mem_cachedPackets_iff]
  exact ⟨by rw [Finset.card_erase_of_mem hj, hT]; rfl, Finset.mem_erase.mpr ⟨hkj, hk⟩⟩

end CachePlacement

/-! ### 3. Bit-Domain XOR Multicasting and MIMO Baseband Signal Model -/

section SignalModel

open scoped Matrix

/-- Bit-domain XOR codeword `X_T = ⨁_{j ∈ T} W_{T \ {j}, j}` formed for a user group `T`. -/
@[expose] def multicastXor {K : ℕ} {M : Type*} [AddCommMonoid M]
    (W : Fin K → Finset (Fin K) → M) (T : Finset (Fin K)) : M :=
  ∑ j ∈ T, W j (T.erase j)

/-- Definitional unfolding of `multicastXor`. -/
lemma multicastXor_def {K : ℕ} {M : Type*} [AddCommMonoid M]
    (W : Fin K → Finset (Fin K) → M) (T : Finset (Fin K)) :
    multicastXor W T = ∑ j ∈ T, W j (T.erase j) := rfl

/-- Characteristic-2 bit-vector self-addition identity `x + x = 0` on `Fin b → ZMod 2`. -/
lemma bitVec_add_self_eq_zero {b : ℕ} (x : Fin b → ZMod 2) : x + x = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero (x i)

/-- Cache-aided XOR decoding: in any characteristic-2 additive group (such as bit vectors
`Fin b → ZMod 2`), once user `k ∈ T` decodes `multicastXor W T` and adds the `t` packets
`W j (T.erase j)` (`j ∈ T.erase k`) available in its cache, it recovers `W k (T.erase k)`
exactly. -/
theorem multicastXor_decode {K : ℕ} {M : Type*} [AddCommGroup M]
    (hchar2 : ∀ x : M, x + x = 0) (W : Fin K → Finset (Fin K) → M)
    {T : Finset (Fin K)} {k : Fin K} (hk : k ∈ T) :
    multicastXor W T + ∑ j ∈ T.erase k, W j (T.erase j) = W k (T.erase k) := by
  rw [multicastXor_def, ← Finset.add_sum_erase T (fun j ↦ W j (T.erase j)) hk, add_assoc,
    hchar2 (∑ j ∈ T.erase k, W j (T.erase j)), add_zero]

/-- Complex baseband MIMO received signal `y_k = H_k *ᵥ x + z_k` at user `k`. -/
@[expose] def rxSignal {G L : ℕ} (H : Matrix (Fin G) (Fin L) ℂ) (x : Fin L → ℂ)
    (z : Fin G → ℂ) : Fin G → ℂ :=
  H *ᵥ x + z

/-- Definitional unfolding of `rxSignal`. -/
lemma rxSignal_def {G L : ℕ} (H : Matrix (Fin G) (Fin L) ℂ) (x : Fin L → ℂ)
    (z : Fin G → ℂ) :
    rxSignal H x z = H *ᵥ x + z := rfl

/-- Superposed complex transmit vector `x = ∑ i ∈ active, s i • w i` built from beamformers
`w i` and modulated symbols `s i`. -/
@[expose] def unicastTxSignal {L : ℕ} {ι : Type*} (w : ι → Fin L → ℂ) (s : ι → ℂ)
    (active : Finset ι) : Fin L → ℂ :=
  ∑ i ∈ active, s i • w i

/-- Definitional unfolding of `unicastTxSignal`. -/
lemma unicastTxSignal_def {L : ℕ} {ι : Type*} (w : ι → Fin L → ℂ) (s : ι → ℂ)
    (active : Finset ι) :
    unicastTxSignal w s active = ∑ i ∈ active, s i • w i := rfl

/-- Linearity decomposition of the received MIMO signal across superposed transmit streams. -/
theorem rxSignal_unicast_decomp {G L : ℕ} {ι : Type*}
    (H : Matrix (Fin G) (Fin L) ℂ) (w : ι → Fin L → ℂ) (s : ι → ℂ)
    (active : Finset ι) (z : Fin G → ℂ) :
    rxSignal H (unicastTxSignal w s active) z =
      (∑ i ∈ active, s i • (H *ᵥ w i)) + z := by
  rw [rxSignal_def, unicastTxSignal_def, Matrix.mulVec_sum]
  refine congrArg (· + z) (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact Matrix.mulVec_smul H (s i) (w i)

/-- Pre-decoding cache interference cancellation: subtracting the regenerated interference from
cached subpackets `cached ⊆ active` removes those terms from `rxSignal` identically. -/
theorem cancelCachedInterference {G L : ℕ} {ι : Type*} [DecidableEq ι]
    (H : Matrix (Fin G) (Fin L) ℂ) (w : ι → Fin L → ℂ) (s : ι → ℂ)
    {active cached : Finset ι} (hcached : cached ⊆ active) (z : Fin G → ℂ) :
    rxSignal H (unicastTxSignal w s active) z - (∑ i ∈ cached, s i • (H *ᵥ w i)) =
      (∑ i ∈ active \ cached, s i • (H *ᵥ w i)) + z := by
  rw [rxSignal_unicast_decomp, ← Finset.sum_sdiff hcached]
  abel

end SignalModel

/-! ### 4. Subpacketization, Delivery Duration, and Symmetric Rate -/

section SymmetricRate

/-- Duration `T = 1 / (Θ * R)` (in seconds) of a transmission vector at subpacketization `Θ`
and max-min link rate `R`. -/
noncomputable def intervalTime (Θ : ℕ) (R : ℝ) : ℝ := 1 / ((Θ : ℝ) * R)

/-- Definitional unfolding of `intervalTime`. -/
lemma intervalTime_def (Θ : ℕ) (R : ℝ) :
    intervalTime Θ R = 1 / ((Θ : ℝ) * R) := by rfl

/-- Total delivery duration `T_total = ∑ i, 1 / (Θ * R i)` across `I` transmission intervals. -/
noncomputable def totalDeliveryTime {I : ℕ} (Θ : ℕ) (R : Fin I → ℝ) : ℝ :=
  ∑ i : Fin I, intervalTime Θ (R i)

/-- Definitional unfolding of `totalDeliveryTime`. -/
lemma totalDeliveryTime_def {I : ℕ} (Θ : ℕ) (R : Fin I → ℝ) :
    totalDeliveryTime Θ R = ∑ i : Fin I, intervalTime Θ (R i) := by rfl

/-- Symmetric delivery rate `R_sym = K / T_total` (files/second) across all `K` users. -/
noncomputable def symmetricRate {I : ℕ} (K Θ : ℕ) (R : Fin I → ℝ) : ℝ :=
  (K : ℝ) / totalDeliveryTime Θ R

/-- Definitional unfolding of `symmetricRate`. -/
lemma symmetricRate_def {I : ℕ} (K Θ : ℕ) (R : Fin I → ℝ) :
    symmetricRate K Θ R = (K : ℝ) / totalDeliveryTime Θ R := by rfl

/-- Positivity of `totalDeliveryTime` when `1 ≤ I`, `1 ≤ Θ`, and every interval rate `R i` is
strictly positive. -/
lemma totalDeliveryTime_pos {I : ℕ} (hI : 1 ≤ I) {Θ : ℕ} (hΘ : 1 ≤ Θ)
    {R : Fin I → ℝ} (hR : ∀ i, 0 < R i) :
    0 < totalDeliveryTime Θ R := by
  rw [totalDeliveryTime_def]
  have hne : (Finset.univ : Finset (Fin I)).Nonempty := ⟨⟨0, hI⟩, Finset.mem_univ _⟩
  refine Finset.sum_pos (fun i _ ↦ ?_) hne
  rw [intervalTime_def]
  have hΘ_pos : (0 : ℝ) < (Θ : ℝ) := by exact_mod_cast hΘ
  exact one_div_pos.mpr (mul_pos hΘ_pos (hR i))

/-- Algebraic factoring `R_sym = (Θ * K) / (∑ i, 1 / R i)` for positive subpacketization `Θ`
and positive per-interval rates `R i`. -/
theorem symmetricRate_eq_mul_div_sum_inv {I : ℕ} {K Θ : ℕ} (hΘ : 1 ≤ Θ)
    {R : Fin I → ℝ} (hR : ∀ i, 0 < R i) :
    symmetricRate K Θ R = ((Θ * K : ℕ) : ℝ) / ∑ i : Fin I, (1 / R i) := by
  have hΘ_pos : (0 : ℝ) < (Θ : ℝ) := by exact_mod_cast hΘ
  have hT : totalDeliveryTime Θ R = (∑ i : Fin I, (1 / R i)) / (Θ : ℝ) := by
    rw [totalDeliveryTime_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalTime_def]
    field_simp [hΘ_pos.ne', (hR i).ne']
  rw [symmetricRate_def, hT, Nat.cast_mul, div_div_eq_mul_div]
  ring

/-- When every interval achieves the same rate `r > 0` across `I ≥ 1` intervals, the symmetric rate
simplifies to `(Θ * K) * r / I`. -/
theorem symmetricRate_const_rate {I : ℕ} (hI : 1 ≤ I) {K Θ : ℕ} (hΘ : 1 ≤ Θ)
    {r : ℝ} (hr : 0 < r) :
    symmetricRate K Θ (fun _ : Fin I ↦ r) = ((Θ * K : ℕ) : ℝ) * r / (I : ℝ) := by
  rw [symmetricRate_eq_mul_div_sum_inv hΘ (fun _ ↦ hr)]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hI_pos : (0 : ℝ) < (I : ℝ) := by exact_mod_cast hI
  field_simp [hr.ne', hI_pos.ne']

end SymmetricRate

/-! ### 5. System Model Benchmarks (Figure 1 and Two-User Comparison) -/

section Benchmarks

open Finset

/-- Concrete verification of the five-user placement and delivery benchmark
(`K = 5, L = 4, G = 2, t = 1`, `Ω = 3`): each file has `5` packets, each user caches `1` packet
(`1/5` of each file), there are `10` three-user delivery subsets, and `2` base intervals per
subset. -/
theorem fiveUserDiagram_benchmark :
    let net := CacheNetwork.fiveUserDiagramNetwork 3 (by norm_num) (by norm_num)
    net.placementPacketCount = 5 ∧
      #(cachedPackets net.K net.t ⟨0, net.k_pos⟩) = 1 ∧
      (#(cachedPackets net.K net.t ⟨0, net.k_pos⟩) : ℚ) /
        (#(packetIndices net.K net.t) : ℚ) = 1 / 5 ∧
      net.deliverySubsetCount = 10 ∧
      net.baseSlots = 2 := by
  refine ⟨by decide, ?_, ?_, by decide, by decide⟩
  · simp [CacheNetwork.fiveUserDiagramNetwork, card_cachedPackets]
  · simp only [CacheNetwork.fiveUserDiagramNetwork]
    rw [cacheFraction_eq (by norm_num)]
    norm_num

/-- Concrete verification of two-user (`t = 1, Ω = 2`) bit-domain XOR decoding (`A_2 ⊕ B_1`):
both user 0 (caching `B_1`) and user 1 (caching `A_2`) recover their missing packets. -/
theorem twoUser_multicast_benchmark :
    let W : Fin 2 → Finset (Fin 2) → ZMod 2 := fun k P ↦
      if k = 0 ∧ P = {1} then 1 else if k = 1 ∧ P = {0} then 1 else 0
    let T : Finset (Fin 2) := Finset.univ
    multicastXor W T + W 1 (T.erase 1) = W 0 (T.erase 0) ∧
      multicastXor W T + W 0 (T.erase 0) = W 1 (T.erase 1) := by
  decide

end Benchmarks

end Papers.arxiv_2407_15743
