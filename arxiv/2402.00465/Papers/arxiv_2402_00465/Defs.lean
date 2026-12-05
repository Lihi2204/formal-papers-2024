module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milad Abolpour, MohammadJavad Salehi, Soheil Mohajer, Seyed Pooya Shariatpanahi, and Antti Tölli,
"Coded Multi-User Information Retrieval with a Multi-Antenna Helper Node", arXiv:2402.00465 (v1),
https://arxiv.org/abs/2402.00465v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2402_00465/README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2402_00465.CyclicShift
public import Papers.arxiv_2402_00465.ZeroForcing

/-!
# System Model, Cache Placement, Codewords, NDT, and Stage Signals

This module formalizes the system model, packet and subpacket placement, Definition 1 (codewords of
size `|V|`), uplink and downlink signal-observation models, normalized delivery time (NDT) and
stage transmission counts, and the proposed stage transmission sets, uplink stage signals, and
noisy BS codewords for Abolpour, Salehi, Mohajer, Shariatpanahi, and Tölli, *Coded Multi-User
Information Retrieval with a Multi-Antenna Helper Node* (`arXiv:2402.00465v1`), proved under
standard Lean axioms.

## Main declarations

* Packet, subpacket, and cache-placement model:
  `packetSubsets`, `numSubpacketsPerPacket`, `subpacketsPerFile`, `fileBitSize`, `SubpacketIdx`,
  `cachingFraction`, `IsCachedBy`, `userCachedPackets`, `card_userCachedPackets_eq_mul_choose`,
  `card_userCachedPackets_eq_t_mul`, `card_userCachedPackets_cast_eq`, `userCacheView`.
* Codewords of size `m` (Definition 1):
  `codeword`, `codeword_def`, `IsCodewordOfSize`, `isCodewordOfSize_def`, `isCodewordOfSize_iff`.
* Channel models, stage counts, and normalized delivery time:
  `ulReceivedSignal`, `dotProduct_ulReceivedSignal`, `dlReceivedSignal`, `subpacketFraction`,
  `ndt`, `numStages`, `numTransPerStage`, `totalTransmissions`, `ndt_totalTransmissions_eq`.
* Stage 1, general stage transmission families, uplink stage signals, and BS noisy codewords:
  `allStages`, `stageOneUsers`, `card_stageOneUsers`, `min'_stageOneUsers`, `stageTransmissions`,
  `card_stageTransmissions`, `ulSubpacketTerm`, `ulStageSignal`, `ulStageSignal_of_mem_of_mem`,
  `ulStageSignal_of_mem_of_notMem`, `ulStageSignal_of_notMem`, `codewordSign`,
  `ulCodewordNoise`, `ulNoisyCodeword`.

## Source correspondence

* `SysModel-MJ.tex` (`arXiv:2402.00465v1`):
  * Library splitting and cache placement (lines 15–37): `packetSubsets`, `numSubpacketsPerPacket`,
    `subpacketsPerFile`, `fileBitSize`, `SubpacketIdx`, `cachingFraction`, `IsCachedBy`,
    `userCachedPackets`, `card_userCachedPackets_eq_mul_choose`, `card_userCachedPackets_eq_t_mul`,
    `card_userCachedPackets_cast_eq`, `userCacheView`.
  * Definition 1 (`\label{defintion: codeword}`, lines 38–49): `codeword`, `IsCodewordOfSize`.
  * Uplink and downlink received signals (`\label{eq: system UL def}`,
    lines 54–81): `ulReceivedSignal`, `dlReceivedSignal`.
  * Simplified high-SNR NDT (`\label{eq: T UL def.}`, lines 101–118):
    `subpacketFraction`, `ndt`.
* `main.tex` (`arXiv:2402.00465v1`):
  * Stage transmission set, uplink signal, and noisy codeword (`\label{eq: set M def}`, lines
    345–380, 491, 858): `numStages`,
    `numTransPerStage`, `totalTransmissions`, `ndt_totalTransmissions_eq`, `allStages`,
    `stageOneUsers`, `stageTransmissions`, `card_stageTransmissions`, `ulSubpacketTerm`,
    `ulStageSignal`, `codewordSign`, `ulCodewordNoise`, `ulNoisyCodeword`.

## Formalization Notes

See `README.md#formalization-notes` regarding the aggregated UL slot noise term in
`ulCodewordNoise` when `U.min' hU ∉ Q`.
-/

public section

namespace Papers.arxiv_2402_00465

/-! ### 1. Packets, subpackets, and cache placement -/

section Placement

/-- All `t`-user subsets `P ⊆ Fin K` indexing packets `W^n_P` of each file. -/
def packetSubsets (K t : ℕ) : Finset (Finset (Fin K)) :=
  (Finset.univ : Finset (Fin K)).powersetCard t

/-- Definitional expansion of `packetSubsets`. -/
theorem packetSubsets_def (K t : ℕ) :
    packetSubsets K t = (Finset.univ : Finset (Fin K)).powersetCard t := by
  rfl

/-- Membership characterization for `packetSubsets`. -/
@[simp, grind =]
theorem mem_packetSubsets {K t : ℕ} {P : Finset (Fin K)} :
    P ∈ packetSubsets K t ↔ P.card = t := by
  simp [packetSubsets_def]

/-- Each file is partitioned into `K.choose t` packets. -/
@[simp]
theorem card_packetSubsets (K t : ℕ) : (packetSubsets K t).card = K.choose t := by
  simp [packetSubsets_def]

/-- Number `(K - t - 1).choose (L - 1)` of subpackets per packet. -/
abbrev numSubpacketsPerPacket (K t L : ℕ) : ℕ :=
  (K - t - 1).choose (L - 1)

/-- Definitional expansion of `numSubpacketsPerPacket`. -/
theorem numSubpacketsPerPacket_def (K t L : ℕ) :
    numSubpacketsPerPacket K t L = (K - t - 1).choose (L - 1) := by
  rfl

/-- Positivity of `numSubpacketsPerPacket K t L` when `1 ≤ L` and `t + L ≤ K`. -/
theorem numSubpacketsPerPacket_pos {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K) :
    0 < numSubpacketsPerPacket K t L :=
  Nat.choose_pos (by omega)

/-- Total number `K.choose t * (K - t - 1).choose (L - 1)` of subpackets per file. -/
def subpacketsPerFile (K t L : ℕ) : ℕ :=
  K.choose t * numSubpacketsPerPacket K t L

/-- Definitional expansion of `subpacketsPerFile`. -/
theorem subpacketsPerFile_def (K t L : ℕ) :
    subpacketsPerFile K t L = K.choose t * (K - t - 1).choose (L - 1) := by
  rfl

/-- Positivity of `subpacketsPerFile K t L` when `1 ≤ L` and `t + L ≤ K`. -/
theorem subpacketsPerFile_pos {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K) :
    0 < subpacketsPerFile K t L := by
  rw [subpacketsPerFile_def]
  exact Nat.mul_pos (Nat.choose_pos (by omega)) (numSubpacketsPerPacket_pos hL hKL)

/-- Total bit length `F = f * subpacketsPerFile K t L` of each file when each subpacket has `f`
bits. -/
def fileBitSize (K t L f : ℕ) : ℕ :=
  f * subpacketsPerFile K t L

/-- Definitional expansion of `fileBitSize`. -/
theorem fileBitSize_def (K t L f : ℕ) :
    fileBitSize K t L f = f * subpacketsPerFile K t L := by
  rfl

/-- Exact subpacket bit-length identity `F / (K.choose t * (K - t - 1).choose (L - 1)) = f`. -/
theorem fileBitSize_div_subpacketsPerFile {K t L : ℕ} (f : ℕ) (hL : 1 ≤ L) (hKL : t + L ≤ K) :
    fileBitSize K t L f / subpacketsPerFile K t L = f := by
  rw [fileBitSize_def]
  exact Nat.mul_div_left f (subpacketsPerFile_pos hL hKL)

/-- Canonical index `(n, P, q)` of a subpacket across all `K` files, `t`-subsets `P`, and
`numSubpacketsPerPacket K t L` subpacket slots. -/
abbrev SubpacketIdx (K t L : ℕ) : Type :=
  Fin K × { P : Finset (Fin K) // P.card = t } × Fin (numSubpacketsPerPacket K t L)

/-- Total cardinality of `SubpacketIdx K t L` across the `K`-file library. -/
theorem card_subpacketIdx (K t L : ℕ) :
    Fintype.card (SubpacketIdx K t L) = K * subpacketsPerFile K t L := by
  let e : { P : Finset (Fin K) // P.card = t } ≃ { P : Finset (Fin K) // P ∈ packetSubsets K t } :=
    Equiv.subtypeEquivRight fun _ ↦ mem_packetSubsets.symm
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_congr e, Fintype.card_coe, card_packetSubsets, subpacketsPerFile_def]

/-- Normalized per-user cache fraction `γ = t / K`. -/
noncomputable def cachingFraction (K t : ℕ) : ℝ :=
  (t : ℝ) / (K : ℝ)

/-- Definitional expansion of `cachingFraction`. -/
theorem cachingFraction_def (K t : ℕ) :
    cachingFraction K t = (t : ℝ) / (K : ℝ) := by
  rfl

/-- Global coded caching gain identity `K * γ = t` when `1 ≤ K`. -/
theorem mul_cachingFraction_eq {K t : ℕ} (hK : 1 ≤ K) :
    (K : ℝ) * cachingFraction K t = (t : ℝ) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cachingFraction_def, mul_div_cancel₀ _ hK0]

/-- Predicate expressing that packet `P` is cached by user `k` (`|P| = t` and `k ∈ P`). -/
def IsCachedBy {K : ℕ} (t : ℕ) (k : Fin K) (P : Finset (Fin K)) : Prop :=
  P.card = t ∧ k ∈ P

/-- Definitional expansion of `IsCachedBy`. -/
theorem isCachedBy_def {K : ℕ} (t : ℕ) (k : Fin K) (P : Finset (Fin K)) :
    IsCachedBy t k P = (P.card = t ∧ k ∈ P) := by
  rfl

/-- Logical equivalence for `IsCachedBy`. -/
@[simp, grind =]
theorem isCachedBy_iff {K : ℕ} {t : ℕ} {k : Fin K} {P : Finset (Fin K)} :
    IsCachedBy t k P ↔ P.card = t ∧ k ∈ P := by
  rfl

/-- Set of `(file, packet)` pairs `(n, P)` cached by user `k` in the placement phase. -/
def userCachedPackets (K t : ℕ) (k : Fin K) : Finset (Fin K × Finset (Fin K)) :=
  (Finset.univ : Finset (Fin K)) ×ˢ ((packetSubsets K t).filter fun P ↦ k ∈ P)

/-- Definitional expansion of `userCachedPackets`. -/
theorem userCachedPackets_def (K t : ℕ) (k : Fin K) :
    userCachedPackets K t k =
      (Finset.univ : Finset (Fin K)) ×ˢ ((packetSubsets K t).filter fun P ↦ k ∈ P) := by
  rfl

/-- Membership characterization for `userCachedPackets`. -/
@[simp, grind =]
theorem mem_userCachedPackets {K t : ℕ} {k : Fin K} {np : Fin K × Finset (Fin K)} :
    np ∈ userCachedPackets K t k ↔ IsCachedBy t k np.2 := by
  simp [userCachedPackets_def, isCachedBy_iff]

/-- Number of `t`-subsets of `Fin K` containing a given user `k : Fin K` equals
`(K - 1).choose (t - 1)` when `1 ≤ t`. -/
theorem card_packets_containing_user {K t : ℕ} (ht : 1 ≤ t) (k : Fin K) :
    ((packetSubsets K t).filter fun P ↦ k ∈ P).card = (K - 1).choose (t - 1) := by
  have hbij :
      ((packetSubsets K t).filter fun P ↦ k ∈ P).card =
        ((Finset.univ.erase k).powersetCard (t - 1)).card := by
    refine Finset.card_bij (fun P _ ↦ P.erase k) ?_ ?_ ?_
    · intro P hP
      simp only [Finset.mem_filter, mem_packetSubsets] at hP
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase k (Finset.subset_univ P), ?_⟩
      rw [Finset.card_erase_of_mem hP.2, hP.1]
    · intro P₁ hP₁ P₂ hP₂ hEq
      simp only [Finset.mem_filter] at hP₁ hP₂
      rw [← Finset.insert_erase hP₁.2, ← Finset.insert_erase hP₂.2, hEq]
    · intro E hE
      rw [Finset.mem_powersetCard] at hE
      have hkE : k ∉ E := fun hk ↦ (Finset.mem_erase.mp (hE.1 hk)).1 rfl
      refine ⟨insert k E, ?_, Finset.erase_insert hkE⟩
      rw [Finset.mem_filter, mem_packetSubsets]
      refine ⟨?_, Finset.mem_insert_self k E⟩
      rw [Finset.card_insert_of_notMem hkE, hE.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_fin]

/-- Each user `k` caches `K * (K - 1).choose (t - 1)` packets across the `K`-file library. -/
theorem card_userCachedPackets_eq_mul_choose {K t : ℕ} (ht : 1 ≤ t) (k : Fin K) :
    (userCachedPackets K t k).card = K * (K - 1).choose (t - 1) := by
  rw [userCachedPackets_def, Finset.card_product, Finset.card_fin, card_packets_containing_user ht]

/-- Each user `k` caches `t * K.choose t` packets across the `K`-file library. -/
theorem card_userCachedPackets_eq_t_mul {K t : ℕ} (ht : 1 ≤ t) (htK : t ≤ K) (k : Fin K) :
    (userCachedPackets K t k).card = t * K.choose t := by
  rw [card_userCachedPackets_eq_mul_choose ht k, mul_choose_sub_eq ht htK]

/-- Real-valued cache-budget identity `(userCachedPackets K t k).card = γ * K * K.choose t`. -/
theorem card_userCachedPackets_cast_eq {K t : ℕ} (ht : 1 ≤ t) (htK : t ≤ K) (k : Fin K) :
    ((userCachedPackets K t k).card : ℝ) = cachingFraction K t * (K : ℝ) * (K.choose t : ℝ) := by
  have hK : 1 ≤ K := by omega
  rw [card_userCachedPackets_eq_t_mul ht htK k, Nat.cast_mul, mul_comm (cachingFraction K t),
    mul_cachingFraction_eq hK]

/-- Restriction of a subpacket table `W` to the local cache of user `k` (returning `0` on uncached
packets). -/
def userCacheView {K t L : ℕ} {α : Type*} [Zero α]
    (W : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → α)
    (k : Fin K) (n : Fin K) (P : Finset (Fin K))
    (q : Fin (numSubpacketsPerPacket K t L)) : α :=
  if P.card = t ∧ k ∈ P then W n P q else 0

/-- Definitional expansion of `userCacheView`. -/
theorem userCacheView_def {K t L : ℕ} {α : Type*} [Zero α]
    (W : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → α)
    (k n : Fin K) (P : Finset (Fin K)) (q : Fin (numSubpacketsPerPacket K t L)) :
    userCacheView W k n P q = if P.card = t ∧ k ∈ P then W n P q else 0 := by
  rfl

/-- `userCacheView` returns `W n P q` when `P.card = t` and `k ∈ P`. -/
@[simp]
theorem userCacheView_of_mem {K t L : ℕ} {α : Type*} [Zero α]
    (W : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → α)
    {k n : Fin K} {P : Finset (Fin K)} (hP : P.card = t) (hk : k ∈ P)
    (q : Fin (numSubpacketsPerPacket K t L)) :
    userCacheView W k n P q = W n P q := by
  rw [userCacheView_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hP, hk⟩ h]

/-- `userCacheView` returns `W n P q` whenever `IsCachedBy t k P` holds. -/
theorem userCacheView_of_isCachedBy {K t L : ℕ} {α : Type*} [Zero α]
    (W : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → α)
    {k n : Fin K} {P : Finset (Fin K)} (hcache : IsCachedBy t k P)
    (q : Fin (numSubpacketsPerPacket K t L)) :
    userCacheView W k n P q = W n P q :=
  userCacheView_of_mem W hcache.1 hcache.2 q

/-- `userCacheView` returns `0` whenever `IsCachedBy t k P` fails. -/
theorem userCacheView_of_not_isCachedBy {K t L : ℕ} {α : Type*} [Zero α]
    (W : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → α)
    {k n : Fin K} {P : Finset (Fin K)} (hcache : ¬ IsCachedBy t k P)
    (q : Fin (numSubpacketsPerPacket K t L)) :
    userCacheView W k n P q = 0 := by
  rw [userCacheView_def, ite_eq_right_iff.mpr fun h ↦ absurd (isCachedBy_iff.mpr h) hcache]

end Placement

/-! ### 2. Codewords of size `|V|` (Definition 1) -/

section Codewords

/-- Superposition signal `∑ k ∈ V, θ k * enc k (P k) (q k)` of Definition 1. -/
def codeword {K t L : ℕ} (V : Finset (Fin K)) (θ : Fin K → ℂ)
    (P : Fin K → Finset (Fin K)) (q : Fin K → Fin (numSubpacketsPerPacket K t L))
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ) : ℂ :=
  ∑ k ∈ V, θ k * enc k (P k) (q k)

/-- Definitional expansion of `codeword`. -/
theorem codeword_def {K t L : ℕ} (V : Finset (Fin K)) (θ : Fin K → ℂ)
    (P : Fin K → Finset (Fin K)) (q : Fin K → Fin (numSubpacketsPerPacket K t L))
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ) :
    codeword V θ P q enc = ∑ k ∈ V, θ k * enc k (P k) (q k) := by
  rfl

/-- Predicate expressing that `z : ℂ` is a codeword of size `m` with packet size `t` under encoded
subpacket table `enc` (Definition 1). -/
def IsCodewordOfSize {K t L : ℕ}
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (m : ℕ) (z : ℂ) : Prop :=
  ∃ (V : Finset (Fin K)) (θ : Fin K → ℂ) (P : Fin K → Finset (Fin K))
    (q : Fin K → Fin (numSubpacketsPerPacket K t L)),
    V.card = m ∧ (∀ k ∈ V, (P k).card = t) ∧ z = codeword V θ P q enc

/-- Definitional expansion of `IsCodewordOfSize`. -/
theorem isCodewordOfSize_def {K t L : ℕ}
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (m : ℕ) (z : ℂ) :
    IsCodewordOfSize enc m z =
      ∃ (V : Finset (Fin K)) (θ : Fin K → ℂ) (P : Fin K → Finset (Fin K))
        (q : Fin K → Fin (numSubpacketsPerPacket K t L)),
        V.card = m ∧ (∀ k ∈ V, (P k).card = t) ∧ z = codeword V θ P q enc := by
  rfl

/-- Logical characterization of `IsCodewordOfSize`. -/
@[simp, grind =]
theorem isCodewordOfSize_iff {K t L : ℕ}
    {enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ}
    {m : ℕ} {z : ℂ} :
    IsCodewordOfSize enc m z ↔
      ∃ (V : Finset (Fin K)) (θ : Fin K → ℂ) (P : Fin K → Finset (Fin K))
        (q : Fin K → Fin (numSubpacketsPerPacket K t L)),
        V.card = m ∧ (∀ k ∈ V, (P k).card = t) ∧ z = codeword V θ P q enc := by
  rfl

end Codewords

/-! ### 3. Channel observation models, stage counts, and NDT -/

section ChannelAndNDT

/-- Uplink BS received vector `∑ k ∈ U, x k • h k + nBS` when active user set `U` transmits `x`. -/
def ulReceivedSignal {ι : Type*} {L : ℕ} (h : ι → Fin L → ℂ) (U : Finset ι)
    (x : ι → ℂ) (nBS : Fin L → ℂ) : Fin L → ℂ :=
  ∑ k ∈ U, x k • h k + nBS

/-- Definitional expansion of `ulReceivedSignal`. -/
theorem ulReceivedSignal_def {ι : Type*} {L : ℕ} (h : ι → Fin L → ℂ) (U : Finset ι)
    (x : ι → ℂ) (nBS : Fin L → ℂ) :
    ulReceivedSignal h U x nBS = ∑ k ∈ U, x k • h k + nBS := by
  rfl

/-- Coordinatewise evaluation of `ulReceivedSignal`. -/
@[simp, grind =]
theorem ulReceivedSignal_apply {ι : Type*} {L : ℕ} (h : ι → Fin L → ℂ) (U : Finset ι)
    (x : ι → ℂ) (nBS : Fin L → ℂ) (j : Fin L) :
    ulReceivedSignal h U x nBS j = (∑ k ∈ U, x k * h k j) + nBS j := by
  simp [ulReceivedSignal_def, Finset.sum_apply]

/-- Linear receive-beamforming projection of `ulReceivedSignal`. -/
theorem dotProduct_ulReceivedSignal {ι : Type*} {L : ℕ} (v : Fin L → ℂ)
    (h : ι → Fin L → ℂ) (U : Finset ι) (x : ι → ℂ) (nBS : Fin L → ℂ) :
    v ⬝ᵥ ulReceivedSignal h U x nBS = ∑ k ∈ U, (v ⬝ᵥ h k) * x k + v ⬝ᵥ nBS := by
  rw [ulReceivedSignal_def, dotProduct_add, dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul, mul_comm]

/-- Downlink scalar signal `star hk ⬝ᵥ xBS + nk` observed by a user with channel `hk`. -/
def dlReceivedSignal {L : ℕ} (hk xBS : Fin L → ℂ) (nk : ℂ) : ℂ :=
  star hk ⬝ᵥ xBS + nk

/-- Definitional expansion of `dlReceivedSignal`. -/
theorem dlReceivedSignal_def {L : ℕ} (hk xBS : Fin L → ℂ) (nk : ℂ) :
    dlReceivedSignal hk xBS nk = star hk ⬝ᵥ xBS + nk := by
  rfl

/-- Normalized subpacket size `Q = (K.choose t * (K - t - 1).choose (L - 1))⁻¹`. -/
noncomputable def subpacketFraction (K t L : ℕ) : ℝ :=
  ((subpacketsPerFile K t L : ℝ))⁻¹

/-- Definitional expansion of `subpacketFraction`. -/
theorem subpacketFraction_def (K t L : ℕ) :
    subpacketFraction K t L =
      ((K.choose t : ℝ) * ((K - t - 1).choose (L - 1) : ℝ))⁻¹ := by
  rw [subpacketFraction, subpacketsPerFile_def, Nat.cast_mul]

/-- Strict positivity of `subpacketFraction` when `1 ≤ L` and `t + L ≤ K`. -/
theorem subpacketFraction_pos {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K) :
    0 < subpacketFraction K t L := by
  rw [subpacketFraction]
  exact inv_pos.mpr (Nat.cast_pos.mpr (subpacketsPerFile_pos hL hKL))

/-- High-SNR normalized delivery time `N * Q` for `N` transmissions. -/
noncomputable def ndt (K t L N : ℕ) : ℝ :=
  (N : ℝ) * subpacketFraction K t L

/-- Definitional expansion of `ndt`. -/
theorem ndt_def (K t L N : ℕ) :
    ndt K t L N = (N : ℝ) * subpacketFraction K t L := by
  rfl

/-- Number of stages `N_S = K.choose (t + L)`. -/
def numStages (K t L : ℕ) : ℕ :=
  K.choose (t + L)

/-- Definitional expansion of `numStages`. -/
theorem numStages_def (K t L : ℕ) : numStages K t L = K.choose (t + L) := by
  rfl

/-- Number of transmissions per stage `N_T = (t + L - 1).choose t`. -/
def numTransPerStage (t L : ℕ) : ℕ :=
  (t + L - 1).choose t

/-- Definitional expansion of `numTransPerStage`. -/
theorem numTransPerStage_def (t L : ℕ) : numTransPerStage t L = (t + L - 1).choose t := by
  rfl

/-- Positivity of `numTransPerStage t L` when `1 ≤ L`. -/
theorem numTransPerStage_pos {t L : ℕ} (hL : 1 ≤ L) : 0 < numTransPerStage t L := by
  rw [numTransPerStage_def]
  exact Nat.choose_pos (by omega)

/-- Total number of UL (and DL) transmissions `N_S * N_T`. -/
def totalTransmissions (K t L : ℕ) : ℕ :=
  numStages K t L * numTransPerStage t L

/-- Definitional expansion of `totalTransmissions`. -/
theorem totalTransmissions_def (K t L : ℕ) :
    totalTransmissions K t L = numStages K t L * numTransPerStage t L := by
  rfl

/-- Fundamental NDT identity `ndt K t L (N_S * N_T) = (K - t) / (t + L)` for `1 ≤ t`, `1 ≤ L`,
and `t + L ≤ K`. -/
theorem ndt_totalTransmissions_eq {K t L : ℕ} (ht : 1 ≤ t) (hL : 1 ≤ L) (hKL : t + L ≤ K) :
    ndt K t L (totalTransmissions K t L) = ((K - t : ℕ) : ℝ) / ((t + L : ℕ) : ℝ) := by
  have hQ0 : (subpacketsPerFile K t L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (subpacketsPerFile_pos hL hKL))
  have htL0 : ((t + L : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hid := choose_add_mul_subpacket_eq_sub_mul ht hL hKL
  have hidR :
      ((K - t : ℕ) : ℝ) * (subpacketsPerFile K t L : ℝ) =
        ((t + L : ℕ) : ℝ) * (totalTransmissions K t L : ℝ) := by
    have hcast :
        (((K - t) * K.choose t * (K - t - 1).choose (L - 1) : ℕ) : ℝ) =
          (((t + L) * K.choose (t + L) * (t + L - 1).choose t : ℕ) : ℝ) :=
      congrArg Nat.cast hid
    simpa [subpacketsPerFile_def, totalTransmissions_def, numStages_def,
      numTransPerStage_def, mul_assoc] using hcast
  rw [ndt_def, subpacketFraction, ← div_eq_mul_inv, div_eq_div_iff hQ0 htL0]
  linarith

end ChannelAndNDT

/-! ### 4. Stages, stage transmission families, uplink stage signals, and BS noisy codewords -/

section StageSignals

/-- All `(t + L)`-user subsets `U ⊆ Fin K` indexing stages of the UL and DL steps. -/
def allStages (K t L : ℕ) : Finset (Finset (Fin K)) :=
  (Finset.univ : Finset (Fin K)).powersetCard (t + L)

/-- Definitional expansion of `allStages`. -/
theorem allStages_def (K t L : ℕ) :
    allStages K t L = (Finset.univ : Finset (Fin K)).powersetCard (t + L) := by
  rfl

/-- Membership characterization for `allStages`. -/
@[simp, grind =]
theorem mem_allStages {K t L : ℕ} {U : Finset (Fin K)} :
    U ∈ allStages K t L ↔ U.card = t + L := by
  simp [allStages_def]

/-- Every stage `U ∈ allStages K t L` is nonempty when `1 ≤ L`. -/
theorem nonempty_of_mem_allStages {K t L : ℕ} (hL : 1 ≤ L) {U : Finset (Fin K)}
    (hU : U ∈ allStages K t L) : U.Nonempty :=
  Finset.card_pos.mp (by rw [mem_allStages.mp hU]; omega)

/-- Total number of stages equals `numStages K t L = K.choose (t + L)`. -/
@[simp]
theorem card_allStages (K t L : ℕ) : (allStages K t L).card = numStages K t L := by
  simp [allStages_def, numStages_def]

/-- Canonical Stage 1 user set `{0, ..., t + L - 1}` inside `Fin K` (corresponding to `[t + L]`
in 1-indexed notation). -/
def stageOneUsers (K t L : ℕ) (hKL : t + L ≤ K) : Finset (Fin K) :=
  (Finset.univ : Finset (Fin (t + L))).map (Fin.castLEEmb hKL)

/-- Definitional expansion of `stageOneUsers`. -/
theorem stageOneUsers_def (K t L : ℕ) (hKL : t + L ≤ K) :
    stageOneUsers K t L hKL = (Finset.univ : Finset (Fin (t + L))).map (Fin.castLEEmb hKL) := by
  rfl

/-- Membership characterization for `stageOneUsers`. -/
@[simp, grind =]
theorem mem_stageOneUsers {K t L : ℕ} {hKL : t + L ≤ K} {k : Fin K} :
    k ∈ stageOneUsers K t L hKL ↔ (k : ℕ) < t + L := by
  rw [stageOneUsers_def, Finset.mem_map]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact i.2
  · intro hk
    exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- `stageOneUsers K t L hKL` has cardinality `t + L`. -/
@[simp]
theorem card_stageOneUsers (K t L : ℕ) (hKL : t + L ≤ K) :
    (stageOneUsers K t L hKL).card = t + L := by
  simp [stageOneUsers_def]

/-- `stageOneUsers K t L hKL` belongs to `allStages K t L`. -/
theorem stageOneUsers_mem_allStages (K t L : ℕ) (hKL : t + L ≤ K) :
    stageOneUsers K t L hKL ∈ allStages K t L := by
  rw [mem_allStages, card_stageOneUsers]

/-- Nonemptiness of `stageOneUsers K t L hKL` when `1 ≤ L`. -/
theorem stageOneUsers_nonempty {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K) :
    (stageOneUsers K t L hKL).Nonempty :=
  Finset.card_pos.mp (by rw [card_stageOneUsers]; omega)

/-- The minimum element of `stageOneUsers K t L hKL` is `⟨0, _⟩` (1-indexed user `1`). -/
theorem min'_stageOneUsers {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (hne : (stageOneUsers K t L hKL).Nonempty := stageOneUsers_nonempty hL hKL) :
    (stageOneUsers K t L hKL).min' hne = ⟨0, by omega⟩ := by
  have h0 : (⟨0, by omega⟩ : Fin K) ∈ stageOneUsers K t L hKL := by
    rw [mem_stageOneUsers]
    simp only
    omega
  refine le_antisymm (Finset.min'_le _ _ h0) ?_
  exact Fin.le_def.mpr (Nat.zero_le _)

/-- Set `M(U)` of `(t + 1)`-subsets `S ⊆ U` containing the minimum user `U.min' hU`. -/
def stageTransmissions {K : ℕ} (U : Finset (Fin K)) (hU : U.Nonempty) (t : ℕ) :
    Finset (Finset (Fin K)) :=
  (U.powersetCard (t + 1)).filter fun S ↦ U.min' hU ∈ S

/-- Definitional expansion of `stageTransmissions`. -/
theorem stageTransmissions_def {K : ℕ} (U : Finset (Fin K)) (hU : U.Nonempty) (t : ℕ) :
    stageTransmissions U hU t = (U.powersetCard (t + 1)).filter fun S ↦ U.min' hU ∈ S := by
  rfl

/-- Membership characterization for `stageTransmissions`. -/
@[simp, grind =]
theorem mem_stageTransmissions {K : ℕ} {U : Finset (Fin K)} {hU : U.Nonempty} {t : ℕ}
    {S : Finset (Fin K)} :
    S ∈ stageTransmissions U hU t ↔ S ⊆ U ∧ S.card = t + 1 ∧ U.min' hU ∈ S := by
  simp [stageTransmissions_def, Finset.mem_powersetCard, and_assoc]

/-- `stageTransmissions U hU t` has cardinality `numTransPerStage t L = (t + L - 1).choose t`
whenever `U.card = t + L`. -/
theorem card_stageTransmissions {K t L : ℕ} {U : Finset (Fin K)} (hU : U.Nonempty)
    (hcard : U.card = t + L) :
    (stageTransmissions U hU t).card = numTransPerStage t L := by
  let u₀ := U.min' hU
  have hbij :
      (stageTransmissions U hU t).card = ((U.erase u₀).powersetCard t).card := by
    refine Finset.card_bij (fun S _ ↦ S.erase u₀) ?_ ?_ ?_
    · intro S hS
      rw [mem_stageTransmissions] at hS
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase u₀ hS.1,
        by rw [Finset.card_erase_of_mem hS.2.2, hS.2.1]; rfl⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      rw [mem_stageTransmissions] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2.2, ← Finset.insert_erase hS₂.2.2, hEq]
    · intro E hE
      rw [Finset.mem_powersetCard] at hE
      have huE : u₀ ∉ E := fun hu ↦ (Finset.mem_erase.mp (hE.1 hu)).1 rfl
      refine ⟨insert u₀ E, ?_, Finset.erase_insert huE⟩
      rw [mem_stageTransmissions]
      refine ⟨Finset.insert_subset (Finset.min'_mem U hU) (hE.1.trans (Finset.erase_subset u₀ U)),
        ?_, Finset.mem_insert_self u₀ E⟩
      rw [Finset.card_insert_of_notMem huE, hE.2]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.min'_mem U hU),
    hcard, numTransPerStage_def]

/-- Encoded subpacket `enc ⟨k⟩_Q (Q \ {⟨k⟩_Q}) (qSchedule ... U)` associated with `(U, Q, k)`. -/
noncomputable def ulSubpacketTerm {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U Q : Finset (Fin K)) (k : Fin K) : ℂ :=
  enc (cyclicNext Q k) (Q.erase (cyclicNext Q k))
    (qSchedule K t L hL hKL (cyclicNext Q k) (Q.erase (cyclicNext Q k)) U)

/-- Definitional expansion of `ulSubpacketTerm`. -/
theorem ulSubpacketTerm_def {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U Q : Finset (Fin K)) (k : Fin K) :
    ulSubpacketTerm hL hKL enc U Q k =
      enc (cyclicNext Q k) (Q.erase (cyclicNext Q k))
        (qSchedule K t L hL hKL (cyclicNext Q k) (Q.erase (cyclicNext Q k)) U) := by
  rfl

/-- Uplink transmitted signal `x^k(S)` of user `k` during transmission `S` of stage `U`
(`\label{eq: x KS A def}`, equal to `0` for inactive users `k ∉ U`). -/
noncomputable def ulStageSignal {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U S : Finset (Fin K)) (k : Fin K) : ℂ :=
  if k ∈ U then
    if k ∈ S then ulSubpacketTerm hL hKL enc U S k
    else - ∑ j ∈ S, ulSubpacketTerm hL hKL enc U ((insert k S).erase j) k
  else 0

/-- Definitional expansion of `ulStageSignal`. -/
theorem ulStageSignal_def {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U S : Finset (Fin K)) (k : Fin K) :
    ulStageSignal hL hKL enc U S k =
      if k ∈ U then
        if k ∈ S then ulSubpacketTerm hL hKL enc U S k
        else - ∑ j ∈ S, ulSubpacketTerm hL hKL enc U ((insert k S).erase j) k
      else 0 := by
  rfl

/-- Active user `k ∈ U` belonging to `S` transmits `ulSubpacketTerm hL hKL enc U S k`. -/
@[simp]
theorem ulStageSignal_of_mem_of_mem {K t L : ℕ} {hL : 1 ≤ L} {hKL : t + L ≤ K}
    {enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ}
    {U S : Finset (Fin K)} {k : Fin K} (hkU : k ∈ U) (hkS : k ∈ S) :
    ulStageSignal hL hKL enc U S k = ulSubpacketTerm hL hKL enc U S k := by
  rw [ulStageSignal_def, ite_eq_left_iff.mpr fun h ↦ absurd hkU h,
    ite_eq_left_iff.mpr fun h ↦ absurd hkS h]

/-- Active user `k ∈ U` outside `S` transmits the negated superposition over `j ∈ S`. -/
theorem ulStageSignal_of_mem_of_notMem {K t L : ℕ} {hL : 1 ≤ L} {hKL : t + L ≤ K}
    {enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ}
    {U S : Finset (Fin K)} {k : Fin K} (hkU : k ∈ U) (hkS : k ∉ S) :
    ulStageSignal hL hKL enc U S k =
      - ∑ j ∈ S, ulSubpacketTerm hL hKL enc U ((insert k S).erase j) k := by
  rw [ulStageSignal_def, ite_eq_left_iff.mpr fun h ↦ absurd hkU h,
    ite_eq_right_iff.mpr fun h ↦ absurd h hkS]

/-- Inactive user `k ∉ U` transmits `0` during stage `U`. -/
@[simp]
theorem ulStageSignal_of_notMem {K t L : ℕ} {hL : 1 ≤ L} {hKL : t + L ≤ K}
    {enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ}
    {U S : Finset (Fin K)} {k : Fin K} (hkU : k ∉ U) :
    ulStageSignal hL hKL enc U S k = 0 := by
  rw [ulStageSignal_def, ite_eq_right_iff.mpr fun h ↦ absurd h hkU]

/-- Sign `θ_Q ∈ {1, -1}` of the UL-created codeword for `Q ⊆ U` (`main.tex`, lines 491 and 864):
`1` if `U.min' hU ∈ Q`, and `-1` otherwise. -/
def codewordSign {K : ℕ} (U : Finset (Fin K)) (hU : U.Nonempty) (Q : Finset (Fin K)) : ℂ :=
  if U.min' hU ∈ Q then 1 else -1

/-- Definitional expansion of `codewordSign`. -/
theorem codewordSign_def {K : ℕ} (U : Finset (Fin K)) (hU : U.Nonempty) (Q : Finset (Fin K)) :
    codewordSign U hU Q = if U.min' hU ∈ Q then 1 else -1 := by
  rfl

/-- `codewordSign U hU Q` is always nonzero. -/
theorem codewordSign_ne_zero {K : ℕ} (U : Finset (Fin K)) (hU : U.Nonempty)
    (Q : Finset (Fin K)) : codewordSign U hU Q ≠ 0 := by
  rw [codewordSign_def]
  split_ifs
  · exact one_ne_zero
  · exact neg_ne_zero.mpr one_ne_zero

/-- Post-beamforming UL noise scalar on codeword `Q` in stage `U`: `v_Q ⬝ᵥ nBS Q` when
`U.min' hU ∈ Q`, and `∑ j ∈ Q, v_Q ⬝ᵥ nBS ((insert (U.min' hU) Q).erase j)` when
`U.min' hU ∉ Q`. -/
def ulCodewordNoise {K L : ℕ} (U : Finset (Fin K)) (hU : U.Nonempty)
    (v : Finset (Fin K) → Fin L → ℂ) (nBS : Finset (Fin K) → Fin L → ℂ)
    (Q : Finset (Fin K)) : ℂ :=
  if U.min' hU ∈ Q then v Q ⬝ᵥ nBS Q
  else ∑ j ∈ Q, v Q ⬝ᵥ nBS ((insert (U.min' hU) Q).erase j)

/-- Definitional expansion of `ulCodewordNoise`. -/
theorem ulCodewordNoise_def {K L : ℕ} (U : Finset (Fin K)) (hU : U.Nonempty)
    (v : Finset (Fin K) → Fin L → ℂ) (nBS : Finset (Fin K) → Fin L → ℂ)
    (Q : Finset (Fin K)) :
    ulCodewordNoise U hU v nBS Q =
      if U.min' hU ∈ Q then v Q ⬝ᵥ nBS Q
      else ∑ j ∈ Q, v Q ⬝ᵥ nBS ((insert (U.min' hU) Q).erase j) := by
  rfl

/-- Noisy codeword `f_Q` of size `t + 1` generated at the BS in stage `U` and broadcast in the DL
step (`main.tex`, lines 491 and 858, with exact aggregated UL slot noise `ulCodewordNoise`). -/
noncomputable def ulNoisyCodeword {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (v : Finset (Fin K) → Fin L → ℂ) (nBS : Finset (Fin K) → Fin L → ℂ)
    (Q : Finset (Fin K)) : ℂ :=
  (∑ l ∈ Q, codewordSign U hU Q * (v Q ⬝ᵥ h l) * ulSubpacketTerm hL hKL enc U Q l) +
    ulCodewordNoise U hU v nBS Q

/-- Definitional expansion of `ulNoisyCodeword`. -/
theorem ulNoisyCodeword_def {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (v : Finset (Fin K) → Fin L → ℂ) (nBS : Finset (Fin K) → Fin L → ℂ)
    (Q : Finset (Fin K)) :
    ulNoisyCodeword hL hKL h enc U hU v nBS Q =
      (∑ l ∈ Q, codewordSign U hU Q * (v Q ⬝ᵥ h l) * ulSubpacketTerm hL hKL enc U Q l) +
        ulCodewordNoise U hU v nBS Q := by
  rfl

/-! ### 5. Shared combinatorial properties of `(cyclicNext Q k, Q \ {cyclicNext Q k})` -/

/-- For `Q` of size `t + 1` and `k ∈ Q`, `Q.erase (cyclicNext Q k)` has cardinality `t`. -/
theorem card_erase_cyclicNext {α : Type*} [LinearOrder α] {t : ℕ} {Q : Finset α} {k : α}
    (hQ : Q.card = t + 1) (hk : k ∈ Q) :
    (Q.erase (cyclicNext Q k)).card = t := by
  rw [Finset.card_erase_of_mem (cyclicNext_mem ⟨k, hk⟩), hQ]
  rfl

/-- Inserting `cyclicNext Q k` back into `Q.erase (cyclicNext Q k)` recovers `Q` when `k ∈ Q`. -/
theorem insert_cyclicNext_erase {α : Type*} [LinearOrder α] {Q : Finset α} {k : α}
    (hk : k ∈ Q) :
    insert (cyclicNext Q k) (Q.erase (cyclicNext Q k)) = Q :=
  Finset.insert_erase (cyclicNext_mem ⟨k, hk⟩)

/-- For `2 ≤ Q.card` and `k ∈ Q`, the packet `Q.erase (cyclicNext Q k)` of size `t` is cached by
user `k`. -/
theorem isCachedBy_erase_cyclicNext {K t : ℕ} (ht : 1 ≤ t) {Q : Finset (Fin K)} {k : Fin K}
    (hQ : Q.card = t + 1) (hk : k ∈ Q) :
    IsCachedBy t k (Q.erase (cyclicNext Q k)) :=
  ⟨card_erase_cyclicNext hQ hk, mem_erase_cyclicNext_of_card_ge_two (by omega) hk⟩

/-- When `k ∈ U \ S`, `S ⊆ U`, `S.card = t + 1`, and `j ∈ S`, the swapped set
`(insert k S).erase j` is a `(t + 1)`-subset of `U` containing `k`. -/
theorem mem_swapped_subset {α : Type*} [DecidableEq α] {t : ℕ} {U S : Finset α} {k j : α}
    (hSU : S ⊆ U) (hS : S.card = t + 1) (hkU : k ∈ U) (hkS : k ∉ S) (hjS : j ∈ S) :
    (insert k S).erase j ⊆ U ∧ ((insert k S).erase j).card = t + 1 ∧
      k ∈ (insert k S).erase j := by
  have hkj : k ≠ j := fun h ↦ hkS (h ▸ hjS)
  refine ⟨(Finset.erase_subset j _).trans (Finset.insert_subset hkU hSU), ?_,
    Finset.mem_erase.mpr ⟨hkj, Finset.mem_insert_self k S⟩⟩
  rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hjS),
    Finset.card_insert_of_notMem hkS, hS]
  rfl

/-- Distinct `j₁, j₂ ∈ S` yield distinct swapped sets `(insert k S).erase j`. -/
theorem swapped_subset_injOn {α : Type*} [DecidableEq α] (S : Finset α) (k : α) :
    Set.InjOn (fun j ↦ (insert k S).erase j) ↑S := by
  intro j₁ hj₁ j₂ hj₂ hEq
  dsimp only at hEq
  by_contra hne
  have hj₁' : j₁ ∈ S := hj₁
  have hmem : j₁ ∈ (insert k S).erase j₂ :=
    Finset.mem_erase.mpr ⟨hne, Finset.mem_insert_of_mem hj₁'⟩
  rw [← hEq] at hmem
  exact (Finset.mem_erase.mp hmem).1 rfl

end StageSignals

end Papers.arxiv_2402_00465
