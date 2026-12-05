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

public import PaperLib.Analysis.Matrix.LogDetTangent
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2407_15743.SystemModel

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear Transmit and Receive Beamforming for MIMO-CC

This module formalizes compiled Appendix A (`\label{section:Linear_BF}`, `Linear.tex` lines 1–35
and active `Linear_old.tex` lines 1–60) of *Cache-Aided MIMO Communications: DoF Analysis and
Transmitter Optimization* (`arXiv:2407.15743v3`) under standard Lean axioms:

1. **Scheduled stream sets**: `scheduledStreams`, `userGroups`, `userScheduledStreams`, and
   `interfScheduledStreams`, together with disjoint-union, cardinality, and received-signal
   decomposition identities (`\eqref{rx_sig_model_Mcuc_basic}`).
2. **SINR, MSE, LMMSE receiver, and max-min group rate**: `vecNormSq`, `txBeamformerMatrix`,
   `rxTotalCov`, `streamInterfCov`, `streamSinrDenom`, `streamSinr`, `streamMse`,
   `lmmseRxBeamformer`, `groupRate`, and `minGroupRate`, proving positive-definiteness of the
   total and interference-plus-noise covariance matrices, the closed-form LMMSE SINR identity,
   the MMSE–SINR relation `\epsilon = (1 + \gamma)^{-1}`, global unique MSE optimality of the
   LMMSE filter, SINR optimality over all nonzero receive filters, and max-min group rate
   optimality (`\eqref{eq:snrmc}`, `\eqref{eq:optmization_problem}`,
   `\eqref{eq:receive_beamformer}`).
3. **3-user MIMO-CC non-vacuity witness**: `threeUserExmp_lmmse_witness` instantiating
   `lmmseRxBeamformer` and `lmmse_minGroupRate_ge` on `CacheNetwork.threeUserExmpNetwork`.

## Main declarations

- `Papers.arxiv_2407_15743.scheduledStreams`,
  `Papers.arxiv_2407_15743.userGroups`,
  `Papers.arxiv_2407_15743.userScheduledStreams`,
  `Papers.arxiv_2407_15743.interfScheduledStreams`,
  `Papers.arxiv_2407_15743.rxSignal_scheduled_decomp`
- `Papers.arxiv_2407_15743.vecNormSq`, `Papers.arxiv_2407_15743.txBeamformerMatrix`,
  `Papers.arxiv_2407_15743.rxTotalCov`, `Papers.arxiv_2407_15743.streamInterfCov`,
  `Papers.arxiv_2407_15743.streamSinrDenom`, `Papers.arxiv_2407_15743.streamSinr`,
  `Papers.arxiv_2407_15743.streamMse`, `Papers.arxiv_2407_15743.streamMse_pos`,
  `Papers.arxiv_2407_15743.lmmseRxBeamformer`, `Papers.arxiv_2407_15743.groupRate`,
  `Papers.arxiv_2407_15743.minGroupRate`
- `Papers.arxiv_2407_15743.lmmse_streamSinr_eq`,
  `Papers.arxiv_2407_15743.lmmse_streamMse_eq_inv_one_add_sinr`,
  `Papers.arxiv_2407_15743.lmmse_streamMse_le`,
  `Papers.arxiv_2407_15743.lmmse_streamMse_eq_iff`,
  `Papers.arxiv_2407_15743.lmmse_streamSinr_ge`,
  `Papers.arxiv_2407_15743.lmmse_minGroupRate_ge`,
  `Papers.arxiv_2407_15743.threeUserExmp_lmmse_witness`

## Source correspondence

- `Linear.tex` (lines 1–35: `\label{section:Linear_BF}`).
- `Linear_old.tex` (active lines 1–60: `\eqref{eq:snrmc}`,
  `\eqref{eq:optmization_problem}`, `\eqref{eq:receive_beamformer}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_15743

open scoped ComplexOrder Matrix

/-! ### 1. Scheduled Stream Sets -/

section ScheduledStreams

open Finset

/-- Set of all scheduled multicast stream-substream pairs `(T, q)` across scheduled groups
`groups` and substream index sets `Q T`. -/
@[expose] def scheduledStreams {K : ℕ} (groups : Finset (Finset (Fin K)))
    (Q : Finset (Fin K) → Finset ℕ) : Finset ((_ : Finset (Fin K)) × ℕ) :=
  groups.sigma Q

/-- Definitional unfolding of `scheduledStreams`. -/
lemma scheduledStreams_def {K : ℕ} (groups : Finset (Finset (Fin K)))
    (Q : Finset (Fin K) → Finset ℕ) :
    scheduledStreams groups Q = groups.sigma Q := rfl

/-- Membership characterization for `scheduledStreams`. -/
@[grind =]
lemma mem_scheduledStreams_iff {K : ℕ} {groups : Finset (Finset (Fin K))}
    {Q : Finset (Fin K) → Finset ℕ} {s : (_ : Finset (Fin K)) × ℕ} :
    s ∈ scheduledStreams groups Q ↔ s.1 ∈ groups ∧ s.2 ∈ Q s.1 :=
  Finset.mem_sigma

/-- Subset of scheduled groups containing user `k`. -/
@[expose] def userGroups {K : ℕ} (groups : Finset (Finset (Fin K))) (k : Fin K) :
    Finset (Finset (Fin K)) :=
  groups.filter (k ∈ ·)

/-- Definitional unfolding of `userGroups`. -/
lemma userGroups_def {K : ℕ} (groups : Finset (Finset (Fin K))) (k : Fin K) :
    userGroups groups k = groups.filter (k ∈ ·) := rfl

/-- Membership characterization for `userGroups`. -/
@[grind =]
lemma mem_userGroups_iff {K : ℕ} {groups : Finset (Finset (Fin K))} {k : Fin K}
    {T : Finset (Fin K)} :
    T ∈ userGroups groups k ↔ T ∈ groups ∧ k ∈ T :=
  Finset.mem_filter

/-- Subset of scheduled streams intended for user `k` (those `(T, q)` with `k ∈ T`). -/
@[expose] def userScheduledStreams {K : ℕ} (groups : Finset (Finset (Fin K)))
    (Q : Finset (Fin K) → Finset ℕ) (k : Fin K) :
    Finset ((_ : Finset (Fin K)) × ℕ) :=
  (scheduledStreams groups Q).filter (fun s ↦ k ∈ s.1)

/-- Definitional unfolding of `userScheduledStreams`. -/
lemma userScheduledStreams_def {K : ℕ} (groups : Finset (Finset (Fin K)))
    (Q : Finset (Fin K) → Finset ℕ) (k : Fin K) :
    userScheduledStreams groups Q k =
      (scheduledStreams groups Q).filter (fun s ↦ k ∈ s.1) := rfl

/-- Membership characterization for `userScheduledStreams`. -/
@[grind =]
lemma mem_userScheduledStreams_iff {K : ℕ} {groups : Finset (Finset (Fin K))}
    {Q : Finset (Fin K) → Finset ℕ} {k : Fin K} {s : (_ : Finset (Fin K)) × ℕ} :
    s ∈ userScheduledStreams groups Q k ↔ s ∈ scheduledStreams groups Q ∧ k ∈ s.1 :=
  Finset.mem_filter

/-- `userScheduledStreams groups Q k` equals the sigma product `(userGroups groups k).sigma Q`. -/
theorem userScheduledStreams_eq_sigma {K : ℕ} (groups : Finset (Finset (Fin K)))
    (Q : Finset (Fin K) → Finset ℕ) (k : Fin K) :
    userScheduledStreams groups Q k = (userGroups groups k).sigma Q := by
  ext ⟨T, q⟩
  simp only [mem_userScheduledStreams_iff, mem_scheduledStreams_iff, Finset.mem_sigma,
    mem_userGroups_iff]
  tauto

/-- Subset of scheduled streams causing uncancelled interference at user `k` (`k ∉ T`). -/
@[expose] def interfScheduledStreams {K : ℕ} (groups : Finset (Finset (Fin K)))
    (Q : Finset (Fin K) → Finset ℕ) (k : Fin K) :
    Finset ((_ : Finset (Fin K)) × ℕ) :=
  (scheduledStreams groups Q).filter (fun s ↦ k ∉ s.1)

/-- Definitional unfolding of `interfScheduledStreams`. -/
lemma interfScheduledStreams_def {K : ℕ} (groups : Finset (Finset (Fin K)))
    (Q : Finset (Fin K) → Finset ℕ) (k : Fin K) :
    interfScheduledStreams groups Q k =
      (scheduledStreams groups Q).filter (fun s ↦ k ∉ s.1) := rfl

/-- Membership characterization for `interfScheduledStreams`. -/
@[grind =]
lemma mem_interfScheduledStreams_iff {K : ℕ} {groups : Finset (Finset (Fin K))}
    {Q : Finset (Fin K) → Finset ℕ} {k : Fin K} {s : (_ : Finset (Fin K)) × ℕ} :
    s ∈ interfScheduledStreams groups Q k ↔ s ∈ scheduledStreams groups Q ∧ k ∉ s.1 :=
  Finset.mem_filter

/-- `interfScheduledStreams groups Q k` equals the complement
`scheduledStreams groups Q \ userScheduledStreams groups Q k`. -/
theorem interfScheduledStreams_eq_sdiff {K : ℕ} (groups : Finset (Finset (Fin K)))
    (Q : Finset (Fin K) → Finset ℕ) (k : Fin K) :
    interfScheduledStreams groups Q k =
      scheduledStreams groups Q \ userScheduledStreams groups Q k := by
  ext s
  simp only [mem_interfScheduledStreams_iff, Finset.mem_sdiff, mem_userScheduledStreams_iff]
  tauto

/-- The intended and interfering stream sets for user `k` are disjoint. -/
theorem disjoint_userScheduledStreams_interfScheduledStreams {K : ℕ}
    (groups : Finset (Finset (Fin K))) (Q : Finset (Fin K) → Finset ℕ) (k : Fin K) :
    Disjoint (userScheduledStreams groups Q k) (interfScheduledStreams groups Q k) :=
  Finset.disjoint_filter.mpr fun _ _ hk hnk ↦ hnk hk

/-- The intended and interfering stream sets for user `k` partition `scheduledStreams`. -/
theorem userScheduledStreams_union_interfScheduledStreams {K : ℕ}
    (groups : Finset (Finset (Fin K))) (Q : Finset (Fin K) → Finset ℕ) (k : Fin K) :
    userScheduledStreams groups Q k ∪ interfScheduledStreams groups Q k =
      scheduledStreams groups Q := by
  ext s
  simp only [Finset.mem_union, mem_userScheduledStreams_iff, mem_interfScheduledStreams_iff]
  tauto

/-- Total number of scheduled streams across all groups in `groups`. -/
theorem card_scheduledStreams {K : ℕ} (groups : Finset (Finset (Fin K)))
    (Q : Finset (Fin K) → Finset ℕ) :
    #(scheduledStreams groups Q) = ∑ T ∈ groups, #(Q T) :=
  Finset.card_sigma groups Q

/-- Total number of intended scheduled streams for user `k`. -/
theorem card_userScheduledStreams {K : ℕ} (groups : Finset (Finset (Fin K)))
    (Q : Finset (Fin K) → Finset ℕ) (k : Fin K) :
    #(userScheduledStreams groups Q k) = ∑ T ∈ userGroups groups k, #(Q T) := by
  rw [userScheduledStreams_eq_sigma, Finset.card_sigma]

/-- Cardinality partition identity `#(userScheduledStreams) + #(interfScheduledStreams) =
#(scheduledStreams)`. -/
theorem card_userScheduledStreams_add_interfScheduledStreams {K : ℕ}
    (groups : Finset (Finset (Fin K))) (Q : Finset (Fin K) → Finset ℕ) (k : Fin K) :
    #(userScheduledStreams groups Q k) + #(interfScheduledStreams groups Q k) =
      #(scheduledStreams groups Q) := by
  rw [← Finset.card_union_of_disjoint
      (disjoint_userScheduledStreams_interfScheduledStreams groups Q k),
    userScheduledStreams_union_interfScheduledStreams]

/-- Decomposition of user `k`'s received baseband signal into intended multicast streams,
interfering streams, and additive noise. -/
theorem rxSignal_scheduled_decomp {K L G : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (groups : Finset (Finset (Fin K)))
    (Q : Finset (Fin K) → Finset ℕ) (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (x : ((_ : Finset (Fin K)) × ℕ) → ℂ) (z : Fin K → Fin G → ℂ) (k : Fin K) :
    rxSignal (H k) (unicastTxSignal w x (scheduledStreams groups Q)) (z k) =
      (∑ s ∈ userScheduledStreams groups Q k, x s • (H k *ᵥ w s)) +
        (∑ s ∈ interfScheduledStreams groups Q k, x s • (H k *ᵥ w s)) + z k := by
  rw [rxSignal_unicast_decomp, ← userScheduledStreams_union_interfScheduledStreams groups Q k,
    Finset.sum_union (disjoint_userScheduledStreams_interfScheduledStreams groups Q k)]

end ScheduledStreams

/-! ### 2. SINR, MSE, LMMSE Receiver, and Max-Min Group Rate -/

section LmmseBeamforming

open Finset

/-- Euclidean squared norm `\sum_i |v_i|^2` of a complex vector `v : Fin n → ℂ`. -/
@[expose] def vecNormSq {n : ℕ} (v : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, Complex.normSq (v i)

/-- Definitional unfolding of `vecNormSq`. -/
lemma vecNormSq_def {n : ℕ} (v : Fin n → ℂ) :
    vecNormSq v = ∑ i : Fin n, Complex.normSq (v i) := rfl

/-- `vecNormSq v` is nonnegative for every complex vector `v`. -/
lemma vecNormSq_nonneg {n : ℕ} (v : Fin n → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg (v i)

/-- `vecNormSq v = 0` if and only if `v = 0`. -/
@[simp, grind =]
lemma vecNormSq_eq_zero_iff {n : ℕ} {v : Fin n → ℂ} :
    vecNormSq v = 0 ↔ v = 0 := by
  rw [vecNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg (v i)]
  simp [funext_iff]

/-- `0 < vecNormSq v` if and only if `v ≠ 0`. -/
lemma vecNormSq_pos_iff {n : ℕ} {v : Fin n → ℂ} :
    0 < vecNormSq v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (vecNormSq_nonneg v), ne_comm, ne_eq, vecNormSq_eq_zero_iff]

/-- Complex inner product `star v ⬝ᵥ v` equals the real embedding of `vecNormSq v`. -/
lemma dotProduct_self_eq_ofReal_vecNormSq {n : ℕ} (v : Fin n → ℂ) :
    star v ⬝ᵥ v = (vecNormSq v : ℂ) := by
  simp only [dotProduct, vecNormSq_def, Complex.ofReal_sum, Pi.star_apply,
    RCLike.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- Real part of `star v ⬝ᵥ v` equals `vecNormSq v`. -/
lemma re_dotProduct_self_eq_vecNormSq {n : ℕ} (v : Fin n → ℂ) :
    Complex.re (star v ⬝ᵥ v) = vecNormSq v := by
  rw [dotProduct_self_eq_ofReal_vecNormSq, Complex.ofReal_re]

/-- Concatenated transmit beamforming matrix `W` with columns `w s.1` indexed by `s : D`. -/
@[expose] def txBeamformerMatrix {K L : ℕ} (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ) : Matrix (Fin L) D ℂ :=
  Matrix.of fun i (s : D) ↦ w s.1 i

/-- Definitional unfolding of `txBeamformerMatrix`. -/
lemma txBeamformerMatrix_def {K L : ℕ} (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ) :
    txBeamformerMatrix D w = Matrix.of fun i (s : D) ↦ w s.1 i := rfl

/-- Entry evaluation of `txBeamformerMatrix`. -/
@[simp, grind =]
lemma txBeamformerMatrix_apply {K L : ℕ} (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ) (i : Fin L) (s : D) :
    txBeamformerMatrix D w i s = w s.1 i := rfl

/-- Total received signal-plus-noise covariance matrix at user `k`:
`R_k = \sum_{s \in D} (H_k w_s)(H_k w_s)^{\mathrm{H}} + N_0 I`. -/
@[expose] def rxTotalCov {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (N₀ : ℝ) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ) (k : Fin K) :
    Matrix (Fin G) (Fin G) ℂ :=
  ∑ s ∈ D, Matrix.vecMulVec (H k *ᵥ w s) (star (H k *ᵥ w s)) + (N₀ : ℂ) • 1

/-- Definitional unfolding of `rxTotalCov`. -/
lemma rxTotalCov_def {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (N₀ : ℝ) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ) (k : Fin K) :
    rxTotalCov H N₀ D w k =
      ∑ s ∈ D, Matrix.vecMulVec (H k *ᵥ w s) (star (H k *ᵥ w s)) + (N₀ : ℂ) • 1 := rfl

private lemma sum_vecMulVec_posSemidef {G : ℕ} {ι : Type*} (S : Finset ι)
    (v : ι → Fin G → ℂ) :
    (∑ s ∈ S, Matrix.vecMulVec (v s) (star (v s))).PosSemidef := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      exact (Matrix.posSemidef_vecMulVec_self_star (v a)).add ih

/-- For strictly positive noise variance `0 < N₀`, `rxTotalCov H N₀ D w k` is positive
definite. -/
theorem rxTotalCov_posDef {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ) (k : Fin K) :
    (rxTotalCov H N₀ D w k).PosDef := by
  rw [rxTotalCov_def]
  exact Matrix.posDef_posSemidef_add_smul_one
    (sum_vecMulVec_posSemidef D (fun s ↦ H k *ᵥ w s)) hN₀

/-- Matrix-product factorization of `rxTotalCov`:
`rxTotalCov H N₀ D w k = (H k * W) * (H k * W)^{\mathrm{H}} + (N₀ : ℂ) • 1`
where `W = txBeamformerMatrix D w`. -/
theorem rxTotalCov_eq_matrix_mul {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (N₀ : ℝ) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ) (k : Fin K) :
    rxTotalCov H N₀ D w k =
      (H k * txBeamformerMatrix D w) * (H k * txBeamformerMatrix D w)ᴴ +
        (N₀ : ℂ) • 1 := by
  rw [rxTotalCov_def]
  congr 1
  ext i j
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, txBeamformerMatrix_apply, Matrix.mulVec, dotProduct,
    Pi.star_apply, RCLike.star_def, map_sum, map_mul]
  exact (Finset.sum_coe_sort D (fun s ↦
    (∑ x, H k i x * w s x) * ∑ x, starRingEnd ℂ (H k j x) * starRingEnd ℂ (w s x))).symm

/-- Interference-plus-noise covariance matrix for stream `s` at user `k`:
`B_{k,s} = \sum_{s' \in D \setminus \{s\}} (H_k w_{s'})(H_k w_{s'})^{\mathrm{H}} + N_0 I`. -/
@[expose] def streamInterfCov {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (N₀ : ℝ) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ) (k : Fin K)
    (s : (_ : Finset (Fin K)) × ℕ) : Matrix (Fin G) (Fin G) ℂ :=
  ∑ s' ∈ D.erase s, Matrix.vecMulVec (H k *ᵥ w s') (star (H k *ᵥ w s')) + (N₀ : ℂ) • 1

/-- Definitional unfolding of `streamInterfCov`. -/
lemma streamInterfCov_def {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (N₀ : ℝ) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ) (k : Fin K)
    (s : (_ : Finset (Fin K)) × ℕ) :
    streamInterfCov H N₀ D w k s =
      ∑ s' ∈ D.erase s, Matrix.vecMulVec (H k *ᵥ w s') (star (H k *ᵥ w s')) +
        (N₀ : ℂ) • 1 := rfl

/-- For strictly positive noise variance `0 < N₀`, `streamInterfCov H N₀ D w k s` is positive
definite. -/
theorem streamInterfCov_posDef {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ) (k : Fin K)
    (s : (_ : Finset (Fin K)) × ℕ) :
    (streamInterfCov H N₀ D w k s).PosDef := by
  rw [streamInterfCov_def]
  exact Matrix.posDef_posSemidef_add_smul_one
    (sum_vecMulVec_posSemidef (D.erase s) (fun s' ↦ H k *ᵥ w s')) hN₀

/-- Rank-one decomposition of the total received covariance matrix for any scheduled stream
`s ∈ D`: `rxTotalCov H N₀ D w k = streamInterfCov H N₀ D w k s + vecMulVec (H k *ᵥ w s)
(star (H k *ᵥ w s))`. -/
theorem rxTotalCov_eq_streamInterfCov_add {K L G : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ) (k : Fin K)
    {s : (_ : Finset (Fin K)) × ℕ} (hs : s ∈ D) :
    rxTotalCov H N₀ D w k =
      streamInterfCov H N₀ D w k s +
        Matrix.vecMulVec (H k *ᵥ w s) (star (H k *ᵥ w s)) := by
  rw [rxTotalCov_def, streamInterfCov_def,
    ← Finset.add_sum_erase D (fun s' ↦ Matrix.vecMulVec (H k *ᵥ w s') (star (H k *ᵥ w s'))) hs]
  abel

/-- Interference-plus-noise power denominator in the SINR of stream `s` at user `k` under
receive filter `u k s`. -/
@[expose] def streamSinrDenom {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (N₀ : ℝ) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ)
    (k : Fin K) (s : (_ : Finset (Fin K)) × ℕ) : ℝ :=
  ∑ s' ∈ D.erase s, ‖star (u k s) ⬝ᵥ (H k *ᵥ w s')‖ ^ 2 + N₀ * vecNormSq (u k s)

/-- Definitional unfolding of `streamSinrDenom`. -/
lemma streamSinrDenom_def {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (N₀ : ℝ) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ)
    (k : Fin K) (s : (_ : Finset (Fin K)) × ℕ) :
    streamSinrDenom H N₀ D w u k s =
      ∑ s' ∈ D.erase s, ‖star (u k s) ⬝ᵥ (H k *ᵥ w s')‖ ^ 2 +
        N₀ * vecNormSq (u k s) := rfl

/-- Quadratic-form identity linking `streamSinrDenom` to `streamInterfCov`:
`streamSinrDenom H N₀ D w u k s = Complex.re (star (u k s) ⬝ᵥ
(streamInterfCov H N₀ D w k s *ᵥ u k s))`. -/
theorem streamSinrDenom_eq_re_dotProduct {K L G : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ)
    (k : Fin K) (s : (_ : Finset (Fin K)) × ℕ) :
    streamSinrDenom H N₀ D w u k s =
      Complex.re (star (u k s) ⬝ᵥ (streamInterfCov H N₀ D w k s *ᵥ u k s)) := by
  rw [streamInterfCov_def, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_sum, dotProduct_smul,
    smul_eq_mul, Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul,
    re_dotProduct_self_eq_vecNormSq, streamSinrDenom_def]
  congr 1
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  exact (Matrix.re_dotProduct_star_vecMulVec_star_mulVec (u k s) (H k *ᵥ w s')).symm

/-- `streamSinrDenom` is nonnegative whenever `0 ≤ N₀`. -/
lemma streamSinrDenom_nonneg {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    {N₀ : ℝ} (hN₀ : 0 ≤ N₀) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ)
    (k : Fin K) (s : (_ : Finset (Fin K)) × ℕ) :
    0 ≤ streamSinrDenom H N₀ D w u k s :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg hN₀ (vecNormSq_nonneg (u k s)))

/-- `streamSinrDenom` is strictly positive whenever `0 < N₀` and `u k s ≠ 0`. -/
lemma streamSinrDenom_pos {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ)
    (k : Fin K) (s : (_ : Finset (Fin K)) × ℕ) (hu : u k s ≠ 0) :
    0 < streamSinrDenom H N₀ D w u k s :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_pos hN₀ (vecNormSq_pos_iff.mpr hu))

/-- Post-equalization SINR `\gamma_{k, \mathcal{T}}^{\hat{q}}` of stream `s` at user `k`
under transmit beamformers `w` and receive filters `u`. -/
@[expose] def streamSinr {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (N₀ : ℝ) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ)
    (k : Fin K) (s : (_ : Finset (Fin K)) × ℕ) : ℝ :=
  ‖star (u k s) ⬝ᵥ (H k *ᵥ w s)‖ ^ 2 / streamSinrDenom H N₀ D w u k s

/-- Definitional unfolding of `streamSinr`. -/
lemma streamSinr_def {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (N₀ : ℝ) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ)
    (k : Fin K) (s : (_ : Finset (Fin K)) × ℕ) :
    streamSinr H N₀ D w u k s =
      ‖star (u k s) ⬝ᵥ (H k *ᵥ w s)‖ ^ 2 / streamSinrDenom H N₀ D w u k s := rfl

/-- `streamSinr` is nonnegative whenever `0 ≤ N₀`. -/
lemma streamSinr_nonneg {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    {N₀ : ℝ} (hN₀ : 0 ≤ N₀) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ)
    (k : Fin K) (s : (_ : Finset (Fin K)) × ℕ) :
    0 ≤ streamSinr H N₀ D w u k s :=
  div_nonneg (sq_nonneg _) (streamSinrDenom_nonneg H hN₀ D w u k s)

/-- Mean-squared error `\epsilon_{k, \mathcal{T}}^{\hat{q}}` of decoding stream `s` at user
`k` with receive filter `u k s`. -/
@[expose] def streamMse {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (N₀ : ℝ) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ)
    (k : Fin K) (s : (_ : Finset (Fin K)) × ℕ) : ℝ :=
  ‖1 - star (u k s) ⬝ᵥ (H k *ᵥ w s)‖ ^ 2 + streamSinrDenom H N₀ D w u k s

/-- Definitional unfolding of `streamMse`. -/
lemma streamMse_def {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (N₀ : ℝ) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ)
    (k : Fin K) (s : (_ : Finset (Fin K)) × ℕ) :
    streamMse H N₀ D w u k s =
      ‖1 - star (u k s) ⬝ᵥ (H k *ᵥ w s)‖ ^ 2 + streamSinrDenom H N₀ D w u k s := rfl

/-- `streamMse` is strictly positive whenever `0 < N₀`. -/
lemma streamMse_pos {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ)
    (k : Fin K) (s : (_ : Finset (Fin K)) × ℕ) :
    0 < streamMse H N₀ D w u k s := by
  rw [streamMse_def]
  by_cases hu : u k s = 0
  · simp [hu, streamSinrDenom_def, vecNormSq_def]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (streamSinrDenom_pos H hN₀ D w u k s hu)

/-- LMMSE receive beamforming vector `u_{k,s}^{\mathrm{LMMSE}} = R_k^{-1} H_k w_s`. -/
@[expose] def lmmseRxBeamformer {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (N₀ : ℝ) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ) (k : Fin K)
    (s : (_ : Finset (Fin K)) × ℕ) : Fin G → ℂ :=
  (rxTotalCov H N₀ D w k)⁻¹ *ᵥ (H k *ᵥ w s)

/-- Definitional unfolding of `lmmseRxBeamformer`. -/
lemma lmmseRxBeamformer_def {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (N₀ : ℝ) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ) (k : Fin K)
    (s : (_ : Finset (Fin K)) × ℕ) :
    lmmseRxBeamformer H N₀ D w k s = (rxTotalCov H N₀ D w k)⁻¹ *ᵥ (H k *ᵥ w s) := rfl

private lemma lmmseRxBeamformer_eq_interf_add_inv_mulVec {K L G : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) (N₀ : ℝ)
    (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ) (k : Fin K)
    {s : (_ : Finset (Fin K)) × ℕ} (hs : s ∈ D) :
    lmmseRxBeamformer H N₀ D w k s =
      (streamInterfCov H N₀ D w k s +
        Matrix.vecMulVec (H k *ᵥ w s) (star (H k *ᵥ w s)))⁻¹ *ᵥ (H k *ᵥ w s) := by
  rw [lmmseRxBeamformer_def, rxTotalCov_eq_streamInterfCov_add H N₀ D w k hs]

/-- When `0 < N₀` and `H k *ᵥ w s ≠ 0`, the LMMSE receive filter `lmmseRxBeamformer H N₀ D w k s`
is nonzero. -/
lemma lmmseRxBeamformer_ne_zero {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ) (k : Fin K)
    (s : (_ : Finset (Fin K)) × ℕ) (ha : H k *ᵥ w s ≠ 0) :
    lmmseRxBeamformer H N₀ D w k s ≠ 0 := by
  intro h0
  apply ha
  have hdet : IsUnit (rxTotalCov H N₀ D w k).det :=
    isUnit_iff_ne_zero.mpr
      (fun h ↦ (rxTotalCov_posDef H hN₀ D w k).re_det_pos_rclike.ne' (by simp [h]))
  calc H k *ᵥ w s = (rxTotalCov H N₀ D w k * (rxTotalCov H N₀ D w k)⁻¹) *ᵥ (H k *ᵥ w s) := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    _ = rxTotalCov H N₀ D w k *ᵥ lmmseRxBeamformer H N₀ D w k s := by
        rw [lmmseRxBeamformer_def, ← Matrix.mulVec_mulVec (H k *ᵥ w s)]
    _ = 0 := by rw [h0, Matrix.mulVec_zero]

/-- Defining linear system satisfied by the LMMSE receive beamformer:
`(H_k W W^{\mathrm{H}} H_k^{\mathrm{H}} + N_0 I) u_{k,s}^{\mathrm{LMMSE}} = H_k w_s`. -/
theorem lmmseRxBeamformer_mulVec_eq {K L G : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ) (k : Fin K)
    (s : (_ : Finset (Fin K)) × ℕ) :
    (H k * txBeamformerMatrix D w * (txBeamformerMatrix D w)ᴴ * (H k)ᴴ +
        (N₀ : ℂ) • 1) *ᵥ lmmseRxBeamformer H N₀ D w k s = H k *ᵥ w s := by
  have hcov :
      H k * txBeamformerMatrix D w * (txBeamformerMatrix D w)ᴴ * (H k)ᴴ + (N₀ : ℂ) • 1 =
        rxTotalCov H N₀ D w k := by
    rw [rxTotalCov_eq_matrix_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hdet : IsUnit (rxTotalCov H N₀ D w k).det :=
    isUnit_iff_ne_zero.mpr
      (fun h ↦ (rxTotalCov_posDef H hN₀ D w k).re_det_pos_rclike.ne' (by simp [h]))
  rw [hcov, lmmseRxBeamformer_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mulVec]

/-- Closed-form LMMSE SINR identity for `s ∈ D` and `H k *ᵥ w s ≠ 0`:
`\gamma_{k,s}^{\mathrm{LMMSE}} = \mathrm{Re}((H_k w_s)^{\mathrm{H}} B_{k,s}^{-1} (H_k w_s))`. -/
theorem lmmse_streamSinr_eq {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ) (k : Fin K)
    {s : (_ : Finset (Fin K)) × ℕ} (hs : s ∈ D) (ha : H k *ᵥ w s ≠ 0) :
    streamSinr H N₀ D w (lmmseRxBeamformer H N₀ D w) k s =
      Complex.re (star (H k *ᵥ w s) ⬝ᵥ
        ((streamInterfCov H N₀ D w k s)⁻¹ *ᵥ (H k *ᵥ w s))) := by
  rw [streamSinr_def, streamSinrDenom_eq_re_dotProduct,
    lmmseRxBeamformer_eq_interf_add_inv_mulVec H N₀ D w k hs]
  exact Matrix.lmmse_sinr_div_eq (streamInterfCov_posDef H hN₀ D w k s) ha

/-- Fundamental MMSE–SINR relation under LMMSE reception:
`\epsilon_{k,s}^{\mathrm{LMMSE}} = (1 + \gamma_{k,s}^{\mathrm{LMMSE}})^{-1}`. -/
theorem lmmse_streamMse_eq_inv_one_add_sinr {K L G : ℕ}
    (H : Fin K → Matrix (Fin G) (Fin L) ℂ) {N₀ : ℝ} (hN₀ : 0 < N₀)
    (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ) (k : Fin K)
    {s : (_ : Finset (Fin K)) × ℕ} (hs : s ∈ D) (ha : H k *ᵥ w s ≠ 0) :
    streamMse H N₀ D w (lmmseRxBeamformer H N₀ D w) k s =
      (1 + streamSinr H N₀ D w (lmmseRxBeamformer H N₀ D w) k s)⁻¹ := by
  rw [lmmse_streamSinr_eq H hN₀ D w k hs ha, streamMse_def, streamSinrDenom_eq_re_dotProduct,
    lmmseRxBeamformer_eq_interf_add_inv_mulVec H N₀ D w k hs]
  exact Matrix.lmmse_mse_eq_inv_one_add_sinr (streamInterfCov_posDef H hN₀ D w k s) (H k *ᵥ w s)

/-- Global MSE optimality of the LMMSE receive filter: for any receive filter `u`,
`\epsilon_{k,s}^{\mathrm{LMMSE}} \le \epsilon_{k,s}(u)`. -/
theorem lmmse_streamMse_le {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ)
    (k : Fin K) {s : (_ : Finset (Fin K)) × ℕ} (hs : s ∈ D) :
    streamMse H N₀ D w (lmmseRxBeamformer H N₀ D w) k s ≤ streamMse H N₀ D w u k s := by
  rw [streamMse_def, streamMse_def, streamSinrDenom_eq_re_dotProduct,
    streamSinrDenom_eq_re_dotProduct,
    lmmseRxBeamformer_eq_interf_add_inv_mulVec H N₀ D w k hs]
  exact Matrix.mse_ge_lmmse (streamInterfCov_posDef H hN₀ D w k s) (H k *ᵥ w s) (u k s)

/-- Uniqueness of the LMMSE receive filter as the global MSE minimizer:
`\epsilon_{k,s}(u) = \epsilon_{k,s}^{\mathrm{LMMSE}}` iff
`u k s = lmmseRxBeamformer H N₀ D w k s`. -/
theorem lmmse_streamMse_eq_iff {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ)
    (k : Fin K) {s : (_ : Finset (Fin K)) × ℕ} (hs : s ∈ D) :
    streamMse H N₀ D w u k s = streamMse H N₀ D w (lmmseRxBeamformer H N₀ D w) k s ↔
      u k s = lmmseRxBeamformer H N₀ D w k s := by
  rw [streamMse_def, streamMse_def, streamSinrDenom_eq_re_dotProduct,
    streamSinrDenom_eq_re_dotProduct,
    lmmseRxBeamformer_eq_interf_add_inv_mulVec H N₀ D w k hs]
  exact Matrix.mse_eq_lmmse_iff (streamInterfCov_posDef H hN₀ D w k s) (H k *ᵥ w s) (u k s)

/-- SINR optimality of the LMMSE receive filter over all nonzero receive filters `u k s ≠ 0`. -/
theorem lmmse_streamSinr_ge {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ)
    (k : Fin K) {s : (_ : Finset (Fin K)) × ℕ} (hs : s ∈ D)
    (ha : H k *ᵥ w s ≠ 0) (hu : u k s ≠ 0) :
    streamSinr H N₀ D w u k s ≤ streamSinr H N₀ D w (lmmseRxBeamformer H N₀ D w) k s := by
  rw [lmmse_streamSinr_eq H hN₀ D w k hs ha, streamSinr_def, streamSinrDenom_eq_re_dotProduct]
  exact Matrix.sinr_div_le_lmmse (streamInterfCov_posDef H hN₀ D w k s) (H k *ᵥ w s) hu

/-- Achievable multicast sum-rate `\sum_{q \in Q_T} \min_{k \in T} \log_2(1 + \gamma_{k,T}^q)`
for a nonempty user group `T`. -/
def groupRate {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (N₀ : ℝ) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ)
    (Q : Finset (Fin K) → Finset ℕ) (T : Finset (Fin K)) (hT : T.Nonempty) : ℝ :=
  ∑ q ∈ Q T, T.inf' hT fun k ↦ Real.logb 2 (1 + streamSinr H N₀ D w u k ⟨T, q⟩)

/-- Definitional unfolding of `groupRate`. -/
lemma groupRate_def {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (N₀ : ℝ) (D : Finset ((_ : Finset (Fin K)) × ℕ))
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ)
    (Q : Finset (Fin K) → Finset ℕ) (T : Finset (Fin K)) (hT : T.Nonempty) :
    groupRate H N₀ D w u Q T hT =
      ∑ q ∈ Q T, T.inf' hT fun k ↦ Real.logb 2 (1 + streamSinr H N₀ D w u k ⟨T, q⟩) := by
  unfold groupRate
  rfl

/-- Worst-case group rate `\min_{T \in \mathrm{groups}} \mathrm{groupRate}(T)` across all
nonempty scheduled groups. -/
def minGroupRate {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (N₀ : ℝ) (groups : Finset (Finset (Fin K))) (Q : Finset (Fin K) → Finset ℕ)
    (hgroups : groups.Nonempty) (hT : ∀ T ∈ groups, T.Nonempty)
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ) : ℝ :=
  groups.attach.inf' (Finset.attach_nonempty_iff.mpr hgroups) fun T ↦
    groupRate H N₀ (scheduledStreams groups Q) w u Q T.1 (hT T.1 T.2)

/-- Definitional unfolding of `minGroupRate`. -/
lemma minGroupRate_def {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (N₀ : ℝ) (groups : Finset (Finset (Fin K))) (Q : Finset (Fin K) → Finset ℕ)
    (hgroups : groups.Nonempty) (hT : ∀ T ∈ groups, T.Nonempty)
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ) :
    minGroupRate H N₀ groups Q hgroups hT w u =
      groups.attach.inf' (Finset.attach_nonempty_iff.mpr hgroups) fun T ↦
        groupRate H N₀ (scheduledStreams groups Q) w u Q T.1 (hT T.1 T.2) := by
  unfold minGroupRate
  rfl

/-- Upper bound `minGroupRate ≤ groupRate T` for every `T ∈ groups`. -/
lemma minGroupRate_le {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (N₀ : ℝ) (groups : Finset (Finset (Fin K))) (Q : Finset (Fin K) → Finset ℕ)
    (hgroups : groups.Nonempty) (hT : ∀ T ∈ groups, T.Nonempty)
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ)
    {T : Finset (Fin K)} (hmem : T ∈ groups) :
    minGroupRate H N₀ groups Q hgroups hT w u ≤
      groupRate H N₀ (scheduledStreams groups Q) w u Q T (hT T hmem) := by
  rw [minGroupRate_def]
  exact Finset.inf'_le
    (fun T' : {T' // T' ∈ groups} ↦
      groupRate H N₀ (scheduledStreams groups Q) w u Q T'.1 (hT T'.1 T'.2))
    (Finset.mem_attach groups ⟨T, hmem⟩)

/-- Lower bound characterization `c ≤ minGroupRate` when `c ≤ groupRate T` for all
`T ∈ groups`. -/
lemma le_minGroupRate {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    (N₀ : ℝ) (groups : Finset (Finset (Fin K))) (Q : Finset (Fin K) → Finset ℕ)
    (hgroups : groups.Nonempty) (hT : ∀ T ∈ groups, T.Nonempty)
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ) {c : ℝ}
    (hc : ∀ T (hmem : T ∈ groups),
      c ≤ groupRate H N₀ (scheduledStreams groups Q) w u Q T (hT T hmem)) :
    c ≤ minGroupRate H N₀ groups Q hgroups hT w u := by
  rw [minGroupRate_def]
  exact Finset.le_inf' (Finset.attach_nonempty_iff.mpr hgroups) _ fun T _ ↦ hc T.1 T.2

/-- Global optimality of LMMSE reception for the max-min group rate objective: for fixed transmit
beamformers `w` with nonzero scheduled user channels, LMMSE receivers maximize `minGroupRate`
among all nonzero receive filters. -/
theorem lmmse_minGroupRate_ge {K L G : ℕ} (H : Fin K → Matrix (Fin G) (Fin L) ℂ)
    {N₀ : ℝ} (hN₀ : 0 < N₀) (groups : Finset (Finset (Fin K)))
    (Q : Finset (Fin K) → Finset ℕ) (hgroups : groups.Nonempty)
    (hT : ∀ T ∈ groups, T.Nonempty)
    (w : ((_ : Finset (Fin K)) × ℕ) → Fin L → ℂ)
    (u : Fin K → ((_ : Finset (Fin K)) × ℕ) → Fin G → ℂ)
    (hw : ∀ T ∈ groups, ∀ q ∈ Q T, ∀ k ∈ T, H k *ᵥ w ⟨T, q⟩ ≠ 0)
    (hu : ∀ T ∈ groups, ∀ q ∈ Q T, ∀ k ∈ T, u k ⟨T, q⟩ ≠ 0) :
    minGroupRate H N₀ groups Q hgroups hT w u ≤
      minGroupRate H N₀ groups Q hgroups hT w
        (lmmseRxBeamformer H N₀ (scheduledStreams groups Q) w) := by
  set D := scheduledStreams groups Q
  set u_lmmse := lmmseRxBeamformer H N₀ D w
  refine le_minGroupRate H N₀ groups Q hgroups hT w u_lmmse fun T hmem ↦ ?_
  refine (minGroupRate_le H N₀ groups Q hgroups hT w u hmem).trans ?_
  rw [groupRate_def, groupRate_def]
  refine Finset.sum_le_sum fun q hq ↦ ?_
  refine Finset.le_inf' (hT T hmem) _ fun k hk ↦ ?_
  refine (Finset.inf'_le _ hk).trans ?_
  have hs : (⟨T, q⟩ : (_ : Finset (Fin K)) × ℕ) ∈ D :=
    mem_scheduledStreams_iff.mpr ⟨hmem, hq⟩
  have hsinr :
      streamSinr H N₀ D w u k ⟨T, q⟩ ≤ streamSinr H N₀ D w u_lmmse k ⟨T, q⟩ :=
    lmmse_streamSinr_ge H hN₀ D w u k hs (hw T hmem q hq k hk) (hu T hmem q hq k hk)
  have hpos1 : 0 < 1 + streamSinr H N₀ D w u k ⟨T, q⟩ := by
    linarith [streamSinr_nonneg H hN₀.le D w u k ⟨T, q⟩]
  rw [Real.logb, Real.logb]
  exact div_le_div_of_nonneg_right
    (Real.log_le_log hpos1 (by linarith)) (Real.log_pos (by norm_num)).le

end LmmseBeamforming

/-! ### 3. Concrete 3-User MIMO-CC LMMSE Non-Vacuity Witness -/

section LmmseWitness

open Finset

/-- Concrete full-rank `2 × 3` channel matrices for the 3-user MIMO-CC benchmark
(`K = 3, L = 3, G = 2`). -/
@[expose] def threeUserExmpChannels : Fin 3 → Matrix (Fin 2) (Fin 3) ℂ
  | ⟨0, _⟩ => Matrix.of ![![1, 0, 0], ![0, 1, 0]]
  | ⟨1, _⟩ => Matrix.of ![![1, 0, 0], ![0, 0, 1]]
  | ⟨2, _⟩ => Matrix.of ![![0, 1, 0], ![0, 0, 1]]

/-- All three 2-user multicast groups `{{0, 1}, {0, 2}, {1, 2}}` for the 3-user benchmark. -/
@[expose] def threeUserExmpAllGroups : Finset (Finset (Fin 3)) :=
  {{0, 1}, {0, 2}, {1, 2}}

/-- Single-substream index assignment `Q T = {0}` for the 3-user benchmark. -/
@[expose] def threeUserExmpSubstreams : Finset (Fin 3) → Finset ℕ :=
  fun _ ↦ {0}

/-- Orthonormal standard-basis transmit beamformers `e₀, e₁, e₂` assigned to the three 2-user
multicast groups `{0, 1}`, `{0, 2}`, and `{1, 2}` for the 3-user benchmark. -/
@[expose] def threeUserExmpTxBeamformers : ((_ : Finset (Fin 3)) × ℕ) → Fin 3 → ℂ := fun s ↦
  if s.1 = {0, 1} then ![1, 0, 0]
  else if s.1 = {0, 2} then ![0, 1, 0]
  else ![0, 0, 1]

/-- Exact LMMSE receive beamformers for the symmetric 3-user MIMO-CC benchmark (`N₀ = 2`). -/
@[expose] def threeUserExmpLmmseRx : Fin 3 → ((_ : Finset (Fin 3)) × ℕ) → Fin 2 → ℂ :=
  lmmseRxBeamformer threeUserExmpChannels 2
    (scheduledStreams threeUserExmpAllGroups threeUserExmpSubstreams)
    threeUserExmpTxBeamformers

private lemma exmp_T01_ne_T02 : ({0, 1} : Finset (Fin 3)) ≠ {0, 2} := by decide
private lemma exmp_T01_ne_T12 : ({0, 1} : Finset (Fin 3)) ≠ {1, 2} := by decide
private lemma exmp_T02_ne_T12 : ({0, 2} : Finset (Fin 3)) ≠ {1, 2} := by decide

private lemma exmp_s1_ne_s2 :
    (⟨{0, 1}, 0⟩ : (_ : Finset (Fin 3)) × ℕ) ≠ ⟨{0, 2}, 0⟩ :=
  fun h ↦ exmp_T01_ne_T02 (congrArg Sigma.fst h)

private lemma exmp_s1_ne_s3 :
    (⟨{0, 1}, 0⟩ : (_ : Finset (Fin 3)) × ℕ) ≠ ⟨{1, 2}, 0⟩ :=
  fun h ↦ exmp_T01_ne_T12 (congrArg Sigma.fst h)

private lemma exmp_s2_ne_s3 :
    (⟨{0, 2}, 0⟩ : (_ : Finset (Fin 3)) × ℕ) ≠ ⟨{1, 2}, 0⟩ :=
  fun h ↦ exmp_T02_ne_T12 (congrArg Sigma.fst h)

private lemma threeUserExmp_scheduledStreams_eq :
    scheduledStreams threeUserExmpAllGroups threeUserExmpSubstreams =
      {⟨{0, 1}, 0⟩, ⟨{0, 2}, 0⟩, ⟨{1, 2}, 0⟩} := by
  ext ⟨T, q⟩
  simp only [mem_scheduledStreams_iff, threeUserExmpAllGroups, threeUserExmpSubstreams,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, hq⟩
    · simp only [hq, Sigma.mk.inj_iff, heq_eq_eq, true_or]
    · simp only [hq, Sigma.mk.inj_iff, heq_eq_eq, or_true, true_or]
    · simp only [hq, Sigma.mk.inj_iff, heq_eq_eq, or_true]
  · rintro (h | h | h) <;> cases h <;> simp

private lemma threeUserExmp_erase_s1 :
    (scheduledStreams threeUserExmpAllGroups threeUserExmpSubstreams).erase ⟨{0, 1}, 0⟩ =
      {⟨{0, 2}, 0⟩, ⟨{1, 2}, 0⟩} := by
  rw [threeUserExmp_scheduledStreams_eq]
  exact Finset.erase_insert (by simp [exmp_T01_ne_T02, exmp_T01_ne_T12])

private lemma threeUserExmp_erase_s2 :
    (scheduledStreams threeUserExmpAllGroups threeUserExmpSubstreams).erase ⟨{0, 2}, 0⟩ =
      {⟨{0, 1}, 0⟩, ⟨{1, 2}, 0⟩} := by
  rw [threeUserExmp_scheduledStreams_eq, Finset.insert_comm]
  exact Finset.erase_insert (by simp [exmp_T01_ne_T02.symm, exmp_T02_ne_T12])

private lemma threeUserExmp_erase_s3 :
    (scheduledStreams threeUserExmpAllGroups threeUserExmpSubstreams).erase ⟨{1, 2}, 0⟩ =
      {⟨{0, 1}, 0⟩, ⟨{0, 2}, 0⟩} := by
  rw [threeUserExmp_scheduledStreams_eq]
  ext x
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hne, rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hne rfl)
  · rintro (rfl | rfl)
    · exact ⟨exmp_s1_ne_s3, Or.inl rfl⟩
    · exact ⟨exmp_s2_ne_s3, Or.inr (Or.inl rfl)⟩

private lemma threeUserExmp_w1 :
    threeUserExmpTxBeamformers ⟨{0, 1}, 0⟩ = ![1, 0, 0] := by
  simp [threeUserExmpTxBeamformers]

private lemma threeUserExmp_w2 :
    threeUserExmpTxBeamformers ⟨{0, 2}, 0⟩ = ![0, 1, 0] := by
  simp [threeUserExmpTxBeamformers, exmp_T01_ne_T02.symm]

private lemma threeUserExmp_w3 :
    threeUserExmpTxBeamformers ⟨{1, 2}, 0⟩ = ![0, 0, 1] := by
  simp [threeUserExmpTxBeamformers, exmp_T01_ne_T12.symm, exmp_T02_ne_T12.symm]

private lemma threeUserExmp_hw :
    ∀ T ∈ threeUserExmpAllGroups, ∀ q ∈ threeUserExmpSubstreams T, ∀ k ∈ T,
      threeUserExmpChannels k *ᵥ threeUserExmpTxBeamformers ⟨T, q⟩ ≠ 0 := by
  intro T hT q hq k hk
  simp only [threeUserExmpAllGroups, Finset.mem_insert, Finset.mem_singleton] at hT
  simp only [threeUserExmpSubstreams, Finset.mem_singleton] at hq
  subst hq
  rcases hT with rfl | rfl | rfl <;> fin_cases k <;> simp at hk <;>
    intro h0 <;> have hc := congrFun h0 0 <;> have hc1 := congrFun h0 1 <;>
    simp [threeUserExmpChannels, threeUserExmp_w1, threeUserExmp_w2, threeUserExmp_w3,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hc hc1

private lemma vecMulVec_mulVec_eq {G : ℕ} (u v : Fin G → ℂ) :
    Matrix.vecMulVec u (star u) *ᵥ v = (star u ⬝ᵥ v) • u := by
  ext a
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, mul_comm, mul_left_comm, Finset.mul_sum]

private lemma threeUserExmp_streamInterfCov_mulVec {k : Fin 3}
    {T : Finset (Fin 3)} (hT : T ∈ threeUserExmpAllGroups) (hk : k ∈ T) :
    streamInterfCov threeUserExmpChannels 2
        (scheduledStreams threeUserExmpAllGroups threeUserExmpSubstreams)
        threeUserExmpTxBeamformers k ⟨T, 0⟩ *ᵥ
        ((1 / 2 : ℂ) • (threeUserExmpChannels k *ᵥ threeUserExmpTxBeamformers ⟨T, 0⟩)) =
      threeUserExmpChannels k *ᵥ threeUserExmpTxBeamformers ⟨T, 0⟩ := by
  set D := scheduledStreams threeUserExmpAllGroups threeUserExmpSubstreams
  have hdot : ∀ s ∈ D.erase ⟨T, 0⟩,
      star (threeUserExmpChannels k *ᵥ threeUserExmpTxBeamformers s) ⬝ᵥ
        (threeUserExmpChannels k *ᵥ threeUserExmpTxBeamformers ⟨T, 0⟩) = 0 := by
    intro s hs
    simp only [threeUserExmpAllGroups, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl | rfl
    · rw [threeUserExmp_erase_s1] at hs
      fin_cases k <;> simp at hk <;>
        rcases Finset.mem_insert.mp hs with rfl | hs' <;>
        [skip; rw [Finset.mem_singleton] at hs'; skip; rw [Finset.mem_singleton] at hs'] <;>
        (try subst hs') <;>
        simp [threeUserExmpChannels, threeUserExmp_w1, threeUserExmp_w2, threeUserExmp_w3,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    · rw [threeUserExmp_erase_s2] at hs
      fin_cases k <;> simp at hk <;>
        rcases Finset.mem_insert.mp hs with rfl | hs' <;>
        [skip; rw [Finset.mem_singleton] at hs'; skip; rw [Finset.mem_singleton] at hs'] <;>
        (try subst hs') <;>
        simp [threeUserExmpChannels, threeUserExmp_w1, threeUserExmp_w2, threeUserExmp_w3,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
    · rw [threeUserExmp_erase_s3] at hs
      fin_cases k <;> simp at hk <;>
        rcases Finset.mem_insert.mp hs with rfl | hs' <;>
        [skip; rw [Finset.mem_singleton] at hs'; skip; rw [Finset.mem_singleton] at hs'] <;>
        (try subst hs') <;>
        simp [threeUserExmpChannels, threeUserExmp_w1, threeUserExmp_w2, threeUserExmp_w3,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
  set a := threeUserExmpChannels k *ᵥ threeUserExmpTxBeamformers ⟨T, 0⟩
  rw [streamInterfCov_def, Matrix.add_mulVec, Matrix.sum_mulVec]
  have hzero :
      ∑ s ∈ D.erase ⟨T, 0⟩,
          Matrix.vecMulVec (threeUserExmpChannels k *ᵥ threeUserExmpTxBeamformers s)
            (star (threeUserExmpChannels k *ᵥ threeUserExmpTxBeamformers s)) *ᵥ
          ((1 / 2 : ℂ) • a) = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [Matrix.mulVec_smul, vecMulVec_mulVec_eq, hdot s hs, zero_smul, smul_zero]
  rw [hzero, zero_add]
  ext i
  simp [Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma threeUserExmp_sinr_eq {k : Fin 3}
    {T : Finset (Fin 3)} (hT : T ∈ threeUserExmpAllGroups) (hk : k ∈ T) :
    streamSinr threeUserExmpChannels 2
        (scheduledStreams threeUserExmpAllGroups threeUserExmpSubstreams)
        threeUserExmpTxBeamformers threeUserExmpLmmseRx k ⟨T, 0⟩ = 1 / 2 := by
  set D := scheduledStreams threeUserExmpAllGroups threeUserExmpSubstreams
  have hs : (⟨T, 0⟩ : (_ : Finset (Fin 3)) × ℕ) ∈ D :=
    mem_scheduledStreams_iff.mpr ⟨hT, Finset.mem_singleton.mpr rfl⟩
  have ha := threeUserExmp_hw T hT 0 (Finset.mem_singleton.mpr rfl) k hk
  rw [threeUserExmpLmmseRx, lmmse_streamSinr_eq threeUserExmpChannels (by norm_num) D
    threeUserExmpTxBeamformers k hs ha]
  set B := streamInterfCov threeUserExmpChannels 2 D threeUserExmpTxBeamformers k ⟨T, 0⟩
  set a := threeUserExmpChannels k *ᵥ threeUserExmpTxBeamformers ⟨T, 0⟩
  have hdet : IsUnit B.det :=
    isUnit_iff_ne_zero.mpr
      (fun h ↦ (streamInterfCov_posDef threeUserExmpChannels (by norm_num : (0 : ℝ) < 2) D
        threeUserExmpTxBeamformers k ⟨T, 0⟩).re_det_pos_rclike.ne' (by simp [B, h]))
  have hinv : B⁻¹ *ᵥ a = (1 / 2 : ℂ) • a := by
    calc B⁻¹ *ᵥ a
        = B⁻¹ *ᵥ (B *ᵥ ((1 / 2 : ℂ) • a)) := by
            rw [threeUserExmp_streamInterfCov_mulVec hT hk]
      _ = (B⁻¹ * B) *ᵥ ((1 / 2 : ℂ) • a) := by rw [Matrix.mulVec_mulVec]
      _ = (1 / 2 : ℂ) • a := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [hinv, dotProduct_smul, smul_eq_mul]
  have hnorm : star a ⬝ᵥ a = (1 : ℂ) := by
    simp only [a, threeUserExmpAllGroups, Finset.mem_insert, Finset.mem_singleton] at hT ⊢
    rcases hT with rfl | rfl | rfl <;> fin_cases k <;> simp at hk <;>
      simp [threeUserExmpChannels, threeUserExmp_w1, threeUserExmp_w2, threeUserExmp_w3,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
  rw [hnorm]
  norm_num

/-- Non-vacuity witness for Appendix A (`lmmseRxBeamformer`,
`lmmse_streamMse_eq_inv_one_add_sinr`, `lmmse_minGroupRate_ge`): on
`CacheNetwork.threeUserExmpNetwork` (`K = 3, L = 3, G = 2`, `N₀ = 2`) with standard-basis
multicast transmit beamformers for `{{0, 1}, {0, 2}, {1, 2}}`, all scheduled channel vectors and
LMMSE receive filters are nonzero, `threeUserExmpLmmseRx` achieves symmetric SINR `1/2`, MMSE `2/3`,
and max-min group rate `log₂(3/2)`, and dominates every nonzero receive beamformer assignment. -/
theorem threeUserExmp_lmmse_witness :
    ∃ (hgroups : threeUserExmpAllGroups.Nonempty)
      (hT : ∀ T ∈ threeUserExmpAllGroups, T.Nonempty),
      (∀ T ∈ threeUserExmpAllGroups, ∀ q ∈ threeUserExmpSubstreams T, ∀ k ∈ T,
        threeUserExmpChannels k *ᵥ threeUserExmpTxBeamformers ⟨T, q⟩ ≠ 0) ∧
      (∀ T ∈ threeUserExmpAllGroups, ∀ q ∈ threeUserExmpSubstreams T, ∀ k ∈ T,
        threeUserExmpLmmseRx k ⟨T, q⟩ ≠ 0) ∧
      (∀ T ∈ threeUserExmpAllGroups, ∀ q ∈ threeUserExmpSubstreams T, ∀ k ∈ T,
        streamMse threeUserExmpChannels 2
          (scheduledStreams threeUserExmpAllGroups threeUserExmpSubstreams)
          threeUserExmpTxBeamformers threeUserExmpLmmseRx k ⟨T, q⟩ = 2 / 3) ∧
      minGroupRate threeUserExmpChannels 2 threeUserExmpAllGroups threeUserExmpSubstreams
          hgroups hT threeUserExmpTxBeamformers threeUserExmpLmmseRx = Real.logb 2 (3 / 2) ∧
      (∀ u : Fin 3 → ((_ : Finset (Fin 3)) × ℕ) → Fin 2 → ℂ,
        (∀ T ∈ threeUserExmpAllGroups, ∀ q ∈ threeUserExmpSubstreams T, ∀ k ∈ T,
          u k ⟨T, q⟩ ≠ 0) →
        minGroupRate threeUserExmpChannels 2 threeUserExmpAllGroups threeUserExmpSubstreams
            hgroups hT threeUserExmpTxBeamformers u ≤
          minGroupRate threeUserExmpChannels 2 threeUserExmpAllGroups threeUserExmpSubstreams
            hgroups hT threeUserExmpTxBeamformers threeUserExmpLmmseRx) := by
  have hgroups : threeUserExmpAllGroups.Nonempty := ⟨{0, 1}, by simp [threeUserExmpAllGroups]⟩
  have hT : ∀ T ∈ threeUserExmpAllGroups, T.Nonempty := by
    intro T hmem
    simp only [threeUserExmpAllGroups, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  refine ⟨hgroups, hT, threeUserExmp_hw, ?_, ?_, ?_, ?_⟩
  · intro T hmem q hq k hk
    exact lmmseRxBeamformer_ne_zero threeUserExmpChannels (by norm_num) _
      threeUserExmpTxBeamformers k ⟨T, q⟩ (threeUserExmp_hw T hmem q hq k hk)
  · intro T hmem q hq k hk
    simp only [threeUserExmpSubstreams, Finset.mem_singleton] at hq
    subst hq
    have hs : (⟨T, 0⟩ : (_ : Finset (Fin 3)) × ℕ) ∈
        scheduledStreams threeUserExmpAllGroups threeUserExmpSubstreams :=
      mem_scheduledStreams_iff.mpr ⟨hmem, Finset.mem_singleton.mpr rfl⟩
    rw [threeUserExmpLmmseRx,
      lmmse_streamMse_eq_inv_one_add_sinr threeUserExmpChannels (by norm_num : (0 : ℝ) < 2) _
        threeUserExmpTxBeamformers k hs
        (threeUserExmp_hw T hmem 0 (Finset.mem_singleton.mpr rfl) k hk),
      ← threeUserExmpLmmseRx, threeUserExmp_sinr_eq hmem hk]
    norm_num
  · rw [minGroupRate_def]
    refine le_antisymm ?_ ?_
    · refine (Finset.inf'_le _
          (Finset.mem_attach _ ⟨{0, 1}, by simp [threeUserExmpAllGroups]⟩)).trans ?_
      rw [groupRate_def, threeUserExmpSubstreams, Finset.sum_singleton]
      refine (Finset.inf'_le _ (by simp : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))).trans ?_
      rw [threeUserExmp_sinr_eq (by simp [threeUserExmpAllGroups]) (by simp)]
      norm_num
    · refine Finset.le_inf' (Finset.attach_nonempty_iff.mpr hgroups) _ fun T _ ↦ ?_
      rw [groupRate_def, threeUserExmpSubstreams, Finset.sum_singleton]
      refine Finset.le_inf' (hT T.1 T.2) _ fun k hk ↦ ?_
      rw [threeUserExmp_sinr_eq T.2 hk]
      norm_num
  · intro u hu
    exact lmmse_minGroupRate_ge threeUserExmpChannels (by norm_num) threeUserExmpAllGroups
      threeUserExmpSubstreams hgroups hT threeUserExmpTxBeamformers u threeUserExmp_hw hu

end LmmseWitness

end Papers.arxiv_2407_15743
