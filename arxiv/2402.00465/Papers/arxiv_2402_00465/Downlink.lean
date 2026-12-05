module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milad Abolpour, MohammadJavad Salehi, Soheil Mohajer, Seyed Pooya Shariatpanahi, and Antti Tölli,
"Coded Multi-User Information Retrieval with a Multi-Antenna Helper Node", arXiv:2402.00465 (v1),
https://arxiv.org/abs/2402.00465v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2402_00465/README.md. -/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2402_00465.Defs

/-!
# Downlink Delivery Step, Achievable NDT, and Concrete System Instantiations

This module formalizes the downlink (DL) delivery step (Section IV-C), Theorem 2 and its complete
proof (Appendix C), end-to-end multi-stage file recovery from uplink-generated BS codewords, and
concrete Vandermonde-channel instantiations of the illustrative examples in Section IV-A
(`K = 3, t = 1, L = 2`) and Appendix D (`K = 5, t = 2, L = 3`) for Abolpour, Salehi, Mohajer,
Shariatpanahi, and Tölli, *Coded Multi-User Information Retrieval with a Multi-Antenna Helper
Node* (`arXiv:2402.00465v1`), proved under standard Lean axioms.

## Main declarations

* Downlink broadcast signal and transmit-ZF observation reduction:
  `userActiveSubsets`, `userActiveSubsets_def`, `mem_userActiveSubsets`, `card_userActiveSubsets`,
  `dlBroadcastSignal`, `dlBroadcastSignal_def`, `dlBroadcastSignal_apply`,
  `dlReceivedSignal_dlBroadcastSignal`, `dlReceivedSignal_eq_sum_userActiveSubsets`.
* Circular-predecessor codeword decomposition and local-cache interference cancellation:
  `ulSubpacketTerm_cyclicPrev`, `ulNoisyCodeword_eq_cached_add_desired`,
  `mem_erase_cyclicPrev_of_card_ge_two`, `isCachedBy_dl_interference`,
  `dlCodewordInterference`, `dlCachedInterference`, `dlCleanedCodeword`,
  `dlCleanedSignal`, `dlCleanedVec`, `dlCleanedSignal_eq_sum_dlCleanedCodeword`.
* Square `N_T × N_T` linear combining system, Vandermonde invertibility, and nonzero gain:
  `activeSubsetEquiv`, `dlCombiningMatrix`, `dlCleanedVec_eq_mulVec`,
  `isUnit_det_dlCombiningMatrix_codebook`, `dlInvertedVec`, `dlInvertedVec_apply`,
  `dlEffectiveGain`, `dlEffectiveGain_ne_zero`, `ulCodewordNoise_zero`,
  `dlInvertedVec_div_gain_eq`, `dlInvertedVec_div_gain_noiseless`.
* Multi-stage subpacket accounting, total decoder, and Theorem 2:
  `card_stages_containing_user`, `subpacket_accounting_nat`, `subpacket_accounting_real`,
  `stageZFReceiveFamily`, `stageZFTransmitFamily`, `dlStageObs`, `reconstructUserSubpacket`,
  `reconstructUserSubpacket_of_mem`, `reconstructUserSubpacket_noisy`,
  `reconstructUserSubpacket_noiseless`, `reconstructUserFile_noiseless`,
  `dl_file_retrieval_and_ndt`.
* Concrete intended-domain instantiations:
  `dl_example_three_one_two`, `dl_example_five_two_three`.

## Source correspondence

* `main.tex` (`arXiv:2402.00465v1`):
  * Section IV-C (`\label{section: DL step}`, lines 478–526): `dlBroadcastSignal`,
    `dl_file_retrieval_and_ndt`.
  * Appendix C (`\label{proof: DL}`, `\label{eq: y k A}`–`\label{eq: f k Q j A}`, Eq. (31),
    lines 832–966): `userActiveSubsets`, `dlReceivedSignal_dlBroadcastSignal`,
    `dlReceivedSignal_eq_sum_userActiveSubsets`, `ulNoisyCodeword_eq_cached_add_desired`,
    `isCachedBy_dl_interference`, `dlCachedInterference`, `dlCleanedCodeword`, `dlCleanedSignal`,
    `dlCombiningMatrix`, `dlCleanedVec_eq_mulVec`, `dlInvertedVec_apply`,
    `dlEffectiveGain_ne_zero`, `subpacket_accounting_nat`, `subpacket_accounting_real`,
    `reconstructUserSubpacket`, `reconstructUserSubpacket_noiseless`,
    `reconstructUserFile_noiseless`.
* `ULDL_Example_MJ.tex` (`arXiv:2402.00465v1`, lines 78–126):
  `dl_example_three_one_two` (`K = 3, t = 1, L = 2` on `vandermondeChannel 3 2`).
* `ExampleAppendx.tex` (`arXiv:2402.00465v1`, lines 132–238):
  `dl_example_five_two_three` (`K = 5, t = 2, L = 3` on `vandermondeChannel 5 3`).

## Formalization Notes

See `README.md#formalization-notes` for the aggregated UL slot noise `ulCodewordNoise` carried
by `ulNoisyCodeword` when `U.min' hU ∉ Q`.
-/

public section

namespace Papers.arxiv_2402_00465

open scoped Matrix

/-! ### 1. Downlink broadcast signal and transmit-ZF observation reduction -/

section BroadcastAndZF

/-- Family `Q_k` of `(t + 1)`-subsets `Q ⊆ U` containing user `k`. -/
def userActiveSubsets {K : ℕ} (U : Finset (Fin K)) (t : ℕ) (k : Fin K) :
    Finset (Finset (Fin K)) :=
  (U.powersetCard (t + 1)).filter fun Q ↦ k ∈ Q

/-- Definitional expansion of `userActiveSubsets`. -/
theorem userActiveSubsets_def {K : ℕ} (U : Finset (Fin K)) (t : ℕ) (k : Fin K) :
    userActiveSubsets U t k = (U.powersetCard (t + 1)).filter fun Q ↦ k ∈ Q := by
  rfl

/-- Membership characterization for `userActiveSubsets`. -/
@[simp, grind =]
theorem mem_userActiveSubsets {K : ℕ} {U : Finset (Fin K)} {t : ℕ} {k : Fin K}
    {Q : Finset (Fin K)} :
    Q ∈ userActiveSubsets U t k ↔ Q ⊆ U ∧ Q.card = t + 1 ∧ k ∈ Q := by
  simp [userActiveSubsets_def, Finset.mem_powersetCard, and_assoc]

/-- Each active user `k ∈ U` in a stage `U` of size `t + L` belongs to `numTransPerStage t L`
codeword subsets `Q ∈ userActiveSubsets U t k`. -/
theorem card_userActiveSubsets {K t L : ℕ} {U : Finset (Fin K)} {k : Fin K}
    (hU : U.card = t + L) (hk : k ∈ U) :
    (userActiveSubsets U t k).card = numTransPerStage t L := by
  have hbij :
      (userActiveSubsets U t k).card = ((U.erase k).powersetCard t).card := by
    refine Finset.card_bij (fun Q _ ↦ Q.erase k) ?_ ?_ ?_
    · intro Q hQ
      rw [mem_userActiveSubsets] at hQ
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.erase_subset_erase k hQ.1,
        by rw [Finset.card_erase_of_mem hQ.2.2, hQ.2.1]; rfl⟩
    · intro Q₁ hQ₁ Q₂ hQ₂ hEq
      rw [mem_userActiveSubsets] at hQ₁ hQ₂
      rw [← Finset.insert_erase hQ₁.2.2, ← Finset.insert_erase hQ₂.2.2, hEq]
    · intro E hE
      rw [Finset.mem_powersetCard] at hE
      have hkE : k ∉ E := fun hmem ↦ (Finset.mem_erase.mp (hE.1 hmem)).1 rfl
      refine ⟨insert k E, ?_, Finset.erase_insert hkE⟩
      rw [mem_userActiveSubsets]
      refine ⟨Finset.insert_subset hk (hE.1.trans (Finset.erase_subset k U)),
        ?_, Finset.mem_insert_self k E⟩
      rw [Finset.card_insert_of_notMem hkE, hE.2]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hk, hU, numTransPerStage_def]

/-- Downlink BS broadcast vector in slot `j` of stage `U`, superposing precoded codewords
`((a Q j : ℂ) * fQ Q) • w Q` over all `(t + 1)`-subsets `Q ⊆ U`. -/
def dlBroadcastSignal {K L : ℕ} (U : Finset (Fin K)) (t : ℕ)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    (fQ : Finset (Fin K) → ℂ) (w : Finset (Fin K) → Fin L → ℂ)
    (j : Fin (numTransPerStage t L)) : Fin L → ℂ :=
  ∑ Q ∈ U.powersetCard (t + 1), ((a Q j : ℂ) * fQ Q) • w Q

/-- Definitional expansion of `dlBroadcastSignal`. -/
theorem dlBroadcastSignal_def {K L : ℕ} (U : Finset (Fin K)) (t : ℕ)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    (fQ : Finset (Fin K) → ℂ) (w : Finset (Fin K) → Fin L → ℂ)
    (j : Fin (numTransPerStage t L)) :
    dlBroadcastSignal U t a fQ w j =
      ∑ Q ∈ U.powersetCard (t + 1), ((a Q j : ℂ) * fQ Q) • w Q := by
  rfl

/-- Antenna-coordinate evaluation of `dlBroadcastSignal`. -/
@[simp, grind =]
theorem dlBroadcastSignal_apply {K L : ℕ} (U : Finset (Fin K)) (t : ℕ)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    (fQ : Finset (Fin K) → ℂ) (w : Finset (Fin K) → Fin L → ℂ)
    (j : Fin (numTransPerStage t L)) (m : Fin L) :
    dlBroadcastSignal U t a fQ w j m =
      ∑ Q ∈ U.powersetCard (t + 1), (a Q j : ℂ) * fQ Q * w Q m := by
  simp [dlBroadcastSignal_def, Finset.sum_apply, mul_assoc]

/-- Expansion of user `k`'s received downlink signal in transmission `j` of stage `U` prior to
zero-forcing simplification. -/
theorem dlReceivedSignal_dlBroadcastSignal {K L : ℕ} (h : Fin K → Fin L → ℂ)
    (U : Finset (Fin K)) (t : ℕ)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    (fQ : Finset (Fin K) → ℂ) (w : Finset (Fin K) → Fin L → ℂ)
    (k : Fin K) (nk : Fin (numTransPerStage t L) → ℂ)
    (j : Fin (numTransPerStage t L)) :
    dlReceivedSignal (h k) (dlBroadcastSignal U t a fQ w j) (nk j) =
      (∑ Q ∈ U.powersetCard (t + 1), (a Q j : ℂ) * (star (h k) ⬝ᵥ w Q) * fQ Q) + nk j := by
  rw [dlReceivedSignal_def, dlBroadcastSignal_def, dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul]
  ring

/-- Under transmit zero-forcing precoders `w Q`, active user `k ∈ U` only observes codewords
`Q ∈ userActiveSubsets U t k`. -/
theorem dlReceivedSignal_eq_sum_userActiveSubsets {K L : ℕ} (h : Fin K → Fin L → ℂ)
    (U : Finset (Fin K)) (t : ℕ)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    (fQ : Finset (Fin K) → ℂ) (w : Finset (Fin K) → Fin L → ℂ)
    {k : Fin K} (hkU : k ∈ U)
    (hw : ∀ Q ∈ U.powersetCard (t + 1), IsZFTransmitVec h U Q (w Q))
    (nk : Fin (numTransPerStage t L) → ℂ)
    (j : Fin (numTransPerStage t L)) :
    dlReceivedSignal (h k) (dlBroadcastSignal U t a fQ w j) (nk j) =
      (∑ Q ∈ userActiveSubsets U t k, (a Q j : ℂ) * (star (h k) ⬝ᵥ w Q) * fQ Q) + nk j := by
  rw [dlReceivedSignal_dlBroadcastSignal]
  congr 1
  symm
  refine Finset.sum_subset (by rw [userActiveSubsets_def]; exact Finset.filter_subset _ _) ?_
  intro Q hQ hnot
  have hkQ : k ∉ Q := fun hkQ ↦ hnot (by
    rw [userActiveSubsets_def, Finset.mem_filter]
    exact ⟨hQ, hkQ⟩)
  rw [(hw Q hQ).dotProduct_eq_zero hkU hkQ]
  ring

end BroadcastAndZF

/-! ### 2. Circular-predecessor decomposition and local-cache interference cancellation -/

section CacheCancellation

/-- Evaluating `ulSubpacketTerm` at the circular predecessor `cyclicPrev Q k` of `k ∈ Q` yields
user `k`'s desired encoded subpacket for packet `Q.erase k` in stage `U`. -/
theorem ulSubpacketTerm_cyclicPrev {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) {Q : Finset (Fin K)} {k : Fin K} (hkQ : k ∈ Q) :
    ulSubpacketTerm hL hKL enc U Q (cyclicPrev Q k) =
      enc k (Q.erase k) (qSchedule K t L hL hKL k (Q.erase k) U) := by
  rw [ulSubpacketTerm_def, cyclicNext_cyclicPrev hkQ]

/-- Decomposition of `ulNoisyCodeword` at `k ∈ Q` into interference over `Q.erase (cyclicPrev Q k)`
plus user `k`'s desired subpacket term at `cyclicPrev Q k` and BS codeword noise. -/
theorem ulNoisyCodeword_eq_cached_add_desired {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (v : Finset (Fin K) → Fin L → ℂ) (nBS : Finset (Fin K) → Fin L → ℂ)
    {Q : Finset (Fin K)} {k : Fin K} (hkQ : k ∈ Q) :
    ulNoisyCodeword hL hKL h enc U hU v nBS Q =
      (∑ l ∈ Q.erase (cyclicPrev Q k),
        codewordSign U hU Q * (v Q ⬝ᵥ h l) * ulSubpacketTerm hL hKL enc U Q l) +
      codewordSign U hU Q * (v Q ⬝ᵥ h (cyclicPrev Q k)) *
        enc k (Q.erase k) (qSchedule K t L hL hKL k (Q.erase k) U) +
      ulCodewordNoise U hU v nBS Q := by
  have hprev : cyclicPrev Q k ∈ Q := cyclicPrev_mem ⟨k, hkQ⟩
  rw [ulNoisyCodeword_def, ← Finset.sum_erase_add Q _ hprev,
    ulSubpacketTerm_cyclicPrev hL hKL enc U hkQ]

/-- When `2 ≤ Q.card` and `k ∈ Q`, `k` belongs to `Q.erase (cyclicPrev Q k)`. -/
theorem mem_erase_cyclicPrev_of_card_ge_two {α : Type*} [LinearOrder α] {Q : Finset α} {k : α}
    (hQ : 2 ≤ Q.card) (hkQ : k ∈ Q) :
    k ∈ Q.erase (cyclicPrev Q k) :=
  Finset.mem_erase.mpr ⟨(cyclicPrev_ne_self hQ).symm, hkQ⟩

/-- For `Q.card = t + 1`, `k ∈ Q`, and any `l ∈ Q.erase (cyclicPrev Q k)`, the packet
`Q.erase (cyclicNext Q l)` is cached locally by user `k`. -/
theorem isCachedBy_dl_interference {K t : ℕ} {Q : Finset (Fin K)} {k l : Fin K}
    (hQ : Q.card = t + 1) (hkQ : k ∈ Q) (hl : l ∈ Q.erase (cyclicPrev Q k)) :
    IsCachedBy t k (Q.erase (cyclicNext Q l)) := by
  have hl' := Finset.mem_erase.mp hl
  have hnext_ne : cyclicNext Q l ≠ k := fun hEq ↦
    hl'.1 (cyclicNext_injOn Q hl'.2 (cyclicPrev_mem ⟨k, hkQ⟩)
      (hEq.trans (cyclicNext_cyclicPrev hkQ).symm))
  rw [isCachedBy_iff]
  exact ⟨card_erase_cyclicNext hQ hl'.2, Finset.mem_erase.mpr ⟨hnext_ne.symm, hkQ⟩⟩

/-- User `k`'s locally-regenerated interference within codeword `Q` in stage `U`, computed solely
from a local cache view `cachek`. -/
noncomputable def dlCodewordInterference {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (cachek : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty) (v : Finset (Fin K) → Fin L → ℂ)
    (k : Fin K) (Q : Finset (Fin K)) : ℂ :=
  ∑ l ∈ Q.erase (cyclicPrev Q k),
    codewordSign U hU Q * (v Q ⬝ᵥ h l) * ulSubpacketTerm hL hKL cachek U Q l

/-- Definitional expansion of `dlCodewordInterference`. -/
theorem dlCodewordInterference_def {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (cachek : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty) (v : Finset (Fin K) → Fin L → ℂ)
    (k : Fin K) (Q : Finset (Fin K)) :
    dlCodewordInterference hL hKL h cachek U hU v k Q =
      ∑ l ∈ Q.erase (cyclicPrev Q k),
        codewordSign U hU Q * (v Q ⬝ᵥ h l) * ulSubpacketTerm hL hKL cachek U Q l := by
  rfl

/-- User `k`'s locally-regenerated total interference in transmission `j` of stage `U`, reading
only the local cache view `cachek`. -/
noncomputable def dlCachedInterference {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (cachek : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    (v w : Finset (Fin K) → Fin L → ℂ) (k : Fin K)
    (j : Fin (numTransPerStage t L)) : ℂ :=
  ∑ Q ∈ userActiveSubsets U t k,
    (a Q j : ℂ) * (star (h k) ⬝ᵥ w Q) * dlCodewordInterference hL hKL h cachek U hU v k Q

/-- Definitional expansion of `dlCachedInterference`. -/
theorem dlCachedInterference_def {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (cachek : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    (v w : Finset (Fin K) → Fin L → ℂ) (k : Fin K)
    (j : Fin (numTransPerStage t L)) :
    dlCachedInterference hL hKL h cachek U hU a v w k j =
      ∑ Q ∈ userActiveSubsets U t k,
        (a Q j : ℂ) * (star (h k) ⬝ᵥ w Q) *
          dlCodewordInterference hL hKL h cachek U hU v k Q := by
  rfl

/-- Cleaned codeword scalar `\hat{f}_Q` remaining for user `k` after cached-subpacket cancellation
on `Q`. -/
noncomputable def dlCleanedCodeword {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (v : Finset (Fin K) → Fin L → ℂ) (nBS : Finset (Fin K) → Fin L → ℂ)
    (k : Fin K) (Q : Finset (Fin K)) : ℂ :=
  codewordSign U hU Q * (v Q ⬝ᵥ h (cyclicPrev Q k)) *
    enc k (Q.erase k) (qSchedule K t L hL hKL k (Q.erase k) U) +
  ulCodewordNoise U hU v nBS Q

/-- Definitional expansion of `dlCleanedCodeword`. -/
theorem dlCleanedCodeword_def {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (v : Finset (Fin K) → Fin L → ℂ) (nBS : Finset (Fin K) → Fin L → ℂ)
    (k : Fin K) (Q : Finset (Fin K)) :
    dlCleanedCodeword hL hKL h enc U hU v nBS k Q =
      codewordSign U hU Q * (v Q ⬝ᵥ h (cyclicPrev Q k)) *
        enc k (Q.erase k) (qSchedule K t L hL hKL k (Q.erase k) U) +
      ulCodewordNoise U hU v nBS Q := by
  rfl

/-- Subtracting `dlCodewordInterference` evaluated solely on `userCacheView enc k` from
`ulNoisyCodeword` isolates `dlCleanedCodeword`. -/
theorem ulNoisyCodeword_sub_dlCodewordInterference {K t L : ℕ} (hL : 1 ≤ L)
    (hKL : t + L ≤ K) (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (v : Finset (Fin K) → Fin L → ℂ) (nBS : Finset (Fin K) → Fin L → ℂ)
    {Q : Finset (Fin K)} {k : Fin K} (hQ : Q.card = t + 1) (hkQ : k ∈ Q) :
    ulNoisyCodeword hL hKL h enc U hU v nBS Q -
        dlCodewordInterference hL hKL h (userCacheView enc k) U hU v k Q =
      dlCleanedCodeword hL hKL h enc U hU v nBS k Q := by
  have hsum :
      dlCodewordInterference hL hKL h (userCacheView enc k) U hU v k Q =
        ∑ l ∈ Q.erase (cyclicPrev Q k),
          codewordSign U hU Q * (v Q ⬝ᵥ h l) * ulSubpacketTerm hL hKL enc U Q l := by
    rw [dlCodewordInterference_def]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [ulSubpacketTerm_def, ulSubpacketTerm_def,
      userCacheView_of_isCachedBy enc (isCachedBy_dl_interference hQ hkQ hl)]
  rw [ulNoisyCodeword_eq_cached_add_desired hL hKL h enc U hU v nBS hkQ, hsum,
    dlCleanedCodeword_def]
  ring

/-- User `k`'s interference-cancelled observation `\hat{y}_k(j)` in slot `j` of stage `U`,
obtained by subtracting `dlCachedInterference` (computed from `cachek`) from `yk j`. -/
noncomputable def dlCleanedSignal {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (cachek : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    (v w : Finset (Fin K) → Fin L → ℂ) (k : Fin K)
    (yk : Fin (numTransPerStage t L) → ℂ)
    (j : Fin (numTransPerStage t L)) : ℂ :=
  yk j - dlCachedInterference hL hKL h cachek U hU a v w k j

/-- Definitional expansion of `dlCleanedSignal`. -/
theorem dlCleanedSignal_def {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (cachek : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    (v w : Finset (Fin K) → Fin L → ℂ) (k : Fin K)
    (yk : Fin (numTransPerStage t L) → ℂ)
    (j : Fin (numTransPerStage t L)) :
    dlCleanedSignal hL hKL h cachek U hU a v w k yk j =
      yk j - dlCachedInterference hL hKL h cachek U hU a v w k j := by
  rfl

/-- Vector `\hat{y}_k` of user `k`'s `numTransPerStage t L` cleaned downlink observations in
stage `U`. -/
noncomputable def dlCleanedVec {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (cachek : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    (v w : Finset (Fin K) → Fin L → ℂ) (k : Fin K)
    (yk : Fin (numTransPerStage t L) → ℂ) :
    Fin (numTransPerStage t L) → ℂ :=
  fun j ↦ dlCleanedSignal hL hKL h cachek U hU a v w k yk j

/-- Definitional expansion of `dlCleanedVec`. -/
theorem dlCleanedVec_def {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (cachek : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    (v w : Finset (Fin K) → Fin L → ℂ) (k : Fin K)
    (yk : Fin (numTransPerStage t L) → ℂ) :
    dlCleanedVec hL hKL h cachek U hU a v w k yk =
      fun j ↦ dlCleanedSignal hL hKL h cachek U hU a v w k yk j := by
  rfl

/-- Coordinatewise evaluation of `dlCleanedVec`. -/
@[simp, grind =]
theorem dlCleanedVec_apply {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (cachek : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    (v w : Finset (Fin K) → Fin L → ℂ) (k : Fin K)
    (yk : Fin (numTransPerStage t L) → ℂ)
    (j : Fin (numTransPerStage t L)) :
    dlCleanedVec hL hKL h cachek U hU a v w k yk j =
      dlCleanedSignal hL hKL h cachek U hU a v w k yk j := by
  rfl

/-- Subtracting locally-cached interference (using `userCacheView enc k` only) from user `k`'s
transmit-ZF downlink observation yields the cleaned superposition over `userActiveSubsets U t k`. -/
theorem dlCleanedSignal_eq_sum_dlCleanedCodeword {K t L : ℕ} (hL : 1 ≤ L)
    (hKL : t + L ≤ K) (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    (v w : Finset (Fin K) → Fin L → ℂ) {k : Fin K} (hkU : k ∈ U)
    (hw : ∀ Q ∈ U.powersetCard (t + 1), IsZFTransmitVec h U Q (w Q))
    (nBS : Finset (Fin K) → Fin L → ℂ) (nk : Fin (numTransPerStage t L) → ℂ)
    (j : Fin (numTransPerStage t L)) :
    dlCleanedSignal hL hKL h (userCacheView enc k) U hU a v w k
        (fun j' ↦ dlReceivedSignal (h k)
          (dlBroadcastSignal U t a (ulNoisyCodeword hL hKL h enc U hU v nBS) w j') (nk j')) j =
      (∑ Q ∈ userActiveSubsets U t k,
        (a Q j : ℂ) * (star (h k) ⬝ᵥ w Q) *
          dlCleanedCodeword hL hKL h enc U hU v nBS k Q) + nk j := by
  rw [dlCleanedSignal_def,
    dlReceivedSignal_eq_sum_userActiveSubsets h U t a _ w hkU hw nk j,
    dlCachedInterference_def, add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun Q hQ ↦ ?_
  have hQ' := mem_userActiveSubsets.mp hQ
  rw [← mul_sub, ulNoisyCodeword_sub_dlCodewordInterference hL hKL h enc U hU v nBS hQ'.2.1
    hQ'.2.2]

end CacheCancellation

/-! ### 3. Square `N_T × N_T` linear system, Vandermonde inversion, and effective gain -/

section LinearSystem

/-- Equivalence indexing `userActiveSubsets U t k` by `Fin (numTransPerStage t L)` when
`U.card = t + L` and `k ∈ U`. -/
noncomputable def activeSubsetEquiv {K t L : ℕ} (U : Finset (Fin K)) (hUcard : U.card = t + L)
    {k : Fin K} (hkU : k ∈ U) :
    Fin (numTransPerStage t L) ≃ userActiveSubsets U t k :=
  (Fintype.equivFinOfCardEq
    ((Fintype.card_coe (userActiveSubsets U t k)).trans (card_userActiveSubsets hUcard hkU))).symm

/-- Square `N_T × N_T` complex combining matrix `A_{Q_k}` at user `k ∈ U` with `(j, i)`-entry
`(a (activeSubsetEquiv U hUcard hkU i).1 j : ℂ)`. -/
noncomputable def dlCombiningMatrix {K t L : ℕ} (U : Finset (Fin K)) (hUcard : U.card = t + L)
    {k : Fin K} (hkU : k ∈ U)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ) :
    Matrix (Fin (numTransPerStage t L)) (Fin (numTransPerStage t L)) ℂ :=
  Matrix.of fun j i ↦ (a (activeSubsetEquiv U hUcard hkU i).1 j : ℂ)

/-- Definitional expansion of `dlCombiningMatrix`. -/
theorem dlCombiningMatrix_def {K t L : ℕ} (U : Finset (Fin K)) (hUcard : U.card = t + L)
    {k : Fin K} (hkU : k ∈ U)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ) :
    dlCombiningMatrix U hUcard hkU a =
      Matrix.of fun j i ↦ (a (activeSubsetEquiv U hUcard hkU i).1 j : ℂ) := by
  rfl

/-- Entrywise evaluation of `dlCombiningMatrix`. -/
@[simp, grind =]
theorem dlCombiningMatrix_apply {K t L : ℕ} (U : Finset (Fin K)) (hUcard : U.card = t + L)
    {k : Fin K} (hkU : k ∈ U)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    (j i : Fin (numTransPerStage t L)) :
    dlCombiningMatrix U hUcard hkU a j i =
      (a (activeSubsetEquiv U hUcard hkU i).1 j : ℂ) := by
  simp [dlCombiningMatrix_def]

/-- Matrix-vector linear system representation of user `k`'s cleaned downlink observations across
all `numTransPerStage t L` transmissions of stage `U`. -/
theorem dlCleanedVec_eq_mulVec {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty) (hUcard : U.card = t + L)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    (v w : Finset (Fin K) → Fin L → ℂ) {k : Fin K} (hkU : k ∈ U)
    (hw : ∀ Q ∈ U.powersetCard (t + 1), IsZFTransmitVec h U Q (w Q))
    (nBS : Finset (Fin K) → Fin L → ℂ) (nk : Fin (numTransPerStage t L) → ℂ) :
    dlCleanedVec hL hKL h (userCacheView enc k) U hU a v w k
        (fun j ↦ dlReceivedSignal (h k)
          (dlBroadcastSignal U t a (ulNoisyCodeword hL hKL h enc U hU v nBS) w j) (nk j)) =
      dlCombiningMatrix U hUcard hkU a *ᵥ
        (fun i ↦
          let Q := (activeSubsetEquiv U hUcard hkU i).1
          (star (h k) ⬝ᵥ w Q) * dlCleanedCodeword hL hKL h enc U hU v nBS k Q) + nk := by
  ext j
  rw [dlCleanedVec_apply,
    dlCleanedSignal_eq_sum_dlCleanedCodeword hL hKL h enc U hU a v w hkU hw nBS nk j,
    Pi.add_apply, Matrix.mulVec, dotProduct]
  congr 1
  have hsum :
      (∑ i : Fin (numTransPerStage t L),
        dlCombiningMatrix U hUcard hkU a j i *
          ((star (h k) ⬝ᵥ w (activeSubsetEquiv U hUcard hkU i).1) *
            dlCleanedCodeword hL hKL h enc U hU v nBS k (activeSubsetEquiv U hUcard hkU i).1)) =
      ∑ q : userActiveSubsets U t k,
        (a q.1 j : ℂ) * ((star (h k) ⬝ᵥ w q.1) *
          dlCleanedCodeword hL hKL h enc U hU v nBS k q.1) := by
    simp only [dlCombiningMatrix_apply]
    exact Equiv.sum_comp (activeSubsetEquiv U hUcard hkU)
      (fun q : userActiveSubsets U t k ↦
        (a q.1 j : ℂ) * ((star (h k) ⬝ᵥ w q.1) *
          dlCleanedCodeword hL hKL h enc U hU v nBS k q.1))
  rw [hsum, ← Finset.sum_coe_sort (userActiveSubsets U t k)]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  ring

/-- When `a = dlCombiningCodebook (numTransPerStage t L)`, the combining matrix
`dlCombiningMatrix U hUcard hkU a` has unit determinant for every active user `k ∈ U`. -/
theorem isUnit_det_dlCombiningMatrix_codebook {K t L : ℕ} (U : Finset (Fin K))
    (hUcard : U.card = t + L) {k : Fin K} (hkU : k ∈ U) :
    IsUnit (dlCombiningMatrix U hUcard hkU
      (dlCombiningCodebook (numTransPerStage t L))).det := by
  rw [dlCombiningMatrix_def]
  exact isUnit_det_dlCombiningCodebook_complex
    (Subtype.val_injective.comp (activeSubsetEquiv U hUcard hkU).injective)

/-- Inverted observation vector `\tilde{y}_k = A_{Q_k}⁻¹ *ᵥ \hat{y}_k` computed locally by user
`k` in stage `U`. -/
noncomputable def dlInvertedVec {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (cachek : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty) (hUcard : U.card = t + L)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    (v w : Finset (Fin K) → Fin L → ℂ) {k : Fin K} (hkU : k ∈ U)
    (yk : Fin (numTransPerStage t L) → ℂ) :
    Fin (numTransPerStage t L) → ℂ :=
  (dlCombiningMatrix U hUcard hkU a)⁻¹ *ᵥ dlCleanedVec hL hKL h cachek U hU a v w k yk

/-- Definitional expansion of `dlInvertedVec`. -/
theorem dlInvertedVec_def {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (cachek : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty) (hUcard : U.card = t + L)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    (v w : Finset (Fin K) → Fin L → ℂ) {k : Fin K} (hkU : k ∈ U)
    (yk : Fin (numTransPerStage t L) → ℂ) :
    dlInvertedVec hL hKL h cachek U hU hUcard a v w hkU yk =
      (dlCombiningMatrix U hUcard hkU a)⁻¹ *ᵥ dlCleanedVec hL hKL h cachek U hU a v w k yk := by
  rfl

/-- Effective scalar gain `(star (h k) ⬝ᵥ w Q) * codewordSign U hU Q * (v Q ⬝ᵥ h (cyclicPrev Q k))`
multiplying user `k`'s desired subpacket in codeword `Q` during stage `U`. -/
def dlEffectiveGain {K L : ℕ} (h : Fin K → Fin L → ℂ) (U : Finset (Fin K))
    (hU : U.Nonempty) (v w : Finset (Fin K) → Fin L → ℂ)
    (k : Fin K) (Q : Finset (Fin K)) : ℂ :=
  (star (h k) ⬝ᵥ w Q) * codewordSign U hU Q * (v Q ⬝ᵥ h (cyclicPrev Q k))

/-- Definitional expansion of `dlEffectiveGain`. -/
theorem dlEffectiveGain_def {K L : ℕ} (h : Fin K → Fin L → ℂ) (U : Finset (Fin K))
    (hU : U.Nonempty) (v w : Finset (Fin K) → Fin L → ℂ)
    (k : Fin K) (Q : Finset (Fin K)) :
    dlEffectiveGain h U hU v w k Q =
      (star (h k) ⬝ᵥ w Q) * codewordSign U hU Q * (v Q ⬝ᵥ h (cyclicPrev Q k)) := by
  rfl

/-- For any invertible combining matrix `dlCombiningMatrix U hUcard hkU a`, coordinate `i` of
`dlInvertedVec` isolates user `k`'s desired subpacket for `Q = (activeSubsetEquiv U hUcard hkU i).1`
plus explicit uplink and downlink post-processing noise. -/
theorem dlInvertedVec_apply {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty) (hUcard : U.card = t + L)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    {k : Fin K} (hkU : k ∈ U)
    (ha : IsUnit (dlCombiningMatrix U hUcard hkU a).det)
    (v w : Finset (Fin K) → Fin L → ℂ)
    (hw : ∀ Q ∈ U.powersetCard (t + 1), IsZFTransmitVec h U Q (w Q))
    (nBS : Finset (Fin K) → Fin L → ℂ) (nk : Fin (numTransPerStage t L) → ℂ)
    (i : Fin (numTransPerStage t L)) :
    let Q := (activeSubsetEquiv U hUcard hkU i).1
    dlInvertedVec hL hKL h (userCacheView enc k) U hU hUcard a v w hkU
        (fun j ↦ dlReceivedSignal (h k)
          (dlBroadcastSignal U t a (ulNoisyCodeword hL hKL h enc U hU v nBS) w j) (nk j)) i =
      (star (h k) ⬝ᵥ w Q) * codewordSign U hU Q * (v Q ⬝ᵥ h (cyclicPrev Q k)) *
          enc k (Q.erase k) (qSchedule K t L hL hKL k (Q.erase k) U) +
        (star (h k) ⬝ᵥ w Q) * ulCodewordNoise U hU v nBS Q +
        ((dlCombiningMatrix U hUcard hkU a)⁻¹ *ᵥ nk) i := by
  intro Q
  rw [dlInvertedVec_def,
    dlCleanedVec_eq_mulVec hL hKL h enc U hU hUcard a v w hkU hw nBS nk,
    Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul (dlCombiningMatrix U hUcard hkU a) ha, Matrix.one_mulVec,
    Pi.add_apply]
  dsimp only
  rw [dlCleanedCodeword_def]
  ring

/-- Under receive ZF vector `v Q` and transmit ZF precoder `w Q`, the effective scalar gain
`dlEffectiveGain h U hU v w k Q` is nonzero whenever `k ∈ Q`. -/
theorem dlEffectiveGain_ne_zero {K L : ℕ} {h : Fin K → Fin L → ℂ} {U : Finset (Fin K)}
    (hU : U.Nonempty) {v w : Finset (Fin K) → Fin L → ℂ} {k : Fin K} {Q : Finset (Fin K)}
    (hkQ : k ∈ Q) (hv : IsZFReceiveVec h U Q (v Q)) (hw : IsZFTransmitVec h U Q (w Q)) :
    dlEffectiveGain h U hU v w k Q ≠ 0 := by
  rw [dlEffectiveGain_def]
  exact mul_ne_zero
    (mul_ne_zero (hw.dotProduct_ne_zero hkQ) (codewordSign_ne_zero U hU Q))
    (hv.dotProduct_ne_zero (cyclicPrev_mem ⟨k, hkQ⟩))

/-- `ulCodewordNoise` vanishes identically when BS antenna noise `nBS` is zero. -/
@[simp]
theorem ulCodewordNoise_zero {K L : ℕ} (U : Finset (Fin K)) (hU : U.Nonempty)
    (v : Finset (Fin K) → Fin L → ℂ) (Q : Finset (Fin K)) :
    ulCodewordNoise U hU v 0 Q = 0 := by
  rw [ulCodewordNoise_def]
  split_ifs <;> simp

/-- Dividing `dlInvertedVec` coordinate `i` by `dlEffectiveGain` recovers the exact desired
subpacket symbol plus normalized post-processing noise. -/
theorem dlInvertedVec_div_gain_eq {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty) (hUcard : U.card = t + L)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    {k : Fin K} (hkU : k ∈ U)
    (ha : IsUnit (dlCombiningMatrix U hUcard hkU a).det)
    (v w : Finset (Fin K) → Fin L → ℂ)
    (hv : ∀ Q ∈ U.powersetCard (t + 1), IsZFReceiveVec h U Q (v Q))
    (hw : ∀ Q ∈ U.powersetCard (t + 1), IsZFTransmitVec h U Q (w Q))
    (nBS : Finset (Fin K) → Fin L → ℂ) (nk : Fin (numTransPerStage t L) → ℂ)
    (i : Fin (numTransPerStage t L)) :
    let Q := (activeSubsetEquiv U hUcard hkU i).1
    let g := dlEffectiveGain h U hU v w k Q
    dlInvertedVec hL hKL h (userCacheView enc k) U hU hUcard a v w hkU
        (fun j ↦ dlReceivedSignal (h k)
          (dlBroadcastSignal U t a (ulNoisyCodeword hL hKL h enc U hU v nBS) w j) (nk j)) i / g =
      enc k (Q.erase k) (qSchedule K t L hL hKL k (Q.erase k) U) +
        ((star (h k) ⬝ᵥ w Q) * ulCodewordNoise U hU v nBS Q +
          ((dlCombiningMatrix U hUcard hkU a)⁻¹ *ᵥ nk) i) / g := by
  intro Q g
  have hQmem := (activeSubsetEquiv U hUcard hkU i).2
  have hQ := mem_userActiveSubsets.mp hQmem
  have hQpow : Q ∈ U.powersetCard (t + 1) := Finset.mem_powersetCard.mpr ⟨hQ.1, hQ.2.1⟩
  have hg : g ≠ 0 := dlEffectiveGain_ne_zero hU hQ.2.2 (hv Q hQpow) (hw Q hQpow)
  rw [dlInvertedVec_apply hL hKL h enc U hU hUcard a hkU ha v w hw nBS nk i]
  change (g * enc k (Q.erase k) (qSchedule K t L hL hKL k (Q.erase k) U) +
      (star (h k) ⬝ᵥ w Q) * ulCodewordNoise U hU v nBS Q +
      ((dlCombiningMatrix U hUcard hkU a)⁻¹ *ᵥ nk) i) / g = _
  rw [add_assoc, add_div, mul_div_cancel_left₀ _ hg]

/-- In the noiseless regime (`nBS = 0`, `nk = 0`), dividing `dlInvertedVec` coordinate `i` by
`dlEffectiveGain` recovers `enc k (Q.erase k) (qSchedule K t L hL hKL k (Q.erase k) U)`
identically. -/
theorem dlInvertedVec_div_gain_noiseless {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty) (hUcard : U.card = t + L)
    (a : Finset (Fin K) → Fin (numTransPerStage t L) → ℝ)
    {k : Fin K} (hkU : k ∈ U)
    (ha : IsUnit (dlCombiningMatrix U hUcard hkU a).det)
    (v w : Finset (Fin K) → Fin L → ℂ)
    (hv : ∀ Q ∈ U.powersetCard (t + 1), IsZFReceiveVec h U Q (v Q))
    (hw : ∀ Q ∈ U.powersetCard (t + 1), IsZFTransmitVec h U Q (w Q))
    (i : Fin (numTransPerStage t L)) :
    let Q := (activeSubsetEquiv U hUcard hkU i).1
    dlInvertedVec hL hKL h (userCacheView enc k) U hU hUcard a v w hkU
        (fun j ↦ dlReceivedSignal (h k)
          (dlBroadcastSignal U t a (ulNoisyCodeword hL hKL h enc U hU v 0) w j) 0) i /
        dlEffectiveGain h U hU v w k Q =
      enc k (Q.erase k) (qSchedule K t L hL hKL k (Q.erase k) U) := by
  intro Q
  have hdiv := dlInvertedVec_div_gain_eq hL hKL h enc U hU hUcard a hkU ha v w hv hw 0 0 i
  dsimp only at hdiv
  refine hdiv.trans ?_
  have h0 : (dlCombiningMatrix U hUcard hkU a)⁻¹ *ᵥ (0 : Fin (numTransPerStage t L) → ℂ) = 0 :=
    Matrix.mulVec_zero _
  rw [ulCodewordNoise_zero, mul_zero, zero_add, h0, Pi.zero_apply, zero_div, add_zero]

end LinearSystem

/-! ### 4. Multi-stage subpacket accounting, genuine total decoder, and Theorem 2 -/

section MultiStageAndTheorem2

/-- Each user `k : Fin K` is served in `(K - 1).choose (t + L - 1)` stages of `allStages K t L`
when `1 ≤ L`. -/
theorem card_stages_containing_user {K t L : ℕ} (hL : 1 ≤ L) (k : Fin K) :
    ((allStages K t L).filter fun U ↦ k ∈ U).card = (K - 1).choose (t + L - 1) := by
  have heq : allStages K t L = packetSubsets K (t + L) := by
    rw [allStages_def, packetSubsets_def]
  rw [heq]
  exact card_packets_containing_user (by omega) k

/-- Natural-number subpacket accounting identity across downlink delivery and local cache
placement: `N_T * (K - 1).choose (t + L - 1) + (K - 1).choose (t - 1) * numSubpacketsPerPacket =
subpacketsPerFile`. -/
theorem subpacket_accounting_nat {K t L : ℕ} (ht : 1 ≤ t) (hL : 1 ≤ L) (hKL : t + L ≤ K) :
    numTransPerStage t L * (K - 1).choose (t + L - 1) +
        (K - 1).choose (t - 1) * numSubpacketsPerPacket K t L =
      subpacketsPerFile K t L := by
  rw [numTransPerStage_def, subpacketsPerFile_def]
  exact choose_subpacket_mul_stages ht hL hKL

/-- Real-valued subpacket accounting identity in terms of `cachingFraction K t`:
`N_T * (K - 1).choose (t + L - 1) + γ * K.choose t * (K - t - 1).choose (L - 1) =
subpacketsPerFile`. -/
theorem subpacket_accounting_real {K t L : ℕ} (ht : 1 ≤ t) (hL : 1 ≤ L) (hKL : t + L ≤ K) :
    (numTransPerStage t L : ℝ) * ((K - 1).choose (t + L - 1) : ℝ) +
        cachingFraction K t * (K.choose t : ℝ) * (numSubpacketsPerPacket K t L : ℝ) =
      (subpacketsPerFile K t L : ℝ) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (K : ℝ) * ((K - 1).choose (t - 1) : ℝ) = (t : ℝ) * (K.choose t : ℝ) := by
    exact_mod_cast mul_choose_sub_eq ht (by omega)
  have hcache : cachingFraction K t * (K.choose t : ℝ) = ((K - 1).choose (t - 1) : ℝ) := by
    rw [cachingFraction_def, div_mul_eq_mul_div, ← hmul, mul_div_cancel_left₀ _ hK0]
  rw [hcache]
  exact_mod_cast subpacket_accounting_nat ht hL hKL

/-- Totalized receive zero-forcing vector family for stage `U` under general position of `h`. -/
noncomputable def stageZFReceiveFamily {K : ℕ} (t : ℕ) {L : ℕ} {h : Fin K → Fin L → ℂ}
    (hGP : TauCeti.InGeneralPosition h) (U : Finset (Fin K)) :
    Finset (Fin K) → Fin L → ℂ := by
  classical
  exact fun Q ↦
    if hQ : Q ⊆ U ∧ U.card = t + L ∧ Q.card = t + 1 then
      zfReceiveVec hGP U Q hQ.1 hQ.2.1 hQ.2.2
    else 0

/-- Every `Q ∈ U.powersetCard (t + 1)` in a stage `U` of size `t + L` receives a valid receive ZF
vector from `stageZFReceiveFamily`. -/
theorem stageZFReceiveFamily_spec {K t L : ℕ} {h : Fin K → Fin L → ℂ}
    (hGP : TauCeti.InGeneralPosition h) {U : Finset (Fin K)} (hUcard : U.card = t + L)
    {Q : Finset (Fin K)} (hQ : Q ∈ U.powersetCard (t + 1)) :
    IsZFReceiveVec h U Q (stageZFReceiveFamily t hGP U Q) := by
  classical
  have hQ' := Finset.mem_powersetCard.mp hQ
  have hcond : Q ⊆ U ∧ U.card = t + L ∧ Q.card = t + 1 := ⟨hQ'.1, hUcard, hQ'.2⟩
  rw [stageZFReceiveFamily, dite_eq_left hcond]
  exact zfReceiveVec_spec hGP U Q hcond.1 hcond.2.1 hcond.2.2

/-- Totalized transmit zero-forcing precoder family for stage `U` under general position of `h`. -/
noncomputable def stageZFTransmitFamily {K : ℕ} (t : ℕ) {L : ℕ} {h : Fin K → Fin L → ℂ}
    (hGP : TauCeti.InGeneralPosition h) (U : Finset (Fin K)) :
    Finset (Fin K) → Fin L → ℂ := by
  classical
  exact fun Q ↦
    if hQ : Q ⊆ U ∧ U.card = t + L ∧ Q.card = t + 1 then
      zfTransmitVec hGP U Q hQ.1 hQ.2.1 hQ.2.2
    else 0

/-- Every `Q ∈ U.powersetCard (t + 1)` in a stage `U` of size `t + L` receives a valid transmit ZF
precoder from `stageZFTransmitFamily`. -/
theorem stageZFTransmitFamily_spec {K t L : ℕ} {h : Fin K → Fin L → ℂ}
    (hGP : TauCeti.InGeneralPosition h) {U : Finset (Fin K)} (hUcard : U.card = t + L)
    {Q : Finset (Fin K)} (hQ : Q ∈ U.powersetCard (t + 1)) :
    IsZFTransmitVec h U Q (stageZFTransmitFamily t hGP U Q) := by
  classical
  have hQ' := Finset.mem_powersetCard.mp hQ
  have hcond : Q ⊆ U ∧ U.card = t + L ∧ Q.card = t + 1 := ⟨hQ'.1, hUcard, hQ'.2⟩
  rw [stageZFTransmitFamily, dite_eq_left hcond]
  exact zfTransmitVec_spec hGP U Q hcond.1 hcond.2.1 hcond.2.2

/-- End-to-end downlink received vector at user `k` during stage `U`, driven by the BS noisy
codewords `ulNoisyCodeword` under `stageZFReceiveFamily`, `stageZFTransmitFamily`, and
`dlCombiningCodebook`. -/
noncomputable def dlStageObs {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {h : Fin K → Fin L → ℂ} (hGP : TauCeti.InGeneralPosition h)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (nBS : Finset (Fin K) → Finset (Fin K) → Fin L → ℂ)
    (nk : Finset (Fin K) → Fin K → Fin (numTransPerStage t L) → ℂ)
    (U : Finset (Fin K)) (k : Fin K) : Fin (numTransPerStage t L) → ℂ :=
  if hU : U.Nonempty then
    fun j ↦
      dlReceivedSignal (h k)
        (dlBroadcastSignal U t (dlCombiningCodebook (numTransPerStage t L))
          (ulNoisyCodeword hL hKL h enc U hU (stageZFReceiveFamily t hGP U) (nBS U))
          (stageZFTransmitFamily t hGP U) j)
        (nk U k j)
  else 0

/-- Evaluation of `dlStageObs` on a nonempty stage `U`. -/
theorem dlStageObs_of_nonempty {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {h : Fin K → Fin L → ℂ} (hGP : TauCeti.InGeneralPosition h)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (nBS : Finset (Fin K) → Finset (Fin K) → Fin L → ℂ)
    (nk : Finset (Fin K) → Fin K → Fin (numTransPerStage t L) → ℂ)
    {U : Finset (Fin K)} (hU : U.Nonempty) (k : Fin K) :
    dlStageObs hL hKL hGP enc nBS nk U k =
      fun j ↦
        dlReceivedSignal (h k)
          (dlBroadcastSignal U t (dlCombiningCodebook (numTransPerStage t L))
            (ulNoisyCodeword hL hKL h enc U hU (stageZFReceiveFamily t hGP U) (nBS U))
            (stageZFTransmitFamily t hGP U) j)
          (nk U k j) := by
  rw [dlStageObs, dite_eq_left hU]

/-- Total per-user subpacket decoder reading solely user `k`'s local cache `cachek` (when `k ∈ P`)
and user `k`'s downlink observations `obs U` in the scheduled stage
`U = ((qScheduleEquiv K t L hL k P hkP hP).symm q).1` (when `k ∉ P`). -/
noncomputable def reconstructUserSubpacket {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {h : Fin K → Fin L → ℂ} (hGP : TauCeti.InGeneralPosition h)
    (cachek : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (obs : Finset (Fin K) → Fin (numTransPerStage t L) → ℂ)
    (k : Fin K) (P : Finset (Fin K)) (q : Fin (numSubpacketsPerPacket K t L)) : ℂ :=
  if hP : P.card = t then
    if hkP : k ∈ P then
      cachek k P q
    else
      let Usub := (qScheduleEquiv K t L hL k P hkP hP).symm q
      let U := Usub.1
      let hkU : k ∈ U := Usub.2.2 (Finset.mem_insert_self k P)
      let hU : U.Nonempty := ⟨k, hkU⟩
      let Q := insert k P
      let hQmem : Q ∈ userActiveSubsets U t k := mem_userActiveSubsets.mpr
        ⟨Usub.2.2, by rw [Finset.card_insert_of_notMem hkP, hP], Finset.mem_insert_self k P⟩
      let i := (activeSubsetEquiv U Usub.2.1 hkU).symm ⟨Q, hQmem⟩
      dlInvertedVec hL hKL h cachek U hU Usub.2.1
          (dlCombiningCodebook (numTransPerStage t L))
          (stageZFReceiveFamily t hGP U) (stageZFTransmitFamily t hGP U) hkU (obs U) i /
        dlEffectiveGain h U hU (stageZFReceiveFamily t hGP U) (stageZFTransmitFamily t hGP U) k Q
  else 0

/-- For cached packets (`P.card = t` and `k ∈ P`), `reconstructUserSubpacket` retrieves `enc k P q`
directly from `userCacheView enc k` under arbitrary noise. -/
theorem reconstructUserSubpacket_of_mem {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {h : Fin K → Fin L → ℂ} (hGP : TauCeti.InGeneralPosition h)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (obs : Finset (Fin K) → Fin (numTransPerStage t L) → ℂ)
    {k : Fin K} {P : Finset (Fin K)} (hP : P.card = t) (hkP : k ∈ P)
    (q : Fin (numSubpacketsPerPacket K t L)) :
    reconstructUserSubpacket hL hKL hGP (userCacheView enc k) obs k P q = enc k P q := by
  rw [reconstructUserSubpacket, dite_eq_left hP, dite_eq_left hkP,
    userCacheView_of_mem enc hP hkP q]

/-- For uncached packets (`P.card = t` and `k ∉ P`) in the noisy model, `reconstructUserSubpacket`
isolates `enc k P q` with nonzero gain `g` plus explicit post-processing noise from stage
`U = ((qScheduleEquiv K t L hL k P hkP hP).symm q).1`. -/
theorem reconstructUserSubpacket_noisy {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {h : Fin K → Fin L → ℂ} (hGP : TauCeti.InGeneralPosition h)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (nBS : Finset (Fin K) → Finset (Fin K) → Fin L → ℂ)
    (nk : Finset (Fin K) → Fin K → Fin (numTransPerStage t L) → ℂ)
    {k : Fin K} {P : Finset (Fin K)} (hP : P.card = t) (hkP : k ∉ P)
    (q : Fin (numSubpacketsPerPacket K t L)) :
    let Usub := (qScheduleEquiv K t L hL k P hkP hP).symm q
    let U := Usub.1
    let hkU : k ∈ U := Usub.2.2 (Finset.mem_insert_self k P)
    let hU : U.Nonempty := ⟨k, hkU⟩
    let Q := insert k P
    let hQmem : Q ∈ userActiveSubsets U t k := mem_userActiveSubsets.mpr
      ⟨Usub.2.2, by rw [Finset.card_insert_of_notMem hkP, hP], Finset.mem_insert_self k P⟩
    let i := (activeSubsetEquiv U Usub.2.1 hkU).symm ⟨Q, hQmem⟩
    let v := stageZFReceiveFamily t hGP U
    let w := stageZFTransmitFamily t hGP U
    let a := dlCombiningCodebook (numTransPerStage t L)
    let g := dlEffectiveGain h U hU v w k Q
    g ≠ 0 ∧
      reconstructUserSubpacket hL hKL hGP (userCacheView enc k)
          (fun U' ↦ dlStageObs hL hKL hGP enc nBS nk U' k) k P q =
        enc k P q +
          ((star (h k) ⬝ᵥ w Q) * ulCodewordNoise U hU v (nBS U) Q +
            ((dlCombiningMatrix U Usub.2.1 hkU a)⁻¹ *ᵥ nk U k) i) / g := by
  intro Usub U hkU hU Q hQmem i v w a g
  have hQpow : Q ∈ U.powersetCard (t + 1) :=
    Finset.mem_powersetCard.mpr ⟨Usub.2.2, by rw [Finset.card_insert_of_notMem hkP, hP]⟩
  have hv : ∀ R ∈ U.powersetCard (t + 1), IsZFReceiveVec h U R (v R) :=
    fun _ hR ↦ stageZFReceiveFamily_spec hGP Usub.2.1 hR
  have hw : ∀ R ∈ U.powersetCard (t + 1), IsZFTransmitVec h U R (w R) :=
    fun _ hR ↦ stageZFTransmitFamily_spec hGP Usub.2.1 hR
  have ha : IsUnit (dlCombiningMatrix U Usub.2.1 hkU a).det :=
    isUnit_det_dlCombiningMatrix_codebook U Usub.2.1 hkU
  have hg : g ≠ 0 :=
    dlEffectiveGain_ne_zero hU (Finset.mem_insert_self k P) (hv Q hQpow) (hw Q hQpow)
  refine ⟨hg, ?_⟩
  rw [reconstructUserSubpacket, dite_eq_left hP, dite_eq_right hkP]
  dsimp only
  rw [dlStageObs_of_nonempty hL hKL hGP enc nBS nk hU k]
  have hdiv :=
    dlInvertedVec_div_gain_eq hL hKL h enc U hU Usub.2.1 a hkU ha v w hv hw (nBS U) (nk U k) i
  have hi : (activeSubsetEquiv U Usub.2.1 hkU i).1 = Q := by
    change ((activeSubsetEquiv U Usub.2.1 hkU)
      ((activeSubsetEquiv U Usub.2.1 hkU).symm ⟨Q, hQmem⟩)).1 = Q
    rw [Equiv.apply_symm_apply]
  dsimp only at hdiv
  rw [hi] at hdiv
  rw [hdiv]
  congr 1
  have herase : Q.erase k = P := Finset.erase_insert hkP
  have hq : qSchedule K t L hL hKL k P U = q := qSchedule_qScheduleEquiv_symm hL hKL hkP hP q
  simpa [herase] using congrArg (enc k P) hq

/-- In the noiseless limit (`nBS = 0`, `nk = 0`), `reconstructUserSubpacket` recovers `enc k P q`
exactly for every user `k : Fin K`, every packet `P ∈ packetSubsets K t`, and every subpacket
`q : Fin (numSubpacketsPerPacket K t L)`. -/
theorem reconstructUserSubpacket_noiseless {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {h : Fin K → Fin L → ℂ} (hGP : TauCeti.InGeneralPosition h)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (k : Fin K) {P : Finset (Fin K)} (hP : P ∈ packetSubsets K t)
    (q : Fin (numSubpacketsPerPacket K t L)) :
    reconstructUserSubpacket hL hKL hGP (userCacheView enc k)
        (fun U ↦ dlStageObs hL hKL hGP enc 0 0 U k) k P q =
      enc k P q := by
  have hPcard : P.card = t := mem_packetSubsets.mp hP
  by_cases hkP : k ∈ P
  · exact reconstructUserSubpacket_of_mem hL hKL hGP enc _ hPcard hkP q
  · have hnoisy := reconstructUserSubpacket_noisy hL hKL hGP enc 0 0 hPcard hkP q
    have h0 :
        ∀ (U : Finset (Fin K)) (hU : U.Nonempty) (hUcard : U.card = t + L)
          (hkU : k ∈ U) (Q : Finset (Fin K))
          (i : Fin (numTransPerStage t L)),
          ((star (h k) ⬝ᵥ stageZFTransmitFamily t hGP U Q) *
              ulCodewordNoise U hU (stageZFReceiveFamily t hGP U)
                ((0 : Finset (Fin K) → Finset (Fin K) → Fin L → ℂ) U) Q +
            ((dlCombiningMatrix U hUcard hkU
              (dlCombiningCodebook (numTransPerStage t L)))⁻¹ *ᵥ
                ((0 : Finset (Fin K) → Fin K → Fin (numTransPerStage t L) → ℂ) U k)) i) /
            dlEffectiveGain h U hU (stageZFReceiveFamily t hGP U)
              (stageZFTransmitFamily t hGP U) k Q = 0 := by
      intro U hU _ _ Q i
      have hn1 : (0 : Finset (Fin K) → Finset (Fin K) → Fin L → ℂ) U = 0 := rfl
      have hn2 : (0 : Finset (Fin K) → Fin K → Fin (numTransPerStage t L) → ℂ) U k = 0 := rfl
      rw [hn1, hn2, ulCodewordNoise_zero, mul_zero, zero_add, Matrix.mulVec_zero,
        Pi.zero_apply, zero_div]
    refine hnoisy.2.trans ?_
    rw [h0 _ ⟨k, ((qScheduleEquiv K t L hL k P hkP hPcard).symm q).2.2 (Finset.mem_insert_self k P)⟩
      _ _ _ _, add_zero]

/-- For any injective modulation/encoding map `c₀ : α → ℂ` and raw file library `W`, inverting
`c₀` on `reconstructUserSubpacket` in the noiseless limit reconstructs every raw subpacket
`W k P q` of user `k`'s requested file. -/
theorem reconstructUserFile_noiseless {α : Type*} [Nonempty α] {K t L : ℕ}
    (hL : 1 ≤ L) (hKL : t + L ≤ K) {h : Fin K → Fin L → ℂ} (hGP : TauCeti.InGeneralPosition h)
    (W : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → α)
    (c₀ : α → ℂ) (hc₀ : Function.Injective c₀)
    (k : Fin K) {P : Finset (Fin K)} (hP : P ∈ packetSubsets K t)
    (q : Fin (numSubpacketsPerPacket K t L)) :
    let enc := fun n P' q' ↦ c₀ (W n P' q')
    Function.invFun c₀
      (reconstructUserSubpacket hL hKL hGP (userCacheView enc k)
        (fun U ↦ dlStageObs hL hKL hGP enc 0 0 U k) k P q) = W k P q := by
  intro enc
  rw [reconstructUserSubpacket_noiseless hL hKL hGP enc k hP q]
  exact Function.leftInverse_invFun hc₀ (W k P q)

/-- Downlink file retrieval and achievable normalized delivery time under general-position complex
channels: every user recovers all cached subpackets directly from `userCacheView enc k`, isolates
every uncached subpacket with nonzero effective gain plus explicit post-processing noise in the
scheduled stage (recovering all subpackets identically at zero noise), and achieves normalized
delivery time `(K - t) / (t + L)`. -/
theorem dl_file_retrieval_and_ndt {K t L : ℕ} (ht : 1 ≤ t) (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {h : Fin K → Fin L → ℂ} (hGP : TauCeti.InGeneralPosition h) :
    (∀ (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
        (nBS : Finset (Fin K) → Finset (Fin K) → Fin L → ℂ)
        (nk : Finset (Fin K) → Fin K → Fin (numTransPerStage t L) → ℂ)
        (k : Fin K) (P : Finset (Fin K)) (hP : P.card = t) (hkP : k ∉ P)
        (q : Fin (numSubpacketsPerPacket K t L)),
      let Usub := (qScheduleEquiv K t L hL k P hkP hP).symm q
      let U := Usub.1
      let hkU : k ∈ U := Usub.2.2 (Finset.mem_insert_self k P)
      let hU : U.Nonempty := ⟨k, hkU⟩
      let Q := insert k P
      let hQmem : Q ∈ userActiveSubsets U t k := mem_userActiveSubsets.mpr
        ⟨Usub.2.2, by rw [Finset.card_insert_of_notMem hkP, hP], Finset.mem_insert_self k P⟩
      let i := (activeSubsetEquiv U Usub.2.1 hkU).symm ⟨Q, hQmem⟩
      let v := stageZFReceiveFamily t hGP U
      let w := stageZFTransmitFamily t hGP U
      let a := dlCombiningCodebook (numTransPerStage t L)
      let g := dlEffectiveGain h U hU v w k Q
      g ≠ 0 ∧
        reconstructUserSubpacket hL hKL hGP (userCacheView enc k)
            (fun U' ↦ dlStageObs hL hKL hGP enc nBS nk U' k) k P q =
          enc k P q +
            ((star (h k) ⬝ᵥ w Q) * ulCodewordNoise U hU v (nBS U) Q +
              ((dlCombiningMatrix U Usub.2.1 hkU a)⁻¹ *ᵥ nk U k) i) / g) ∧
    (∀ (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
        (k : Fin K) (P : Finset (Fin K)),
        P ∈ packetSubsets K t →
        ∀ q : Fin (numSubpacketsPerPacket K t L),
          reconstructUserSubpacket hL hKL hGP (userCacheView enc k)
              (fun U ↦ dlStageObs hL hKL hGP enc 0 0 U k) k P q =
            enc k P q) ∧
    ndt K t L (totalTransmissions K t L) = ((K - t : ℕ) : ℝ) / ((t + L : ℕ) : ℝ) :=
  ⟨fun enc nBS nk _ _ hP hkP q ↦
      reconstructUserSubpacket_noisy hL hKL hGP enc nBS nk hP hkP q,
    fun enc k _ hP q ↦ reconstructUserSubpacket_noiseless hL hKL hGP enc k hP q,
    ndt_totalTransmissions_eq ht hL hKL⟩

end MultiStageAndTheorem2

/-! ### 5. Concrete intended-domain instantiations (`K = 3, t = 1, L = 2` and `K = 5, t = 2, L = 3`)
-/

section ConcreteExamples

/-- Concrete downlink instantiation for `K = 3` users, `t = 1`, and `L = 2` antennas on
`vandermondeChannel 3 2`: `1` stage of `2` transmissions, subpacket fraction `1 / 3`, downlink NDT
`2 / 3`, and exact retrieval of all `3` packets per file for every user. -/
theorem dl_example_three_one_two :
    numStages 3 1 2 = 1 ∧
    numTransPerStage 1 2 = 2 ∧
    totalTransmissions 3 1 2 = 2 ∧
    subpacketsPerFile 3 1 2 = 3 ∧
    subpacketFraction 3 1 2 = 1 / 3 ∧
    ndt 3 1 2 (totalTransmissions 3 1 2) = 2 / 3 ∧
    (∀ (enc : Fin 3 → Finset (Fin 3) → Fin (numSubpacketsPerPacket 3 1 2) → ℂ)
        (k : Fin 3) (P : Finset (Fin 3)),
        P ∈ packetSubsets 3 1 →
        ∀ q : Fin (numSubpacketsPerPacket 3 1 2),
          reconstructUserSubpacket (by omega) (by omega)
              (inGeneralPosition_vandermondeChannel 3 2) (userCacheView enc k)
              (fun U ↦ dlStageObs (by omega) (by omega)
                (inGeneralPosition_vandermondeChannel 3 2) enc 0 0 U k) k P q =
            enc k P q) := by
  refine ⟨by rw [numStages_def]; decide,
    by rw [numTransPerStage_def]; decide,
    by rw [totalTransmissions_def, numStages_def, numTransPerStage_def]; decide,
    by rw [subpacketsPerFile_def]; decide,
    ?_, ?_, ?_⟩
  · rw [subpacketFraction_def]
    norm_num [Nat.choose]
  · rw [ndt_totalTransmissions_eq (by omega) (by omega) (by omega)]
    norm_num
  · intro enc k P hP q
    exact reconstructUserSubpacket_noiseless (by omega) (by omega)
      (inGeneralPosition_vandermondeChannel 3 2) enc k hP q

/-- Concrete downlink instantiation for `K = 5` users, `t = 2`, and `L = 3` antennas on
`vandermondeChannel 5 3`: `1` stage of `6` transmissions, `10` packets per file (`4` cached locally
and `6` delivered in downlink), subpacket fraction `1 / 10`, downlink NDT `3 / 5`, and exact
retrieval of all `10` packets per file for every user. -/
theorem dl_example_five_two_three :
    numStages 5 2 3 = 1 ∧
    numTransPerStage 2 3 = 6 ∧
    totalTransmissions 5 2 3 = 6 ∧
    (packetSubsets 5 2).card = 10 ∧
    numSubpacketsPerPacket 5 2 3 = 1 ∧
    subpacketsPerFile 5 2 3 = 10 ∧
    (∀ k : Fin 5, ((packetSubsets 5 2).filter fun P ↦ k ∈ P).card = 4) ∧
    (∀ k : Fin 5, (userActiveSubsets (Finset.univ : Finset (Fin 5)) 2 k).card = 6) ∧
    subpacketFraction 5 2 3 = 1 / 10 ∧
    ndt 5 2 3 (totalTransmissions 5 2 3) = 3 / 5 ∧
    (∀ (enc : Fin 5 → Finset (Fin 5) → Fin (numSubpacketsPerPacket 5 2 3) → ℂ)
        (k : Fin 5) (P : Finset (Fin 5)),
        P ∈ packetSubsets 5 2 →
        ∀ q : Fin (numSubpacketsPerPacket 5 2 3),
          reconstructUserSubpacket (by omega) (by omega)
              (inGeneralPosition_vandermondeChannel 5 3) (userCacheView enc k)
              (fun U ↦ dlStageObs (by omega) (by omega)
                (inGeneralPosition_vandermondeChannel 5 3) enc 0 0 U k) k P q =
            enc k P q) := by
  refine ⟨by rw [numStages_def]; decide,
    by rw [numTransPerStage_def]; decide,
    by rw [totalTransmissions_def, numStages_def, numTransPerStage_def]; decide,
    by rw [card_packetSubsets]; decide,
    by rw [numSubpacketsPerPacket_def]; decide,
    by rw [subpacketsPerFile_def]; decide,
    fun k ↦ by rw [card_packets_containing_user (by omega) k]; decide,
    fun k ↦ by
      rw [card_userActiveSubsets (L := 3) (by simp) (Finset.mem_univ k), numTransPerStage_def]
      decide,
    ?_, ?_, ?_⟩
  · rw [subpacketFraction_def]
    norm_num [Nat.choose]
  · rw [ndt_totalTransmissions_eq (by omega) (by omega) (by omega)]
    norm_num
  · intro enc k P hP q
    exact reconstructUserSubpacket_noiseless (by omega) (by omega)
      (inGeneralPosition_vandermondeChannel 5 3) enc k hP q

end ConcreteExamples

end Papers.arxiv_2402_00465
