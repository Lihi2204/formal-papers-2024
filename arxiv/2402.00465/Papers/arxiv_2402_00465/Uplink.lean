module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milad Abolpour, MohammadJavad Salehi, Soheil Mohajer, Seyed Pooya Shariatpanahi, and Antti Tölli,
"Coded Multi-User Information Retrieval with a Multi-Antenna Helper Node", arXiv:2402.00465 (v1),
https://arxiv.org/abs/2402.00465v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2402_00465/README.md. -/

public import Papers.arxiv_2402_00465.Defs

/-!
# Uplink Transmission Strategy, Beamforming Extraction, and Achievable Uplink NDT

This module formalizes the uplink (UL) transmission strategy, receive zero-forcing (ZF)
beamforming for codeword sets `A` and `B`, equivalence of the two indexings of set `B`, exact
telescoping cancellation of the interference sums `Δ_k`, verification of the codeword structure of
size `t + 1`, achievable uplink normalized delivery time (NDT) across Stage 1 and all stages,
illustrative concrete evaluations, and the genuine-channel noise-aggregation counterexample for
Abolpour, Salehi, Mohajer, Shariatpanahi, and Tölli, *Coded Multi-User Information Retrieval with
a Multi-Antenna Helper Node* (`arXiv:2402.00465v1`), proved under standard Lean axioms.

## Main declarations

* BS stage received signals and Set `A` beamforming:
  `ulStageReceived`, `ulStageReceived_def`, `ulStageReceived_apply`,
  `dotProduct_ulStageReceived`, `zf_dotProduct_ulStageReceived`,
  `ul_setA_codeword_eq`, `ul_setA_eq_ulNoisyCodeword`.
* Equivalence of Set `B` indexings:
  `stageNonLeaderSubsets`, `stageNonLeaderSubsets_def`, `mem_stageNonLeaderSubsets`,
  `card_stageNonLeaderSubsets`, `insert_min'_erase_eq_insert`,
  `insert_min'_erase_mem_stageTransmissions`,
  `mem_stageNonLeaderSubsets_iff_exists_stageTransmission`,
  `stageNonLeaderSubsets_eq_biUnion`.
* Telescoping sum `Δ_k` and Set `B` beamforming:
  `ulDeltaSum`, `ulDeltaSum_def`, `ulDeltaSum_eq_add_erase`,
  `ulDeltaSum_eq_neg_sum_add_sum`, `ulDeltaSum_eq_neg_ulSubpacketTerm`,
  `ul_setB_codeword_eq`, `ul_setB_eq_ulNoisyCodeword`, `ul_setB_swapped_codeword_eq`,
  `ul_setB_const_noise_eq`, `ul_setB_noiseless_eq`.
* Partition of `(t + 1)`-subsets, codeword property, and main uplink theorems:
  `disjoint_stageTransmissions_stageNonLeaderSubsets`,
  `stageTransmissions_union_stageNonLeaderSubsets`,
  `card_stageTransmissions_add_card_stageNonLeaderSubsets`,
  `ulNoiselessCodeword`, `ulNoiselessCodeword_def`, `ulNoisyCodeword_zero_noise`,
  `isCodewordOfSize_ulNoiselessCodeword`, `isCodewordOfSize_ulNoisyCodeword_zero`,
  `bsExtractUlCodeword`, `bsExtractUlCodeword_def`, `bsExtractFromStageSignals`,
  `bsExtractFromStageSignals_eq_bsExtractUlCodeword`, `bsExtractUlCodeword_eq_ulNoisyCodeword`,
  `stageZFReceiveVec`, `isZFReceiveVec_stageZFReceiveVec`,
  `theorem_ul_stageOne`, `theorem_ul_allStages`.
* Concrete evaluations and noise-aggregation disproof:
  `ul_example_three_users_signals`, `ul_example_three_users_beamforming`,
  `ul_example_five_users_ndt`, `ul_setB_single_noise_disproof`.

## Source correspondence

* `main.tex` (`arXiv:2402.00465v1`):
  * Theorem 1 (`\label{theorem: load UL A}`, lines 428–476): `theorem_ul_stageOne`,
    `theorem_ul_allStages`.
  * Appendix B (`\label{proof: theorem  UL}`, lines 708–830):
    `ulStageReceived`, `ul_setA_codeword_eq`, `stageNonLeaderSubsets`,
    `mem_stageNonLeaderSubsets_iff_exists_stageTransmission`, `ulDeltaSum`,
    `ulDeltaSum_eq_add_erase`, `ulDeltaSum_eq_neg_sum_add_sum`,
    `ulDeltaSum_eq_neg_ulSubpacketTerm`, `ul_setB_codeword_eq`,
    `card_stageTransmissions_add_card_stageNonLeaderSubsets`.
* `ULDL_Example_MJ.tex` (`arXiv:2402.00465v1`, lines 5–76) and
  `ExampleAppendx.tex` (`\label{exmp: general}`, lines 1–130):
  `ul_example_three_users_signals`, `ul_example_three_users_beamforming`,
  `ul_example_five_users_ndt`.

## Formalization Notes

See `README.md#formalization-notes`: when summing `t + 1` distinct uplink reception slots in
`\eqref{eq: Ysl code def}`–`\eqref{eq: Ysl code final}` to form a codeword in set `B`
(`U.min' hU ∉ R`), the post-beamforming noise is the sum
`∑ j ∈ R, v R ⬝ᵥ nBS ((insert (U.min' hU) R).erase j)` (`ulCodewordNoise`) rather than a single
unsummed term `v R ⬝ᵥ nBS`. Even under constant nonzero slot noise `nBS = fun _ ↦ n₀`, this sum
equals `(t + 1) * (v R ⬝ᵥ n₀)`, which disagrees with `v R ⬝ᵥ n₀` for all `t ≥ 1` whenever
`v R ⬝ᵥ n₀ ≠ 0`, as formally refuted on `vandermondeChannel 3 2` in
`ul_setB_single_noise_disproof`.
-/

public section

namespace Papers.arxiv_2402_00465

/-! ### 1. BS stage received signals and Set `A` receive beamforming -/

section SetABeamforming

/-- BS received antenna vector during transmission slot `S` of stage `U` with slot-indexed BS
receiver noise `nBS S`. -/
noncomputable def ulStageReceived {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (nBS : Finset (Fin K) → Fin L → ℂ)
    (S : Finset (Fin K)) : Fin L → ℂ :=
  ulReceivedSignal h U (ulStageSignal hL hKL enc U S) (nBS S)

/-- Definitional expansion of `ulStageReceived`. -/
theorem ulStageReceived_def {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (nBS : Finset (Fin K) → Fin L → ℂ)
    (S : Finset (Fin K)) :
    ulStageReceived hL hKL h enc U nBS S =
      ulReceivedSignal h U (ulStageSignal hL hKL enc U S) (nBS S) := by
  rfl

/-- Coordinatewise evaluation of `ulStageReceived`. -/
@[simp, grind =]
theorem ulStageReceived_apply {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (nBS : Finset (Fin K) → Fin L → ℂ)
    (S : Finset (Fin K)) (i : Fin L) :
    ulStageReceived hL hKL h enc U nBS S i =
      (∑ k ∈ U, ulStageSignal hL hKL enc U S k * h k i) + nBS S i := by
  rw [ulStageReceived_def, ulReceivedSignal_apply]

/-- Linear receive-beamforming projection of `ulStageReceived` by `v : Fin L → ℂ`. -/
theorem dotProduct_ulStageReceived {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (v : Fin L → ℂ) (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (nBS : Finset (Fin K) → Fin L → ℂ) (S : Finset (Fin K)) :
    v ⬝ᵥ ulStageReceived hL hKL h enc U nBS S =
      (∑ k ∈ U, (v ⬝ᵥ h k) * ulStageSignal hL hKL enc U S k) + v ⬝ᵥ nBS S := by
  rw [ulStageReceived_def, dotProduct_ulReceivedSignal]

/-- Projecting `ulStageReceived` onto a receive zero-forcing vector `vQ` for `Q ⊆ U` eliminates
all interference from users in `U \ Q`. -/
theorem zf_dotProduct_ulStageReceived {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {h : Fin K → Fin L → ℂ}
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    {U Q : Finset (Fin K)} (hQU : Q ⊆ U) {vQ : Fin L → ℂ}
    (hv : IsZFReceiveVec h U Q vQ)
    (nBS : Finset (Fin K) → Fin L → ℂ) (S : Finset (Fin K)) :
    vQ ⬝ᵥ ulStageReceived hL hKL h enc U nBS S =
      (∑ k ∈ Q, (vQ ⬝ᵥ h k) * ulStageSignal hL hKL enc U S k) + vQ ⬝ᵥ nBS S := by
  rw [dotProduct_ulStageReceived]
  congr 1
  exact (Finset.sum_subset hQU fun k hkU hkQ ↦ by
    rw [hv.dotProduct_eq_zero hkU hkQ, zero_mul]).symm

/-- For any stage transmission `S ∈ stageTransmissions U hU t`, projecting `ulStageReceived` onto
`v S` extracts the positive noisy superposition codeword in set `A`. -/
theorem ul_setA_codeword_eq {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {h : Fin K → Fin L → ℂ}
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    {U S : Finset (Fin K)} (hU : U.Nonempty)
    (hS : S ∈ stageTransmissions U hU t)
    {v : Finset (Fin K) → Fin L → ℂ} (hv : IsZFReceiveVec h U S (v S))
    (nBS : Finset (Fin K) → Fin L → ℂ) :
    v S ⬝ᵥ ulStageReceived hL hKL h enc U nBS S =
      (∑ k ∈ S, (v S ⬝ᵥ h k) * ulSubpacketTerm hL hKL enc U S k) + v S ⬝ᵥ nBS S := by
  have hSU : S ⊆ U := (mem_stageTransmissions.mp hS).1
  rw [zf_dotProduct_ulStageReceived hL hKL enc hSU hv nBS S]
  congr 1
  refine Finset.sum_congr rfl fun k hkS ↦ ?_
  rw [ulStageSignal_of_mem_of_mem (hSU hkS) hkS]

/-- For `S ∈ stageTransmissions U hU t`, the beamformed received signal equals
`ulNoisyCodeword hL hKL h enc U hU v nBS S`. -/
theorem ul_setA_eq_ulNoisyCodeword {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {h : Fin K → Fin L → ℂ}
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    {U S : Finset (Fin K)} (hU : U.Nonempty)
    (hS : S ∈ stageTransmissions U hU t)
    {v : Finset (Fin K) → Fin L → ℂ} (hv : IsZFReceiveVec h U S (v S))
    (nBS : Finset (Fin K) → Fin L → ℂ) :
    v S ⬝ᵥ ulStageReceived hL hKL h enc U nBS S =
      ulNoisyCodeword hL hKL h enc U hU v nBS S := by
  have hminS : U.min' hU ∈ S := (mem_stageTransmissions.mp hS).2.2
  rw [ul_setA_codeword_eq hL hKL enc hU hS hv nBS, ulNoisyCodeword_def,
    codewordSign_def, ulCodewordNoise_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hminS h,
    ite_eq_left_iff.mpr fun h ↦ absurd hminS h]
  simp only [one_mul]

end SetABeamforming

/-! ### 2. Equivalence of Set `B` indexings -/

section SetBIndexing

/-- Family of `(t + 1)`-user subsets `R ⊆ U` excluding the stage leader `U.min' hU`. -/
def stageNonLeaderSubsets {K : ℕ} (U : Finset (Fin K)) (hU : U.Nonempty) (t : ℕ) :
    Finset (Finset (Fin K)) :=
  (U.erase (U.min' hU)).powersetCard (t + 1)

/-- Definitional expansion of `stageNonLeaderSubsets`. -/
theorem stageNonLeaderSubsets_def {K : ℕ} (U : Finset (Fin K)) (hU : U.Nonempty) (t : ℕ) :
    stageNonLeaderSubsets U hU t = (U.erase (U.min' hU)).powersetCard (t + 1) := by
  rfl

/-- Membership characterization for `stageNonLeaderSubsets`. -/
@[simp, grind =]
theorem mem_stageNonLeaderSubsets {K : ℕ} {U : Finset (Fin K)} {hU : U.Nonempty} {t : ℕ}
    {R : Finset (Fin K)} :
    R ∈ stageNonLeaderSubsets U hU t ↔ R ⊆ U ∧ R.card = t + 1 ∧ U.min' hU ∉ R := by
  rw [stageNonLeaderSubsets_def, Finset.mem_powersetCard, Finset.subset_erase]
  tauto

/-- `stageNonLeaderSubsets U hU t` has cardinality `(t + L - 1).choose (t + 1)` when
`U.card = t + L`. -/
theorem card_stageNonLeaderSubsets {K t L : ℕ} {U : Finset (Fin K)} (hU : U.Nonempty)
    (hcard : U.card = t + L) :
    (stageNonLeaderSubsets U hU t).card = (t + L - 1).choose (t + 1) := by
  rw [stageNonLeaderSubsets_def, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.min'_mem U hU), hcard]

/-- Re-inserting `U.min' hU` into `(insert l S).erase (U.min' hU)` recovers `insert l S` whenever
`S ∈ stageTransmissions U hU t`. -/
theorem insert_min'_erase_eq_insert {K t : ℕ} {U S : Finset (Fin K)} {hU : U.Nonempty}
    (hS : S ∈ stageTransmissions U hU t) (l : Fin K) :
    insert (U.min' hU) ((insert l S).erase (U.min' hU)) = insert l S :=
  Finset.insert_erase (Finset.mem_insert_of_mem (mem_stageTransmissions.mp hS).2.2)

/-- Replacing any element `j ∈ R` of `R ∈ stageNonLeaderSubsets U hU t` by `U.min' hU` produces a
valid stage transmission `(insert (U.min' hU) R).erase j ∈ stageTransmissions U hU t`. -/
theorem insert_min'_erase_mem_stageTransmissions {K t : ℕ} {U R : Finset (Fin K)}
    {hU : U.Nonempty} (hR : R ∈ stageNonLeaderSubsets U hU t) {j : Fin K} (hjR : j ∈ R) :
    (insert (U.min' hU) R).erase j ∈ stageTransmissions U hU t := by
  obtain ⟨hRU, hRcard, hminR⟩ := mem_stageNonLeaderSubsets.mp hR
  rw [mem_stageTransmissions]
  exact mem_swapped_subset hRU hRcard (Finset.min'_mem U hU) hminR hjR

/-- Equivalence between the non-leader subset characterization `R ∈ stageNonLeaderSubsets U hU t`
and the swapped-leader indexing `R = (insert l S).erase (U.min' hU)` with
`S ∈ stageTransmissions U hU t` and `l ∈ U \ S`. -/
theorem mem_stageNonLeaderSubsets_iff_exists_stageTransmission {K t : ℕ}
    {U : Finset (Fin K)} (hU : U.Nonempty) {R : Finset (Fin K)} :
    R ∈ stageNonLeaderSubsets U hU t ↔
      ∃ S ∈ stageTransmissions U hU t, ∃ l ∈ U, l ∉ S ∧
        R = (insert l S).erase (U.min' hU) := by
  constructor
  · intro hR
    obtain ⟨hRU, hRcard, hminR⟩ := mem_stageNonLeaderSubsets.mp hR
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨l, hlR⟩ := hRne
    refine ⟨(insert (U.min' hU) R).erase l, insert_min'_erase_mem_stageTransmissions hR hlR,
      l, hRU hlR, Finset.notMem_erase l _, ?_⟩
    rw [Finset.insert_erase (Finset.mem_insert_of_mem hlR), Finset.erase_insert hminR]
  · rintro ⟨S, hS, l, hlU, hlS, rfl⟩
    obtain ⟨hSU, hScard, hminS⟩ := mem_stageTransmissions.mp hS
    have hswap := mem_swapped_subset hSU hScard hlU hlS hminS
    exact mem_stageNonLeaderSubsets.mpr ⟨hswap.1, hswap.2.1, Finset.notMem_erase _ _⟩

/-- Finset identity equating `stageNonLeaderSubsets U hU t` with all sets
`(insert l S).erase (U.min' hU)` as `S` ranges over `stageTransmissions U hU t` and `l` over
`U \ S`. -/
theorem stageNonLeaderSubsets_eq_biUnion {K : ℕ} (U : Finset (Fin K)) (hU : U.Nonempty)
    (t : ℕ) :
    stageNonLeaderSubsets U hU t =
      (stageTransmissions U hU t).biUnion fun S ↦
        (U \ S).image fun l ↦ (insert l S).erase (U.min' hU) := by
  ext R
  rw [mem_stageNonLeaderSubsets_iff_exists_stageTransmission]
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨S, hS, l, hlU, hlS, rfl⟩
    exact ⟨S, hS, l, ⟨hlU, hlS⟩, rfl⟩
  · rintro ⟨S, hS, l, ⟨hlU, hlS⟩, hR⟩
    exact ⟨S, hS, l, hlU, hlS, hR.symm⟩

end SetBIndexing

/-! ### 3. Telescoping sum `Δ_k` and Set `B` receive beamforming -/

section SetBBeamforming

/-- Aggregated transmitted signal `Δ_k = ∑ j ∈ R, x^k((insert (U.min' hU) R).erase j)` of user `k`
across the `t + 1` stage transmissions associated with `R ∈ stageNonLeaderSubsets U hU t`. -/
noncomputable def ulDeltaSum {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty) (R : Finset (Fin K)) (k : Fin K) : ℂ :=
  ∑ j ∈ R, ulStageSignal hL hKL enc U ((insert (U.min' hU) R).erase j) k

/-- Definitional expansion of `ulDeltaSum`. -/
theorem ulDeltaSum_def {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty) (R : Finset (Fin K)) (k : Fin K) :
    ulDeltaSum hL hKL enc U hU R k =
      ∑ j ∈ R, ulStageSignal hL hKL enc U ((insert (U.min' hU) R).erase j) k := by
  rfl

/-- Decomposition of `ulDeltaSum` for `k ∈ R` into the `j = k` slot (where `k` is outside the
transmission set) plus the sum over `j ∈ R.erase k` (where `k` belongs to the transmission set). -/
theorem ulDeltaSum_eq_add_erase {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    {U R : Finset (Fin K)} (hU : U.Nonempty) {k : Fin K} (hkR : k ∈ R) :
    ulDeltaSum hL hKL enc U hU R k =
      ulStageSignal hL hKL enc U ((insert (U.min' hU) R).erase k) k +
        ∑ j ∈ R.erase k, ulStageSignal hL hKL enc U ((insert (U.min' hU) R).erase j) k := by
  rw [ulDeltaSum_def, ← Finset.add_sum_erase _ _ hkR]

/-- Explicit subpacket-sum expansion of `ulDeltaSum` before telescoping cancellation. -/
theorem ulDeltaSum_eq_neg_sum_add_sum {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    {U R : Finset (Fin K)} (hU : U.Nonempty)
    (hR : R ∈ stageNonLeaderSubsets U hU t) {k : Fin K} (hkR : k ∈ R) :
    ulDeltaSum hL hKL enc U hU R k =
      - (∑ j ∈ (insert (U.min' hU) R).erase k,
          ulSubpacketTerm hL hKL enc U ((insert (U.min' hU) R).erase j) k) +
        ∑ j ∈ R.erase k,
          ulSubpacketTerm hL hKL enc U ((insert (U.min' hU) R).erase j) k := by
  obtain ⟨hRU, _, _⟩ := mem_stageNonLeaderSubsets.mp hR
  have hkU : k ∈ U := hRU hkR
  have hins : insert k ((insert (U.min' hU) R).erase k) = insert (U.min' hU) R :=
    Finset.insert_erase (Finset.mem_insert_of_mem hkR)
  rw [ulDeltaSum_eq_add_erase hL hKL enc hU hkR,
    ulStageSignal_of_mem_of_notMem hkU (Finset.notMem_erase k _)]
  congr 1
  · rw [hins]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hkmem : k ∈ (insert (U.min' hU) R).erase j :=
      Finset.mem_erase.mpr ⟨hkj, Finset.mem_insert_of_mem hkR⟩
    exact ulStageSignal_of_mem_of_mem hkU hkmem

/-- Exact telescoping cancellation of `ulDeltaSum`: for `R ∈ stageNonLeaderSubsets U hU t` and
`k ∈ R`, all terms with `j ∈ R.erase k` cancel, leaving `- ulSubpacketTerm hL hKL enc U R k`. -/
theorem ulDeltaSum_eq_neg_ulSubpacketTerm {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    {U R : Finset (Fin K)} (hU : U.Nonempty)
    (hR : R ∈ stageNonLeaderSubsets U hU t) {k : Fin K} (hkR : k ∈ R) :
    ulDeltaSum hL hKL enc U hU R k = - ulSubpacketTerm hL hKL enc U R k := by
  obtain ⟨_, _, hminR⟩ := mem_stageNonLeaderSubsets.mp hR
  have hne : U.min' hU ≠ k := fun h ↦ hminR (h ▸ hkR)
  have herase : (insert (U.min' hU) R).erase k = insert (U.min' hU) (R.erase k) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert]
    grind
  have hnotMem : U.min' hU ∉ R.erase k := fun h ↦ hminR (Finset.mem_of_mem_erase h)
  rw [ulDeltaSum_eq_neg_sum_add_sum hL hKL enc hU hR hkR, herase,
    Finset.sum_insert hnotMem, Finset.erase_insert hminR, neg_add, add_assoc,
    neg_add_cancel, add_zero]

/-- Summing the beamformed received signals over `j ∈ R` for `R ∈ stageNonLeaderSubsets U hU t`
extracts the negated superposition codeword in set `B` together with the aggregated slot noise. -/
theorem ul_setB_codeword_eq {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {h : Fin K → Fin L → ℂ}
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    {U R : Finset (Fin K)} (hU : U.Nonempty)
    (hR : R ∈ stageNonLeaderSubsets U hU t)
    {v : Finset (Fin K) → Fin L → ℂ} (hv : IsZFReceiveVec h U R (v R))
    (nBS : Finset (Fin K) → Fin L → ℂ) :
    (∑ j ∈ R, v R ⬝ᵥ ulStageReceived hL hKL h enc U nBS ((insert (U.min' hU) R).erase j)) =
      (∑ k ∈ R, - (v R ⬝ᵥ h k) * ulSubpacketTerm hL hKL enc U R k) +
        ∑ j ∈ R, v R ⬝ᵥ nBS ((insert (U.min' hU) R).erase j) := by
  have hRU : R ⊆ U := (mem_stageNonLeaderSubsets.mp hR).1
  have hstep :
      (∑ j ∈ R, v R ⬝ᵥ ulStageReceived hL hKL h enc U nBS ((insert (U.min' hU) R).erase j)) =
        (∑ j ∈ R, ∑ k ∈ R,
            (v R ⬝ᵥ h k) * ulStageSignal hL hKL enc U ((insert (U.min' hU) R).erase j) k) +
          ∑ j ∈ R, v R ⬝ᵥ nBS ((insert (U.min' hU) R).erase j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact zf_dotProduct_ulStageReceived hL hKL enc hRU hv nBS ((insert (U.min' hU) R).erase j)
  rw [hstep, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hkR ↦ ?_
  rw [← Finset.mul_sum, ← ulDeltaSum_def,
    ulDeltaSum_eq_neg_ulSubpacketTerm hL hKL enc hU hR hkR, mul_neg, neg_mul]

/-- For `R ∈ stageNonLeaderSubsets U hU t`, the summed beamformed received signal equals
`ulNoisyCodeword hL hKL h enc U hU v nBS R`. -/
theorem ul_setB_eq_ulNoisyCodeword {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {h : Fin K → Fin L → ℂ}
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    {U R : Finset (Fin K)} (hU : U.Nonempty)
    (hR : R ∈ stageNonLeaderSubsets U hU t)
    {v : Finset (Fin K) → Fin L → ℂ} (hv : IsZFReceiveVec h U R (v R))
    (nBS : Finset (Fin K) → Fin L → ℂ) :
    (∑ j ∈ R, v R ⬝ᵥ ulStageReceived hL hKL h enc U nBS ((insert (U.min' hU) R).erase j)) =
      ulNoisyCodeword hL hKL h enc U hU v nBS R := by
  have hminR : U.min' hU ∉ R := (mem_stageNonLeaderSubsets.mp hR).2.2
  rw [ul_setB_codeword_eq hL hKL enc hU hR hv nBS, ulNoisyCodeword_def,
    codewordSign_def, ulCodewordNoise_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hminR,
    ite_eq_right_iff.mpr fun h ↦ absurd h hminR]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Swapped-leader formulation of Set `B` beamforming for `S ∈ stageTransmissions U hU t`,
`l ∈ U \ S`, and `R = (insert l S).erase (U.min' hU)`. -/
theorem ul_setB_swapped_codeword_eq {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {h : Fin K → Fin L → ℂ}
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    {U S : Finset (Fin K)} (hU : U.Nonempty)
    (hS : S ∈ stageTransmissions U hU t) {l : Fin K} (hlU : l ∈ U) (hlS : l ∉ S)
    {v : Finset (Fin K) → Fin L → ℂ}
    (hv : IsZFReceiveVec h U ((insert l S).erase (U.min' hU))
      (v ((insert l S).erase (U.min' hU))))
    (nBS : Finset (Fin K) → Fin L → ℂ) :
    let R := (insert l S).erase (U.min' hU)
    (∑ j ∈ R, v R ⬝ᵥ ulStageReceived hL hKL h enc U nBS ((insert l S).erase j)) =
      ulNoisyCodeword hL hKL h enc U hU v nBS R := by
  intro R
  have hR : R ∈ stageNonLeaderSubsets U hU t :=
    (mem_stageNonLeaderSubsets_iff_exists_stageTransmission hU).mpr ⟨S, hS, l, hlU, hlS, rfl⟩
  have hins : insert (U.min' hU) R = insert l S := insert_min'_erase_eq_insert hS l
  simp_rw [← hins]
  exact ul_setB_eq_ulNoisyCodeword hL hKL enc hU hR hv nBS

/-- Under constant slot noise `nBS = fun _ ↦ n₀`, the aggregated post-beamforming noise on any
`R ∈ stageNonLeaderSubsets U hU t` equals `(t + 1) * (v R ⬝ᵥ n₀)`. -/
theorem ul_setB_const_noise_eq {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {h : Fin K → Fin L → ℂ}
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    {U R : Finset (Fin K)} (hU : U.Nonempty)
    (hR : R ∈ stageNonLeaderSubsets U hU t)
    {v : Finset (Fin K) → Fin L → ℂ} (hv : IsZFReceiveVec h U R (v R))
    (n₀ : Fin L → ℂ) :
    (∑ j ∈ R, v R ⬝ᵥ ulStageReceived hL hKL h enc U (fun _ ↦ n₀)
        ((insert (U.min' hU) R).erase j)) =
      (∑ k ∈ R, - (v R ⬝ᵥ h k) * ulSubpacketTerm hL hKL enc U R k) +
        ((t + 1 : ℕ) : ℂ) * (v R ⬝ᵥ n₀) := by
  have hRcard : R.card = t + 1 := (mem_stageNonLeaderSubsets.mp hR).2.1
  rw [ul_setB_codeword_eq hL hKL enc hU hR hv (fun _ ↦ n₀), Finset.sum_const, hRcard, nsmul_eq_mul]

/-- In the noiseless regime `nBS = 0`, Set `B` beamforming recovers the exact negated codeword
`- ∑ k ∈ R, (v R ⬝ᵥ h k) * ulSubpacketTerm hL hKL enc U R k`. -/
theorem ul_setB_noiseless_eq {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {h : Fin K → Fin L → ℂ}
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    {U R : Finset (Fin K)} (hU : U.Nonempty)
    (hR : R ∈ stageNonLeaderSubsets U hU t)
    {v : Finset (Fin K) → Fin L → ℂ} (hv : IsZFReceiveVec h U R (v R)) :
    (∑ j ∈ R, v R ⬝ᵥ ulStageReceived hL hKL h enc U 0 ((insert (U.min' hU) R).erase j)) =
      - ∑ k ∈ R, (v R ⬝ᵥ h k) * ulSubpacketTerm hL hKL enc U R k := by
  rw [ul_setB_codeword_eq hL hKL enc hU hR hv 0]
  simp only [Pi.zero_apply, dotProduct_zero, Finset.sum_const_zero, add_zero, neg_mul,
    Finset.sum_neg_distrib]

end SetBBeamforming

/-! ### 4. Partition of `(t + 1)`-subsets, codeword property, and main uplink theorems -/

section MainUplinkTheorem

/-- `stageTransmissions U hU t` and `stageNonLeaderSubsets U hU t` are disjoint. -/
theorem disjoint_stageTransmissions_stageNonLeaderSubsets {K : ℕ} (U : Finset (Fin K))
    (hU : U.Nonempty) (t : ℕ) :
    Disjoint (stageTransmissions U hU t) (stageNonLeaderSubsets U hU t) :=
  Finset.disjoint_left.mpr fun _ hA hB ↦
    (mem_stageNonLeaderSubsets.mp hB).2.2 (mem_stageTransmissions.mp hA).2.2

/-- `stageTransmissions U hU t` and `stageNonLeaderSubsets U hU t` partition all `(t + 1)`-subsets
of `U`. -/
theorem stageTransmissions_union_stageNonLeaderSubsets {K : ℕ} (U : Finset (Fin K))
    (hU : U.Nonempty) (t : ℕ) :
    stageTransmissions U hU t ∪ stageNonLeaderSubsets U hU t = U.powersetCard (t + 1) := by
  ext Q
  simp only [Finset.mem_union, mem_stageTransmissions, mem_stageNonLeaderSubsets,
    Finset.mem_powersetCard]
  by_cases h : U.min' hU ∈ Q <;> simp [h]

/-- Total number of `(t + 1)`-user codewords generated across sets `A` and `B` in any stage `U` of
size `t + L` equals `(t + L).choose (t + 1)`. -/
theorem card_stageTransmissions_add_card_stageNonLeaderSubsets {K t L : ℕ} (hL : 1 ≤ L)
    {U : Finset (Fin K)} (hU : U.Nonempty) (hcard : U.card = t + L) :
    (stageTransmissions U hU t).card + (stageNonLeaderSubsets U hU t).card =
      (t + L).choose (t + 1) := by
  rw [card_stageTransmissions hU hcard, numTransPerStage_def,
    card_stageNonLeaderSubsets hU hcard, choose_sub_one_add_succ hL]

/-- Noiseless signal component of the uplink codeword generated for `Q ⊆ U`. -/
noncomputable def ulNoiselessCodeword {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (v : Finset (Fin K) → Fin L → ℂ) (Q : Finset (Fin K)) : ℂ :=
  ∑ l ∈ Q, codewordSign U hU Q * (v Q ⬝ᵥ h l) * ulSubpacketTerm hL hKL enc U Q l

/-- Definitional expansion of `ulNoiselessCodeword`. -/
theorem ulNoiselessCodeword_def {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (v : Finset (Fin K) → Fin L → ℂ) (Q : Finset (Fin K)) :
    ulNoiselessCodeword hL hKL h enc U hU v Q =
      ∑ l ∈ Q, codewordSign U hU Q * (v Q ⬝ᵥ h l) * ulSubpacketTerm hL hKL enc U Q l := by
  rfl

/-- At zero BS noise (`nBS = 0`), `ulNoisyCodeword` reduces to `ulNoiselessCodeword`. -/
@[simp]
theorem ulNoisyCodeword_zero_noise {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (v : Finset (Fin K) → Fin L → ℂ) (Q : Finset (Fin K)) :
    ulNoisyCodeword hL hKL h enc U hU v 0 Q =
      ulNoiselessCodeword hL hKL h enc U hU v Q := by
  rw [ulNoisyCodeword_def, ulNoiselessCodeword_def, ulCodewordNoise_def]
  split_ifs <;> simp

/-- For every subset `Q` of cardinality `t + 1`, `ulNoiselessCodeword` is a valid codeword of size
`t + 1` with packet size `t`. -/
theorem isCodewordOfSize_ulNoiselessCodeword {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (v : Finset (Fin K) → Fin L → ℂ) {Q : Finset (Fin K)} (hQ : Q.card = t + 1) :
    IsCodewordOfSize enc (t + 1) (ulNoiselessCodeword hL hKL h enc U hU v Q) := by
  rw [isCodewordOfSize_iff]
  refine ⟨Q, fun n ↦ codewordSign U hU Q * (v Q ⬝ᵥ h (cyclicPrev Q n)),
    fun n ↦ Q.erase n, fun n ↦ qSchedule K t L hL hKL n (Q.erase n) U,
    hQ, fun n hn ↦ ?_, ?_⟩
  · rw [Finset.card_erase_of_mem hn, hQ]
    rfl
  · rw [ulNoiselessCodeword_def, codeword_def]
    refine Finset.sum_bij (fun l _ ↦ cyclicNext Q l) ?_ ?_ ?_ ?_
    · intro l hl
      exact cyclicNext_mem ⟨l, hl⟩
    · intro l₁ hl₁ l₂ hl₂ heq
      exact cyclicNext_injOn Q hl₁ hl₂ heq
    · intro n hn
      exact ⟨cyclicPrev Q n, cyclicPrev_mem ⟨n, hn⟩, cyclicNext_cyclicPrev hn⟩
    · intro l hl
      rw [cyclicPrev_cyclicNext hl, ulSubpacketTerm_def]

/-- For every `Q` of cardinality `t + 1`, `ulNoisyCodeword` at `nBS = 0` satisfies
`IsCodewordOfSize enc (t + 1)`. -/
theorem isCodewordOfSize_ulNoisyCodeword_zero {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (v : Finset (Fin K) → Fin L → ℂ) {Q : Finset (Fin K)} (hQ : Q.card = t + 1) :
    IsCodewordOfSize enc (t + 1) (ulNoisyCodeword hL hKL h enc U hU v 0 Q) := by
  rw [ulNoisyCodeword_zero_noise]
  exact isCodewordOfSize_ulNoiselessCodeword hL hKL h enc U hU v hQ

/-- BS linear receive-beamforming extractor mapping stage received signals to the noisy codeword
for any `(t + 1)`-subset `Q ⊆ U`. -/
noncomputable def bsExtractUlCodeword {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (v : Finset (Fin K) → Fin L → ℂ) (nBS : Finset (Fin K) → Fin L → ℂ)
    (Q : Finset (Fin K)) : ℂ :=
  if U.min' hU ∈ Q then
    v Q ⬝ᵥ ulStageReceived hL hKL h enc U nBS Q
  else
    ∑ j ∈ Q, v Q ⬝ᵥ ulStageReceived hL hKL h enc U nBS ((insert (U.min' hU) Q).erase j)

/-- Definitional expansion of `bsExtractUlCodeword`. -/
theorem bsExtractUlCodeword_def {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (v : Finset (Fin K) → Fin L → ℂ) (nBS : Finset (Fin K) → Fin L → ℂ)
    (Q : Finset (Fin K)) :
    bsExtractUlCodeword hL hKL h enc U hU v nBS Q =
      if U.min' hU ∈ Q then
        v Q ⬝ᵥ ulStageReceived hL hKL h enc U nBS Q
      else
        ∑ j ∈ Q, v Q ⬝ᵥ ulStageReceived hL hKL h enc U nBS ((insert (U.min' hU) Q).erase j) := by
  rfl

/-- BS codeword post-processor restricted strictly to the `numTransPerStage t L` received signals
indexed by `{ S // S ∈ stageTransmissions U hU t }`. -/
def bsExtractFromStageSignals {K t L : ℕ} (U : Finset (Fin K)) (hU : U.Nonempty)
    (v : Finset (Fin K) → Fin L → ℂ)
    (yStage : { S : Finset (Fin K) // S ∈ stageTransmissions U hU t } → Fin L → ℂ)
    (Q : Finset (Fin K)) (hQ : Q ∈ U.powersetCard (t + 1)) : ℂ :=
  if hmin : U.min' hU ∈ Q then
    v Q ⬝ᵥ yStage ⟨Q, mem_stageTransmissions.mpr
      ⟨(Finset.mem_powersetCard.mp hQ).1, (Finset.mem_powersetCard.mp hQ).2, hmin⟩⟩
  else
    ∑ j ∈ Q.attach, v Q ⬝ᵥ yStage ⟨(insert (U.min' hU) Q).erase j.1,
      insert_min'_erase_mem_stageTransmissions
        (mem_stageNonLeaderSubsets.mpr
          ⟨(Finset.mem_powersetCard.mp hQ).1, (Finset.mem_powersetCard.mp hQ).2, hmin⟩)
        j.2⟩

/-- `bsExtractFromStageSignals` applied to the stage's `stageTransmissions U hU t` slots coincides
with `bsExtractUlCodeword`. -/
theorem bsExtractFromStageSignals_eq_bsExtractUlCodeword {K t L : ℕ} (hL : 1 ≤ L)
    (hKL : t + L ≤ K) (h : Fin K → Fin L → ℂ)
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty)
    (v : Finset (Fin K) → Fin L → ℂ) (nBS : Finset (Fin K) → Fin L → ℂ)
    {Q : Finset (Fin K)} (hQ : Q ∈ U.powersetCard (t + 1)) :
    bsExtractFromStageSignals U hU v
        (fun S ↦ ulStageReceived hL hKL h enc U nBS S.1) Q hQ =
      bsExtractUlCodeword hL hKL h enc U hU v nBS Q := by
  rw [bsExtractFromStageSignals, bsExtractUlCodeword_def]
  by_cases hmin : U.min' hU ∈ Q
  · rw [dite_eq_left hmin, ite_eq_left_iff.mpr fun h ↦ absurd hmin h]
  · rw [dite_eq_right hmin, ite_eq_right_iff.mpr fun h ↦ absurd h hmin]
    exact Finset.sum_attach Q fun j ↦
      v Q ⬝ᵥ ulStageReceived hL hKL h enc U nBS ((insert (U.min' hU) Q).erase j)

/-- Unified stage extraction theorem: for any `(t + 1)`-subset `Q ∈ U.powersetCard (t + 1)` and
receive ZF vector `v Q`, `bsExtractUlCodeword` recovers `ulNoisyCodeword` in both Set `A` and
Set `B`. -/
theorem bsExtractUlCodeword_eq_ulNoisyCodeword {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {h : Fin K → Fin L → ℂ}
    (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    {U Q : Finset (Fin K)} (hU : U.Nonempty)
    (hQ : Q ∈ U.powersetCard (t + 1))
    {v : Finset (Fin K) → Fin L → ℂ} (hv : IsZFReceiveVec h U Q (v Q))
    (nBS : Finset (Fin K) → Fin L → ℂ) :
    bsExtractUlCodeword hL hKL h enc U hU v nBS Q =
      ulNoisyCodeword hL hKL h enc U hU v nBS Q := by
  obtain ⟨hQU, hQcard⟩ := Finset.mem_powersetCard.mp hQ
  rw [bsExtractUlCodeword_def]
  by_cases hmin : U.min' hU ∈ Q
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmin h]
    exact ul_setA_eq_ulNoisyCodeword hL hKL enc hU
      (mem_stageTransmissions.mpr ⟨hQU, hQcard, hmin⟩) hv nBS
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmin]
    exact ul_setB_eq_ulNoisyCodeword hL hKL enc hU
      (mem_stageNonLeaderSubsets.mpr ⟨hQU, hQcard, hmin⟩) hv nBS

/-- Totalized receive zero-forcing vector assignment for stage `U` and subset `Q` constructed from
general position of `h`. -/
noncomputable def stageZFReceiveVec {K t L : ℕ} {h : Fin K → Fin L → ℂ}
    (hGP : TauCeti.InGeneralPosition h) (U Q : Finset (Fin K)) : Fin L → ℂ := by
  classical
  exact
    if hUQ : Q ⊆ U ∧ U.card = t + L ∧ Q.card = t + 1 then
      zfReceiveVec hGP U Q hUQ.1 hUQ.2.1 hUQ.2.2
    else 0

/-- Definitional expansion of `stageZFReceiveVec` on valid `(t + 1)`-subsets of a `(t + L)`-user
stage `U`. -/
theorem stageZFReceiveVec_of_mem {K t L : ℕ} {h : Fin K → Fin L → ℂ}
    (hGP : TauCeti.InGeneralPosition h) {U Q : Finset (Fin K)}
    (hU : U.card = t + L) (hQ : Q ∈ U.powersetCard (t + 1)) :
    stageZFReceiveVec (t := t) hGP U Q =
      zfReceiveVec hGP U Q (Finset.mem_powersetCard.mp hQ).1 hU
        (Finset.mem_powersetCard.mp hQ).2 := by
  obtain ⟨hQU, hQcard⟩ := Finset.mem_powersetCard.mp hQ
  rw [stageZFReceiveVec, dite_eq_left ⟨hQU, hU, hQcard⟩]

/-- For any stage `U` of cardinality `t + L` and any `Q ∈ U.powersetCard (t + 1)`,
`stageZFReceiveVec hGP U Q` satisfies `IsZFReceiveVec h U Q`. -/
theorem isZFReceiveVec_stageZFReceiveVec {K t L : ℕ} {h : Fin K → Fin L → ℂ}
    (hGP : TauCeti.InGeneralPosition h) {U Q : Finset (Fin K)}
    (hU : U.card = t + L) (hQ : Q ∈ U.powersetCard (t + 1)) :
    IsZFReceiveVec h U Q (stageZFReceiveVec (t := t) hGP U Q) := by
  rw [stageZFReceiveVec_of_mem hGP hU hQ]
  exact zfReceiveVec_spec hGP U Q _ hU _

/-- Main uplink theorem for Stage 1: under general position of `h`, `1 ≤ t`, `1 ≤ L`, and
`t + L ≤ K`, there exist receive-ZF beamforming vectors `v` such that from the
`numTransPerStage t L` Stage-1 uplink transmissions, the BS extracts `ulNoisyCodeword` for all
`(t + L).choose (t + 1)` subsets `Q ∈ U₁.powersetCard (t + 1)` partitioned into sets `A` and `B`,
every noiseless codeword has size `t + 1`, and the achievable uplink NDT equals
`(K - t) / (t + L)`. -/
theorem theorem_ul_stageOne {K t L : ℕ} (ht : 1 ≤ t) (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {h : Fin K → Fin L → ℂ} (hGP : TauCeti.InGeneralPosition h) :
    let U₁ := stageOneUsers K t L hKL
    let hU₁ := stageOneUsers_nonempty hL hKL
    (stageTransmissions U₁ hU₁ t).card = numTransPerStage t L ∧
      stageTransmissions U₁ hU₁ t ∪ stageNonLeaderSubsets U₁ hU₁ t =
        U₁.powersetCard (t + 1) ∧
      (stageTransmissions U₁ hU₁ t).card + (stageNonLeaderSubsets U₁ hU₁ t).card =
        (t + L).choose (t + 1) ∧
      (∃ v : Finset (Fin K) → Fin L → ℂ,
        (∀ Q ∈ U₁.powersetCard (t + 1), IsZFReceiveVec h U₁ Q (v Q)) ∧
        (∀ (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
            (nBS : Finset (Fin K) → Fin L → ℂ) (Q : Finset (Fin K))
            (hQ : Q ∈ U₁.powersetCard (t + 1)),
          bsExtractFromStageSignals U₁ hU₁ v
              (fun S ↦ ulStageReceived hL hKL h enc U₁ nBS S.1) Q hQ =
            ulNoisyCodeword hL hKL h enc U₁ hU₁ v nBS Q) ∧
        (∀ (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
            (Q : Finset (Fin K)),
          Q ∈ U₁.powersetCard (t + 1) →
            IsCodewordOfSize enc (t + 1) (ulNoisyCodeword hL hKL h enc U₁ hU₁ v 0 Q))) ∧
      ndt K t L (totalTransmissions K t L) = ((K - t : ℕ) : ℝ) / ((t + L : ℕ) : ℝ) := by
  intro U₁ hU₁
  have hcard : U₁.card = t + L := card_stageOneUsers K t L hKL
  refine ⟨card_stageTransmissions hU₁ hcard,
    stageTransmissions_union_stageNonLeaderSubsets U₁ hU₁ t,
    card_stageTransmissions_add_card_stageNonLeaderSubsets hL hU₁ hcard, ?_,
    ndt_totalTransmissions_eq ht hL hKL⟩
  refine ⟨stageZFReceiveVec (t := t) hGP U₁,
    fun Q hQ ↦ isZFReceiveVec_stageZFReceiveVec hGP hcard hQ,
    fun enc nBS Q hQ ↦ ?_,
    fun enc Q hQ ↦ isCodewordOfSize_ulNoisyCodeword_zero hL hKL h enc U₁ hU₁ _
      (Finset.mem_powersetCard.mp hQ).2⟩
  rw [bsExtractFromStageSignals_eq_bsExtractUlCodeword hL hKL h enc U₁ hU₁ _ nBS hQ]
  exact bsExtractUlCodeword_eq_ulNoisyCodeword hL hKL enc hU₁ hQ
    (isZFReceiveVec_stageZFReceiveVec hGP hcard hQ) nBS

/-- Main uplink theorem across all `numStages K t L` stages: under general position of `h`,
`1 ≤ t`, `1 ≤ L`, and `t + L ≤ K`, there exist stagewise receive-ZF beamforming vectors `v U Q`
such that in every stage `U ∈ allStages K t L`, the BS extracts `ulNoisyCodeword` for all
`(t + 1)`-subsets `Q ⊆ U` from the `numTransPerStage t L` stage transmissions, every noiseless
codeword satisfies `IsCodewordOfSize enc (t + 1)`, and the total uplink NDT across
`totalTransmissions K t L` slots equals `(K - t) / (t + L)`. -/
theorem theorem_ul_allStages {K t L : ℕ} (ht : 1 ≤ t) (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {h : Fin K → Fin L → ℂ} (hGP : TauCeti.InGeneralPosition h) :
    (allStages K t L).card = numStages K t L ∧
      ndt K t L (totalTransmissions K t L) = ((K - t : ℕ) : ℝ) / ((t + L : ℕ) : ℝ) ∧
      ∃ v : Finset (Fin K) → Finset (Fin K) → Fin L → ℂ,
        ∀ (U : Finset (Fin K)) (hUmem : U ∈ allStages K t L),
          let hU := nonempty_of_mem_allStages hL hUmem
          (stageTransmissions U hU t).card = numTransPerStage t L ∧
            (∀ Q ∈ U.powersetCard (t + 1), IsZFReceiveVec h U Q (v U Q)) ∧
            (∀ (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
                (nBS : Finset (Fin K) → Fin L → ℂ) (Q : Finset (Fin K))
                (hQ : Q ∈ U.powersetCard (t + 1)),
              bsExtractFromStageSignals U hU (v U)
                  (fun S ↦ ulStageReceived hL hKL h enc U nBS S.1) Q hQ =
                ulNoisyCodeword hL hKL h enc U hU (v U) nBS Q) ∧
            (∀ (enc : Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
                (Q : Finset (Fin K)),
              Q ∈ U.powersetCard (t + 1) →
                IsCodewordOfSize enc (t + 1)
                  (ulNoisyCodeword hL hKL h enc U hU (v U) 0 Q)) := by
  refine ⟨card_allStages K t L, ndt_totalTransmissions_eq ht hL hKL,
    stageZFReceiveVec (t := t) hGP, fun U hUmem ↦ ?_⟩
  intro hU
  have hcard : U.card = t + L := mem_allStages.mp hUmem
  refine ⟨card_stageTransmissions hU hcard,
    fun Q hQ ↦ isZFReceiveVec_stageZFReceiveVec hGP hcard hQ,
    fun enc nBS Q hQ ↦ ?_,
    fun enc Q hQ ↦ isCodewordOfSize_ulNoisyCodeword_zero hL hKL h enc U hU _
      (Finset.mem_powersetCard.mp hQ).2⟩
  rw [bsExtractFromStageSignals_eq_bsExtractUlCodeword hL hKL h enc U hU _ nBS hQ]
  exact bsExtractUlCodeword_eq_ulNoisyCodeword hL hKL enc hU hQ
    (isZFReceiveVec_stageZFReceiveVec hGP hcard hQ) nBS

end MainUplinkTheorem

/-! ### 5. Illustrative uplink checks and genuine-channel noise disproof -/

section ExamplesAndCounterexample

private lemma subpacket_idx_eq_zero_three (q : Fin (numSubpacketsPerPacket 3 1 2)) :
    q = ⟨0, numSubpacketsPerPacket_pos (by decide) le_rfl⟩ := by
  ext
  have h1 : numSubpacketsPerPacket 3 1 2 = 1 := by rw [numSubpacketsPerPacket_def]; decide
  have hlt : (q : ℕ) < 1 := lt_of_lt_of_eq q.2 h1
  exact Nat.lt_one_iff.mp hlt

/-- Concrete transmitted uplink signals for `K = 3, t = 1, L = 2` on the two stage transmissions
`{0, 1}` and `{0, 2}` (corresponding to `{1, 2}` and `{1, 3}` in 1-indexed user notation). -/
theorem ul_example_three_users_signals
    (enc : Fin 3 → Finset (Fin 3) → Fin (numSubpacketsPerPacket 3 1 2) → ℂ) :
    let hL : 1 ≤ 2 := by decide
    let hKL : 1 + 2 ≤ 3 := le_rfl
    let U := stageOneUsers 3 1 2 hKL
    let q₀ : Fin (numSubpacketsPerPacket 3 1 2) :=
      ⟨0, numSubpacketsPerPacket_pos hL hKL⟩
    ulStageSignal hL hKL enc U {0, 1} 0 = enc 1 {0} q₀ ∧
      ulStageSignal hL hKL enc U {0, 1} 1 = enc 0 {1} q₀ ∧
      ulStageSignal hL hKL enc U {0, 1} 2 = - enc 1 {2} q₀ - enc 0 {2} q₀ ∧
      ulStageSignal hL hKL enc U {0, 2} 0 = enc 2 {0} q₀ ∧
      ulStageSignal hL hKL enc U {0, 2} 1 = - enc 2 {1} q₀ - enc 0 {1} q₀ ∧
      ulStageSignal hL hKL enc U {0, 2} 2 = enc 0 {2} q₀ := by
  intro hL hKL U q₀
  have hU0 : (0 : Fin 3) ∈ U := by simp [U]
  have hU1 : (1 : Fin 3) ∈ U := by simp [U]
  have hU2 : (2 : Fin 3) ∈ U := by simp [U]
  have hc01_0 : cyclicNext ({0, 1} : Finset (Fin 3)) 0 = 1 := by rw [cyclicNext_def]; decide
  have hc01_1 : cyclicNext ({0, 1} : Finset (Fin 3)) 1 = 0 := by rw [cyclicNext_def]; decide
  have hc02_0 : cyclicNext ({0, 2} : Finset (Fin 3)) 0 = 2 := by rw [cyclicNext_def]; decide
  have hc02_2 : cyclicNext ({0, 2} : Finset (Fin 3)) 2 = 0 := by rw [cyclicNext_def]; decide
  have hc12_1 : cyclicNext ({1, 2} : Finset (Fin 3)) 1 = 2 := by rw [cyclicNext_def]; decide
  have hc12_2 : cyclicNext ({1, 2} : Finset (Fin 3)) 2 = 1 := by rw [cyclicNext_def]; decide
  have he01_1 : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
  have he01_0 : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
  have he02_2 : ({0, 2} : Finset (Fin 3)).erase 2 = {0} := by decide
  have he02_0 : ({0, 2} : Finset (Fin 3)).erase 0 = {2} := by decide
  have he12_2 : ({1, 2} : Finset (Fin 3)).erase 2 = {1} := by decide
  have he12_1 : ({1, 2} : Finset (Fin 3)).erase 1 = {2} := by decide
  have hs2_0 : (insert (2 : Fin 3) ({0, 1} : Finset (Fin 3))).erase 0 = {1, 2} := by decide
  have hs2_1 : (insert (2 : Fin 3) ({0, 1} : Finset (Fin 3))).erase 1 = {0, 2} := by decide
  have hs1_0 : (insert (1 : Fin 3) ({0, 2} : Finset (Fin 3))).erase 0 = {1, 2} := by decide
  have hs1_2 : (insert (1 : Fin 3) ({0, 2} : Finset (Fin 3))).erase 2 = {0, 1} := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ulStageSignal_of_mem_of_mem hU0 (by decide), ulSubpacketTerm_def, hc01_0, he01_1]
    exact congrArg (enc 1 {0}) (subpacket_idx_eq_zero_three _)
  · rw [ulStageSignal_of_mem_of_mem hU1 (by decide), ulSubpacketTerm_def, hc01_1, he01_0]
    exact congrArg (enc 0 {1}) (subpacket_idx_eq_zero_three _)
  · rw [ulStageSignal_of_mem_of_notMem hU2 (by decide),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), hs2_0, hs2_1,
      ulSubpacketTerm_def, ulSubpacketTerm_def, hc12_2, he12_1, hc02_2, he02_0,
      subpacket_idx_eq_zero_three (qSchedule 3 1 2 hL hKL 1 {2} U),
      subpacket_idx_eq_zero_three (qSchedule 3 1 2 hL hKL 0 {2} U)]
    ring
  · rw [ulStageSignal_of_mem_of_mem hU0 (by decide), ulSubpacketTerm_def, hc02_0, he02_2]
    exact congrArg (enc 2 {0}) (subpacket_idx_eq_zero_three _)
  · rw [ulStageSignal_of_mem_of_notMem hU1 (by decide),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), hs1_0, hs1_2,
      ulSubpacketTerm_def, ulSubpacketTerm_def, hc12_1, he12_2, hc01_1, he01_0,
      subpacket_idx_eq_zero_three (qSchedule 3 1 2 hL hKL 2 {1} U),
      subpacket_idx_eq_zero_three (qSchedule 3 1 2 hL hKL 0 {1} U)]
    ring
  · rw [ulStageSignal_of_mem_of_mem hU2 (by decide), ulSubpacketTerm_def, hc02_2, he02_0]
    exact congrArg (enc 0 {2}) (subpacket_idx_eq_zero_three _)

/-- Noiseless uplink receive-beamforming combinations for `K = 3, t = 1, L = 2`, including the
two Set-`A` projections on `{0, 1}` and `{0, 2}` and the Set-`B` sum
`v {1, 2} ⬝ᵥ (yBS {0, 1} + yBS {0, 2}) = -(v {1, 2} ⬝ᵥ h 1) * C₂ - (v {1, 2} ⬝ᵥ h 2) * B₃`. -/
theorem ul_example_three_users_beamforming {h : Fin 3 → Fin 2 → ℂ}
    (enc : Fin 3 → Finset (Fin 3) → Fin (numSubpacketsPerPacket 3 1 2) → ℂ)
    {v : Finset (Fin 3) → Fin 2 → ℂ}
    (hv01 : IsZFReceiveVec h (stageOneUsers 3 1 2 le_rfl) {0, 1} (v {0, 1}))
    (hv02 : IsZFReceiveVec h (stageOneUsers 3 1 2 le_rfl) {0, 2} (v {0, 2}))
    (hv12 : IsZFReceiveVec h (stageOneUsers 3 1 2 le_rfl) {1, 2} (v {1, 2})) :
    let hL : 1 ≤ 2 := by decide
    let hKL : 1 + 2 ≤ 3 := le_rfl
    let U := stageOneUsers 3 1 2 hKL
    let q₀ : Fin (numSubpacketsPerPacket 3 1 2) :=
      ⟨0, numSubpacketsPerPacket_pos hL hKL⟩
    v {0, 1} ⬝ᵥ ulStageReceived hL hKL h enc U 0 {0, 1} =
        (v {0, 1} ⬝ᵥ h 0) * enc 1 {0} q₀ + (v {0, 1} ⬝ᵥ h 1) * enc 0 {1} q₀ ∧
      v {0, 2} ⬝ᵥ ulStageReceived hL hKL h enc U 0 {0, 2} =
        (v {0, 2} ⬝ᵥ h 0) * enc 2 {0} q₀ + (v {0, 2} ⬝ᵥ h 2) * enc 0 {2} q₀ ∧
      v {1, 2} ⬝ᵥ (ulStageReceived hL hKL h enc U 0 {0, 1} +
          ulStageReceived hL hKL h enc U 0 {0, 2}) =
        - (v {1, 2} ⬝ᵥ h 1) * enc 2 {1} q₀ - (v {1, 2} ⬝ᵥ h 2) * enc 1 {2} q₀ := by
  intro hL hKL U q₀
  have hU : U.Nonempty := stageOneUsers_nonempty hL hKL
  have hmin : U.min' hU = 0 := min'_stageOneUsers hL hKL hU
  have hUeq : U = {0, 1, 2} := by ext x; fin_cases x <;> simp [U]
  have hS01 : ({0, 1} : Finset (Fin 3)) ∈ stageTransmissions U hU 1 := by
    rw [mem_stageTransmissions, hmin, hUeq]
    decide
  have hS02 : ({0, 2} : Finset (Fin 3)) ∈ stageTransmissions U hU 1 := by
    rw [mem_stageTransmissions, hmin, hUeq]
    decide
  have hR12 : ({1, 2} : Finset (Fin 3)) ∈ stageNonLeaderSubsets U hU 1 := by
    rw [mem_stageNonLeaderSubsets, hmin, hUeq]
    decide
  have hc01_0 : cyclicNext ({0, 1} : Finset (Fin 3)) 0 = 1 := by rw [cyclicNext_def]; decide
  have hc01_1 : cyclicNext ({0, 1} : Finset (Fin 3)) 1 = 0 := by rw [cyclicNext_def]; decide
  have hc02_0 : cyclicNext ({0, 2} : Finset (Fin 3)) 0 = 2 := by rw [cyclicNext_def]; decide
  have hc02_2 : cyclicNext ({0, 2} : Finset (Fin 3)) 2 = 0 := by rw [cyclicNext_def]; decide
  have hc12_1 : cyclicNext ({1, 2} : Finset (Fin 3)) 1 = 2 := by rw [cyclicNext_def]; decide
  have hc12_2 : cyclicNext ({1, 2} : Finset (Fin 3)) 2 = 1 := by rw [cyclicNext_def]; decide
  have he01_1 : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
  have he01_0 : ({0, 1} : Finset (Fin 3)).erase 0 = {1} := by decide
  have he02_2 : ({0, 2} : Finset (Fin 3)).erase 2 = {0} := by decide
  have he02_0 : ({0, 2} : Finset (Fin 3)).erase 0 = {2} := by decide
  have he12_2 : ({1, 2} : Finset (Fin 3)).erase 2 = {1} := by decide
  have he12_1 : ({1, 2} : Finset (Fin 3)).erase 1 = {2} := by decide
  have hr1 : (insert (0 : Fin 3) ({1, 2} : Finset (Fin 3))).erase 1 = {0, 2} := by decide
  have hr2 : (insert (0 : Fin 3) ({1, 2} : Finset (Fin 3))).erase 2 = {0, 1} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [ul_setA_codeword_eq hL hKL enc hU hS01 hv01 0]
    simp only [Pi.zero_apply, dotProduct_zero, add_zero,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), ulSubpacketTerm_def,
      hc01_0, he01_1, hc01_1, he01_0,
      subpacket_idx_eq_zero_three (qSchedule 3 1 2 hL hKL 1 {0} U),
      subpacket_idx_eq_zero_three (qSchedule 3 1 2 hL hKL 0 {1} U)]
    rfl
  · rw [ul_setA_codeword_eq hL hKL enc hU hS02 hv02 0]
    simp only [Pi.zero_apply, dotProduct_zero, add_zero,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), ulSubpacketTerm_def,
      hc02_0, he02_2, hc02_2, he02_0,
      subpacket_idx_eq_zero_three (qSchedule 3 1 2 hL hKL 2 {0} U),
      subpacket_idx_eq_zero_three (qSchedule 3 1 2 hL hKL 0 {2} U)]
    rfl
  · have hsum := ul_setB_noiseless_eq hL hKL enc hU hR12 hv12
    rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hmin, hr1, hr2,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at hsum
    rw [dotProduct_add, add_comm (v {1, 2} ⬝ᵥ ulStageReceived hL hKL h enc U 0 {0, 1}), hsum,
      ulSubpacketTerm_def, ulSubpacketTerm_def, hc12_1, he12_2, hc12_2, he12_1,
      subpacket_idx_eq_zero_three (qSchedule 3 1 2 hL hKL 2 {1} U),
      subpacket_idx_eq_zero_three (qSchedule 3 1 2 hL hKL 1 {2} U)]
    ring

/-- Concrete stage, transmission, codeword-set, and uplink NDT parameters for the `K = 5, t = 2,
L = 3` network (`numStages = 1`, `numTransPerStage = 6`, `4` Set-`B` codewords, `10` total
codewords of size `3`, and `ndt = 3 / 5`). -/
theorem ul_example_five_users_ndt :
    numStages 5 2 3 = 1 ∧
      numTransPerStage 2 3 = 6 ∧
      (stageNonLeaderSubsets (stageOneUsers 5 2 3 le_rfl)
        (stageOneUsers_nonempty (K := 5) (t := 2) (L := 3) (by decide) le_rfl) 2).card = 4 ∧
      ndt 5 2 3 (totalTransmissions 5 2 3) = (3 : ℝ) / 5 := by
  refine ⟨by rw [numStages_def]; decide, by rw [numTransPerStage_def]; decide, ?_, ?_⟩
  · rw [card_stageNonLeaderSubsets (stageOneUsers_nonempty (K := 5) (t := 2) (L := 3)
      (by decide) le_rfl) (card_stageOneUsers 5 2 3 le_rfl)]
    decide
  · rw [ndt_totalTransmissions_eq (K := 5) (t := 2) (L := 3) (by decide) (by decide) le_rfl]
    norm_num

/-- Genuine-channel counterexample on `K = 3, t = 1, L = 2` and `h = vandermondeChannel 3 2`
refuting the unsummed single-noise term `v R ⬝ᵥ n₀` in Set `B` under constant nonzero BS slot
noise `nBS = fun _ ↦ n₀`. -/
theorem ul_setB_single_noise_disproof :
    let hL : 1 ≤ 2 := by decide
    let hKL : 1 + 2 ≤ 3 := le_rfl
    let h := vandermondeChannel 3 2
    let U := stageOneUsers 3 1 2 hKL
    let hU := stageOneUsers_nonempty hL hKL
    let R : Finset (Fin 3) := {1, 2}
    TauCeti.InGeneralPosition h ∧
      R ∈ stageNonLeaderSubsets U hU 1 ∧
      ∃ (vR : Fin 2 → ℂ) (n₀ : Fin 2 → ℂ),
        IsZFReceiveVec h U R vR ∧
          vR ⬝ᵥ n₀ ≠ 0 ∧
          ∀ (enc : Fin 3 → Finset (Fin 3) → Fin (numSubpacketsPerPacket 3 1 2) → ℂ),
            (∑ j ∈ R, vR ⬝ᵥ ulStageReceived hL hKL h enc U (fun _ ↦ n₀)
                ((insert (U.min' hU) R).erase j)) ≠
              (∑ k ∈ R, - (vR ⬝ᵥ h k) * ulSubpacketTerm hL hKL enc U R k) + vR ⬝ᵥ n₀ := by
  intro hL hKL h U hU R
  have hGP : TauCeti.InGeneralPosition h := inGeneralPosition_vandermondeChannel 3 2
  have hmin : U.min' hU = 0 := min'_stageOneUsers hL hKL hU
  have hUeq : U = {0, 1, 2} := by ext x; fin_cases x <;> simp [U]
  have hR : R ∈ stageNonLeaderSubsets U hU 1 := by
    rw [mem_stageNonLeaderSubsets, hmin, hUeq]
    decide
  have hQ : R ∈ U.powersetCard (1 + 1) := by
    rw [← stageTransmissions_union_stageNonLeaderSubsets U hU 1, Finset.mem_union]
    exact Or.inr hR
  let v : Finset (Fin 3) → Fin 2 → ℂ := stageZFReceiveVec (t := 1) hGP U
  have hvR : IsZFReceiveVec h U R (v R) :=
    isZFReceiveVec_stageZFReceiveVec hGP (card_stageOneUsers 3 1 2 hKL) hQ
  have hn0 : v R ⬝ᵥ h 1 ≠ 0 := hvR.dotProduct_ne_zero (by decide : (1 : Fin 3) ∈ R)
  refine ⟨hGP, hR, v R, h 1, hvR, hn0, fun enc hEq ↦ ?_⟩
  have hactual := ul_setB_const_noise_eq hL hKL enc hU hR hvR (h 1)
  have hdiff : (((1 + 1 : ℕ) : ℂ) * (v R ⬝ᵥ h 1)) = v R ⬝ᵥ h 1 :=
    add_left_cancel (hactual.symm.trans hEq)
  have hzero : v R ⬝ᵥ h 1 = 0 := by
    push_cast at hdiff
    linear_combination hdiff
  exact hn0 hzero

end ExamplesAndCounterexample

end Papers.arxiv_2402_00465
