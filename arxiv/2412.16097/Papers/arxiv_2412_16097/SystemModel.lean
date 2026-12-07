module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx,
   "Dual-Polarized Beyond Diagonal RIS", arXiv:2412.16097 (v2),
   https://arxiv.org/abs/2412.16097. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16097.Polarization
public import PaperLib.LinearAlgebra.Matrix.UnitaryBilinearExtremum

/-!
# Dual-Polarized RIS Scattering Attainment and LoS Scaling Laws

This module proves the exact variational received-power bounds and scattering-matrix attainability
for single-connected (D-RIS) and lossless beyond-diagonal RIS (BD-RIS) architectures, together with
all line-of-sight (LoS) received-power scaling laws, additive performance gaps, and asymptotic
BD-RIS gains from Sections II–III of Nerini and Clerckx, *Dual-Polarized Beyond Diagonal RIS*
(`arXiv:2412.16097v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_16097.isSingleConnectedRIS_diagonal`,
  `Papers.arxiv_2412_16097.norm_sq_cascadedChannel_le_singleReceivedPower`, and
  `Papers.arxiv_2412_16097.exists_isSingleConnectedRIS_norm_sq_cascadedChannel_eq`: tight upper
  bound and attainability of $P_R^{\mathrm{Single}}$ over diagonal unitary matrices.
- `Papers.arxiv_2412_16097.norm_sq_cascadedChannel_le_fullyReceivedPower`,
  `Papers.arxiv_2412_16097.exists_isLosslessRIS_norm_sq_cascadedChannel_eq`, and
  `Papers.arxiv_2412_16097.singleReceivedPower_le_fullyReceivedPower`: tight upper bound and
  attainability of $P_R^{\mathrm{Fully}}$ over unitary matrices $\mathrm{U}(N)$, and the ordering
  $P_R^{\mathrm{Single}} \le P_R^{\mathrm{Fully}}$.
- `Papers.arxiv_2412_16097.singleReceivedPower_of_isLoSChannel`,
  `Papers.arxiv_2412_16097.fullyReceivedPower_of_isLoSChannel`, and
  `Papers.arxiv_2412_16097.tendsto_uniLoSGain`: uni-polarized LoS scaling laws and gain $G = 1$.
- `Papers.arxiv_2412_16097.singleReceivedPower_polarizedChannel_same_of_isLoSChannel`,
  `Papers.arxiv_2412_16097.fullyReceivedPower_polarizedChannel_same_of_isLoSChannel`, and
  `Papers.arxiv_2412_16097.tendsto_sameLoSGain`: co-polarized LoS scaling laws and gain $G = 1$.
- `Papers.arxiv_2412_16097.singleReceivedPower_polarizedChannel_opposite_of_isLoSChannel`,
  `Papers.arxiv_2412_16097.fullyReceivedPower_polarizedChannel_of_isLoSChannel`,
  `Papers.arxiv_2412_16097.fullyReceivedPower_polarizedChannel_opposite_of_isLoSChannel`,
  `Papers.arxiv_2412_16097.losOppositeGain`, `Papers.arxiv_2412_16097.tendsto_oppositeLoSGain`,
  and
  `Papers.arxiv_2412_16097.fullyReceivedPower_sub_singleReceivedPower_opposite_of_isLoSChannel`:
  cross-polarized LoS scaling laws, asymptotic BD-RIS gain $G(\chi) = (1 + \chi)^2 / (4\chi)$,
  monotonicity, divergence as $\chi \to 0^+$, and additive performance gap.
- `Papers.arxiv_2412_16097.exists_nondegenerate_dualPolarized_los_witness`: unconditional
  non-degenerate witness for $N = 4$ and $\chi = 1 / 4$.

## Source correspondence

- Section III intro (`main.tex:178–195`),
  `\label{eq:gain}`: variational characterization of $P_R^{\mathrm{Single}}$ and
  $P_R^{\mathrm{Fully}}$.
- Section III-B (`\label{eq:same-los}`, `main.tex:234–244`), Section III-D
  (`\label{eq:single-oppo-los}`,
  `main.tex:270–300`), Table I (`\label{tab}` LoS row), Fig. 2 (`\label{fig:gain}` LoS curves),
  and Section IV Observation 1 (`main.tex:481–482`): LoS received-power scaling laws, BD-RIS gain,
  and additive performance gap.

## Formalization Notes

- In Section III-D (`main.tex:300`), the prose remarks that for $\chi = 0.1$ under
  opposite-polarization LoS channels one has $G = 3$; the exact value from
  `\label{eq:gain-oppo-los}` is $G(0.1) = (1 + 0.1)^2 / (4 \times 0.1) = 121 / 40 = 3.025$
  (`losOppositeGain_one_tenth`), so $3$ is a rounded numerical value in prose.
-/

public section

namespace Papers.arxiv_2412_16097

open scoped ComplexConjugate Matrix

/-! ## Section 1: Exact Variational Characterization of D-RIS and Fully-Connected BD-RIS -/

/-- A diagonal complex matrix whose diagonal entries all have unit modulus represents a
single-connected RIS scattering matrix. -/
theorem isSingleConnectedRIS_diagonal {N : ℕ} {d : Fin N → ℂ} (hd : ∀ n : Fin N, ‖d n‖ = 1) :
    IsSingleConnectedRIS (Matrix.diagonal d) :=
  isSingleConnectedRIS_iff.mpr ⟨Matrix.isDiag_diagonal d, Matrix.diagonal_mem_unitaryGroup hd⟩

/-- Any single-connected RIS scattering matrix achieves normalized received power at most
`singleReceivedPower hR hT`. -/
theorem norm_sq_cascadedChannel_le_singleReceivedPower {N : ℕ} (hR hT : Fin N → ℂ)
    {Θ : Matrix (Fin N) (Fin N) ℂ} (hΘ : IsSingleConnectedRIS Θ) :
    ‖cascadedChannel hR Θ hT‖ ^ 2 ≤ singleReceivedPower hR hT := by
  rcases isSingleConnectedRIS_iff.mp hΘ with ⟨hdiag, hU⟩
  rw [cascadedChannel_def, singleReceivedPower_def]
  exact Matrix.norm_sq_dotProduct_mulVec_le_of_isDiag_unitary hR hT hdiag hU

/-- There exists a single-connected RIS scattering matrix that attains
`singleReceivedPower hR hT`. -/
theorem exists_isSingleConnectedRIS_norm_sq_cascadedChannel_eq {N : ℕ} (hR hT : Fin N → ℂ) :
    ∃ Θ : Matrix (Fin N) (Fin N) ℂ,
      IsSingleConnectedRIS Θ ∧ ‖cascadedChannel hR Θ hT‖ ^ 2 = singleReceivedPower hR hT := by
  rcases Matrix.exists_isDiag_unitary_norm_sq_dotProduct_mulVec_eq hR hT with
    ⟨Θ, hdiag, hU, hpow⟩
  refine ⟨Θ, isSingleConnectedRIS_iff.mpr ⟨hdiag, hU⟩, ?_⟩
  rw [cascadedChannel_def, singleReceivedPower_def]
  exact hpow

/-- A unitary scattering matrix preserves the squared Euclidean norm of any complex channel
vector. -/
theorem sum_norm_sq_mulVec_of_isLosslessRIS {N : ℕ} {Θ : Matrix (Fin N) (Fin N) ℂ}
    (hΘ : IsLosslessRIS Θ) (v : Fin N → ℂ) :
    (∑ n : Fin N, ‖Θ.mulVec v n‖ ^ 2) = ∑ n : Fin N, ‖v n‖ ^ 2 :=
  Matrix.sum_norm_sq_mulVec_of_mem_unitaryGroup (isLosslessRIS_iff.mp hΘ) v

/-- Any lossless BD-RIS scattering matrix achieves normalized received power at most
`fullyReceivedPower hR hT`. -/
theorem norm_sq_cascadedChannel_le_fullyReceivedPower {N : ℕ} (hR hT : Fin N → ℂ)
    {Θ : Matrix (Fin N) (Fin N) ℂ} (hΘ : IsLosslessRIS Θ) :
    ‖cascadedChannel hR Θ hT‖ ^ 2 ≤ fullyReceivedPower hR hT := by
  rw [cascadedChannel_def, fullyReceivedPower_def]
  exact Matrix.norm_sq_dotProduct_mulVec_le_of_mem_unitaryGroup hR hT (isLosslessRIS_iff.mp hΘ)

/-- There exists a lossless BD-RIS scattering matrix whose cascaded channel equals the nonnegative
real product $\sqrt{\sum_n |h_{R,n}|^2} \sqrt{\sum_n |h_{T,n}|^2}$. -/
theorem exists_isLosslessRIS_cascadedChannel_eq_sqrt_fullyReceivedPower {N : ℕ}
    (hR hT : Fin N → ℂ) :
    ∃ Θ : Matrix (Fin N) (Fin N) ℂ,
      IsLosslessRIS Θ ∧
        cascadedChannel hR Θ hT = ((Real.sqrt (fullyReceivedPower hR hT) : ℝ) : ℂ) := by
  rcases Matrix.exists_mem_unitaryGroup_dotProduct_mulVec_eq hR hT with ⟨Θ, hU, hdot⟩
  refine ⟨Θ, isLosslessRIS_iff.mpr hU, ?_⟩
  rw [cascadedChannel_def, fullyReceivedPower_def]
  exact hdot

/-- There exists a lossless BD-RIS scattering matrix that attains `fullyReceivedPower hR hT`. -/
theorem exists_isLosslessRIS_norm_sq_cascadedChannel_eq {N : ℕ} (hR hT : Fin N → ℂ) :
    ∃ Θ : Matrix (Fin N) (Fin N) ℂ,
      IsLosslessRIS Θ ∧ ‖cascadedChannel hR Θ hT‖ ^ 2 = fullyReceivedPower hR hT := by
  rcases Matrix.exists_mem_unitaryGroup_norm_sq_dotProduct_mulVec_eq hR hT with ⟨Θ, hU, hpow⟩
  refine ⟨Θ, isLosslessRIS_iff.mpr hU, ?_⟩
  rw [cascadedChannel_def, fullyReceivedPower_def]
  exact hpow

/-- Maximum normalized received power of a single-connected RIS never exceeds that of a
fully-connected BD-RIS: $P_R^{\mathrm{Single}} \le P_R^{\mathrm{Fully}}$. -/
theorem singleReceivedPower_le_fullyReceivedPower {N : ℕ} (hR hT : Fin N → ℂ) :
    singleReceivedPower hR hT ≤ fullyReceivedPower hR hT := by
  rcases exists_isSingleConnectedRIS_norm_sq_cascadedChannel_eq hR hT with ⟨Θ, hΘ, hpow⟩
  rw [← hpow]
  exact norm_sq_cascadedChannel_le_fullyReceivedPower hR hT hΘ.isLosslessRIS

/-! ## Section 2: Line-of-Sight (LoS) Scaling Laws, Additive Gap, and BD-RIS Gain -/

/-- In a uni-polarized system with LoS channels, the single-connected RIS received power is
$P_R^{\mathrm{Single}} = N^2$. -/
theorem singleReceivedPower_of_isLoSChannel {N : ℕ} {hR hT : Fin N → ℂ}
    (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    singleReceivedPower hR hT = (N : ℝ) ^ 2 := by
  simp [singleReceivedPower_def, hhR.norm_eq_one, hhT.norm_eq_one]

/-- In a uni-polarized system with LoS channels, the fully-connected BD-RIS received power is
$P_R^{\mathrm{Fully}} = N^2$. -/
theorem fullyReceivedPower_of_isLoSChannel {N : ℕ} {hR hT : Fin N → ℂ}
    (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    fullyReceivedPower hR hT = (N : ℝ) ^ 2 := by
  simp [fullyReceivedPower_def, hhR.norm_sq_eq_one, hhT.norm_sq_eq_one, sq]

/-- In a uni-polarized system with LoS channels, the asymptotic BD-RIS gain over D-RIS as
$N \to \infty$ is $G = 1$. -/
theorem tendsto_uniLoSGain (hR hT : ∀ N : ℕ, Fin N → ℂ) (hhR : ∀ N, IsLoSChannel (hR N))
    (hhT : ∀ N, IsLoSChannel (hT N)) :
    Filter.Tendsto
      (fun N : ℕ ↦ fullyReceivedPower (hR N) (hT N) / singleReceivedPower (hR N) (hT N))
      Filter.atTop (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun N hN ↦ ?_⟩
  rw [fullyReceivedPower_of_isLoSChannel (hhR N) (hhT N),
    singleReceivedPower_of_isLoSChannel (hhR N) (hhT N)]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hN
  exact (div_self (pow_ne_zero 2 (ne_of_gt hNpos))).symm

/-- Squared norm $\|\mathbf{h}\|^2 = \frac{1 + \chi}{2} N$ of a dual-polarized LoS channel when $N$
is even. -/
theorem sum_norm_sq_polarizedChannel_of_isLoSChannel {N : ℕ} (hN : Even N) (pol : Polarization)
    {χ : ℝ} (hχ : 0 ≤ χ) {hTilde : Fin N → ℂ} (hh : IsLoSChannel hTilde) :
    (∑ n : Fin N, ‖polarizedChannel N pol χ hTilde n‖ ^ 2) = (1 + χ) / 2 * (N : ℝ) := by
  rw [sum_norm_sq_polarizedChannel pol hχ]
  simp only [hh.norm_sq_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    card_elementsOfPolarization N hN, cast_div_two_of_even hN]
  ring

/-- In a dual-polarized system where Tx and Rx have the same polarization and LoS channels, the
single-connected RIS received power is $P_R^{\mathrm{Single}} = \frac{(1 + \chi)^2}{4} N^2$. -/
theorem singleReceivedPower_polarizedChannel_same_of_isLoSChannel {N : ℕ} (hN : Even N)
    (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ) {hR hT : Fin N → ℂ}
    (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    singleReceivedPower (polarizedChannel N pol χ hR) (polarizedChannel N pol χ hT) =
      (1 + χ) ^ 2 / 4 * (N : ℝ) ^ 2 := by
  rw [singleReceivedPower_polarizedChannel_same pol hχ]
  simp only [norm_mul, hhR.norm_eq_one, hhT.norm_eq_one, mul_one, Finset.sum_const, nsmul_eq_mul,
    card_elementsOfPolarization N hN, cast_div_two_of_even hN]
  ring

/-- In a dual-polarized system with LoS channels and arbitrary Tx and Rx polarizations `polR`,
`polT`, the fully-connected BD-RIS received power is
$P_R^{\mathrm{Fully}} = \frac{(1 + \chi)^2}{4} N^2$. -/
theorem fullyReceivedPower_polarizedChannel_of_isLoSChannel {N : ℕ} (hN : Even N)
    (polR polT : Polarization) {χ : ℝ} (hχ : 0 ≤ χ) {hR hT : Fin N → ℂ}
    (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    fullyReceivedPower (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) =
      (1 + χ) ^ 2 / 4 * (N : ℝ) ^ 2 := by
  rw [fullyReceivedPower_def, sum_norm_sq_polarizedChannel_of_isLoSChannel hN polR hχ hhR,
    sum_norm_sq_polarizedChannel_of_isLoSChannel hN polT hχ hhT]
  ring

/-- In a dual-polarized system where Tx and Rx have the same polarization and LoS channels, the
fully-connected BD-RIS received power is $P_R^{\mathrm{Fully}} = \frac{(1 + \chi)^2}{4} N^2$. -/
theorem fullyReceivedPower_polarizedChannel_same_of_isLoSChannel {N : ℕ} (hN : Even N)
    (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ) {hR hT : Fin N → ℂ}
    (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    fullyReceivedPower (polarizedChannel N pol χ hR) (polarizedChannel N pol χ hT) =
      (1 + χ) ^ 2 / 4 * (N : ℝ) ^ 2 :=
  fullyReceivedPower_polarizedChannel_of_isLoSChannel hN pol pol hχ hhR hhT

/-- When Tx and Rx have the same polarization and LoS channels, the asymptotic BD-RIS gain over
D-RIS as $N = 2M \to \infty$ is $G = 1$. -/
theorem tendsto_sameLoSGain (pol : Polarization) {χ : ℝ} (hχ : 0 ≤ χ)
    (hR hT : ∀ N : ℕ, Fin N → ℂ) (hhR : ∀ N, IsLoSChannel (hR N))
    (hhT : ∀ N, IsLoSChannel (hT N)) :
    Filter.Tendsto
      (fun M : ℕ ↦
        fullyReceivedPower (polarizedChannel (2 * M) pol χ (hR (2 * M)))
            (polarizedChannel (2 * M) pol χ (hT (2 * M))) /
          singleReceivedPower (polarizedChannel (2 * M) pol χ (hR (2 * M)))
            (polarizedChannel (2 * M) pol χ (hT (2 * M))))
      Filter.atTop (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun M hM ↦ ?_⟩
  have hEven : Even (2 * M) := even_two_mul M
  rw [fullyReceivedPower_polarizedChannel_same_of_isLoSChannel hEven pol hχ (hhR _) (hhT _),
    singleReceivedPower_polarizedChannel_same_of_isLoSChannel hEven pol hχ (hhR _) (hhT _)]
  have hMpos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by decide : 0 < 2) (Nat.succ_le_iff.mp hM)
  have hne : (1 + χ) ^ 2 / 4 * ((2 * M : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
  exact (div_self hne).symm

/-- In a dual-polarized system where Tx and Rx have opposite polarizations and LoS channels, the
single-connected RIS received power is $P_R^{\mathrm{Single}} = \chi N^2$. -/
theorem singleReceivedPower_polarizedChannel_opposite_of_isLoSChannel {N : ℕ}
    {polR polT : Polarization} (hpol : polR = polT.opposite) {χ : ℝ} (hχ : 0 ≤ χ)
    {hR hT : Fin N → ℂ} (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    singleReceivedPower (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) =
      χ * (N : ℝ) ^ 2 := by
  rw [singleReceivedPower_polarizedChannel_opposite hpol hχ,
    singleReceivedPower_of_isLoSChannel hhR hhT]

/-- In a dual-polarized system where Tx and Rx have opposite polarizations and LoS channels, the
fully-connected BD-RIS received power is $P_R^{\mathrm{Fully}} = \frac{(1 + \chi)^2}{4} N^2$. -/
theorem fullyReceivedPower_polarizedChannel_opposite_of_isLoSChannel {N : ℕ} (hN : Even N)
    (polT : Polarization) {χ : ℝ} (hχ : 0 ≤ χ) {hR hT : Fin N → ℂ}
    (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    fullyReceivedPower (polarizedChannel N polT.opposite χ hR) (polarizedChannel N polT χ hT) =
      (1 + χ) ^ 2 / 4 * (N : ℝ) ^ 2 :=
  fullyReceivedPower_polarizedChannel_of_isLoSChannel hN polT.opposite polT hχ hhR hhT

/-- Additive received-power gap between fully-connected BD-RIS and single-connected D-RIS under
opposite Tx and Rx polarizations and LoS channels:
$P_R^{\mathrm{Fully}} - P_R^{\mathrm{Single}} = \frac{(1 - \chi)^2}{4} N^2$. -/
theorem fullyReceivedPower_sub_singleReceivedPower_opposite_of_isLoSChannel {N : ℕ} (hN : Even N)
    {polR polT : Polarization} (hpol : polR = polT.opposite) {χ : ℝ} (hχ : 0 ≤ χ)
    {hR hT : Fin N → ℂ} (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    fullyReceivedPower (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) -
        singleReceivedPower (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) =
      (1 - χ) ^ 2 / 4 * (N : ℝ) ^ 2 := by
  rw [fullyReceivedPower_polarizedChannel_of_isLoSChannel hN polR polT hχ hhR hhT,
    singleReceivedPower_polarizedChannel_opposite_of_isLoSChannel hpol hχ hhR hhT]
  ring

/-- Under opposite Tx and Rx polarizations and LoS channels with $N > 0$, the fully-connected
BD-RIS and single-connected D-RIS received powers differ if and only if $\chi \ne 1$. -/
theorem singleReceivedPower_lt_fullyReceivedPower_opposite_iff {N : ℕ} (hN : Even N)
    (hNpos : 0 < N) {polR polT : Polarization} (hpol : polR = polT.opposite) {χ : ℝ}
    (hχ : 0 ≤ χ) {hR hT : Fin N → ℂ} (hhR : IsLoSChannel hR) (hhT : IsLoSChannel hT) :
    singleReceivedPower (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) <
        fullyReceivedPower (polarizedChannel N polR χ hR) (polarizedChannel N polT χ hT) ↔
      χ ≠ 1 := by
  have hgap :=
    fullyReceivedPower_sub_singleReceivedPower_opposite_of_isLoSChannel hN hpol hχ hhR hhT
  have hNreal : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    positivity
  constructor
  · intro hlt h1
    subst h1
    linarith
  · intro hne
    have hsq : 0 < (1 - χ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
    have hpos : 0 < (1 - χ) ^ 2 / 4 * (N : ℝ) ^ 2 := by positivity
    linarith

/-- For $N > 0$, the additive LoS performance gap $\chi \mapsto \frac{(1 - \chi)^2}{4} N^2$ is
strictly decreasing on $[0, 1]$ (equivalently, strictly increasing as $\chi$ decreases). -/
theorem strictAntiOn_losOppositeGap {N : ℕ} (hNpos : 0 < N) :
    StrictAntiOn (fun χ : ℝ ↦ (1 - χ) ^ 2 / 4 * (N : ℝ) ^ 2) (Set.Icc 0 1) := by
  intro a ha b hb hab
  have hNsq : (0 : ℝ) < (N : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    positivity
  have hdiff : (1 - a) ^ 2 - (1 - b) ^ 2 = (b - a) * ((1 - a) + (1 - b)) := by ring
  have hsum_pos : 0 < (1 - a) + (1 - b) := by linarith [ha.2, hb.2]
  have hsq_lt : (1 - b) ^ 2 < (1 - a) ^ 2 := by
    have hmul : 0 < (b - a) * ((1 - a) + (1 - b)) := mul_pos (sub_pos.mpr hab) hsum_pos
    linarith
  nlinarith

/-- The BD-RIS over D-RIS received-power gain $G(\chi) = \frac{(1 + \chi)^2}{4\chi}$ under opposite
Tx and Rx polarizations and LoS channels. -/
noncomputable def losOppositeGain (χ : ℝ) : ℝ :=
  (1 + χ) ^ 2 / (4 * χ)

/-- Unfolding lemma for `losOppositeGain`. -/
theorem losOppositeGain_def (χ : ℝ) :
    losOppositeGain χ = (1 + χ) ^ 2 / (4 * χ) := by
  rfl

/-- When Tx and Rx have opposite polarizations and LoS channels, the ratio of fully-connected
BD-RIS received power to single-connected D-RIS received power converges to `losOppositeGain χ` as
$N = 2M \to \infty$. -/
theorem tendsto_oppositeLoSGain {polR polT : Polarization} (hpol : polR = polT.opposite)
    {χ : ℝ} (hχ : 0 < χ) (hR hT : ∀ N : ℕ, Fin N → ℂ)
    (hhR : ∀ N, IsLoSChannel (hR N)) (hhT : ∀ N, IsLoSChannel (hT N)) :
    Filter.Tendsto
      (fun M : ℕ ↦
        fullyReceivedPower (polarizedChannel (2 * M) polR χ (hR (2 * M)))
            (polarizedChannel (2 * M) polT χ (hT (2 * M))) /
          singleReceivedPower (polarizedChannel (2 * M) polR χ (hR (2 * M)))
            (polarizedChannel (2 * M) polT χ (hT (2 * M))))
      Filter.atTop (nhds (losOppositeGain χ)) := by
  refine tendsto_const_nhds.congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨1, fun M hM ↦ ?_⟩
  have hEven : Even (2 * M) := even_two_mul M
  rw [fullyReceivedPower_polarizedChannel_of_isLoSChannel hEven polR polT (le_of_lt hχ)
      (hhR _) (hhT _),
    singleReceivedPower_polarizedChannel_opposite_of_isLoSChannel hpol (le_of_lt hχ)
      (hhR _) (hhT _),
    losOppositeGain_def]
  have hMpos : (0 : ℝ) < ((2 * M : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by decide : 0 < 2) (Nat.succ_le_iff.mp hM)
  have hMsq : ((2 * M : ℕ) : ℝ) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hMpos)
  have hχne : χ ≠ 0 := ne_of_gt hχ
  field_simp

/-- The opposite-polarization LoS BD-RIS gain satisfies $G(\chi) \ge 1$ for all $\chi > 0$. -/
theorem one_le_losOppositeGain {χ : ℝ} (hχ : 0 < χ) : 1 ≤ losOppositeGain χ := by
  rw [losOppositeGain_def, le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1 - χ)]

/-- The opposite-polarization LoS BD-RIS gain satisfies $G(\chi) > 1$ whenever $0 < \chi < 1$. -/
theorem one_lt_losOppositeGain {χ : ℝ} (hχ₀ : 0 < χ) (hχ₁ : χ < 1) :
    1 < losOppositeGain χ := by
  rw [losOppositeGain_def, lt_div_iff₀ (by positivity)]
  have hsq : 0 < (1 - χ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hχ₁)
  linarith

@[simp]
theorem losOppositeGain_one : losOppositeGain 1 = 1 := by
  norm_num [losOppositeGain_def]

/-- The opposite-polarization LoS BD-RIS gain $G(\chi) = (1 + \chi)^2 / (4\chi)$ is strictly
decreasing on $(0, 1]$. -/
theorem strictAntiOn_losOppositeGain : StrictAntiOn losOppositeGain (Set.Ioc 0 1) := by
  intro a ha b hb hab
  rcases ha with ⟨ha0, _⟩
  rcases hb with ⟨hb0, hb1⟩
  have hdiff : losOppositeGain a - losOppositeGain b =
      (b - a) * (1 - a * b) / (4 * a * b) := by
    rw [losOppositeGain_def, losOppositeGain_def]
    field_simp [ne_of_gt ha0, ne_of_gt hb0]
    ring
  have hab_lt_one : a * b < 1 := by
    calc
      a * b ≤ a * 1 := mul_le_mul_of_nonneg_left hb1 (le_of_lt ha0)
      _ = a := mul_one a
      _ < 1 := lt_of_lt_of_le hab hb1
  have hpos : 0 < (b - a) * (1 - a * b) / (4 * a * b) :=
    div_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hab_lt_one)) (by positivity)
  linarith

/-- As $\chi \to 0^+$, the opposite-polarization LoS BD-RIS gain $G(\chi)$ tends to $+\infty$. -/
theorem tendsto_losOppositeGain_nhdsGT_zero :
    Filter.Tendsto losOppositeGain (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max B 1
  have hM : 0 < M := lt_max_of_lt_right zero_lt_one
  let δ : ℝ := 1 / (4 * M)
  have hδ : 0 < δ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ] with χ hχ
  rcases hχ with ⟨hχ0, hχδ⟩
  have h1 : B ≤ M := le_max_left B 1
  have h2 : M ≤ 1 / (4 * χ) := by
    rw [le_div_iff₀ (by positivity)]
    have h4 : 4 * χ < 1 / M := by
      calc
        4 * χ < 4 * δ := mul_lt_mul_of_pos_left hχδ (by positivity)
        _ = 1 / M := by
          dsimp [δ]
          ring
    have h5 := (lt_div_iff₀ hM).mp h4
    linarith
  have h3 : 1 / (4 * χ) ≤ losOppositeGain χ := by
    rw [losOppositeGain_def]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [sq_nonneg χ]
  exact h1.trans (h2.trans h3)

/-- Exact evaluation of the opposite-polarization LoS BD-RIS gain at $\chi = 1 / 10$:
$G(1 / 10) = 121 / 40 = 3.025$. -/
theorem losOppositeGain_one_tenth : losOppositeGain (1 / 10) = 121 / 40 := by
  norm_num [losOppositeGain_def]

/-! ## Section 3: Non-Degenerate Intended-Domain Witnesses -/

/-- Unconditional non-degenerate dual-polarized LoS witness for $N = 4$ and $\chi = 1 / 4$:
there exist non-constant unit-modulus LoS channels `hR, hT : Fin 4 → ℂ`, opposite polarizations,
a single-connected D-RIS scattering matrix `ΘS` attaining `singleReceivedPower = 4`, and a
lossless BD-RIS scattering matrix `ΘF` attaining `fullyReceivedPower = 25 / 4 > 4`. -/
theorem exists_nondegenerate_dualPolarized_los_witness :
    ∃ (hR hT : Fin 4 → ℂ) (polR polT : Polarization) (ΘS ΘF : Matrix (Fin 4) (Fin 4) ℂ),
      IsLoSChannel hR ∧ IsLoSChannel hT ∧
        (∃ i j : Fin 4, hR i ≠ hR j) ∧ (∃ i j : Fin 4, hT i ≠ hT j) ∧
        polR = polT.opposite ∧
        IsSingleConnectedRIS ΘS ∧
        ‖cascadedChannel (polarizedChannel 4 polR (1 / 4) hR) ΘS
            (polarizedChannel 4 polT (1 / 4) hT)‖ ^ 2 =
          singleReceivedPower (polarizedChannel 4 polR (1 / 4) hR)
            (polarizedChannel 4 polT (1 / 4) hT) ∧
        singleReceivedPower (polarizedChannel 4 polR (1 / 4) hR)
          (polarizedChannel 4 polT (1 / 4) hT) = 4 ∧
        IsLosslessRIS ΘF ∧
        ‖cascadedChannel (polarizedChannel 4 polR (1 / 4) hR) ΘF
            (polarizedChannel 4 polT (1 / 4) hT)‖ ^ 2 =
          fullyReceivedPower (polarizedChannel 4 polR (1 / 4) hR)
            (polarizedChannel 4 polT (1 / 4) hT) ∧
        fullyReceivedPower (polarizedChannel 4 polR (1 / 4) hR)
          (polarizedChannel 4 polT (1 / 4) hT) = 25 / 4 ∧
        (4 : ℝ) <
          fullyReceivedPower (polarizedChannel 4 polR (1 / 4) hR)
            (polarizedChannel 4 polT (1 / 4) hT) := by
  let hR : Fin 4 → ℂ := fun n ↦ if n = 0 then (1 : ℂ) else -1
  let hT : Fin 4 → ℂ := fun n ↦ if n = 0 then (1 : ℂ) else Complex.I
  have hhR : IsLoSChannel hR := by
    rw [isLoSChannel_def]
    intro n
    dsimp [hR]
    split_ifs <;> simp
  have hhT : IsLoSChannel hT := by
    rw [isLoSChannel_def]
    intro n
    dsimp [hT]
    split_ifs <;> simp
  have hR_nonconst : ∃ i j : Fin 4, hR i ≠ hR j :=
    ⟨0, 1, by simp [hR]; norm_num⟩
  have hT_nonconst : ∃ i j : Fin 4, hT i ≠ hT j :=
    ⟨0, 1, by simp [hT, Complex.ext_iff]⟩
  have hχ : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hEven : Even (4 : ℕ) := ⟨2, rfl⟩
  have hpol : Polarization.horizontal = Polarization.vertical.opposite :=
    Polarization.opposite_vertical.symm
  rcases exists_isSingleConnectedRIS_norm_sq_cascadedChannel_eq
      (polarizedChannel 4 .horizontal (1 / 4) hR)
      (polarizedChannel 4 .vertical (1 / 4) hT) with
    ⟨ΘS, hΘS, hpowS⟩
  rcases exists_isLosslessRIS_norm_sq_cascadedChannel_eq
      (polarizedChannel 4 .horizontal (1 / 4) hR)
      (polarizedChannel 4 .vertical (1 / 4) hT) with
    ⟨ΘF, hΘF, hpowF⟩
  have hS_eq :
      singleReceivedPower (polarizedChannel 4 .horizontal (1 / 4) hR)
        (polarizedChannel 4 .vertical (1 / 4) hT) = 4 := by
    rw [singleReceivedPower_polarizedChannel_opposite_of_isLoSChannel hpol hχ hhR hhT]
    norm_num
  have hF_eq :
      fullyReceivedPower (polarizedChannel 4 .horizontal (1 / 4) hR)
        (polarizedChannel 4 .vertical (1 / 4) hT) = 25 / 4 := by
    rw [fullyReceivedPower_polarizedChannel_of_isLoSChannel hEven .horizontal .vertical hχ hhR hhT]
    norm_num
  refine ⟨hR, hT, .horizontal, .vertical, ΘS, ΘF, hhR, hhT, hR_nonconst, hT_nonconst, hpol,
    hΘS, hpowS, hS_eq, hΘF, hpowF, hF_eq, ?_⟩
  linarith

end Papers.arxiv_2412_16097
