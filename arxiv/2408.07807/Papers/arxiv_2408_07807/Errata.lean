module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadaf ul Zuhra, Samir M. Perlaza, H.
   Vincent Poor, Mikael Skoglund, "Simultaneous Information and Energy Transmission with Short
   Packets and Finite Constellations", arXiv:2408.07807 (v1), https://arxiv.org/abs/2408.07807.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07807.Impossibility
public import Papers.arxiv_2408_07807.LayeredConstellation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Counterexamples for Source Statement Discrepancies in Short-Packet SIET

This module constructs genuine finite-constellation block codes (`NMXCode`) and multi-ring PSK
layered codes (`LayeredCode`) witnessing the mathematical discrepancies in literal source
statements of `arXiv:2408.07807v1` under the paper's standing assumptions, confirming the necessity
of the hypotheses and formulations established in `Impossibility.lean` and
`LayeredConstellation.lean`.

## Main declarations

- `Papers.arxiv_2408_07807.counterexample_dep_factor_m_ge_three`: a constant-composition
  $4$-codeword BPSK code over $\{1, -1\} \subset \mathbb{C}$ showing that the $(M - 1)$ factor in
  the DEP converse fails at $M = 4$ (exceeding $1$ while `avgDEP` $\le 1$).
- `Papers.arxiv_2408_07807.counterexample_energy_upper_delta_one`: a constant-composition BPSK
  code showing that $B \le e_{\mathscr{C}}$ fails at $\delta = 1$.
- `Papers.arxiv_2408_07807.counterexample_quantile_energy_boundary`: a two-codeword layered code
  over $\{2, 1\} \subset \mathbb{C}$ with $\delta = 1 / 2 < 1$ showing that the non-strict quantile
  index $\min \{j \mid \delta \le F(j)\}$ violates $B \le \bar{e}_{j^+}$, whereas the strict
  quantile index $\min \{j \mid \delta < F(j)\}$ satisfies it.
- `Papers.arxiv_2408_07807.counterexample_amplitude_difference_sign`: an explicit two-ring
  `LayeredFamilyParams 2` witness refuting the unreversed sign $A_{c+1} - A_c \ge r_{c+1} + r_c$.
- `Papers.arxiv_2408_07807.counterexample_lemma_lc_without_disjointness`: a single-ring PSK
  `LayeredCode` showing that the intra-layer packing bound fails without pairwise disjointness of
  intra-ring symbol disks (`HasDisjointLayerDisks`).
- `Papers.arxiv_2408_07807.counterexample_lemma_amplitude_c_eq`: a constant-composition
  `LayeredCode` showing that an $(n, M, \mathcal{X}, \epsilon, B, \delta)$-code satisfies
  $\mathbf{1}_{\{e_{\mathscr{C}} < B\}} \le \delta$ rather than equality.

## Source correspondence

- `impossibility.tex` / `impossibility_proofs.tex`: `\label{EqeImp}`,
  `\label{EqboundDEP}` (`counterexample_dep_factor_m_ge_three`); `\label{EqBImp}`
  (`counterexample_energy_upper_delta_one`); `\label{LemmaBnew}`,
  `\label{Eqjplus}` (`counterexample_quantile_energy_boundary`).
- `achievability.tex`: `\label{EqAmplitudesDifference}`
  (`counterexample_amplitude_difference_sign`); `\label{EqTheoremB2}`
  (`counterexample_quantile_energy_boundary`).
- `lemmas_achievability.tex`: `\label{LemmaAmplitudeC}`, `\label{Eq266}`
  (`counterexample_lemma_amplitude_c_eq`); `\label{LemmaBAchievable}`, `\label{EqBAchievable}`
  (`counterexample_quantile_energy_boundary`).
- `misc_lemmas_dep.tex`: `\label{LemmaLc}`, `\label{Eq159n}`
  (`counterexample_lemma_lc_without_disjointness`).

## Formalization Notes

All six theorems in this module provide genuine-carrier counterexamples corresponding to the
statement discrepancies documented in `README.md#formalization-notes` for `arXiv:2408.07807v1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_07807

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

/-! ### Helper Constructions and Estimates -/

private lemma neg_one_ne_one_complex : (-1 : ℂ) ≠ 1 := by
  intro h; have hre := congrArg Complex.re h; norm_num at hre

private lemma half_sub_half_mul_le_gaussianQ {x : ℝ} (hx : 0 ≤ x) :
    1 / 2 - x / 2 ≤ gaussianQ x := by
  rw [gaussianQ_eq_half_sub_intervalIntegral]
  have hint_le : ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) ≤ x := by
    calc
      ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2)
        ≤ ∫ _u in (0 : ℝ)..x, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hx
            ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)).intervalIntegrable 0 x)
            intervalIntegrable_const fun u _ ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
      _ = x := by simp
  have hsqrt_gt : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)).symm.trans_le
      (Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three]))
  have hinv_le : (Real.sqrt (2 * Real.pi))⁻¹ ≤ (1 / 2 : ℝ) :=
    one_div (2 : ℝ) ▸ inv_anti₀ two_pos hsqrt_gt
  have hint_nonneg : 0 ≤ ∫ u in (0 : ℝ)..x, Real.exp (-u ^ 2 / 2) :=
    intervalIntegral.integral_nonneg hx fun u _ ↦ (Real.exp_pos _).le
  linarith [mul_le_mul hinv_le hint_le hint_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma isFarthestNeighbor_bpsk :
    IsFarthestNeighbor ({1, -1} : Finset ℂ) (fun x ↦ -x) := by
  have h1 : (1 : ℂ) ≠ -1 := neg_one_ne_one_complex.symm
  rw [isFarthestNeighbor_iff]
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · refine ⟨Finset.mem_erase.mpr ⟨neg_one_ne_one_complex, by simp⟩, fun x' hx' ↦ ?_⟩
    rcases Finset.mem_erase.mp hx' with ⟨hne, hmem⟩
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · exact (hne rfl).elim
    · rw [Finset.mem_singleton.mp hmem']
  · rw [Finset.mem_singleton.mp hx']
    refine ⟨Finset.mem_erase.mpr ⟨by simpa using h1, by simp⟩, fun x' hx' ↦ ?_⟩
    rcases Finset.mem_erase.mp hx' with ⟨hne, hmem⟩
    rcases Finset.mem_insert.mp hmem with rfl | hmem'
    · simp
    · exact (hne (Finset.mem_singleton.mp hmem')).elim

private def bpskFourWord : Fin 4 → Fin 4 → ℂ
  | 0 => ![1, 1, -1, -1]
  | 1 => ![1, -1, 1, -1]
  | 2 => ![-1, 1, 1, -1]
  | 3 => ![-1, -1, 1, 1]

private def bpskFourCode : NMXCode 4 4 ({1, -1} : Finset ℂ) where
  codeword := bpskFourWord
  codeword_mem := fun i m ↦ by fin_cases i <;> fin_cases m <;> simp [bpskFourWord]
  codeword_injective := fun i j hij ↦ by
    have h0 := congrFun hij 0; have h1 := congrFun hij 1
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | exact (neg_one_ne_one_complex h0).elim
      | exact (neg_one_ne_one_complex h0.symm).elim
      | exact (neg_one_ne_one_complex h1).elim
      | exact (neg_one_ne_one_complex h1.symm).elim
  decodingRegion := fun i ↦ if i = 0 then Set.univ else ∅
  measurableSet_decodingRegion := fun i ↦ by by_cases hi : i = 0 <;> simp [hi]
  disjoint_decodingRegion := fun i j hij ↦ by
    by_cases hi : i = 0
    · subst hi; simp [hij.symm]
    · simp [hi]

private lemma codewordType_bpskFourCode_one (i : Fin 4) :
    codewordType bpskFourCode i 1 = 1 / 2 := by
  have h1 : (-1 : ℂ) ≠ 1 := neg_one_ne_one_complex
  rw [codewordType_eq_sum_boole, Fin.sum_univ_four]
  fin_cases i <;> simp [bpskFourCode, bpskFourWord, h1] <;> norm_num

private lemma codewordType_bpskFourCode_neg_one (i : Fin 4) :
    codewordType bpskFourCode i (-1) = 1 / 2 := by
  have hsum := sum_codewordType (by decide : 0 < 4) bpskFourCode i
  rw [Finset.sum_pair neg_one_ne_one_complex.symm, codewordType_bpskFourCode_one] at hsum
  linarith

private lemma codeType_bpskFourCode_one : codeType bpskFourCode 1 = 1 / 2 := by
  rw [codeType_def]; simp_rw [codewordType_bpskFourCode_one]; norm_num

private lemma codeType_bpskFourCode_neg_one : codeType bpskFourCode (-1) = 1 / 2 := by
  rw [codeType_def]; simp_rw [codewordType_bpskFourCode_neg_one]; norm_num

private lemma isConstantComposition_bpskFourCode : IsConstantComposition bpskFourCode := by
  rw [isConstantComposition_iff]; intro i x hx
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · rw [codewordType_bpskFourCode_one, codeType_bpskFourCode_one]
  · rw [Finset.mem_singleton.mp hx', codewordType_bpskFourCode_neg_one,
      codeType_bpskFourCode_neg_one]

/-! ### Counterexamples to Literal Source Claims -/

/-- Counterexample at $M = 4$ showing that the literal $(M - 1)$ prefactor in the constant
composition DEP lower bound can exceed $1$ (and hence exceed $\epsilon = 1 \ge \gamma(\mathscr{C})$)
for a genuine constant-composition $(4, 4, \{1, -1\})$-code over the complex AWGN channel. -/
theorem counterexample_dep_factor_m_ge_three :
    ∃ C : NMXCode 4 4 ({1, -1} : Finset ℂ),
      IsConstantComposition C ∧
      IsFarthestNeighbor ({1, -1} : Finset ℂ) (fun x ↦ -x) ∧
      IsNMEDCode 20 1 1 C 1 0 1 ∧
      (1 : ℝ) < ((4 : ℝ) - 1) *
        gaussianQ (Real.sqrt ((∑ x ∈ ({1, -1} : Finset ℂ),
          (4 : ℝ) * codeType C x * ‖x - (-x)‖ ^ 2) / (2 * (20 : ℝ) ^ 2))) := by
  refine ⟨bpskFourCode, isConstantComposition_bpskFourCode, isFarthestNeighbor_bpsk,
    (isNMEDCode_iff _ _ _ _ _ _ _).mpr ⟨avgDEP_le_one (by norm_num) _, eop_le_one 1 1 _ 0⟩, ?_⟩
  have hsum : (∑ x ∈ ({1, -1} : Finset ℂ),
      (4 : ℝ) * codeType bpskFourCode x * ‖x - (-x)‖ ^ 2) = 16 := by
    rw [Finset.sum_pair neg_one_ne_one_complex.symm, codeType_bpskFourCode_one,
      codeType_bpskFourCode_neg_one]
    have hn1 : ‖(1 : ℂ) - -(1 : ℂ)‖ = 2 := by
      rw [show (1 : ℂ) - -1 = 2 by ring, Complex.norm_ofNat]
    have hn2 : ‖(-1 : ℂ) - -(-1 : ℂ)‖ = 2 := by
      rw [show (-1 : ℂ) - -(-1 : ℂ) = -2 by ring, norm_neg, Complex.norm_ofNat]
    rw [hn1, hn2]; norm_num
  rw [hsum, show (16 : ℝ) / (2 * (20 : ℝ) ^ 2) = 1 / 50 by norm_num]
  have hsqrt_lt : Real.sqrt (1 / 50) < 1 / 7 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 7)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith [half_sub_half_mul_le_gaussianQ (Real.sqrt_nonneg (1 / 50))]

/-- Counterexample showing that at $\delta = 1$, a constant-composition
$(n, M, \mathcal{X}, \epsilon, B, \delta)$-code can satisfy $e_{\mathscr{C}} < B$, so the upper
bound $B \le e_{\mathscr{C}}$ requires the strict outage hypothesis $\delta < 1$. -/
theorem counterexample_energy_upper_delta_one :
    ∃ (C : NMXCode 2 2 ({1, -1} : Finset ℂ)) (B : ℝ),
      IsConstantComposition C ∧
      IsNMEDCode 1 1 1 C 1 B 1 ∧
      constCompEnergy 1 1 C < B := by
  let C : NMXCode 2 2 ({1, -1} : Finset ℂ) :=
    { codeword := fun i m ↦ if i = m then 1 else -1
      codeword_mem := fun i m ↦ by fin_cases i <;> fin_cases m <;> simp
      codeword_injective := fun i j hij ↦ by
        have h0 := congrFun hij 0; fin_cases i <;> fin_cases j
        · rfl
        · exact (neg_one_ne_one_complex h0.symm).elim
        · exact (neg_one_ne_one_complex h0).elim
        · rfl
      decodingRegion := fun i ↦ if i = 0 then Set.univ else ∅
      measurableSet_decodingRegion := fun i ↦ by by_cases hi : i = 0 <;> simp [hi]
      disjoint_decodingRegion := fun i j hij ↦ by
        by_cases hi : i = 0
        · subst hi; simp [hij.symm]
        · simp [hi] }
  have h1 : (-1 : ℂ) ≠ 1 := neg_one_ne_one_complex
  have htype1 : ∀ i : Fin 2, codewordType C i 1 = 1 / 2 := fun i ↦ by
    rw [codewordType_eq_sum_boole, Fin.sum_univ_two]; fin_cases i <;> simp [C, h1]
  have htype_neg1 : ∀ i : Fin 2, codewordType C i (-1) = 1 / 2 := fun i ↦ by
    have hsum := sum_codewordType (by decide : 0 < 2) C i
    rw [Finset.sum_pair h1.symm, htype1 i] at hsum; linarith
  have hcc : IsConstantComposition C := by
    rw [isConstantComposition_iff]; intro i x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · rw [codeType_def, htype1 i]; simp_rw [htype1]; norm_num
    · rw [Finset.mem_singleton.mp hx', codeType_def, htype_neg1 i]; simp_rw [htype_neg1]; norm_num
  exact ⟨C, constCompEnergy 1 1 C + 1, hcc,
    (isNMEDCode_iff _ _ _ _ _ _ _).mpr ⟨avgDEP_le_one one_pos C, eop_le_one 1 1 C _⟩, by linarith⟩

private abbrev twoAmpParams : LayeredFamilyParams 2 where
  A := ![2, 1]
  L := fun _ ↦ 1
  α := fun _ ↦ 0
  p := fun _ ↦ 1 / 2
  r := ![1 / 4, 1 / 4]
  layers_pos := by decide
  amp_pos := fun c ↦ by fin_cases c <;> norm_num
  amp_strictAnti := fun c₁ c₂ hlt ↦ by fin_cases c₁ <;> fin_cases c₂ <;> simp_all
  layerCard_pos := fun _ ↦ by decide
  phase_mem := fun _ ↦ ⟨le_rfl, by positivity⟩
  radius_pos := fun c ↦ by fin_cases c <;> norm_num
  radial_sep := fun c₁ c₂ hlt _ ↦ by fin_cases c₁ <;> fin_cases c₂ <;> simp_all; norm_num
  prob_nonneg := fun _ ↦ by norm_num
  sum_prob := by norm_num [Fin.sum_univ_two]

/-- Counterexample with $\delta = 1 / 2 < 1$ on a two-ring `LayeredCode` showing that when $\delta$
equals an interior jump of the cumulative energy distribution, the non-strict quantile index
$\min \{j \mid \delta \le F(j)\}$ selects a strictly smaller energy level than $B$, whereas the
strict quantile index $\min \{j \mid \delta < F(j)\}$ bounds $B$. -/
theorem counterexample_quantile_energy_boundary :
    ∃ (P : LayeredFamilyParams 2) (LCode : LayeredCode 1 2 2 P),
      IsNMEDCode 1 1 1 LCode.toNMXCode 1 20 (1 / 2) ∧
      (1 / 2 : ℝ) ≤
        energyCumProb 1 1 LCode.toNMXCode
          ⟨0, uniqueEnergyCount_pos 1 1 LCode.toNMXCode (by decide)⟩ ∧
      sortedEnergy 1 1 LCode.toNMXCode
        ⟨0, uniqueEnergyCount_pos 1 1 LCode.toNMXCode (by decide)⟩ < 20 := by
  let P : LayeredFamilyParams 2 := twoAmpParams
  let u : Fin 2 → Fin 1 → ℂ := fun i _ ↦ layerSymbol (P.A i) 1 0 0
  have hsig := sigmaLayerSymbol_injective P.amp_pos P.amp_strictAnti P.L P.α
  have hinj : Function.Injective u :=
    fun i j hij ↦ congrArg Sigma.fst (@hsig ⟨i, 0⟩ ⟨j, 0⟩ (congrFun hij 0))
  have hu0 : u 0 0 = 2 := by simp [u, P, layerSymbol_def]
  have hu1 : u 1 0 = 1 := by simp [u, P, layerSymbol_def]
  have hsep : 2 * (1 / 4 : ℝ) < ‖(2 : ℂ) - 1‖ := by
    rw [show (2 : ℂ) - 1 = 1 by ring, norm_one]; norm_num
  let raw : NMXCode 1 2 P.constellation :=
    { codeword := u
      codeword_mem := fun i _ ↦ by
        rw [P.constellation_def]; exact layerSymbol_mem_multiRingConstellation P.A P.L P.α i 0
      codeword_injective := hinj
      decodingRegion := fun i ↦ Set.univ.pi fun m ↦ symbolDisk (u i m) (1 / 4)
      measurableSet_decodingRegion := fun _ ↦
        MeasurableSet.univ_pi fun _ ↦ measurableSet_symbolDisk _ _
      disjoint_decodingRegion := fun i j hij ↦ Set.disjoint_left.mpr fun y hyi hyj ↦ by
        have h0i : y 0 ∈ symbolDisk (u i 0) (1 / 4) := hyi 0 (Set.mem_univ 0)
        have h0j : y 0 ∈ symbolDisk (u j 0) (1 / 4) := hyj 0 (Set.mem_univ 0)
        fin_cases i <;> fin_cases j
        · exact hij rfl
        · have h0i' : y 0 ∈ symbolDisk 2 (1 / 4) := hu0 ▸ h0i
          have h0j' : y 0 ∈ symbolDisk 1 (1 / 4) := hu1 ▸ h0j
          exact Set.disjoint_left.mp ((disjoint_symbolDisk_iff (by norm_num)).mpr hsep) h0i' h0j'
        · have h0i' : y 0 ∈ symbolDisk 1 (1 / 4) := hu1 ▸ h0i
          have h0j' : y 0 ∈ symbolDisk 2 (1 / 4) := hu0 ▸ h0j
          exact Set.disjoint_left.mp ((disjoint_symbolDisk_iff (by norm_num)).mpr
            (norm_sub_rev (2 : ℂ) 1 ▸ hsep)) h0i' h0j'
        · exact hij rfl }
  let LCode : LayeredCode 1 2 2 P :=
    { toNMXCode := raw
      layer_type_uniform := fun c ℓ ↦ by
        have h21 : (1 : ℂ) ≠ 2 := by
          intro h; have hre := congrArg Complex.re h; norm_num at hre
        fin_cases c
        · dsimp [P] at ℓ ⊢
          have hℓ : ℓ = 0 := Subsingleton.elim _ _; subst hℓ
          rw [codeType_def, Fin.sum_univ_two]
          simp_rw [codewordType_eq_sum_boole, Fin.sum_univ_one]
          simp [raw, hu0, hu1, layerSymbol_def, h21]
        · dsimp [P] at ℓ ⊢
          have hℓ : ℓ = 0 := Subsingleton.elim _ _; subst hℓ
          rw [codeType_def, Fin.sum_univ_two]
          simp_rw [codewordType_eq_sum_boole, Fin.sum_univ_one]
          simp [raw, hu0, hu1, layerSymbol_def]
      decodingRegion_eq_pi := fun i ↦ ⟨fun _ ↦ i, fun _ ↦ 0, fun _ ↦ rfl, by
        fin_cases i <;> rfl⟩ }
  have he0 : codewordEnergy 1 1 LCode.toNMXCode 0 = 20 := by
    rw [codewordEnergy_def, Fin.sum_univ_one, Fin.sum_univ_one]
    change (1 : ℝ) * ‖u 0 0‖ ^ 2 + 1 * ‖u 0 0‖ ^ 4 = 20
    rw [hu0, Complex.norm_ofNat]; norm_num
  have he1 : codewordEnergy 1 1 LCode.toNMXCode 1 = 2 := by
    rw [codewordEnergy_def, Fin.sum_univ_one, Fin.sum_univ_one]
    change (1 : ℝ) * ‖u 1 0‖ ^ 2 + 1 * ‖u 1 0‖ ^ 4 = 2
    rw [hu1, norm_one]; norm_num
  obtain ⟨j1_witness, hj1_eq⟩ := exists_sortedEnergy_eq 1 1 LCode.toNMXCode 1
  let j0 : Fin (uniqueEnergyCount 1 1 LCode.toNMXCode) :=
    ⟨0, uniqueEnergyCount_pos 1 1 LCode.toNMXCode (by decide)⟩
  have hsort0_le : sortedEnergy 1 1 LCode.toNMXCode j0 ≤ 2 := by
    have hle : j0 ≤ j1_witness := Fin.le_def.mpr (Nat.zero_le _)
    have hmono := (sortedEnergy 1 1 LCode.toNMXCode).le_iff_le.mpr hle
    linarith [hj1_eq, he1]
  have hsort0_ge : 2 ≤ sortedEnergy 1 1 LCode.toNMXCode j0 := by
    have heop2 : eop 1 1 LCode.toNMXCode 2 = 0 := by
      rw [eop_def, Fin.sum_univ_two, he0, he1]; norm_num
    exact energy_le_sortedEnergy_zero_of_nonpos (by decide)
      ((isNMEDCode_iff _ _ _ _ _ _ _).mpr ⟨avgDEP_le_one one_pos _, heop2.le⟩) le_rfl
  have hsort0 : sortedEnergy 1 1 LCode.toNMXCode j0 = 2 := le_antisymm hsort0_le hsort0_ge
  have heop20 : eop 1 1 LCode.toNMXCode 20 = 1 / 2 := by
    rw [eop_def, Fin.sum_univ_two, he0, he1]; norm_num
  refine ⟨P, LCode, (isNMEDCode_iff _ _ _ _ _ _ _).mpr ⟨avgDEP_le_one one_pos _, heop20.le⟩,
    ?_, by linarith [hsort0]⟩
  rw [energyCumProb_eq_sum_le, hsort0, Fin.sum_univ_two, he0, he1]; norm_num

/-- Explicit two-ring parameter witness confirming that under strictly decreasing amplitudes
$A_0 > A_1$ and positive radii $r_c > 0$, the unreversed inequality $r_1 + r_0 \le A_1 - A_0$
cannot hold. -/
theorem counterexample_amplitude_difference_sign :
    ∃ P : LayeredFamilyParams 2,
      P.A = ![2, 1] ∧ P.r = ![1 / 4, 1 / 4] ∧ ¬ (P.r 1 + P.r 0 ≤ P.A 1 - P.A 0) :=
  ⟨twoAmpParams, rfl, rfl,
    not_literal_eqAmplitudesDifference twoAmpParams (by decide : (0 : Fin 2) < 1)⟩

/-- Counterexample showing that without pairwise disjoint intra-layer symbol disks
(`HasDisjointLayerDisks`), a valid `LayeredCode` can exceed the packing floor
$\lfloor \pi / (2 \arcsin(r_0 / (2 A_0))) \rfloor$. -/
theorem counterexample_lemma_lc_without_disjointness :
    ∃ (P : LayeredFamilyParams 1) (LCode : LayeredCode 2 2 1 P),
      0 < P.r 0 ∧ P.r 0 ≤ 2 * P.A 0 ∧
      IsNMEDCode 1 1 1 LCode.toNMXCode 1 0 1 ∧
      ⌊Real.pi / (2 * Real.arcsin (P.r 0 / (2 * P.A 0)))⌋₊ < P.L 0 := by
  obtain ⟨P, LCode, hr, hNMED, hlt⟩ := exists_layeredCode_gt_packing_floor
  exact ⟨P, LCode, P.radius_pos 0, hr, hNMED, hlt⟩

/-- Counterexample showing that a constant-composition layered $(n, M, \mathcal{X}, \epsilon, B,
\delta)$-code need not satisfy $\delta = \mathbf{1}_{\{e_{\mathscr{C}} < B\}}$, because $\delta$ is
an upper bound on `eop` rather than `eop` itself. -/
theorem counterexample_lemma_amplitude_c_eq :
    ∃ (P : LayeredFamilyParams 2) (LCode : LayeredCode 2 2 2 P),
      IsConstantComposition LCode.toNMXCode ∧
      IsNMEDCode 1 1 1 LCode.toNMXCode 1 0 (1 / 2) ∧
      (if (1 : ℝ) * (∑ c : Fin 2, (2 : ℝ) * P.p c * (P.A c) ^ 2) +
          (1 : ℝ) * (∑ c : Fin 2, (2 : ℝ) * P.p c * (P.A c) ^ 4) < 0
        then (1 : ℝ) else 0) ≠ 1 / 2 := by
  let P : LayeredFamilyParams 2 := twoAmpParams
  let cOf : Fin 2 → Fin 2 → Fin 2 := fun i m ↦ if i = m then 0 else 1
  let u : Fin 2 → Fin 2 → ℂ := fun i m ↦ layerSymbol (P.A (cOf i m)) 1 0 0
  have hsig := sigmaLayerSymbol_injective P.amp_pos P.amp_strictAnti P.L P.α
  have hinj : Function.Injective u := fun i j hij ↦ by
    have h0 := congrArg Sigma.fst (@hsig ⟨cOf i 0, 0⟩ ⟨cOf j 0, 0⟩ (congrFun hij 0))
    fin_cases i <;> fin_cases j <;> simp_all [cOf]
  have hs0 : layerSymbol (P.A 0) 1 0 0 = 2 := by simp [P, layerSymbol_def]
  have hs1 : layerSymbol (P.A 1) 1 0 0 = 1 := by simp [P, layerSymbol_def]
  have hsep : 2 * (1 / 4 : ℝ) < ‖(2 : ℂ) - 1‖ := by
    rw [show (2 : ℂ) - 1 = 1 by ring, norm_one]; norm_num
  have hcw_cnt : ∀ (i c : Fin 2),
      (Finset.univ.filter fun m : Fin 2 ↦ u i m = layerSymbol (P.A c) 1 0 0).card = 1 := by
    intro i c
    have hrew : ∀ m : Fin 2, (u i m = layerSymbol (P.A c) 1 0 0) ↔ cOf i m = c := fun m ↦
      ⟨fun h ↦ congrArg Sigma.fst (@hsig ⟨cOf i m, 0⟩ ⟨c, 0⟩ h), fun h ↦ h ▸ rfl⟩
    simp_rw [hrew]; fin_cases i <;> fin_cases c <;> decide
  let raw : NMXCode 2 2 P.constellation :=
    { codeword := u
      codeword_mem := fun i m ↦ by
        rw [P.constellation_def]
        exact layerSymbol_mem_multiRingConstellation P.A P.L P.α (cOf i m) 0
      codeword_injective := hinj
      decodingRegion := fun i ↦ Set.univ.pi fun m ↦ symbolDisk (u i m) (1 / 4)
      measurableSet_decodingRegion := fun _ ↦
        MeasurableSet.univ_pi fun _ ↦ measurableSet_symbolDisk _ _
      disjoint_decodingRegion := fun i j hij ↦ Set.disjoint_left.mpr fun y hyi hyj ↦ by
        have h0i : y 0 ∈ symbolDisk (u i 0) (1 / 4) := hyi 0 (Set.mem_univ 0)
        have h0j : y 0 ∈ symbolDisk (u j 0) (1 / 4) := hyj 0 (Set.mem_univ 0)
        fin_cases i <;> fin_cases j
        · exact hij rfl
        · have h0i' : y 0 ∈ symbolDisk 2 (1 / 4) := by simpa [u, cOf, hs0] using h0i
          have h0j' : y 0 ∈ symbolDisk 1 (1 / 4) := by simpa [u, cOf, hs1] using h0j
          exact Set.disjoint_left.mp ((disjoint_symbolDisk_iff (by norm_num)).mpr hsep) h0i' h0j'
        · have h0i' : y 0 ∈ symbolDisk 1 (1 / 4) := by simpa [u, cOf, hs1] using h0i
          have h0j' : y 0 ∈ symbolDisk 2 (1 / 4) := by simpa [u, cOf, hs0] using h0j
          exact Set.disjoint_left.mp ((disjoint_symbolDisk_iff (by norm_num)).mpr
            (norm_sub_rev (2 : ℂ) 1 ▸ hsep)) h0i' h0j'
        · exact hij rfl }
  let LCode : LayeredCode 2 2 2 P :=
    { toNMXCode := raw
      layer_type_uniform := fun c ℓ ↦ by
        have hℓ : ℓ = 0 := Subsingleton.elim _ _; subst hℓ
        have hcnt_c := fun i : Fin 2 ↦ hcw_cnt i c
        simp only [codeType_def, codewordType_def, codewordSymbolCount_def, raw]
        change (∑ i : Fin 2, ((Finset.univ.filter fun m : Fin 2 ↦
          u i m = layerSymbol (P.A c) 1 0 0).card : ℝ) / (2 : ℕ)) / (2 : ℕ) = P.p c / (1 : ℕ)
        simp_rw [hcnt_c]; fin_cases c <;> norm_num [P, twoAmpParams]
      decodingRegion_eq_pi := fun i ↦ ⟨cOf i, fun _ ↦ 0, fun _ ↦ rfl, by
        ext y; fin_cases i <;> simp [raw, P, cOf]⟩ }
  have hcc : IsConstantComposition LCode.toNMXCode := by
    rw [isConstantComposition_iff]; intro i x hx
    obtain ⟨⟨c, ℓ⟩, rfl, _⟩ := P.existsUnique_layerSymbol hx
    have hℓ : ℓ = 0 := Subsingleton.elim _ _; subst hℓ
    rw [LCode.layer_type_uniform c 0]
    change codewordType raw i (layerSymbol (P.A c) 1 0 0) = P.p c / (1 : ℕ)
    rw [codewordType_def, codewordSymbolCount_def, hcw_cnt i c]
    fin_cases c <;> norm_num [P, twoAmpParams]
  have heop0 : eop 1 1 LCode.toNMXCode 0 = 0 := by
    rw [eop_def]
    have hterm : ∀ i : Fin 2,
        (if codewordEnergy 1 1 LCode.toNMXCode i < 0 then (1 : ℝ) else 0) = 0 := fun i ↦
      ite_eq_right_iff.mpr fun hlt ↦
        absurd hlt (not_lt.mpr (codewordEnergy_nonneg zero_le_one zero_le_one _ i))
    simp [hterm]
  refine ⟨P, LCode, hcc,
    (isNMEDCode_iff _ _ _ _ _ _ _).mpr ⟨avgDEP_le_one one_pos _, by linarith [heop0]⟩, ?_⟩
  split_ifs <;> norm_num

end Papers.arxiv_2408_07807

end
