module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yixin Wang, Xiao Ma, "Coding Theorems for
   Repetition and Superposition Codes over Binary-Input Output-Symmetric Channels",
   arXiv:2402.13603 (v1), https://arxiv.org/abs/2402.13603v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13603.ConvCodingTheorem
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Joint Non-Vacuity Witnesses and Compiled-Source Discrepancy Counterexamples

Simultaneous non-degenerate channel/source witnesses for Theorem 1, Corollaries 1–4, and Theorem 2,
together with compiling counterexamples supporting the three compiled-source discrepancies
documented in `README.md#formalization-notes` (`arXiv:2402.13603v1`), proved under standard
Lean axioms.

## Main declarations

- `nonvacuity_theorem1_and_theorem2_witness`: simultaneous non-degenerate BIOS channel and biased
  source witnesses satisfying all hypotheses of Theorem 1, Corollaries 1–4, and Theorem 2.
- `errata_partialMutualInfo₀_endpoint_bec`: endpoint singularity of `I_0(p)` and
  `partialGallagerBase` at `p = 1` without support inclusion (Lemma 1 and Theorem 3).
- `errata_globalList_suffix_counterexample`: universal `K' ≥ 1` counterexample to the global
  empirical-entropy list suffix projection bound (Section IV.D, lines 610–617, Eq. 36).
- `errata_truncConv_wholeVector_counterexample`: universal `m` lower bound on whole-vector `fer`
  for the truncated Conv-RaS matrix `G.trunc` (Section IV.D, Eq. 35 and lines 761–768).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix Topology
open InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2402_13603

private lemma sum_zmod2_real (f : ZMod 2 → ℝ) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

/-! ### 1. Joint non-vacuity witnesses for Theorem 1, Corollaries 1–4, and Theorem 2 -/

section NonVacuityWitnesses

private lemma pmfEntropyBase_bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pmfEntropyBase 2 (bernoulliPMF p hp0 hp1) = Real.qaryEntropyBase 2 p := by
  rw [pmfEntropyBase_def, Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, sum_zmod2_real,
    toReal_bernoulliPMF_apply, toReal_bernoulliPMF_apply]
  simp only [ite_true, (by decide : (1 : ZMod 2) ≠ 0), ite_false]; ring

private lemma qaryEntropyBase_two_one_fourth_lt : Real.qaryEntropyBase 2 (1 / 4) < 7 / 8 := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h1 := Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ))
  rw [Real.log_pow, Real.log_pow] at h1; norm_num at h1
  have hlog3 : 3 / 2 < Real.logb 2 3 := by rw [Real.logb, lt_div_iff₀ hlog2]; linarith
  rw [show Real.qaryEntropyBase 2 (1 / 4) = 2 - (3 / 4) * Real.logb 2 3 from by
    rw [Real.qaryEntropyBase_eq_logb, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.logb_one, mul_zero, zero_sub, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num, Real.logb_rpow zero_lt_two (by norm_num),
      Real.logb_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      Real.logb_rpow zero_lt_two (by norm_num)]; ring]; linarith

private lemma qaryEntropyBase_two_one_tenth_lt :
    0 < Real.qaryEntropyBase 2 (1 / 10) ∧ Real.qaryEntropyBase 2 (1 / 10) < 53 / 105 := by
  refine ⟨Real.qaryEntropyBase_pos (by decide) (by norm_num) (by norm_num), ?_⟩
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h5 : Real.logb 2 5 < 7 / 3 := by
    have h := Real.log_lt_log (by norm_num) (by norm_num : (5 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (7 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h; norm_num at h
    rw [Real.logb, div_lt_iff₀ hlog2]; linarith
  have h3 : 11 / 7 < Real.logb 2 3 := by
    have h := Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) ^ (11 : ℕ) < (3 : ℝ) ^ (7 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h; norm_num at h
    rw [Real.logb, lt_div_iff₀ hlog2]; linarith
  rw [show Real.qaryEntropyBase 2 (1 / 10) = 1 + Real.logb 2 5 - (9 / 5) * Real.logb 2 3 from by
    rw [Real.qaryEntropyBase_eq_logb, Nat.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.logb_one, mul_zero, zero_sub, show (1 : ℝ) - 1 / 10 = 9 / 10 by norm_num,
      Real.logb_div (by norm_num) (by norm_num), Real.logb_div (by norm_num) (by norm_num),
      Real.logb_one, zero_sub, show Real.logb 2 9 = 2 * Real.logb 2 3 from by
        rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow, Nat.cast_ofNat],
      show Real.logb 2 10 = 1 + Real.logb 2 5 from by
        rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
          Real.logb_self_eq_one one_lt_two]]; ring]; linarith

/-- Simultaneous non-degenerate noisy-channel and biased-source witnesses for Theorem 1,
Corollaries 1–4, and Theorem 2. -/
theorem nonvacuity_theorem1_and_theorem2_witness :
    let pU₁ := bernoulliPMF (1 / 4) (by norm_num) (by norm_num)
    let pU₂ := bernoulliPMF (1 / 10) (by norm_num) (by norm_num)
    let W₁ := becZMod2 (1 / 3) (by norm_num) (by norm_num)
    let W₂ := bscZMod2 (1 / 4) (by norm_num) (by norm_num)
    IsOutputSymmetric W₁ (Option.map (· + 1)) ∧ IsOutputSymmetric W₂ (· + 1) ∧
    (0 < pmfCondEntropyBase 2 (channelJointPMF pU₁ W₁) ∧
      (1 : ℝ) * pmfCondEntropyBase 2 (channelJointPMF pU₁ W₁) <
        ((12 - 1 : ℕ) : ℝ) * infoCapacity W₂) ∧
    (pmfEntropyBase 2 pU₁ < ((2 - 1 : ℕ) : ℝ) / (1 : ℝ)) ∧
    ((1 : ℝ) / (9 : ℝ) < infoCapacity W₂) ∧
    (0 < infoCapacity W₂ ∧
      pmfEntropyBase 2 pU₁ / infoCapacity W₂ < ((12 - 1 : ℕ) : ℝ) / (1 : ℝ)) ∧
    (1 - infoCapacity W₁ < ((9 - 5 : ℕ) : ℝ) / (5 : ℝ) ∧
      (0 : ℝ) < ((2 * (5 : ℤ) - (9 : ℤ)) : ℝ) / (5 : ℝ)) ∧
    (0 < pmfEntropyBase 2 pU₁ ∧
      (1 : ℝ) / ((12 - 1 : ℕ) : ℝ) < infoCapacity W₂ / pmfEntropyBase 2 pU₁) ∧
    (0 < pmfEntropyBase 2 pU₂ ∧
      (5 : ℝ) / ((9 - 5 : ℕ) : ℝ) < infoCapacity W₁ / pmfEntropyBase 2 pU₂) ∧
    (∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m > m₀,
      ∃ (G : ConvRaSMatrix 1 (12 - 1) m)
        (dec₀ : (Fin ((m + 1) * (12 - 1)) → ZMod 2) → (Fin 1 → ZMod 2)),
        firstErrorEventProb W₂ pU₁ G dec₀ ≤ ε) := by
  intro pU₁ pU₂ W₁ W₂
  have hH₁ := pmfEntropyBase_bernoulliPMF (1 / 4) (by norm_num) (by norm_num)
  have hH₂ := pmfEntropyBase_bernoulliPMF (1 / 10) (by norm_num) (by norm_num)
  have hH₁_hi := qaryEntropyBase_two_one_fourth_lt
  obtain ⟨hH₂_pos, hH₂_hi⟩ := qaryEntropyBase_two_one_tenth_lt
  have hC₁ : infoCapacity W₁ = 2 / 3 := by dsimp [W₁]; rw [infoCapacity_becZMod2]; norm_num
  have hC₂ : 1 / 8 < infoCapacity W₂ := by dsimp [W₂]; rw [infoCapacity_bscZMod2]; linarith
  have hH₁_pos : 0 < pmfEntropyBase 2 pU₁ :=
    hH₁ ▸ Real.qaryEntropyBase_pos (by decide) (by norm_num) (by norm_num)
  have hcond_pos : 0 < pmfCondEntropyBase 2 (channelJointPMF pU₁ W₁) := by
    refine lt_of_le_of_ne (pmfCondEntropyBase_nonneg 2 _) (Ne.symm fun h ↦ ?_)
    rw [pmfCondEntropyBase_eq_zero_iff (by decide : 2 ≤ 2)] at h
    exact absurd (h 0 1 none (by simp [channelJointPMF_apply, pU₁, W₁, becZMod2_apply,
        erasureChannel_apply_none, bernoulliPMF_apply]; norm_num)
      (by simp [channelJointPMF_apply, pU₁, W₁, becZMod2_apply, erasureChannel_apply_none,
        bernoulliPMF_apply])) (by decide)
  have hcond_le : pmfCondEntropyBase 2 (channelJointPMF pU₁ W₁) < 7 / 8 := by
    have hle := pmfCondEntropyBase_le_fst 2 (channelJointPMF pU₁ W₁)
    rw [map_fst_channelJointPMF, hH₁] at hle; linarith
  have hW₂ := isOutputSymmetric_bscZMod2 (1 / 4) (by norm_num) (by norm_num)
  have h11 : ((12 - 1 : ℕ) : ℝ) = 11 := by norm_num
  refine ⟨isOutputSymmetric_becZMod2 _ _ _, hW₂, ⟨hcond_pos, by norm_num; linarith⟩,
    by rw [hH₁]; norm_num; linarith, by norm_num; linarith,
    ⟨by linarith, (div_lt_iff₀ (by linarith)).mpr (by rw [hH₁]; norm_num; linarith)⟩,
    ⟨by rw [hC₁]; norm_num, by norm_num⟩,
    ⟨hH₁_pos, (div_lt_div_iff₀ (by norm_num) hH₁_pos).mpr (by rw [hH₁, h11]; linarith)⟩,
    ⟨hH₂ ▸ hH₂_pos, (div_lt_div_iff₀ (by norm_num) (hH₂ ▸ hH₂_pos)).mpr
      (by rw [hC₁, hH₂]; norm_num; linarith)⟩, fun ε hε ↦ theorem_for_conv hW₂ pU₁ (k := 1)
      (n := 12) (by decide) (by decide) (by rw [hH₁, h11]; linarith) hε⟩

end NonVacuityWitnesses

/-! ### 2. Compiling counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- **Erratum 1 (`I_0(p)` and `E_0(p, γ)` endpoint singularities at `p = 1`)**: on `BEC(1/2)`,
at `p = 1` the output `some 0` has positive `W 0 (some 0)` while `P(some 0) = 0`, and for
`p < 1`, `I_0(p) = (1 / 2) * log_2 (1 / (1 - p)) → +∞` as `p → 1⁻`; on `noiselessZMod2Channel`,
`partialGallagerBase` vanishes at `p = 1` for `γ ∈ (0, 1]`. -/
theorem errata_partialMutualInfo₀_endpoint_bec :
    let W := becZMod2 (1 / 2) (by norm_num) (by norm_num)
    ((W 0 (some 0)).toReal ≠ 0 ∧
      (1 - (1 : ℝ)) * (W 0 (some 0)).toReal + (1 : ℝ) * (W 1 (some 0)).toReal = 0) ∧
    (∀ p : ℝ, p < 1 → partialMutualInfo₀ W p = (1 / 2) * Real.logb 2 (1 / (1 - p))) ∧
    Filter.Tendsto (partialMutualInfo₀ W) (nhdsWithin 1 (Set.Iio 1)) Filter.atTop ∧
    ∀ γ ∈ Set.Ioc (0 : ℝ) 1, partialGallagerBase noiselessZMod2Channel 1 γ = 0 := by
  intro W
  have hW0 : (W 0 none).toReal = 1 / 2 ∧ (W 1 none).toReal = 1 / 2 ∧
      (W 0 (some 0)).toReal = 1 / 2 ∧ (W 1 (some 0)).toReal = 0 ∧
      (W 0 (some 1)).toReal = 0 := by
    simp [W, becZMod2_apply, erasureChannel_apply_none, erasureChannel_apply_some,
      PMF.pure_apply]; norm_num
  have hformula p (hp : p < 1) : partialMutualInfo₀ W p = (1 / 2) * Real.logb 2 (1 / (1 - p)) := by
    have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp.ne'
    rw [partialMutualInfo₀_def, Fintype.sum_option, sum_zmod2_real, hW0.1, hW0.2.1, hW0.2.2.1,
      hW0.2.2.2.1, hW0.2.2.2.2, show (1 / 2 : ℝ) / ((1 - p) * (1 / 2) + p * (1 / 2)) = 1 from by
        rw [show (1 - p) * (1 / 2) + p * (1 / 2) = 1 / 2 by ring, div_self (by norm_num)],
      Real.logb_one, mul_zero, zero_mul, add_zero, zero_add]
    congr 2; field_simp [h1p]; ring
  refine ⟨⟨by rw [hW0.2.2.1]; norm_num, by rw [hW0.2.2.1, hW0.2.2.2.1]; ring⟩, hformula, ?_, ?_⟩
  · refine (Filter.tendsto_atTop.mpr fun B ↦ ?_).congr'
      (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun _ hp ↦ (hformula _ hp).symm))
    let δ : ℝ := (2 : ℝ) ^ (-2 * max B 1); rw [eventually_nhdsWithin_iff]
    refine Metric.eventually_nhds_iff.mpr ⟨δ, Real.rpow_pos_of_pos zero_lt_two _, fun p hp hp1 ↦ ?_⟩
    have hlt1 : 1 - p < δ := by
      have := Real.dist_eq p 1 ▸ hp; rw [abs_of_neg (sub_neg.mpr hp1)] at this; linarith
    have hinv : (2 : ℝ) ^ (2 * max B 1) < 1 / (1 - p) := (lt_div_iff₀ (sub_pos.mpr hp1)).mpr <|
      (mul_lt_mul_of_pos_left hlt1 (Real.rpow_pos_of_pos zero_lt_two _)).trans_eq
        (by dsimp [δ]; rw [← Real.rpow_add zero_lt_two]; simp)
    linarith [le_max_left B 1,
      (Real.lt_logb_iff_rpow_lt one_lt_two (div_pos zero_lt_one (sub_pos.mpr hp1))).mpr hinv]
  · intro γ hγ
    rw [partialGallagerBase_def, sum_zmod2_real]
    have hinv : (1 + γ)⁻¹ ≠ 0 := inv_ne_zero (by linarith [hγ.1])
    simp [noiselessZMod2Channel_apply, PMF.pure_apply, (by decide : (1 : ZMod 2) ≠ 0),
      (by decide : (0 : ZMod 2) ≠ 1), Real.zero_rpow hinv, Real.zero_rpow hγ.1.ne']

/-- **Erratum 2 (global typical-list suffix projection, lines 610–617)**: for `Bernoulli(1/10)`,
`δ = 1/20`, and every `K' ≥ 1` with `K = 10 * K'`, every length-`K'` suffix pads to a typical
length-`K` sequence in both Eq. (36)'s empirical-entropy list `L_type` and `weakTypicalSet`, so
`|L'| = 2^K' > 2^(K'(H(U) + δ))`. -/
theorem errata_globalList_suffix_counterexample :
    let pU := bernoulliPMF (1 / 10) (by norm_num) (by norm_num)
    let δ : ℝ := 1 / 20
    ∀ K' : ℕ, 1 ≤ K' →
      let K := 10 * K'
      let L_type : Set (Fin K → ZMod 2) :=
        {u | Real.qaryEntropyBase 2 ((hammingNorm u : ℝ) / (K : ℝ)) ≤ pmfEntropyBase 2 pU + δ}
      let L_weak : Set (Fin K → ZMod 2) := weakTypicalSet K pU δ
      let L'_type : Set (Fin K' → ZMod 2) :=
        {u' | ∃ u ∈ L_type, ∀ j : Fin K', u ⟨9 * K' + j.1, by omega⟩ = u' j}
      let L'_weak : Set (Fin K' → ZMod 2) :=
        {u' | ∃ u ∈ L_weak, ∀ j : Fin K', u ⟨9 * K' + j.1, by omega⟩ = u' j}
      L'_type = Set.univ ∧ L'_weak = Set.univ ∧
        (2 : ℝ) ^ ((K' : ℝ) * (pmfEntropyBase 2 pU + δ)) < (Nat.card L'_type : ℝ) ∧
        (2 : ℝ) ^ ((K' : ℝ) * (pmfEntropyBase 2 pU + δ)) < (Nat.card L'_weak : ℝ) := by
  intro pU δ K' hK' K L_type L_weak L'_type L'_weak
  have hH_eq := pmfEntropyBase_bernoulliPMF (1 / 10) (by norm_num) (by norm_num)
  have hpad : ∀ u' : Fin K' → ZMod 2, ∃ u : Fin K → ZMod 2, u ∈ L_type ∧ u ∈ L_weak ∧
      ∀ j : Fin K', u ⟨9 * K' + j.1, by omega⟩ = u' j := fun u' ↦ by
    let w' := hammingNorm u'
    have hw' : w' ≤ K' := by
      simpa [w', Fintype.card_fin] using hammingNorm_le_card_fintype (x := u')
    let e : Fin (9 * K') ⊕ Fin K' ≃ Fin K :=
      finSumFinEquiv.trans (Fin.castOrderIso (by omega : 9 * K' + K' = K)).toEquiv
    let u : Fin K → ZMod 2 := fun i ↦
      Sum.elim (fun j : Fin (9 * K') ↦ if j.1 < K' - w' then (1 : ZMod 2) else 0) u' (e.symm i)
    have hL : (Finset.univ.filter fun j : Fin (9 * K') ↦ j.1 < K' - w').card = K' - w' :=
      (Finset.card_bij (fun j _ ↦ j.1) (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp
        hj).2) (fun _ _ _ _ h ↦ Fin.ext h) fun t ht ↦ ⟨⟨t,
          by have := Finset.mem_range.mp ht; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩).trans
        (Finset.card_range _)
    have hnz : (Finset.univ.filter fun i : Fin K ↦ u i ≠ 0).card = K' := by
      have hR : (Finset.univ.filter fun j : Fin K' ↦ u' j ≠ 0).card = w' := by
        simp [w', hammingNorm]
      have h1 : (Finset.univ.filter fun i : Fin K ↦ u i ≠ 0).card =
          (Finset.univ.filter fun j : Fin (9 * K') ↦ j.1 < K' - w').card +
          (Finset.univ.filter fun j : Fin K' ↦ u' j ≠ 0).card := by
        rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
          ← e.sum_comp, Fintype.sum_sum_type]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by
            simp only [u, Equiv.symm_apply_apply, Sum.elim_inl]
            by_cases h : j.1 < K' - w' <;> simp [h, (by decide : (1 : ZMod 2) ≠ 0)])
          (Finset.sum_congr rfl fun j _ ↦ by
            simp only [u, Equiv.symm_apply_apply, Sum.elim_inr])
      omega
    have hzero : (Finset.univ.filter fun i : Fin K ↦ u i = 0).card = 9 * K' := by
      have hcf :=
        (Finset.univ : Finset (Fin K)).card_filter_add_card_filter_not (fun i ↦ u i = 0)
      rw [Finset.card_univ, Fintype.card_fin] at hcf
      change _ + (Finset.univ.filter fun i : Fin K ↦ u i ≠ 0).card = _ at hcf; omega
    have hK'_ne : (K' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htype : u ∈ L_type := by
      change Real.qaryEntropyBase 2 ((hammingNorm u : ℝ) / (K : ℝ)) ≤ pmfEntropyBase 2 pU + δ
      rw [show hammingNorm u = K' from hnz, show (K' : ℝ) / (K : ℝ) = 1 / 10 from by
        dsimp [K]; push_cast; field_simp [hK'_ne], ← hH_eq]
      dsimp [δ]; linarith
    have hpi_eq : (PMF.pi (fun _ : Fin K ↦ pU) u).toReal =
        (2 : ℝ) ^ (-(K : ℝ) * pmfEntropyBase 2 pU) := by
      rw [PMF.pi_apply, ENNReal.toReal_prod, Finset.prod_congr rfl (fun i _ ↦ (by
          rw [toReal_bernoulliPMF_apply]; norm_num : (pU (u i)).toReal =
            if u i = 0 then (9 / 10 : ℝ) else 1 / 10)), Finset.prod_ite, Finset.prod_const,
        Finset.prod_const, hzero, hnz, hH_eq,
        show -(K : ℝ) * Real.qaryEntropyBase 2 (1 / 10) =
          Real.logb 2 (9 / 10) * (9 * K' : ℕ) + Real.logb 2 (1 / 10) * (K' : ℕ) from by
            rw [Real.qaryEntropyBase_eq_logb]; dsimp [K]; push_cast; norm_num; ring,
        Real.rpow_add zero_lt_two, Real.rpow_mul zero_le_two, Real.rpow_mul zero_le_two,
        Real.rpow_logb zero_lt_two (by norm_num) (by norm_num),
        Real.rpow_logb zero_lt_two (by norm_num) (by norm_num),
        Real.rpow_natCast, Real.rpow_natCast]
    exact ⟨u, htype, by rw [mem_weakTypicalSet_iff, hpi_eq]; exact ⟨Real.rpow_le_rpow_of_exponent_le
      (by norm_num) (by dsimp [δ]; nlinarith [show (0 : ℝ) ≤ (K : ℝ) by positivity]),
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by dsimp [δ]; nlinarith [show (0 : ℝ) ≤ (K : ℝ) by positivity])⟩, fun j ↦ by
      rw [show (⟨9 * K' + j.1, by omega⟩ : Fin K) = e (Sum.inr j) from
        Fin.ext (by simp [e, finSumFinEquiv_apply_right])]
      simp [u]⟩
  have ht_univ : L'_type = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun u' ↦ let ⟨u, hu, _, hj⟩ := hpad u'; ⟨u, hu, hj⟩
  have hw_univ : L'_weak = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun u' ↦ let ⟨u, _, hu, hj⟩ := hpad u'; ⟨u, hu, hj⟩
  have hcard_lt : (2 : ℝ) ^ ((K' : ℝ) * (pmfEntropyBase 2 pU + δ)) < (2 : ℝ) ^ (K' : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two <| by
      have hK'_pos : (0 : ℝ) < (K' : ℝ) := Nat.cast_pos.mpr hK'
      rw [hH_eq]; dsimp [δ]; nlinarith [qaryEntropyBase_two_one_tenth_lt.2]
  have huniv_card : (Nat.card (Set.univ : Set (Fin K' → ZMod 2)) : ℝ) = (2 : ℝ) ^ (K' : ℝ) := by
    rw [Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin, ZMod.card 2]; norm_cast
  exact ⟨ht_univ, hw_univ, ht_univ ▸ huniv_card ▸ hcard_lt, hw_univ ▸ huniv_card ▸ hcard_lt⟩

private lemma snocBlock_castSucc {α : Type*} {m k : ℕ} (p : Fin m → Fin k → α) (q : Fin k → α)
    (i : Fin m) : subblockSplit (subblockJoin (Fin.snoc p q)) i.castSucc = p i :=
  (subblockSplit_subblockJoin _ _).trans (Fin.snoc_castSucc _ _ _)

private lemma snocBlock_last {α : Type*} {m k : ℕ} (p : Fin m → Fin k → α) (q : Fin k → α) :
    subblockSplit (subblockJoin (Fin.snoc p q)) (Fin.last m) = q :=
  (subblockSplit_subblockJoin _ _).trans (Fin.snoc_last _ _)

private def snocBlockEquiv {α : Type*} (m k : ℕ) :
    ((Fin m → Fin k → α) × (Fin k → α)) ≃ (Fin ((m + 1) * k) → α) :=
  ⟨fun p ↦ subblockJoin (Fin.snoc p.1 p.2),
   fun u ↦ (Fin.init (subblockSplit u), subblockSplit u (Fin.last m)),
   fun p ↦ Prod.ext (funext fun i ↦ snocBlock_castSucc p.1 p.2 i) (snocBlock_last p.1 p.2),
   fun u ↦ (congrArg subblockJoin (Fin.snoc_init_self _)).trans (subblockJoin_subblockSplit u)⟩

private lemma truncConv_wholeVector_fer_ge {k r m : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (G : ConvRaSMatrix k r m) (dec : (Fin ((m + 1) * k) → Option (ZMod 2)) →
      (Fin ((m + 1) * r) → Option (ZMod 2)) → Fin ((m + 1) * k) → ZMod 2) :
    (1 - (2 : ℝ)⁻¹ ^ k) * ε ^ r ≤ fer (becZMod2 1 zero_le_one le_rfl)
      (becZMod2 ε hε0 hε1) (PMF.uniformFintype (ZMod 2)) G.trunc dec := by
  classical
  set W₁ := becZMod2 1 zero_le_one le_rfl; set W₂ := becZMod2 ε hε0 hε1
  let v₀ : Fin ((m + 1) * k) → Option (ZMod 2) := fun _ ↦ none
  have hW₁_dmc u v : (dmcExtend ((m + 1) * k) W₁ u v).toReal = if v = v₀ then 1 else 0 := by
    rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]; by_cases hv : v = v₀
    · subst hv; simp [W₁, v₀, becZMod2_apply, erasureChannel_apply_none]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv; simp only [hv, ite_false]
      exact Finset.prod_eq_zero (Finset.mem_univ i)
        (by cases h : v i with | none => exact absurd h hi | some _ => simp [W₁, becZMod2_apply])
  let eU := snocBlockEquiv (α := ZMod 2) m k; let eY := snocBlockEquiv (α := Option (ZMod 2)) m r
  let y0 yP := eY (yP, fun _ ↦ none)
  let eY_flat : (Fin m → Fin r → Option (ZMod 2)) ≃ (Fin (m * r) → Option (ZMod 2)) :=
    ⟨fun yP idx ↦ yP (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2, fun z j c ↦
      z (finProdFinEquiv (j, c)), fun _ ↦ funext₂ fun _ _ ↦ by simp,
      fun z ↦ funext fun idx ↦ congrArg z (finProdFinEquiv.apply_symm_apply idx)⟩
  let xPref (uP : Fin m → Fin k → ZMod 2) (idx : Fin (m * r)) : ZMod 2 :=
    let p := finProdFinEquiv.symm idx; (∑ i : Fin m, uP i ᵥ* G.block i.1 p.1.1) p.2
  have hdmc_fact uP uL yP : (dmcExtend ((m + 1) * r) W₂ (eU (uP, uL) ᵥ* G.trunc)
      (y0 yP)).toReal = (dmcExtend (m * r) W₂ (xPref uP) (eY_flat yP)).toReal * ε ^ r := by
    rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod, ← (finProdFinEquiv (m := m + 1)
      (n := r)).prod_comp, Fintype.prod_prod_type, Fin.prod_univ_castSucc]; congr 1
    · rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod,
        ← (finProdFinEquiv (m := m) (n := r)).prod_comp, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun c _ ↦ congrArg₂
        (fun a b ↦ (W₂ a b).toReal) (by
          rw [← subblockSplit_apply (eU (uP, uL) ᵥ* G.trunc) j.castSucc c, subblockSplit_vecMul,
            Finset.sum_apply, Fin.sum_univ_castSucc, ConvRaSMatrix.trunc_def,
            rasBlock_fromRaSBlocks, G.zero_of_lt (Fin.last m).1 j.castSucc.1 j.isLt,
            Matrix.vecMul_zero, Pi.zero_apply, add_zero]
          dsimp [xPref]; rw [Finset.sum_apply]; simp only [Equiv.symm_apply_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by
            change (subblockSplit (subblockJoin (Fin.snoc uP uL)) i.castSucc ᵥ* _) c = _
            rw [snocBlock_castSucc, rasBlock_fromRaSBlocks]; rfl) (by
          rw [← subblockSplit_apply (y0 yP) j.castSucc c]
          dsimp [y0, eY, snocBlockEquiv, eY_flat]
          rw [snocBlock_castSucc, Equiv.symm_apply_apply])
    · have hlast c : (W₂ ((eU (uP, uL) ᵥ* G.trunc) (finProdFinEquiv (Fin.last m, c)))
          (y0 yP (finProdFinEquiv (Fin.last m, c)))).toReal = ε := by
        rw [← subblockSplit_apply (y0 yP) (Fin.last m) c]
        dsimp [y0, eY, snocBlockEquiv]; rw [snocBlock_last]
        simp [W₂, becZMod2_apply, erasureChannel_apply_none, ENNReal.toReal_ofReal hε0]
      simp_rw [hlast, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let err y u :=
    if dec v₀ y = u then (0 : ℝ) else (dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.trunc) y).toReal
  have hcol u : (∑ v, ∑ y, if dec v y = u then (0 : ℝ) else (if v = v₀ then 1 else 0) *
      (dmcExtend ((m + 1) * r) W₂ (u ᵥ* G.trunc) y).toReal) = ∑ y, err y u :=
    (Finset.sum_eq_single v₀ (fun _ _ hv ↦ by simp [hv]) (by simp)).trans
      (Finset.sum_congr rfl fun _ _ ↦ by simp [err])
  have hpi_u (u : Fin ((m + 1) * k) → ZMod 2) : (PMF.pi (fun _ : Fin ((m + 1) * k) ↦
      PMF.uniformFintype (ZMod 2)) u).toReal = (2 : ℝ)⁻¹ ^ ((m + 1) * k) := by
    simp [PMF.pi_apply, PMF.uniformFintype_apply, ZMod.card 2]
  rw [fer_def]; simp_rw [condFer_def, hW₁_dmc, hcol, hpi_u, ← Finset.mul_sum]
  have hy_drop u : ∑ yP, err (y0 yP) u ≤ ∑ y, err y u := by
    rw [← eY.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun yP _ ↦ Finset.single_le_sum (f := fun yL ↦ err (eY (yP, yL)) u)
      (fun _ _ ↦ by dsimp [err]; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
      (Finset.mem_univ (fun _ ↦ none))
  have hsum_uL uP yP : (2 ^ k - 1 : ℝ) * ((dmcExtend (m * r) W₂ (xPref uP) (eY_flat yP)).toReal
      * ε ^ r) ≤ ∑ uL : Fin k → ZMod 2, err (y0 yP) (eU (uP, uL)) := by
    let d₀ := subblockSplit (dec v₀ (y0 yP)) (Fin.last m)
    have hcard : (((Finset.univ : Finset (Fin k → ZMod 2)).erase d₀).card : ℝ) = 2 ^ k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, ZMod.card 2, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
      push_cast; rfl
    refine (le_of_eq ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset d₀ _)
      fun _ _ _ ↦ by dsimp [err]; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg])
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_congr rfl fun uL huL ↦ ?_
    dsimp [err]; rw [ite_eq_right_iff.mpr fun h ↦
      False.elim <| (Finset.mem_erase.mp huL).1 <|
        (snocBlock_last uP uL).symm.trans (congrArg (subblockSplit · (Fin.last m)) h.symm)]
    exact (hdmc_fact uP uL yP).symm
  have hsum_ge : (2 : ℝ) ^ (m * k) * ((2 ^ k - 1 : ℝ) * ε ^ r) ≤ ∑ u, ∑ y, err y u := by
    have hu uP : (∑ yP : Fin m → Fin r → Option (ZMod 2), (2 ^ k - 1 : ℝ) *
        ((dmcExtend (m * r) W₂ (xPref uP) (eY_flat yP)).toReal * ε ^ r)) =
        (2 ^ k - 1 : ℝ) * ε ^ r := by
      simp_rw [← mul_assoc, mul_right_comm (2 ^ k - 1 : ℝ) _ (ε ^ r), ← Finset.mul_sum,
        eY_flat.sum_comp (fun z ↦ (dmcExtend (m * r) W₂ (xPref uP) z).toReal),
        (dmcExtend (m * r) W₂ (xPref uP)).sum_toReal_eq_one, mul_one]
    have h0 : (2 : ℝ) ^ (m * k) * ((2 ^ k - 1 : ℝ) * ε ^ r) = ∑ uP : Fin m → Fin k → ZMod 2,
        ∑ yP : Fin m → Fin r → Option (ZMod 2), (2 ^ k - 1 : ℝ) *
          ((dmcExtend (m * r) W₂ (xPref uP) (eY_flat yP)).toReal * ε ^ r) := by
      simp_rw [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp [pow_mul, mul_comm m k]
    refine (h0.trans_le (Finset.sum_le_sum fun uP _ ↦ Finset.sum_le_sum fun yP _ ↦
      hsum_uL uP yP)).trans ?_
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, ← eU.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun uP _ ↦ Finset.sum_le_sum fun uL _ ↦ hy_drop (eU (uP, uL))
  refine ((by rw [add_mul, one_mul, pow_add, inv_pow, inv_pow]; field_simp :
    (1 - (2 : ℝ)⁻¹ ^ k) * ε ^ r = (2 : ℝ)⁻¹ ^ ((m + 1) * k) * ((2 : ℝ) ^ (m * k) *
      ((2 ^ k - 1 : ℝ) * ε ^ r)))).trans_le (mul_le_mul_of_nonneg_left hsum_ge (by positivity))

/-- **Erratum 3 (truncated-matrix whole-vector claim, Theorem 2 / L769)**: for `W = BEC(1/2)`,
uniform binary source `pU`, and any coupling memory `m` and whole-vector decoder on `G.trunc`,
erasing the final `r` parity positions prevents recovering `u^{(m)}`, giving frame error rate
at least `(1 - 2⁻¹ ^ k) * 2⁻¹ ^ r` (`1 / 16` at `k = 1, n = 4` where `k * H(U) < (n - k) * C(W)`,
and `3 / 8` at `k = 2, n = 3`). -/
theorem errata_truncConv_wholeVector_counterexample (m : ℕ) :
    let pU := PMF.uniformFintype (ZMod 2)
    let W := becZMod2 (1 / 2) (by norm_num) (by norm_num)
    (1 : ℝ) * pmfEntropyBase 2 pU < ((4 - 1 : ℕ) : ℝ) * infoCapacity W ∧
    (∀ (G : ConvRaSMatrix 1 (4 - 1) m)
       (dec : (Fin ((m + 1) * (4 - 1)) → Option (ZMod 2)) → Fin ((m + 1) * 1) → ZMod 2),
      (1 / 16 : ℝ) ≤ fer (becZMod2 1 zero_le_one le_rfl) W pU G.trunc (fun _ y ↦ dec y)) ∧
    (∀ (G : ConvRaSMatrix 2 (3 - 2) m)
       (dec : (Fin ((m + 1) * (3 - 2)) → Option (ZMod 2)) → Fin ((m + 1) * 2) → ZMod 2),
      (3 / 8 : ℝ) ≤ fer (becZMod2 1 zero_le_one le_rfl) W pU G.trunc (fun _ y ↦ dec y)) := by
  intro pU W
  have hH : pmfEntropyBase 2 pU = 1 := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [pmfEntropyBase_def, Nat.cast_ofNat, sum_zmod2_real, PMF.uniformFintype_apply,
      PMF.uniformFintype_apply, ZMod.card 2, Nat.cast_ofNat,
      show (2⁻¹ : ℝ≥0∞).toReal = (2 : ℝ)⁻¹ by norm_num, Real.negMulLog_def]
    simp only [Real.log_inv]; field_simp [hlog2.ne']; ring
  have hC : infoCapacity W = 1 / 2 := by dsimp [W]; rw [infoCapacity_becZMod2]; norm_num
  refine ⟨by rw [hH, hC]; norm_num,
    fun G _ ↦ le_trans (by norm_num)
      (truncConv_wholeVector_fer_ge (by norm_num) (by norm_num) G _),
    fun G _ ↦ le_trans (by norm_num)
      (truncConv_wholeVector_fer_ge (by norm_num) (by norm_num) G _)⟩

end ErrataCounterexamples

end Papers.arxiv_2402_13603

end
