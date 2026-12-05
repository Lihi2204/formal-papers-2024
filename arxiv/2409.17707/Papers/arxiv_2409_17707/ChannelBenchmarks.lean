module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Gu, Zhengchun Zhou, Pingzhi Fan, Avik
   Ranjan Adhikary, Zilong Liu, "Oversampled Low Ambiguity Zone Sequences for Channel Estimation
   over Doubly Selective Channels", arXiv:2409.17707 (v1), https://arxiv.org/abs/2409.17707v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Cazac.ZadoffChu
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2409_17707.ChannelEstimation

/-!
# Appendix I Integral Bounds, Stochastic MSE Expectations, and Section V Pilot Benchmarks

This module completes the formalization of Zhi Gu, Zhengchun Zhou, Pingzhi Fan, Avik Ranjan
Adhikary, and Zilong Liu, *Oversampled Low Ambiguity Zone Sequences for Channel Estimation over
Doubly Selective Channels* (`arXiv:2409.17707v1`), covering:

1. **Appendix I multiplicity identity and integral bound (Equations (45)--(46))**:
   Reindexing the off-diagonal sum inside `eta3` by delay lag $\tau = r - c$ yields the exact
   weighted sum $\eta_3(f) = \frac{1}{N^2} \sum_{\tau \in [-L+1, L-1] \setminus \{0\}}
   (L - |\tau|) |\widetilde{AF}_{\mathbf{a}}(\tau, f)|^2$, its pointwise and interval-integral
   bounds by $\mathrm{CR}_3(\mathbf{a}; Z, F_r)$, and the $1/N$ bound when $L \le N$.
2. **Stochastic expectation MSEs and midpoint optimality (Lemma 1, Equations (13)--(14), (52),
   and frame MSE)**:
   Probability expectations `mseAvg`, `mseMid`, and `mseFrame`, stochastic counterparts of
   Mostofi and Cox's midpoint approximation lemma (`lemma1_stochastic_avg_minimizes`,
   `lemma1_stochastic_ls_minimizes`, and `lemma1_stochastic_ls_minimizes_of_aestronglyMeasurable`),
   single-tap LS unbiasedness (`lemma1_singleTap_lsEstimator_eq_avg`), the Rademacher noisy
   witness, verified Lemma 1 source-note counterexamples (`erratum_lemma1_nonlinear_counterexample`
   and `erratum_lemma1_ls_counterexample`), and the stochastic Jakes' channel error expectation
   identity `mseAvg_jakesChannel_eq`.
3. **Section V numerical experiment definitions, Zadoff--Chu pilots, and extended $m$-sequences**:
   Decibel ambiguity level `ambiguityLevelDB`, time-invariant CRLB `crlbTimeInvariant`, OFDM
   frame sample count and pilot symbol indices, the length-$N$ Zadoff--Chu pilot sequence
   `zcPilotSeq` bridged to `ZMod.zadoffChu` and `ZMod.isCazac_zadoffChu` (proving zero periodic
   autocorrelation at non-multiple lags and $\mathrm{CR}_1 = 0$ when $L \le N$ and $N$ is even),
   and the length-$128$ extended $m$-sequence `extendedMSeq` over $\mathrm{GF}(2, 7)$.

## Main declarations

* Appendix I `eta3` bounds and O-ZAZ link: `IsUnimodular.eta3_eq_weighted_sum`,
  `IsUnimodular.eta3_le_sum_opaaf`, `IsUnimodular.eta3_le_inv_mul_sum_opaaf`,
  `intervalIntegrable_eta3`, `IsUnimodular.integral_eta3_le_criterionCR3`,
  `IsUnimodular.integral_eta3_le_inv_mul_criterionCR3`, `IsOZAZ.criterionCR1_eq_zero`.
* Stochastic MSEs & Lemma 1: `mseAvg`, `mseMid`, `mseFrame`,
  `vecNormSq_sub_linearChannelTrajectory_eq`, `lemma1_stochastic_avg_minimizes`,
  `lemma1_stochastic_ls_minimizes`, `lemma1_stochastic_ls_minimizes_of_aestronglyMeasurable`,
  `lemma1_singleTap_lsEstimator_eq_avg`, `lemma1_stochastic_rademacher_noisy_example`,
  `erratum_lemma1_nonlinear_counterexample`, `erratum_lemma1_ls_counterexample`,
  `mseAvg_jakesChannel_eq`, `mseAvg_jakesChannel_eq_noise_of_unbiased_cond`.
* Section V benchmarks & geometry: `ambiguityLevelDB`, `crlbTimeInvariant`,
  `frameMseSampleCount`, `frameSampleMSE`, `pilotSymbolIdx`, `pilotSymbolIdx_lt_ofdmFrameLength`,
  `ofdmFrameLength_eight_one`.
* Zadoff--Chu & extended $m$-sequences: `zcPilotSeq`, `isUnimodular_zcPilotSeq`,
  `zcPilotSeq_eq_zadoffChu`, `pacf_zcPilotSeq_eq_zero`, `criterionCR1_zcPilotSeq_eq_zero`,
  `zcPilotSeq_four_one_witness`, `extendedMSeq`, `isUnimodular_extendedMSeq`, `extendedMSeq_last`,
  `extendedMSeq_values`, `exists_primitiveRoot_galoisField_2_7`,
  `extendedMSeq_nontrivial_of_primitive`.

## Source correspondence

* Appendix I, Equations (45)--(46):
  `IsUnimodular.eta3_eq_weighted_sum`, `IsUnimodular.eta3_le_sum_opaaf`,
  `IsUnimodular.eta3_le_inv_mul_sum_opaaf`, `intervalIntegrable_eta3`,
  `IsUnimodular.integral_eta3_le_criterionCR3`,
  `IsUnimodular.integral_eta3_le_inv_mul_criterionCR3`, `IsOZAZ.criterionCR1_eq_zero`.
* Section II.B (`\label{sec2b}`, denoted II.C in Sec. V), Lemma 1 and Section III.A, Equations
  (13)--(14): `mseAvg`,
  `lemma1_stochastic_avg_minimizes`, `lemma1_stochastic_ls_minimizes`,
  `lemma1_stochastic_ls_minimizes_of_aestronglyMeasurable`,
  `erratum_lemma1_nonlinear_counterexample`, `erratum_lemma1_ls_counterexample`,
  `mseAvg_jakesChannel_eq`, `mseAvg_jakesChannel_eq_noise_of_unbiased_cond`.
* Section V.A--C (lines 1061--1216): `ambiguityLevelDB`, `ambiguityLevelDB_zero_zero`,
  `IsUnimodular.ambiguityLevelDB_eq`, `mseMid`, `zcPilotSeq`, `isUnimodular_zcPilotSeq`,
  `zcPilotSeq_eq_zadoffChu`, `pacf_zcPilotSeq_eq_zero`, `criterionCR1_zcPilotSeq_eq_zero`,
  `zcPilotSeq_four_one_witness`, `extendedMSeq`, `isUnimodular_extendedMSeq`, `extendedMSeq_last`,
  `extendedMSeq_values`, `exists_primitiveRoot_galoisField_2_7`,
  `extendedMSeq_nontrivial_of_primitive`, `crlbTimeInvariant`, `crlbTimeInvariant_nonneg`,
  `frameMseSampleCount`, `frameSampleMSE`, `mseFrame`, `pilotSymbolIdx`,
  `pilotSymbolIdx_lt_ofdmFrameLength`, `ofdmFrameLength_eight_one`.

## Formalization notes

* Section II.B, Lemma 1 (lines 524--538) states midpoint optimality for $\mathbf{h}_{\mathrm{avg}}$
  and the LS estimator $\hat{\mathbf{h}}$ without linearity or error-to-slope orthogonality.
  `erratum_lemma1_nonlinear_counterexample` shows midpoint failure without linearity ($N=3, L=1$),
  and `erratum_lemma1_ls_counterexample` shows that even for a noiseless linear channel with an
  orthogonal unimodular pilot ($\mathrm{CR}_1 = 0$, $N=4, L=2$), $\hat{\mathbf{h}}_{\mathrm{LS}}
  \ne \mathbf{h}_{\mathrm{avg}}$ and midpoint optimality fails. See
  `Papers/arxiv_2409_17707/README.md`.

All proofs in this module are complete and verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2409_17707

open scoped BigOperators Matrix

/-! ### Appendix I: Multiplicity Identity and Integral Bound for `eta3` (Eqs. 45--46) -/

/-- For any `τ ∈ delayZone (L - 1)`, the number of off-diagonal index pairs
`(r, c) : Fin L × Fin L` satisfying `(r : ℤ) - (c : ℤ) = τ` equals `L - τ.natAbs`. -/
private theorem card_offDiag_diff_eq (L : ℕ) {τ : ℤ} (hτ : τ ∈ delayZone (L - 1)) :
    ((Finset.univ.filter fun p : Fin L × Fin L ↦
      p.1 ≠ p.2 ∧ (p.1 : ℤ) - (p.2 : ℤ) = τ)).card = L - τ.natAbs := by
  rw [mem_delayZone_iff] at hτ
  rcases hτ with ⟨hτ_ne, hτ_lo, hτ_hi⟩
  let S : Finset (Fin L × Fin L) :=
    Finset.univ.filter fun p : Fin L × Fin L ↦ p.1 ≠ p.2 ∧ (p.1 : ℤ) - (p.2 : ℤ) = τ
  change S.card = L - τ.natAbs
  rw [← Fintype.card_coe S, ← Fintype.card_fin (L - τ.natAbs)]
  refine Fintype.card_congr ?_
  by_cases hpos : 0 < τ
  · have hτ_nat : (τ.natAbs : ℤ) = τ := Int.natAbs_of_nonneg (le_of_lt hpos)
    have hτ_pos : 0 < τ.natAbs := Int.natAbs_pos.mpr hτ_ne
    refine
      { toFun := fun ⟨p, hp⟩ ↦ ⟨p.2.1, by
          have hp' := (Finset.mem_filter.mp hp).2
          have hr : p.1.1 < L := p.1.isLt
          omega⟩
        invFun := fun i ↦ ⟨(⟨i.1 + τ.natAbs, by omega⟩, ⟨i.1, by omega⟩), by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun heq ↦ ?_, by dsimp only; omega⟩
          have hv := congrArg Fin.val heq
          dsimp only at hv; omega⟩
        left_inv := fun ⟨p, hp⟩ ↦ by
          have hp' := (Finset.mem_filter.mp hp).2
          exact Subtype.ext (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext rfl))
        right_inv := fun i ↦ by ext; rfl }
  · have hneg : τ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hτ_ne
    have hτ_nat : (τ.natAbs : ℤ) = -τ := Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
    have hτ_pos : 0 < τ.natAbs := Int.natAbs_pos.mpr hτ_ne
    refine
      { toFun := fun ⟨p, hp⟩ ↦ ⟨p.1.1, by
          have hp' := (Finset.mem_filter.mp hp).2
          have hc : p.2.1 < L := p.2.isLt
          omega⟩
        invFun := fun i ↦ ⟨(⟨i.1, by omega⟩, ⟨i.1 + τ.natAbs, by omega⟩), by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun heq ↦ ?_, by dsimp only; omega⟩
          have hv := congrArg Fin.val heq
          dsimp only at hv; omega⟩
        left_inv := fun ⟨p, hp⟩ ↦ by
          have hp' := (Finset.mem_filter.mp hp).2
          exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega)))
        right_inv := fun i ↦ by ext; rfl }

/-- Reindexing an off-diagonal `Fin L × Fin L` sum depending only on `r - c` into a weighted sum
over `delayZone (L - 1)`. -/
private theorem sum_offDiag_delay_eq_weighted (L : ℕ) (g : ℤ → ℝ) :
    (∑ r : Fin L, ∑ c : Fin L, if r = c then 0 else g ((r : ℤ) - (c : ℤ))) =
      ∑ τ ∈ delayZone (L - 1), ((L - τ.natAbs : ℕ) : ℝ) * g τ := by
  let S : Finset (Fin L × Fin L) := Finset.univ.filter fun p : Fin L × Fin L ↦ p.1 ≠ p.2
  let φ : Fin L × Fin L → ℤ := fun p ↦ (p.1 : ℤ) - (p.2 : ℤ)
  have hprod :
      (∑ r : Fin L, ∑ c : Fin L, if r = c then 0 else g ((r : ℤ) - (c : ℤ))) =
        ∑ p ∈ S, g (φ p) := by
    rw [← Fintype.sum_prod_type' (fun r c : Fin L ↦ if r = c then 0 else g ((r : ℤ) - (c : ℤ)))]
    have hite :
        (∑ p : Fin L × Fin L, if p.1 = p.2 then 0 else g (φ p)) =
          ∑ p : Fin L × Fin L, if p.1 ≠ p.2 then g (φ p) else 0 :=
      Finset.sum_congr rfl fun p _ ↦ by by_cases h : p.1 = p.2 <;> simp [h]
    rw [hite, Finset.sum_filter]
  have hmaps : ∀ p ∈ S, φ p ∈ delayZone (L - 1) := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hp1 : (p.1 : ℕ) < L := p.1.isLt
    have hp2 : (p.2 : ℕ) < L := p.2.isLt
    rw [mem_delayZone_iff]
    refine ⟨fun h0 ↦ hne (Fin.ext (by dsimp only [φ] at h0; omega)), ?_, ?_⟩ <;>
      · dsimp only [φ]; omega
  rw [hprod, ← Finset.sum_fiberwise_of_maps_to hmaps (fun p ↦ g (φ p))]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have hcongr : (∑ p ∈ S with φ p = τ, g (φ p)) = ∑ _p ∈ S with φ _p = τ, g τ :=
    Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  congr 2
  have hfilter :
      (S.filter fun p ↦ φ p = τ) =
        Finset.univ.filter fun p : Fin L × Fin L ↦ p.1 ≠ p.2 ∧ φ p = τ := by
    ext p; simp [S]
  rw [hfilter]
  exact card_offDiag_diff_eq L hτ

/-- Multiplicity-weighted O-AF expansion of $\eta_3(f)$ for a unimodular length-$N$ sequence
$\mathbf{a}$:
$$\eta_3(f) = \frac{1}{N^2} \sum_{\substack{\tau = -(L-1) \\ \tau \neq 0}}^{L-1}
(L - |\tau|)\,|\widetilde{AF}_{\mathbf{a}}(\tau, f)|^2.$$ -/
theorem IsUnimodular.eta3_eq_weighted_sum {N L : ℕ} [NeZero N]
    {a : Fin N → ℂ} (ha : IsUnimodular a) (f : ℝ) :
    eta3 L a f =
      (1 / (N : ℝ) ^ 2) *
        ∑ τ ∈ delayZone (L - 1), ((L - τ.natAbs : ℕ) : ℝ) * ‖opaaf a τ f‖ ^ 2 := by
  rw [ha.eta3_eq_offDiag_sum]
  congr 1
  exact sum_offDiag_delay_eq_weighted L (fun τ ↦ ‖opaaf a τ f‖ ^ 2)

/-- Pointwise upper bound on $\eta_3(f)$ in terms of the O-AF sidelobe energy sum over
$\tau \in [-Z, Z] \setminus \{0\}$ whenever $L - 1 \le Z$:
$$\eta_3(f) \le \frac{L}{N^2} \sum_{\substack{\tau = -Z \\ \tau \neq 0}}^Z
|\widetilde{AF}_{\mathbf{a}}(\tau, f)|^2.$$ -/
theorem IsUnimodular.eta3_le_sum_opaaf {N L Z : ℕ} [NeZero N]
    {a : Fin N → ℂ} (ha : IsUnimodular a) (hLZ : L - 1 ≤ Z) (f : ℝ) :
    eta3 L a f ≤ ((L : ℝ) / (N : ℝ) ^ 2) * ∑ τ ∈ delayZone Z, ‖opaaf a τ f‖ ^ 2 := by
  rw [ha.eta3_eq_weighted_sum]
  have hsub : delayZone (L - 1) ⊆ delayZone Z := by
    intro τ hτ
    rw [mem_delayZone_iff] at hτ ⊢
    omega
  have hwt :
      (∑ τ ∈ delayZone (L - 1), ((L - τ.natAbs : ℕ) : ℝ) * ‖opaaf a τ f‖ ^ 2) ≤
        ∑ τ ∈ delayZone (L - 1), (L : ℝ) * ‖opaaf a τ f‖ ^ 2 := by
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le L _)) (sq_nonneg _)
  have hzone :
      (∑ τ ∈ delayZone (L - 1), (L : ℝ) * ‖opaaf a τ f‖ ^ 2) ≤
        ∑ τ ∈ delayZone Z, (L : ℝ) * ‖opaaf a τ f‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ _ _ ↦
      mul_nonneg (Nat.cast_nonneg L) (sq_nonneg _)
  have hsum_le :
      (∑ τ ∈ delayZone (L - 1), ((L - τ.natAbs : ℕ) : ℝ) * ‖opaaf a τ f‖ ^ 2) ≤
        (L : ℝ) * ∑ τ ∈ delayZone Z, ‖opaaf a τ f‖ ^ 2 := by
    calc
      (∑ τ ∈ delayZone (L - 1), ((L - τ.natAbs : ℕ) : ℝ) * ‖opaaf a τ f‖ ^ 2) ≤
          ∑ τ ∈ delayZone Z, (L : ℝ) * ‖opaaf a τ f‖ ^ 2 := hwt.trans hzone
      _ = (L : ℝ) * ∑ τ ∈ delayZone Z, ‖opaaf a τ f‖ ^ 2 := (Finset.mul_sum _ _ _).symm
  have hbound := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ) ^ 2)
  linarith [show (1 / (N : ℝ) ^ 2) * ((L : ℝ) * ∑ τ ∈ delayZone Z, ‖opaaf a τ f‖ ^ 2) =
    ((L : ℝ) / (N : ℝ) ^ 2) * ∑ τ ∈ delayZone Z, ‖opaaf a τ f‖ ^ 2 by ring]

/-- Pointwise $1/N$ upper bound on $\eta_3(f)$ when $L - 1 \le Z$ and $L \le N$:
$$\eta_3(f) \le \frac{1}{N} \sum_{\substack{\tau = -Z \\ \tau \neq 0}}^Z
|\widetilde{AF}_{\mathbf{a}}(\tau, f)|^2.$$ -/
theorem IsUnimodular.eta3_le_inv_mul_sum_opaaf {N L Z : ℕ} [NeZero N]
    {a : Fin N → ℂ} (ha : IsUnimodular a) (hLZ : L - 1 ≤ Z) (hLN : L ≤ N) (f : ℝ) :
    eta3 L a f ≤ (1 / (N : ℝ)) * ∑ τ ∈ delayZone Z, ‖opaaf a τ f‖ ^ 2 := by
  have hbase := ha.eta3_le_sum_opaaf hLZ f
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hcoeff : (L : ℝ) / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
    have hLN_real : (L : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hLN
    rw [div_le_div_iff₀ (sq_pos_of_pos hN_pos) hN_pos]
    nlinarith
  have hsum_nn : 0 ≤ ∑ τ ∈ delayZone Z, ‖opaaf a τ f‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact hbase.trans (mul_le_mul_of_nonneg_right hcoeff hsum_nn)

/-- Continuity of the single-variable integrand $f \mapsto \eta_3(f)$ on $\mathbb{R}$. -/
theorem continuous_eta3 {N : ℕ} [NeZero N] (L : ℕ) (a : Fin N → ℂ) :
    Continuous (eta3 L a) := by
  have hfun :
      eta3 L a = fun f : ℝ ↦ ∑ r : Fin L, ∑ c : Fin L,
        ‖(1 / (N : ℂ)) * (opaaf a ((r : ℤ) - (c : ℤ)) f -
          if r = c then
            ∑ n : Fin N,
              Complex.exp (2 * Real.pi * Complex.I * ((f * (n : ℝ) : ℝ) / (N : ℝ)))
          else 0)‖ ^ 2 := by
    ext f
    rw [eta3_def, frobNormSq_def]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [eta3Matrix_apply]
    simp_rw [zetaPow_def]
  have hterm : ∀ r c : Fin L,
      Continuous (fun f : ℝ ↦
        ‖(1 / (N : ℂ)) * (opaaf a ((r : ℤ) - (c : ℤ)) f -
          if r = c then
            ∑ n : Fin N,
              Complex.exp (2 * Real.pi * Complex.I * ((f * (n : ℝ) : ℝ) / (N : ℝ)))
          else 0)‖ ^ 2) := by
    intro r c
    by_cases hrc : r = c
    · subst hrc
      simp only [↓reduceIte]
      have hopaaf := continuous_opaaf a ((r : ℤ) - (r : ℤ))
      fun_prop
    · simp only [hrc, ↓reduceIte]
      have hopaaf := continuous_opaaf a ((r : ℤ) - (c : ℤ))
      fun_prop
  rw [hfun]
  fun_prop

/-- Interval integrability of $f \mapsto \eta_3(f)$ over $[-F_r, F_r]$ for any length-$N$
sequence $\mathbf{a}$. -/
theorem intervalIntegrable_eta3 {N : ℕ} [NeZero N] (L : ℕ) (a : Fin N → ℂ) (F_r : ℝ) :
    IntervalIntegrable (eta3 L a) MeasureTheory.volume (-F_r) F_r :=
  (continuous_eta3 L a).intervalIntegrable (-F_r) F_r

/-- Integral upper bound connecting Appendix I's $\eta_3(f)$ integral to the third pilot design
criterion $\mathrm{CR}_3(\mathbf{a}; Z, F_r)$ whenever $F_r \ge 0$ and $L - 1 \le Z$:
$$\int_{-F_r}^{F_r} \eta_3(f)\,\mathrm{d}f \le
\frac{L}{N^2}\,\mathrm{CR}_3(\mathbf{a}; Z, F_r).$$ -/
theorem IsUnimodular.integral_eta3_le_criterionCR3 {N L Z : ℕ} [NeZero N]
    {a : Fin N → ℂ} (ha : IsUnimodular a) {F_r : ℝ} (hF : 0 ≤ F_r) (hLZ : L - 1 ≤ Z) :
    (∫ f in (-F_r)..F_r, eta3 L a f) ≤ ((L : ℝ) / (N : ℝ) ^ 2) * criterionCR3 a Z F_r := by
  have hint_eta : IntervalIntegrable (eta3 L a) MeasureTheory.volume (-F_r) F_r :=
    intervalIntegrable_eta3 L a F_r
  have hint_sum :
      IntervalIntegrable (fun f : ℝ ↦ ∑ τ ∈ delayZone Z, ‖opaaf a τ f‖ ^ 2)
        MeasureTheory.volume (-F_r) F_r := by
    have hcont : Continuous (fun f : ℝ ↦ ∑ τ ∈ delayZone Z, ‖opaaf a τ f‖ ^ 2) := by
      have := continuous_opaaf a
      fun_prop
    exact hcont.intervalIntegrable (-F_r) F_r
  have hint_rhs :
      IntervalIntegrable
        (fun f : ℝ ↦ ((L : ℝ) / (N : ℝ) ^ 2) * ∑ τ ∈ delayZone Z, ‖opaaf a τ f‖ ^ 2)
        MeasureTheory.volume (-F_r) F_r :=
    hint_sum.const_mul ((L : ℝ) / (N : ℝ) ^ 2)
  have hmono := intervalIntegral.integral_mono_on (by linarith) hint_eta hint_rhs
    fun f _ ↦ ha.eta3_le_sum_opaaf hLZ f
  have hrhs :
      (∫ f in (-F_r)..F_r, ((L : ℝ) / (N : ℝ) ^ 2) * ∑ τ ∈ delayZone Z, ‖opaaf a τ f‖ ^ 2) =
        ((L : ℝ) / (N : ℝ) ^ 2) * criterionCR3 a Z F_r := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun τ _ ↦
        intervalIntegrable_norm_opaaf_sq a τ (-F_r) F_r,
      criterionCR3_def]
  exact hmono.trans_eq hrhs

/-- Appendix I Equation (46) integral bound for $L \le N$:
$$\int_{-F_r}^{F_r} \eta_3(f)\,\mathrm{d}f \le
\frac{1}{N}\,\mathrm{CR}_3(\mathbf{a}; Z, F_r).$$ -/
theorem IsUnimodular.integral_eta3_le_inv_mul_criterionCR3 {N L Z : ℕ} [NeZero N]
    {a : Fin N → ℂ} (ha : IsUnimodular a) {F_r : ℝ} (hF : 0 ≤ F_r)
    (hLZ : L - 1 ≤ Z) (hLN : L ≤ N) :
    (∫ f in (-F_r)..F_r, eta3 L a f) ≤ (1 / (N : ℝ)) * criterionCR3 a Z F_r := by
  have hbase := ha.integral_eta3_le_criterionCR3 hF hLZ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hcoeff : (L : ℝ) / (N : ℝ) ^ 2 ≤ 1 / (N : ℝ) := by
    have hLN_real : (L : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hLN
    rw [div_le_div_iff₀ (sq_pos_of_pos hN_pos) hN_pos]
    nlinarith
  have hcr3_nn : 0 ≤ criterionCR3 a Z F_r := by
    rw [criterionCR3_eq_islOAF]
    exact islOAF_nonneg a Z hF
  exact hbase.trans (mul_le_mul_of_nonneg_right hcoeff hcr3_nn)

/-! ### Stochastic Expectation MSEs and Lemma 1 Counterparts -/

/-- Mean-squared error of the channel estimate against the symbol-averaged channel response:
$\mathrm{MSE}_{\mathrm{avg}} = \mathbb{E}[\|\hat{\mathbf{h}} - \mathbf{h}_{\mathrm{avg}}\|_2^2]$
modeled as the Bochner integral with respect to a measure $\mu$. -/
noncomputable def mseAvg {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (μ : MeasureTheory.Measure Ω) (h_hat h_avg : Ω → Fin L → ℂ) : ℝ :=
  ∫ ω, vecNormSq (fun l ↦ h_hat ω l - h_avg ω l) ∂μ

/-- Definitional unfolding of `mseAvg`. -/
theorem mseAvg_def {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (μ : MeasureTheory.Measure Ω) (h_hat h_avg : Ω → Fin L → ℂ) :
    mseAvg μ h_hat h_avg = ∫ ω, vecNormSq (fun l ↦ h_hat ω l - h_avg ω l) ∂μ := by rfl

/-- The averaged channel estimation MSE `mseAvg` is always nonnegative. -/
theorem mseAvg_nonneg {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (μ : MeasureTheory.Measure Ω) (h_hat h_avg : Ω → Fin L → ℂ) :
    0 ≤ mseAvg μ h_hat h_avg := by
  rw [mseAvg_def]
  exact MeasureTheory.integral_nonneg fun ω ↦ vecNormSq_nonneg _

/-- Over a probability measure, `mseAvg` of deterministic vectors equals their squared Euclidean
difference. -/
theorem mseAvg_const {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {L : ℕ} (h_hat h_avg : Fin L → ℂ) :
    mseAvg μ (fun _ ↦ h_hat) (fun _ ↦ h_avg) = vecNormSq (h_hat - h_avg) := by
  rw [mseAvg_def, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  rfl

/-- Mean-squared error at the midpoint instant of an OFDM pilot symbol:
$\mathrm{MSE}_{\mathrm{mid}} = \mathbb{E}[\|\mathbf{h}_{\mathrm{mid}} - \hat{\mathbf{h}}\|_2^2]$
modeled as the Bochner integral with respect to a measure $\mu$. -/
noncomputable def mseMid {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (μ : MeasureTheory.Measure Ω) (h_mid h_hat : Ω → Fin L → ℂ) : ℝ :=
  ∫ ω, vecNormSq (fun l ↦ h_mid ω l - h_hat ω l) ∂μ

/-- Definitional unfolding of `mseMid`. -/
theorem mseMid_def {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (μ : MeasureTheory.Measure Ω) (h_mid h_hat : Ω → Fin L → ℂ) :
    mseMid μ h_mid h_hat = ∫ ω, vecNormSq (fun l ↦ h_mid ω l - h_hat ω l) ∂μ := by rfl

/-- The midpoint channel estimation MSE `mseMid` is always nonnegative. -/
theorem mseMid_nonneg {Ω : Type*} [MeasurableSpace Ω] {L : ℕ}
    (μ : MeasureTheory.Measure Ω) (h_mid h_hat : Ω → Fin L → ℂ) :
    0 ≤ mseMid μ h_mid h_hat := by
  rw [mseMid_def]
  exact MeasureTheory.integral_nonneg fun ω ↦ vecNormSq_nonneg _

/-- Over a probability measure, `mseMid` of deterministic vectors equals their squared Euclidean
difference. -/
theorem mseMid_const {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {L : ℕ} (h_mid h_hat : Fin L → ℂ) :
    mseMid μ (fun _ ↦ h_mid) (fun _ ↦ h_hat) = vecNormSq (h_mid - h_hat) := by
  rw [mseMid_def, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  rfl

/-- Normalized mean-squared error across an entire OFDM frame of $M$ symbols with cyclic prefix
length $L$:
$$\mathrm{MSE}_{\mathrm{frame}} =
\frac{\mathbb{E}[\|\mathbf{h} - \hat{\mathbf{h}}\|_F^2]}{(N+L)M}.$$ -/
noncomputable def mseFrame {Ω : Type*} [MeasurableSpace Ω] {N L M : ℕ}
    (μ : MeasureTheory.Measure Ω)
    (h_frame h_hat_frame : Ω → Matrix (Fin L) (Fin ((N + L) * M)) ℂ) : ℝ :=
  (∫ ω, frobNormSq (fun l s ↦ h_frame ω l s - h_hat_frame ω l s) ∂μ) / ((N + L) * M : ℝ)

/-- Definitional unfolding of `mseFrame`. -/
theorem mseFrame_def {Ω : Type*} [MeasurableSpace Ω] {N L M : ℕ}
    (μ : MeasureTheory.Measure Ω)
    (h_frame h_hat_frame : Ω → Matrix (Fin L) (Fin ((N + L) * M)) ℂ) :
    mseFrame μ h_frame h_hat_frame =
      (∫ ω, frobNormSq (fun l s ↦ h_frame ω l s - h_hat_frame ω l s) ∂μ) /
        ((N + L) * M : ℝ) := by rfl

/-- The normalized OFDM frame MSE `mseFrame` is always nonnegative. -/
theorem mseFrame_nonneg {Ω : Type*} [MeasurableSpace Ω] {N L M : ℕ}
    (μ : MeasureTheory.Measure Ω)
    (h_frame h_hat_frame : Ω → Matrix (Fin L) (Fin ((N + L) * M)) ℂ) :
    0 ≤ mseFrame μ h_frame h_hat_frame := by
  rw [mseFrame_def]
  refine div_nonneg (MeasureTheory.integral_nonneg fun ω ↦ frobNormSq_nonneg _) ?_
  positivity

/-- Over a probability measure, `mseFrame` of deterministic matrices equals the normalized squared
Frobenius difference. -/
theorem mseFrame_const {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {N L M : ℕ}
    (h_frame h_hat_frame : Matrix (Fin L) (Fin ((N + L) * M)) ℂ) :
    mseFrame μ (fun _ ↦ h_frame) (fun _ ↦ h_hat_frame) =
      frobNormSq (h_frame - h_hat_frame) / ((N + L) * M : ℝ) := by
  rw [mseFrame_def, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  rfl

/-- Stochastic counterpart of Mostofi and Cox's midpoint approximation lemma for the average
channel response: the expected squared Euclidean distance
$\mathbb{E}[\|\mathbf{h}_{\mathrm{avg}} - \mathbf{h}(t)\|_2^2]$ equals
$(t - \frac{N-1}{2})^2 \mathbb{E}[\|\boldsymbol{\delta}\|_2^2]$ and vanishes uniquely at the
midpoint instant $t = \frac{N-1}{2}$. -/
theorem lemma1_stochastic_avg_minimizes
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {N L : ℕ} [NeZero N] (h0 delta : Ω → Fin L → ℂ)
    (hδ : MeasureTheory.Integrable (fun ω ↦ vecNormSq (delta ω)) μ) (t : ℝ) :
    (∫ ω, vecNormSq (fun l ↦ avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l -
      linearChannelTrajectory (h0 ω) (delta ω) t l) ∂μ) =
      (t - ((N : ℝ) - 1) / 2) ^ 2 * ∫ ω, vecNormSq (delta ω) ∂μ ∧
    (∫ ω, vecNormSq (fun l ↦ avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l -
      linearChannelTrajectory (h0 ω) (delta ω) (((N : ℝ) - 1) / 2) l) ∂μ) = 0 ∧
    (∫ ω, vecNormSq (fun l ↦ avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l -
      linearChannelTrajectory (h0 ω) (delta ω) (((N : ℝ) - 1) / 2) l) ∂μ) ≤
      (∫ ω, vecNormSq (fun l ↦ avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l -
        linearChannelTrajectory (h0 ω) (delta ω) t l) ∂μ) := by
  have heq (s : ℝ) :
      (∫ ω, vecNormSq (fun l ↦ avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l -
        linearChannelTrajectory (h0 ω) (delta ω) s l) ∂μ) =
        (s - ((N : ℝ) - 1) / 2) ^ 2 * ∫ ω, vecNormSq (delta ω) ∂μ := by
    simp_rw [vecNormSq_avg_sub_linearChannelTrajectory]
    exact MeasureTheory.integral_const_mul _ _
  have hmid :
      (∫ ω, vecNormSq (fun l ↦ avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l -
        linearChannelTrajectory (h0 ω) (delta ω) (((N : ℝ) - 1) / 2) l) ∂μ) = 0 := by
    rw [heq]
    ring
  refine ⟨heq t, hmid, ?_⟩
  rw [hmid, heq, ← MeasureTheory.integral_const_mul]
  have h0 : (∫ _ : Ω, (0 : ℝ) ∂μ) = 0 := MeasureTheory.integral_zero Ω ℝ
  rw [← h0]
  exact MeasureTheory.integral_mono (MeasureTheory.integrable_zero Ω ℝ μ)
    (hδ.const_mul ((t - ((N : ℝ) - 1) / 2) ^ 2))
    fun ω ↦ mul_nonneg (sq_nonneg _) (vecNormSq_nonneg (delta ω))

/-- Complex norm-square expansion $\|u + c v\|^2 = \|u\|^2 + c^2 \|v\|^2 + 2 c\,\mathrm{Re}(u v^*)$
for $u, v \in \mathbb{C}$ and $c \in \mathbb{R}$. -/
private theorem norm_add_real_mul_sq_bench (u v : ℂ) (c : ℝ) :
    ‖u + (c : ℂ) * v‖ ^ 2 =
      ‖u‖ ^ 2 + c ^ 2 * ‖v‖ ^ 2 + 2 * c * (u * star v).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  change (u + (c : ℂ) * v).re * (u + (c : ℂ) * v).re +
      (u + (c : ℂ) * v).im * (u + (c : ℂ) * v).im =
    (u.re * u.re + u.im * u.im) + c ^ 2 * (v.re * v.re + v.im * v.im) +
      2 * c * (u * (starRingEnd ℂ) v).re
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Pointwise decomposition of $\|\hat{\mathbf{h}} - \mathbf{h}(s)\|_2^2$ around the
symbol-averaged channel response $\mathbf{h}_{\mathrm{avg}}$ for a linear time-varying channel
$\mathbf{h}(s) = \mathbf{h}_0 + s\,\boldsymbol{\delta}$. -/
theorem vecNormSq_sub_linearChannelTrajectory_eq {N L : ℕ} [NeZero N]
    (h0 delta h_hat : Fin L → ℂ) (s : ℝ) :
    vecNormSq (fun l ↦ h_hat l - linearChannelTrajectory h0 delta s l) =
      vecNormSq (fun l ↦ h_hat l - avgChannelResponse (linearChannelSample N h0 delta) l) +
        (s - ((N : ℝ) - 1) / 2) ^ 2 * vecNormSq delta +
        2 * (((N : ℝ) - 1) / 2 - s) *
          ∑ l : Fin L,
            ((h_hat l - avgChannelResponse (linearChannelSample N h0 delta) l) *
              star (delta l)).re := by
  set c : ℝ := ((N : ℝ) - 1) / 2 - s
  have hterm :
      ∀ l : Fin L,
        ‖h_hat l - linearChannelTrajectory h0 delta s l‖ ^ 2 =
          ‖h_hat l - avgChannelResponse (linearChannelSample N h0 delta) l‖ ^ 2 +
            c ^ 2 * ‖delta l‖ ^ 2 +
            2 * c *
              ((h_hat l - avgChannelResponse (linearChannelSample N h0 delta) l) *
                star (delta l)).re := by
    intro l
    have hsplit :
        h_hat l - linearChannelTrajectory h0 delta s l =
          (h_hat l - avgChannelResponse (linearChannelSample N h0 delta) l) +
            (c : ℂ) * delta l := by
      rw [avgChannelResponse_linearChannelSample]
      simp only [linearChannelTrajectory_apply, c]
      push_cast
      ring
    rw [hsplit, norm_add_real_mul_sq_bench]
  simp_rw [vecNormSq_def, hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hc : c ^ 2 = (s - ((N : ℝ) - 1) / 2) ^ 2 := by dsimp [c]; ring
  rw [hc]

/-- Stochastic counterpart of `lemma1_midpoint_minimizes_ls_dist`: under integrability of the
estimation error energy, slope energy, and error-to-slope inner product together with
expectation-level orthogonality $\mathbb{E}[\mathrm{Re}\langle \hat{\mathbf{h}} -
\mathbf{h}_{\mathrm{avg}}, \boldsymbol{\delta} \rangle] = 0$, the expected squared error
$\mathbb{E}[\|\hat{\mathbf{h}} - \mathbf{h}(t)\|_2^2]$ decomposes as $\mathrm{MSE}_{\mathrm{avg}}
+ (t - \frac{N-1}{2})^2 \mathbb{E}[\|\boldsymbol{\delta}\|_2^2]$ and is minimized at the midpoint
instant $t = \frac{N-1}{2}$. -/
theorem lemma1_stochastic_ls_minimizes
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {N L : ℕ} [NeZero N] (h0 delta h_hat : Ω → Fin L → ℂ)
    (herr : MeasureTheory.Integrable
      (fun ω ↦ vecNormSq (fun l ↦ h_hat ω l -
        avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l)) μ)
    (hδ : MeasureTheory.Integrable (fun ω ↦ vecNormSq (delta ω)) μ)
    (hcross : MeasureTheory.Integrable
      (fun ω ↦ ∑ l : Fin L,
        ((h_hat ω l - avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l) *
          star (delta ω l)).re) μ)
    (horth :
      (∫ ω, ∑ l : Fin L,
        ((h_hat ω l - avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l) *
          star (delta ω l)).re ∂μ) = 0)
    (t : ℝ) :
    (∫ ω, vecNormSq (fun l ↦ h_hat ω l - linearChannelTrajectory (h0 ω) (delta ω) t l) ∂μ) =
      mseAvg μ h_hat (fun ω ↦ avgChannelResponse (linearChannelSample N (h0 ω) (delta ω))) +
        (t - ((N : ℝ) - 1) / 2) ^ 2 * ∫ ω, vecNormSq (delta ω) ∂μ ∧
    (∫ ω, vecNormSq (fun l ↦ h_hat ω l -
        linearChannelTrajectory (h0 ω) (delta ω) (((N : ℝ) - 1) / 2) l) ∂μ) ≤
      (∫ ω, vecNormSq (fun l ↦ h_hat ω l - linearChannelTrajectory (h0 ω) (delta ω) t l) ∂μ) := by
  have hdecomp (s : ℝ) :
      (∫ ω, vecNormSq (fun l ↦ h_hat ω l - linearChannelTrajectory (h0 ω) (delta ω) s l) ∂μ) =
        mseAvg μ h_hat (fun ω ↦ avgChannelResponse (linearChannelSample N (h0 ω) (delta ω))) +
          (s - ((N : ℝ) - 1) / 2) ^ 2 * ∫ ω, vecNormSq (delta ω) ∂μ := by
    simp_rw [vecNormSq_sub_linearChannelTrajectory_eq (N := N)]
    have hsum_int :
        (∫ ω,
          (vecNormSq (fun l ↦ h_hat ω l -
              avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l) +
            (s - ((N : ℝ) - 1) / 2) ^ 2 * vecNormSq (delta ω) +
            2 * (((N : ℝ) - 1) / 2 - s) *
              ∑ l : Fin L,
                ((h_hat ω l - avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l) *
                  star (delta ω l)).re) ∂μ) =
          (∫ ω, vecNormSq (fun l ↦ h_hat ω l -
              avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l) ∂μ) +
          (∫ ω, (s - ((N : ℝ) - 1) / 2) ^ 2 * vecNormSq (delta ω) ∂μ) +
          (∫ ω, 2 * (((N : ℝ) - 1) / 2 - s) *
            ∑ l : Fin L,
              ((h_hat ω l - avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l) *
                star (delta ω l)).re ∂μ) := by
      have h1 :
          MeasureTheory.Integrable
            (fun ω ↦
              vecNormSq (fun l ↦ h_hat ω l -
                  avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l) +
                (s - ((N : ℝ) - 1) / 2) ^ 2 * vecNormSq (delta ω)) μ :=
        herr.add (hδ.const_mul _)
      rw [MeasureTheory.integral_add
          (f := fun ω ↦
            vecNormSq (fun l ↦ h_hat ω l -
                avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l) +
              (s - ((N : ℝ) - 1) / 2) ^ 2 * vecNormSq (delta ω))
          (g := fun ω ↦
            2 * (((N : ℝ) - 1) / 2 - s) *
              ∑ l : Fin L,
                ((h_hat ω l - avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l) *
                  star (delta ω l)).re)
          h1 (hcross.const_mul _),
        MeasureTheory.integral_add
          (f := fun ω ↦ vecNormSq (fun l ↦ h_hat ω l -
            avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l))
          (g := fun ω ↦ (s - ((N : ℝ) - 1) / 2) ^ 2 * vecNormSq (delta ω))
          herr (hδ.const_mul _)]
    rw [hsum_int, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, horth,
      mul_zero, add_zero, mseAvg_def]
  refine ⟨hdecomp t, ?_⟩
  rw [hdecomp (((N : ℝ) - 1) / 2), hdecomp t]
  have hnonneg :
      0 ≤ (t - ((N : ℝ) - 1) / 2) ^ 2 * ∫ ω, vecNormSq (delta ω) ∂μ :=
    mul_nonneg (sq_nonneg _) (MeasureTheory.integral_nonneg fun ω ↦ vecNormSq_nonneg (delta ω))
  linarith

/-- Measurable-random-variable version of `lemma1_stochastic_ls_minimizes`: assuming `h0`,
`delta`, and `h_hat` are `AEStronglyMeasurable`, cross-term integrability follows automatically
from $L^2(\mu)$ integrability `herr` and `hδ` via Cauchy--Schwarz/AM--GM. -/
theorem lemma1_stochastic_ls_minimizes_of_aestronglyMeasurable
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {N L : ℕ} [NeZero N] (h0 delta h_hat : Ω → Fin L → ℂ)
    (herr : MeasureTheory.Integrable
      (fun ω ↦ vecNormSq (fun l ↦ h_hat ω l -
        avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l)) μ)
    (hδ : MeasureTheory.Integrable (fun ω ↦ vecNormSq (delta ω)) μ)
    (h0_meas : MeasureTheory.AEStronglyMeasurable h0 μ)
    (hδ_meas : MeasureTheory.AEStronglyMeasurable delta μ)
    (hh_meas : MeasureTheory.AEStronglyMeasurable h_hat μ)
    (horth :
      (∫ ω, ∑ l : Fin L,
        ((h_hat ω l - avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l) *
          star (delta ω l)).re ∂μ) = 0)
    (t : ℝ) :
    (∫ ω, vecNormSq (fun l ↦ h_hat ω l - linearChannelTrajectory (h0 ω) (delta ω) t l) ∂μ) =
      mseAvg μ h_hat (fun ω ↦ avgChannelResponse (linearChannelSample N (h0 ω) (delta ω))) +
        (t - ((N : ℝ) - 1) / 2) ^ 2 * ∫ ω, vecNormSq (delta ω) ∂μ ∧
    (∫ ω, vecNormSq (fun l ↦ h_hat ω l -
        linearChannelTrajectory (h0 ω) (delta ω) (((N : ℝ) - 1) / 2) l) ∂μ) ≤
      (∫ ω, vecNormSq (fun l ↦ h_hat ω l - linearChannelTrajectory (h0 ω) (delta ω) t l) ∂μ) := by
  have havg_eq :
      (fun ω ↦ avgChannelResponse (linearChannelSample N (h0 ω) (delta ω))) =
        fun ω l ↦ h0 ω l + ((((N : ℝ) - 1) / 2 : ℝ) : ℂ) * delta ω l := by
    ext ω l
    rw [avgChannelResponse_linearChannelSample, linearChannelTrajectory_apply]
  have hcont_avg :
      Continuous (Function.uncurry fun u v : Fin L → ℂ ↦
        fun l : Fin L ↦ u l + ((((N : ℝ) - 1) / 2 : ℝ) : ℂ) * v l) := by
    refine continuous_pi fun l ↦ ?_
    exact ((continuous_apply l).comp continuous_fst).add
      (continuous_const.mul ((continuous_apply l).comp continuous_snd))
  have havg_meas :
      MeasureTheory.AEStronglyMeasurable
        (fun ω ↦ avgChannelResponse (linearChannelSample N (h0 ω) (delta ω))) μ := by
    rw [havg_eq]
    exact hcont_avg.comp_aestronglyMeasurable₂ h0_meas hδ_meas
  have herr_meas :
      MeasureTheory.AEStronglyMeasurable
        (fun ω l ↦ h_hat ω l - avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l)
        μ := by
    have hcont_sub : Continuous (Function.uncurry fun u v : Fin L → ℂ ↦ u - v) :=
      continuous_fst.sub continuous_snd
    exact hcont_sub.comp_aestronglyMeasurable₂ hh_meas havg_meas
  have hcont_cross :
      Continuous (Function.uncurry fun u v : Fin L → ℂ ↦
        ∑ l : Fin L, (u l * star (v l)).re) := by
    change Continuous (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦
      ∑ l : Fin L, (p.1 l * star (p.2 l)).re)
    fun_prop
  have hcross_meas :
      MeasureTheory.AEStronglyMeasurable
        (fun ω ↦ ∑ l : Fin L,
          ((h_hat ω l - avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l) *
            star (delta ω l)).re) μ :=
    hcont_cross.comp_aestronglyMeasurable₂ herr_meas hδ_meas
  have hcross :
      MeasureTheory.Integrable
        (fun ω ↦ ∑ l : Fin L,
          ((h_hat ω l - avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l) *
            star (delta ω l)).re) μ := by
    refine MeasureTheory.Integrable.mono' ((herr.add hδ).const_mul (1 / 2 : ℝ)) hcross_meas ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_eq_abs]
    calc
      |∑ l : Fin L,
          ((h_hat ω l - avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l) *
            star (delta ω l)).re|
          ≤ ∑ l : Fin L,
              |((h_hat ω l - avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l) *
                star (delta ω l)).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : Fin L,
            ‖h_hat ω l - avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l‖ *
              ‖delta ω l‖ := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          calc
            |((h_hat ω l - avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l) *
                star (delta ω l)).re|
                ≤ ‖(h_hat ω l - avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l) *
                    star (delta ω l)‖ := Complex.abs_re_le_norm _
            _ = ‖h_hat ω l - avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l‖ *
                  ‖delta ω l‖ := by rw [norm_mul, norm_star]
      _ ≤ ∑ l : Fin L,
            (1 / 2 : ℝ) *
              (‖h_hat ω l - avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l‖ ^ 2 +
                ‖delta ω l‖ ^ 2) := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          linarith [two_mul_le_add_sq
            ‖h_hat ω l - avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l‖
            ‖delta ω l‖]
      _ = (1 / 2 : ℝ) *
            (vecNormSq (fun l ↦ h_hat ω l -
                avgChannelResponse (linearChannelSample N (h0 ω) (delta ω)) l) +
              vecNormSq (delta ω)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, vecNormSq_def, vecNormSq_def]
  exact lemma1_stochastic_ls_minimizes μ h0 delta h_hat herr hδ hcross horth t

/-- In the single-tap ($L = 1$) noiseless regime with any unimodular pilot sequence $\mathbf{a}$,
the least-squares estimator recovers $\mathbf{h}_{\mathrm{avg}}$ exactly (connecting `lsEstimator`
to `lemma1_midpoint_minimizes_ls_dist` and `lemma1_stochastic_ls_minimizes`). -/
theorem lemma1_singleTap_lsEstimator_eq_avg {N : ℕ} [NeZero N]
    (h : Fin 1 → Fin N → ℂ) {a : Fin N → ℂ} (ha : IsUnimodular a) :
    lsEstimator a (receivedSignal h a 0) = avgChannelResponse h := by
  have hG : gramMatrix (pilotCyclicMatrix 1 a) = (N : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext r c
    fin_cases r; fin_cases c
    rw [gramMatrix_def, pilotCyclicMatrix_gram_apply_eq_pacf, sub_self,
      pacf_zero_of_isUnimodular ha, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hinv_eq :
      ((1 / (N : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
        gramMatrix (pilotCyclicMatrix 1 a) = 1 := by
    rw [hG, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, one_div_mul_cancel hN,
      one_smul]
  have hinv :
      (gramMatrix (pilotCyclicMatrix 1 a))⁻¹ =
        (1 / (N : ℂ)) • (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
    Matrix.inv_eq_left_inv hinv_eq
  ext l
  fin_cases l
  rw [lsEstimator_def, hinv, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, avgChannelResponse_apply]
  congr 1
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, pilotCyclicMatrix_apply,
    receivedSignal_apply, Fin.sum_univ_one, Fin.isValue, Pi.zero_apply, add_zero, sub_zero,
    Fin.val_zero, CharP.cast_eq_zero]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  calc
    star (a (cyclicIdx N (n : ℤ))) * (h 0 n * a (cyclicIdx N (n : ℤ)))
        = (star (a (cyclicIdx N (n : ℤ))) * a (cyclicIdx N (n : ℤ))) * h 0 n := by ring
    _ = h 0 n := by rw [ha.star_mul_self _, one_mul]

/-- Concrete Rademacher witness demonstrating that `lemma1_stochastic_ls_minimizes` holds for a
zero-mean noisy estimator $\hat{\mathbf{h}} = \mathbf{h}_{\mathrm{avg}} \pm 1$ satisfying
expectation orthogonality even though pointwise $\mu$-a.e. orthogonality fails. -/
theorem lemma1_stochastic_rademacher_noisy_example :
    let μ : MeasureTheory.Measure Bool :=
      (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac true +
        (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac false
    let h0 : Bool → Fin 1 → ℂ := fun _ _ ↦ 0
    let delta : Bool → Fin 1 → ℂ := fun _ _ ↦ 1
    let h_hat : Bool → Fin 1 → ℂ := fun b _ ↦ (3 / 2 : ℂ) + if b then 1 else -1
    MeasureTheory.IsProbabilityMeasure μ ∧
      (∫ b, ∑ l : Fin 1,
        ((h_hat b l - avgChannelResponse (linearChannelSample 4 (h0 b) (delta b)) l) *
          star (delta b l)).re ∂μ) = 0 ∧
      ¬ (∀ᵐ b ∂μ,
        (∑ l : Fin 1,
          ((h_hat b l - avgChannelResponse (linearChannelSample 4 (h0 b) (delta b)) l) *
            star (delta b l)).re) = 0) ∧
      ∀ t : ℝ,
        (∫ b, vecNormSq (fun l ↦ h_hat b l -
            linearChannelTrajectory (h0 b) (delta b) (((4 : ℝ) - 1) / 2) l) ∂μ) ≤
          (∫ b, vecNormSq (fun l ↦ h_hat b l -
            linearChannelTrajectory (h0 b) (delta b) t l) ∂μ) := by
  intro μ h0 delta h_hat
  have huniv : μ Set.univ = 1 := by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply]
    rw [mul_one]
    exact ENNReal.add_halves 1
  have hprob : MeasureTheory.IsProbabilityMeasure μ := ⟨huniv⟩
  have hfin : MeasureTheory.IsFiniteMeasure μ := inferInstance
  have hf_int : ∀ f : Bool → ℝ, MeasureTheory.Integrable f μ := fun f ↦
    MeasureTheory.Integrable.of_finite
  have havg_val :
      ∀ b : Bool, avgChannelResponse (linearChannelSample 4 (h0 b) (delta b)) 0 = (3 / 2 : ℂ) := by
    intro b
    rw [avgChannelResponse_linearChannelSample, linearChannelTrajectory_apply]
    simp [h0, delta]
    norm_num
  have hcross_val :
      ∀ b : Bool,
        (∑ l : Fin 1,
          ((h_hat b l - avgChannelResponse (linearChannelSample 4 (h0 b) (delta b)) l) *
            star (delta b l)).re) = if b then (1 : ℝ) else (-1 : ℝ) := by
    intro b
    rw [Fin.sum_univ_one]
    simp only [h_hat, delta, havg_val b, star_one, mul_one, add_sub_cancel_left]
    cases b <;> simp
  have horth :
      (∫ b, ∑ l : Fin 1,
        ((h_hat b l - avgChannelResponse (linearChannelSample 4 (h0 b) (delta b)) l) *
          star (delta b l)).re ∂μ) = 0 := by
    have hcongr :
        (fun b : Bool ↦ ∑ l : Fin 1,
          ((h_hat b l - avgChannelResponse (linearChannelSample 4 (h0 b) (delta b)) l) *
            star (delta b l)).re) = fun b ↦ if b then (1 : ℝ) else (-1 : ℝ) :=
      funext hcross_val
    rw [hcongr]
    simp only [μ]
    rw [MeasureTheory.integral_add_measure
      (MeasureTheory.integrable_dirac (by norm_num) |>.smul_measure (by norm_num))
      (MeasureTheory.integrable_dirac (by norm_num) |>.smul_measure (by norm_num)),
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
    norm_num
  have hnot_ae :
      ¬ (∀ᵐ b ∂μ,
        (∑ l : Fin 1,
          ((h_hat b l - avgChannelResponse (linearChannelSample 4 (h0 b) (delta b)) l) *
            star (delta b l)).re) = 0) := by
    intro hae
    have hnull :
        μ {b | (∑ l : Fin 1,
          ((h_hat b l - avgChannelResponse (linearChannelSample 4 (h0 b) (delta b)) l) *
            star (delta b l)).re) ≠ 0} = 0 := MeasureTheory.ae_iff.mp hae
    have htrue_mem :
        true ∈ {b : Bool | (∑ l : Fin 1,
          ((h_hat b l - avgChannelResponse (linearChannelSample 4 (h0 b) (delta b)) l) *
            star (delta b l)).re) ≠ 0} := by
      simp only [Set.mem_ofPred_eq, hcross_val true, ↓reduceIte, ne_eq, one_ne_zero,
        not_false_eq_true]
    have hle :
        μ {true} ≤ μ {b | (∑ l : Fin 1,
          ((h_hat b l - avgChannelResponse (linearChannelSample 4 (h0 b) (delta b)) l) *
            star (delta b l)).re) ≠ 0} :=
      MeasureTheory.measure_mono (Set.singleton_subset_iff.mpr htrue_mem)
    rw [hnull] at hle
    have hpos : μ {true} = (1 / 2 : ENNReal) := by simp [μ]
    rw [hpos] at hle
    norm_num at hle
  refine ⟨hprob, horth, hnot_ae, fun t ↦ ?_⟩
  exact (lemma1_stochastic_ls_minimizes μ h0 delta h_hat
    (hf_int _) (hf_int _) (hf_int _) horth t).2

/-- Counterexample showing that Mostofi and Cox's midpoint lemma (Lemma 1, first claim) requires
linear time variation: for $N = 3$, $L = 1$, and the nonlinear channel $h[0, n] = \mathbf{1}_{n=1}$,
the symbol-averaged channel response is $\mathbf{h}_{\mathrm{avg}} = [1/3]$, whose squared distance
to $\mathbf{h}_n$ is strictly larger at the midpoint $n = (3 - 1) / 2 = 1$ ($4/9$) than at
$n = 0$ ($1/9$). -/
theorem erratum_lemma1_nonlinear_counterexample :
    ∃ h : Fin 1 → Fin 3 → ℂ,
      avgChannelResponse h = ![1 / 3] ∧
      vecNormSq (fun l ↦ avgChannelResponse h l - h l ⟨0, by decide⟩) <
        vecNormSq (fun l ↦ avgChannelResponse h l - h l ⟨(3 - 1) / 2, by decide⟩) := by
  let h : Fin 1 → Fin 3 → ℂ := fun _ n ↦ if (n : ℕ) = 1 then 1 else 0
  have havg : avgChannelResponse h = ![1 / 3] := by
    ext l
    fin_cases l
    simp only [avgChannelResponse_apply, Fin.sum_univ_three, h]
    norm_num
  refine ⟨h, havg, ?_⟩
  rw [havg]
  simp only [vecNormSq_def, Fin.sum_univ_one, Matrix.cons_val_zero, h]
  norm_num

/-- Counterexample showing that Lemma 1's second claim ($\hat{\mathbf{h}} =
\hat{\mathbf{h}}_{\mathrm{avg}}$ and midpoint optimality of $\|\hat{\mathbf{h}} -
\mathbf{h}_n\|_2^2$) fails even on a noiseless linear time-varying channel with an orthogonal
unimodular pilot ($\mathrm{CR}_1 = 0$) unless error-to-slope orthogonality holds: for $N = 4$,
$L = 2$, $\mathbf{a} = [1, 1, -1, 1]^\mathrm{T}$, $\mathbf{h}_0 = \mathbf{0}$, and
$\boldsymbol{\delta} = [1, 1]^\mathrm{T}$, we have $\mathrm{CR}_1(\mathbf{a}) = 0$,
$\hat{\mathbf{h}}_{\mathrm{LS}} = [1/2, 1/2]^\mathrm{T} \ne [3/2, 3/2]^\mathrm{T} =
\mathbf{h}_{\mathrm{avg}}$, and $\|\hat{\mathbf{h}}_{\mathrm{LS}} - \mathbf{h}(t)\|_2^2$ is
strictly smaller at $n = 1$ ($1/2$) and $t = 1/2$ ($0$) than at the midpoint $t = 3/2$ ($2$). -/
theorem erratum_lemma1_ls_counterexample :
    ∃ (a : Fin 4 → ℂ) (h0 delta : Fin 2 → ℂ),
      IsUnimodular a ∧
      criterionCR1 2 a = 0 ∧
      let h := linearChannelSample 4 h0 delta
      let h_hat := lsEstimator a (receivedSignal h a 0)
      h_hat ≠ avgChannelResponse h ∧
      vecNormSq (fun l ↦ h_hat l - h l ⟨1, by decide⟩) <
        vecNormSq (fun l ↦ h_hat l - linearChannelTrajectory h0 delta (((4 : ℝ) - 1) / 2) l) ∧
      vecNormSq (fun l ↦ h_hat l - linearChannelTrajectory h0 delta (1 / 2) l) <
        vecNormSq (fun l ↦ h_hat l - linearChannelTrajectory h0 delta (((4 : ℝ) - 1) / 2) l) := by
  let a : Fin 4 → ℂ := ![1, 1, -1, 1]
  let h0 : Fin 2 → ℂ := 0
  let delta : Fin 2 → ℂ := ![1, 1]
  have ha : IsUnimodular a := by
    rw [isUnimodular_iff]
    intro k
    fin_cases k <;> simp [a]
  have hc0 : cyclicIdx 4 0 = 0 := cyclicIdx_zero 4
  have hc1 : cyclicIdx 4 1 = 1 := cyclicIdx_natCast_of_lt (by decide)
  have hc2 : cyclicIdx 4 2 = 2 := cyclicIdx_natCast_of_lt (by decide)
  have hc3 : cyclicIdx 4 3 = 3 := cyclicIdx_natCast_of_lt (by decide)
  have hcm1 : cyclicIdx 4 (-1) = 3 := by
    rw [← cyclicIdx_add_nat]
    exact cyclicIdx_natCast_of_lt (by decide)
  have hG : gramMatrix (pilotCyclicMatrix 2 a) = (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext r c
    rw [gramMatrix_def, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases r <;> fin_cases c <;>
      simp [pilotCyclicMatrix_apply, Matrix.conjTranspose_apply, hc0, hc1, hc2, hc3, hcm1, a] <;>
      norm_num
  have hG' :
      (pilotCyclicMatrix 2 a).conjTranspose * pilotCyclicMatrix 2 a =
        (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simpa [gramMatrix_def] using hG
  have hcr1 : criterionCR1 2 a = 0 := (criterionCR1_eq_zero_iff_gram_eq a).mpr hG'
  have hinv_eq :
      ((1 / (4 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        gramMatrix (pilotCyclicMatrix 2 a) = 1 := by
    rw [hG, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hinv :
      (gramMatrix (pilotCyclicMatrix 2 a))⁻¹ =
        (1 / (4 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.inv_eq_left_inv hinv_eq
  refine ⟨a, h0, delta, ha, hcr1, ?_⟩
  dsimp only
  have hh_hat :
      lsEstimator a (receivedSignal (linearChannelSample 4 h0 delta) a 0) = ![1 / 2, 1 / 2] := by
    ext l
    rw [lsEstimator_def, hinv, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    fin_cases l <;>
      simp [Matrix.conjTranspose_apply, pilotCyclicMatrix_apply, receivedSignal_apply,
        linearChannelSample_apply, hc0, hc1, hc2, hc3, hcm1, h0, delta, a] <;>
      norm_num
  have havg :
      avgChannelResponse (linearChannelSample 4 h0 delta) = ![3 / 2, 3 / 2] := by
    ext l
    rw [avgChannelResponse_linearChannelSample, linearChannelTrajectory_apply]
    fin_cases l <;> simp [h0, delta] <;> norm_num
  have hne :
      lsEstimator a (receivedSignal (linearChannelSample 4 h0 delta) a 0) ≠
        avgChannelResponse (linearChannelSample 4 h0 delta) := by
    intro heq
    have h0' := congr_fun heq 0
    rw [hh_hat, havg] at h0'
    norm_num at h0'
  have hd1 :
      vecNormSq (fun l ↦
          lsEstimator a (receivedSignal (linearChannelSample 4 h0 delta) a 0) l -
            linearChannelSample 4 h0 delta l ⟨1, by decide⟩) <
        vecNormSq (fun l ↦
          lsEstimator a (receivedSignal (linearChannelSample 4 h0 delta) a 0) l -
            linearChannelTrajectory h0 delta (((4 : ℝ) - 1) / 2) l) := by
    rw [hh_hat]
    simp only [vecNormSq_def, Fin.sum_univ_two, linearChannelSample_apply,
      linearChannelTrajectory_apply, h0, delta, Fin.isValue, Pi.zero_apply]
    norm_num
  have hd2 :
      vecNormSq (fun l ↦
          lsEstimator a (receivedSignal (linearChannelSample 4 h0 delta) a 0) l -
            linearChannelTrajectory h0 delta (1 / 2) l) <
        vecNormSq (fun l ↦
          lsEstimator a (receivedSignal (linearChannelSample 4 h0 delta) a 0) l -
            linearChannelTrajectory h0 delta (((4 : ℝ) - 1) / 2) l) := by
    rw [hh_hat]
    simp only [vecNormSq_def, Fin.sum_univ_two, linearChannelTrajectory_apply, h0, delta,
      Fin.isValue, Pi.zero_apply]
    norm_num
  exact ⟨hne, hd1, hd2⟩

/-- Stochastic expectation identity for Equation (14) (`lsEstimationError_jakesChannel_eq`):
for a random Jakes doubly selective channel realization `(g ω, omega ω)` and additive noise `w ω`,
`mseAvg` equals the expectation of the squared norm of the ICI-plus-noise error vector. -/
theorem mseAvg_jakesChannel_eq {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {N L Q : ℕ} [NeZero N]
    (g : Ω → Fin Q → Fin L → ℂ) (omega : Ω → Fin Q → Fin L → ℝ)
    (a : Fin N → ℂ) (w : Ω → Fin N → ℂ) :
    mseAvg μ
      (fun ω ↦ lsEstimator a (receivedSignal (jakesChannel (N := N) (g ω) (omega ω)) a (w ω)))
      (fun ω ↦ avgChannelResponse (jakesChannel (N := N) (g ω) (omega ω))) =
      ∫ ω, vecNormSq
        ((∑ q : Fin Q,
          (((gramMatrix (pilotCyclicMatrix L a))⁻¹ * (pilotCyclicMatrix L a).conjTranspose *
            Matrix.hadamard (pilotCyclicMatrix L a) (dopplerVandermonde N (omega ω) q) -
            Matrix.diagonal (gammaVec N (omega ω) q)).mulVec (g ω q))) +
          ((gramMatrix (pilotCyclicMatrix L a))⁻¹ *
            (pilotCyclicMatrix L a).conjTranspose).mulVec (w ω)) ∂μ := by
  rw [mseAvg_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hdiff :
      (fun l : Fin L ↦
        lsEstimator a (receivedSignal (jakesChannel (N := N) (g ω) (omega ω)) a (w ω)) l -
          avgChannelResponse (jakesChannel (N := N) (g ω) (omega ω)) l) =
        lsEstimator a (receivedSignal (jakesChannel (N := N) (g ω) (omega ω)) a (w ω)) -
          avgChannelResponse (jakesChannel (N := N) (g ω) (omega ω)) := by rfl
  rw [hdiff, lsEstimationError_jakesChannel_eq]

/-- Under $\mu$-almost-everywhere satisfaction of the zero-ICI condition on the pilot sequence
`a`, `mseAvg` over the Jakes channel reduces purely to the expected squared norm of the filtered
noise term. -/
theorem mseAvg_jakesChannel_eq_noise_of_unbiased_cond
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {N L Q : ℕ} [NeZero N]
    (g : Ω → Fin Q → Fin L → ℂ) (omega : Ω → Fin Q → Fin L → ℝ)
    (a : Fin N → ℂ) (w : Ω → Fin N → ℂ)
    (h_unbiased : ∀ᵐ ω ∂μ, ∀ q : Fin Q,
      (gramMatrix (pilotCyclicMatrix L a))⁻¹ * (pilotCyclicMatrix L a).conjTranspose *
        Matrix.hadamard (pilotCyclicMatrix L a) (dopplerVandermonde N (omega ω) q) -
        Matrix.diagonal (gammaVec N (omega ω) q) = 0) :
    mseAvg μ
      (fun ω ↦ lsEstimator a (receivedSignal (jakesChannel (N := N) (g ω) (omega ω)) a (w ω)))
      (fun ω ↦ avgChannelResponse (jakesChannel (N := N) (g ω) (omega ω))) =
      ∫ ω, vecNormSq
        (((gramMatrix (pilotCyclicMatrix L a))⁻¹ *
          (pilotCyclicMatrix L a).conjTranspose).mulVec (w ω)) ∂μ := by
  rw [mseAvg_def]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [h_unbiased] with ω hω
  have hdiff :
      (fun l : Fin L ↦
        lsEstimator a (receivedSignal (jakesChannel (N := N) (g ω) (omega ω)) a (w ω)) l -
          avgChannelResponse (jakesChannel (N := N) (g ω) (omega ω)) l) =
        lsEstimator a (receivedSignal (jakesChannel (N := N) (g ω) (omega ω)) a (w ω)) -
          avgChannelResponse (jakesChannel (N := N) (g ω) (omega ω)) := by rfl
  rw [hdiff, lsEstimationError_eq_noise_of_unbiased_cond _ _ _ _ hω]

/-! ### Section V: Benchmarks, Frame Geometry, Zadoff--Chu Pilots, and Extended $m$-Sequences -/

/-- Ambiguity level in decibels (dB) of a length-$N$ sequence $\mathbf{a}$ at delay $\tau$ and
Doppler shift $f$:
$$\mathrm{ambiguity\ level}(\mathbf{a}; \tau, f) =
20 \log_{10}
\frac{|\widetilde{AF}_{\mathbf{a}}(\tau, f)|}{|\widetilde{AF}_{\mathbf{a}}(0, 0)|}.$$ -/
noncomputable def ambiguityLevelDB {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ) (f : ℝ) : ℝ :=
  20 * Real.logb 10 (‖opaaf a τ f‖ / ‖opaaf a 0 0‖)

/-- Definitional unfolding of `ambiguityLevelDB`. -/
theorem ambiguityLevelDB_def {N : ℕ} [NeZero N] (a : Fin N → ℂ) (τ : ℤ) (f : ℝ) :
    ambiguityLevelDB a τ f = 20 * Real.logb 10 (‖opaaf a τ f‖ / ‖opaaf a 0 0‖) := by rfl

/-- At the origin $(\tau, f) = (0, 0)$, the ambiguity level vanishes whenever
$\widetilde{AF}_{\mathbf{a}}(0, 0) \neq 0$. -/
theorem ambiguityLevelDB_zero_zero {N : ℕ} [NeZero N] {a : Fin N → ℂ}
    (h0 : opaaf a 0 0 ≠ 0) :
    ambiguityLevelDB a 0 0 = 0 := by
  rw [ambiguityLevelDB_def, div_self (norm_ne_zero_iff.mpr h0), Real.logb_one, mul_zero]

/-- For a unimodular sequence $\mathbf{a}$ of length $N$, $\widetilde{AF}_{\mathbf{a}}(0, 0) = N$
and the ambiguity level simplifies to
$20 \log_{10}(|\widetilde{AF}_{\mathbf{a}}(\tau, f)| / N)$. -/
theorem IsUnimodular.ambiguityLevelDB_eq {N : ℕ} [NeZero N] {a : Fin N → ℂ}
    (ha : IsUnimodular a) (τ : ℤ) (f : ℝ) :
    ambiguityLevelDB a τ f = 20 * Real.logb 10 (‖opaaf a τ f‖ / (N : ℝ)) := by
  rw [ambiguityLevelDB_def, ha.opaaf_zero_left_zero, Complex.norm_natCast]

/-- Cramér--Rao lower bound (CRLB) for channel estimation under time-invariant channel conditions:
$\mathrm{CRLB} = \frac{N_{\mathrm{CP}}}{N} \sigma^2$. -/
noncomputable def crlbTimeInvariant (N_CP N : ℕ) (sigmaSq : ℝ) : ℝ :=
  (N_CP : ℝ) / (N : ℝ) * sigmaSq

/-- Definitional unfolding of `crlbTimeInvariant`. -/
theorem crlbTimeInvariant_def (N_CP N : ℕ) (sigmaSq : ℝ) :
    crlbTimeInvariant N_CP N sigmaSq = (N_CP : ℝ) / (N : ℝ) * sigmaSq := by rfl

/-- The time-invariant Cramér--Rao lower bound is nonnegative whenever $\sigma^2 \ge 0$. -/
theorem crlbTimeInvariant_nonneg (N_CP N : ℕ) {sigmaSq : ℝ} (hσ : 0 ≤ sigmaSq) :
    0 ≤ crlbTimeInvariant N_CP N sigmaSq := by
  rw [crlbTimeInvariant_def]
  positivity

/-- Total time-domain sample count $(N + L) M$ across an OFDM frame of $M = M_P + M_D(M_P - 1)$
symbols with subcarrier count $N$ and cyclic prefix / tap length $L$. -/
def frameMseSampleCount (N L M_P M_D : ℕ) : ℕ :=
  (N + L) * ofdmFrameLength M_P M_D

/-- Definitional unfolding of `frameMseSampleCount`. -/
theorem frameMseSampleCount_def (N L M_P M_D : ℕ) :
    frameMseSampleCount N L M_P M_D = (N + L) * ofdmFrameLength M_P M_D := by rfl

/-- Normalized Frobenius squared error of a single frame realization
$\|\mathbf{h} - \hat{\mathbf{h}}\|_F^2 / ((N + L) M)$. -/
noncomputable def frameSampleMSE {N L M_P M_D : ℕ}
    (h_frame h_hat_frame :
      Matrix (Fin L) (Fin ((N + L) * ofdmFrameLength M_P M_D)) ℂ) : ℝ :=
  frobNormSq (h_frame - h_hat_frame) / (frameMseSampleCount N L M_P M_D : ℝ)

/-- Definitional unfolding of `frameSampleMSE`. -/
theorem frameSampleMSE_def {N L M_P M_D : ℕ}
    (h_frame h_hat_frame :
      Matrix (Fin L) (Fin ((N + L) * ofdmFrameLength M_P M_D)) ℂ) :
    frameSampleMSE h_frame h_hat_frame =
      frobNormSq (h_frame - h_hat_frame) / (frameMseSampleCount N L M_P M_D : ℝ) := by rfl

/-- Single-realization frame MSE `frameSampleMSE` is always nonnegative. -/
theorem frameSampleMSE_nonneg {N L M_P M_D : ℕ}
    (h_frame h_hat_frame :
      Matrix (Fin L) (Fin ((N + L) * ofdmFrameLength M_P M_D)) ℂ) :
    0 ≤ frameSampleMSE h_frame h_hat_frame := by
  rw [frameSampleMSE_def]
  exact div_nonneg (frobNormSq_nonneg _) (Nat.cast_nonneg _)

/-- Expectation of `frameSampleMSE` coincides with `mseFrame` at
$M = \mathrm{ofdmFrameLength}(M_P, M_D)$. -/
theorem mseFrame_eq_integral_frameSampleMSE {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {N L M_P M_D : ℕ}
    (h_frame h_hat_frame :
      Ω → Matrix (Fin L) (Fin ((N + L) * ofdmFrameLength M_P M_D)) ℂ) :
    mseFrame μ h_frame h_hat_frame =
      ∫ ω, frameSampleMSE (h_frame ω) (h_hat_frame ω) ∂μ := by
  rw [mseFrame_def, ← MeasureTheory.integral_div]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  have hsub :
      (fun l s ↦ h_frame ω l s - h_hat_frame ω l s) = h_frame ω - h_hat_frame ω := by rfl
  rw [hsub, frameSampleMSE_def, frameMseSampleCount_def]
  push_cast
  rfl

/-- Zero-based OFDM symbol index $j (M_D + 1)$ of the $j$-th pilot OFDM symbol in a frame with
$M_D$ data symbols between consecutive pilot symbols. -/
def pilotSymbolIdx (M_D : ℕ) (j : ℕ) : ℕ :=
  j * (M_D + 1)

/-- Definitional unfolding of `pilotSymbolIdx`. -/
theorem pilotSymbolIdx_def (M_D j : ℕ) :
    pilotSymbolIdx M_D j = j * (M_D + 1) := by rfl

/-- Every pilot symbol index $j \in \mathrm{Fin}\,M_P$ lies strictly inside the OFDM frame
of length $M = M_P + M_D(M_P - 1)$. -/
theorem pilotSymbolIdx_lt_ofdmFrameLength (M_P M_D : ℕ) (j : Fin M_P) :
    pilotSymbolIdx M_D j < ofdmFrameLength M_P M_D := by
  rw [pilotSymbolIdx_def, ofdmFrameLength_def]
  have hj : (j : ℕ) ≤ M_P - 1 := Nat.le_pred_of_lt j.isLt
  have hmul : (j : ℕ) * (M_D + 1) ≤ (M_P - 1) * (M_D + 1) := Nat.mul_le_mul_right _ hj
  have hexp : (M_P - 1) * (M_D + 1) = (M_P - 1) + M_D * (M_P - 1) := by ring
  have hpos : 0 < M_P := j.pos
  omega

/-- Section V.C frame length benchmark: with $M_P = 8$ pilot symbols and $M_D = 1$ data symbol
between consecutive pilots, the OFDM frame contains $15$ symbols. -/
theorem ofdmFrameLength_eight_one : ofdmFrameLength 8 1 = 15 := by
  rw [ofdmFrameLength_def]

/-- Zadoff--Chu benchmark pilot sequence of length $N$ and root parameter $\mu \in \mathbb{Z}$
from Section V.C:
$$s_{\mathrm{zc}}^{(\mu)}[k] = \zeta_{2N}^{-\mu k^2}.$$ -/
noncomputable def zcPilotSeq (N : ℕ) (mu : ℤ) (k : Fin N) : ℂ :=
  zetaPow (2 * N) (-(mu : ℝ) * (k : ℝ) ^ 2)

/-- Definitional unfolding of `zcPilotSeq`. -/
theorem zcPilotSeq_def (N : ℕ) (mu : ℤ) (k : Fin N) :
    zcPilotSeq N mu k = zetaPow (2 * N) (-(mu : ℝ) * (k : ℝ) ^ 2) := by rfl

/-- Every Zadoff--Chu pilot sequence `zcPilotSeq N mu` is unimodular. -/
theorem isUnimodular_zcPilotSeq (N : ℕ) (mu : ℤ) :
    IsUnimodular (zcPilotSeq N mu) := by
  rw [isUnimodular_iff]
  intro k
  rw [zcPilotSeq_def]
  exact norm_zetaPow (2 * N) _

section
open PaperLib

/-- For even length $N$, the Section V.C Zadoff--Chu pilot sequence `zcPilotSeq N mu` coincides
entrywise with `ZMod.zadoffChu N mu 0`. -/
theorem zcPilotSeq_eq_zadoffChu {N : ℕ} [NeZero N] (hN : Even N) (mu : ℤ) (k : Fin N) :
    zcPilotSeq N mu k = ZMod.zadoffChu N mu 0 (k : ZMod N) := by
  rw [zcPilotSeq_def, zetaPow_def, ZMod.zadoffChu_natCast_eq_exp]
  have hmod : N % 2 = 0 := Nat.even_iff.mp hN
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [hmod]
  congr 1
  push_cast
  field_simp [hN_ne]
  ring

/-- Bridge relating `pacf (zcPilotSeq N mu) τ` to `ZMod.periodicAutoCorr` of `ZMod.zadoffChu`. -/
private theorem pacf_zcPilotSeq_eq_periodicAutoCorr {N : ℕ} [NeZero N] (hN : Even N)
    (mu τ : ℤ) :
    pacf (zcPilotSeq N mu) τ =
      ZMod.periodicAutoCorr (ZMod.zadoffChu N mu 0) (τ : ZMod N) := by
  rw [pacf_def, pccf_def, ZMod.periodicAutoCorr_eq_sum]
  have hsum_fin :
      (∑ k : Fin N,
        zcPilotSeq N mu k * star (zcPilotSeq N mu (cyclicIdx N ((k : ℤ) + τ)))) =
        ∑ k : Fin N,
          ZMod.zadoffChu N mu 0 ((k : ℕ) : ZMod N) *
            star (ZMod.zadoffChu N mu 0 (((k : ℕ) : ZMod N) + (τ : ZMod N))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zcPilotSeq_eq_zadoffChu hN, zcPilotSeq_eq_zadoffChu hN]
    have hidx :
        ((cyclicIdx N ((k : ℤ) + τ) : ℕ) : ZMod N) =
          ((k : ℕ) : ZMod N) + (τ : ZMod N) := by
      rw [zmod_cast_cyclicIdx]
      push_cast
      rfl
    rw [hidx]
  let e : Fin N ≃ ZMod N :=
    { toFun := fun k ↦ (k : ℕ)
      invFun := fun x ↦ ⟨x.val, ZMod.val_lt x⟩
      left_inv := fun k ↦ Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt])
      right_inv := fun x ↦ ZMod.natCast_zmod_val x }
  rw [hsum_fin]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Whenever $N$ is even and $\gcd(\mu, N) = 1$, the periodic autocorrelation of `zcPilotSeq N mu`
vanishes at every integer lag $\tau$ not divisible by $N$ (by the Chu--Popović CAZAC theorem
`ZMod.isCazac_zadoffChu`). -/
theorem pacf_zcPilotSeq_eq_zero {N : ℕ} [NeZero N] (hN : Even N) {mu : ℤ}
    (hgcd : Int.gcd mu N = 1) {τ : ℤ} (hτ : ¬ (N : ℤ) ∣ τ) :
    pacf (zcPilotSeq N mu) τ = 0 := by
  rw [pacf_zcPilotSeq_eq_periodicAutoCorr hN]
  have hτ_ne : (τ : ZMod N) ≠ 0 := by
    intro h0
    exact hτ ((ZMod.intCast_zmod_eq_zero_iff_dvd τ N).mp h0)
  exact (ZMod.isZeroAutoCorr_iff.mp (ZMod.isCazac_zadoffChu hgcd 0).isZeroAutoCorr)
    (τ : ZMod N) hτ_ne

end

/-- For even $N$, $L \le N$, and $\gcd(\mu, N) = 1$, the Zadoff--Chu pilot sequence satisfies
$\mathrm{CR}_1(\mathbf{s}_{\mathrm{zc}}^{(\mu)}) = 0$. -/
theorem criterionCR1_zcPilotSeq_eq_zero {N L : ℕ} [NeZero N] (hN : Even N) (hLN : L ≤ N)
    {mu : ℤ} (hgcd : Int.gcd mu N = 1) :
    criterionCR1 L (zcPilotSeq N mu) = 0 := by
  rw [(isUnimodular_zcPilotSeq N mu).criterionCR1_eq_zero_iff_isZCZ,
    isZCZ_iff_forall_pacf_eq_zero]
  intro τ hτ
  rw [Finset.mem_Icc] at hτ
  have hndvd : ¬ (N : ℤ) ∣ τ := by
    intro hdvd
    have hle : (N : ℤ) ≤ τ := Int.le_of_dvd (by omega) hdvd
    have hlt : ((L - 1 : ℕ) : ℤ) < (N : ℤ) := by omega
    omega
  exact pacf_zcPilotSeq_eq_zero hN hgcd hndvd

/-- Extended $m$-sequence of length $128$ over $\mathrm{GF}(2, 7)$ from Section V.C:
$$s_{\mathrm{m}}[k] = (-1)^{\mathrm{Tr}(\alpha^k)} \quad (0 \le k < 127), \qquad
s_{\mathrm{m}}[127] = 1.$$ -/
noncomputable def extendedMSeq (α : GaloisField 2 7) (k : Fin 128) : ℂ :=
  if (k : ℕ) < 127 then
    ((-1 : ℂ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 7) (α ^ (k : ℕ))).val)
  else 1

/-- Definitional unfolding of `extendedMSeq`. -/
theorem extendedMSeq_def (α : GaloisField 2 7) (k : Fin 128) :
    extendedMSeq α k =
      if (k : ℕ) < 127 then
        ((-1 : ℂ) ^ (Algebra.trace (ZMod 2) (GaloisField 2 7) (α ^ (k : ℕ))).val)
      else 1 := by rfl

/-- The appended final entry $s_{\mathrm{m}}[127]$ of the extended $m$-sequence equals $1$. -/
theorem extendedMSeq_last (α : GaloisField 2 7) :
    extendedMSeq α ⟨127, by decide⟩ = 1 := by
  rw [extendedMSeq_def]
  simp

/-- Every entry of the extended $m$-sequence takes value $1$ or $-1$. -/
theorem extendedMSeq_values (α : GaloisField 2 7) (k : Fin 128) :
    extendedMSeq α k = 1 ∨ extendedMSeq α k = -1 := by
  rw [extendedMSeq_def]
  split_ifs with hk
  · have hlt : (Algebra.trace (ZMod 2) (GaloisField 2 7) (α ^ (k : ℕ))).val < 2 :=
      ZMod.val_lt _
    have hval :
        (Algebra.trace (ZMod 2) (GaloisField 2 7) (α ^ (k : ℕ))).val = 0 ∨
        (Algebra.trace (ZMod 2) (GaloisField 2 7) (α ^ (k : ℕ))).val = 1 := by omega
    rcases hval with h0 | h1
    · left; simp [h0]
    · right; simp [h1]
  · left; rfl

/-- Every extended $m$-sequence `extendedMSeq α` is unimodular. -/
theorem isUnimodular_extendedMSeq (α : GaloisField 2 7) :
    IsUnimodular (extendedMSeq α) := by
  rw [isUnimodular_iff]
  intro k
  rcases extendedMSeq_values α k with h | h <;> simp [h]

/-- There exists a primitive element $\alpha \in \mathrm{GF}(2, 7)$ of multiplicative order
$2^7 - 1 = 127$. -/
theorem exists_primitiveRoot_galoisField_2_7 :
    ∃ α : GaloisField 2 7, IsPrimitiveRoot α 127 := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField 2 7)ˣ)
  have hcard_field : Nat.card (GaloisField 2 7) = 128 := by
    rw [GaloisField.card 2 (n := 7) (by decide)]
    norm_num
  have hcard_units : Nat.card (GaloisField 2 7)ˣ = 127 := by
    rw [Nat.card_units, hcard_field]
  have hord : orderOf u = 127 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, hcard_units]
  refine ⟨(u : GaloisField 2 7), IsPrimitiveRoot.coe_units_iff.mpr ?_⟩
  rw [← hord]
  exact IsPrimitiveRoot.orderOf u

/-- For any primitive element $\alpha \in \mathrm{GF}(2, 7)$ of order $127$, the extended
$m$-sequence `extendedMSeq α` is non-constant and attains $-1$ at some index $k < 128$. -/
theorem extendedMSeq_nontrivial_of_primitive {α : GaloisField 2 7}
    (hα : IsPrimitiveRoot α 127) :
    ∃ k : Fin 128, extendedMSeq α k = -1 := by
  classical
  have : Fintype (GaloisField 2 7) := Fintype.ofFinite (GaloisField 2 7)
  have hsurj : Function.Surjective (Algebra.trace (ZMod 2) (GaloisField 2 7)) :=
    Algebra.trace_surjective (ZMod 2) (GaloisField 2 7)
  obtain ⟨x, hx⟩ := hsurj 1
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hx
    exact zero_ne_one hx
  have hα_ne : α ≠ 0 := by
    intro h0
    have h1 := hα.pow_eq_one
    rw [h0, zero_pow (by decide : 127 ≠ 0)] at h1
    exact zero_ne_one h1
  let img : Finset (GaloisField 2 7) := (Finset.range 127).image (fun k : ℕ ↦ α ^ k)
  let nonzeros : Finset (GaloisField 2 7) := Finset.univ.erase 0
  have hsub : img ⊆ nonzeros := by
    intro y hy
    dsimp only [img] at hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨pow_ne_zero k hα_ne, Finset.mem_univ _⟩
  have hcard_img : img.card = 127 := by
    dsimp only [img]
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range 127
    · intro i hi j hj hij
      exact hα.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij
  have hcard_nz : nonzeros.card = 127 := by
    have hcard_field : Fintype.card (GaloisField 2 7) = 128 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (n := 7) (by decide)]
      norm_num
    dsimp only [nonzeros]
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : GaloisField 2 7)),
      Finset.card_univ, hcard_field]
  have heq : img = nonzeros := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_img, hcard_nz])
  have hx_mem : x ∈ img := by
    rw [heq]
    exact Finset.mem_erase.mpr ⟨hx_ne, Finset.mem_univ x⟩
  dsimp only [img] at hx_mem
  rcases Finset.mem_image.mp hx_mem with ⟨k, hk_lt, hpow⟩
  have hk_lt_127 : k < 127 := Finset.mem_range.mp hk_lt
  refine ⟨⟨k, by omega⟩, ?_⟩
  rw [extendedMSeq_def]
  simp only [hk_lt_127, ↓reduceIte, hpow, hx, ZMod.val_one, pow_one]

/-- Every unimodular O-ZAZ sequence of size $Z \times F_r$ with $F_r > 0$ and $L - 1 \le Z$
satisfies the first pilot design criterion $\mathrm{CR}_1(\mathbf{a}) = 0$ (formalizing the
Appendix I claim that minimizing the oversampled ISL satisfies $\mathrm{CR}_1$). -/
theorem IsOZAZ.criterionCR1_eq_zero {N L Z : ℕ} [NeZero N] {a : Fin N → ℂ}
    (ha : IsUnimodular a) {F_r : ℝ} (hF : 0 < F_r) (hLZ : L - 1 ≤ Z) (h : IsOZAZ a Z F_r) :
    criterionCR1 L a = 0 := by
  rw [ha.criterionCR1_eq_zero_iff_isZCZ, isZCZ_iff_forall_pacf_eq_zero]
  have hzcz := h.isZCZ hF
  rw [isZCZ_iff_forall_pacf_eq_zero] at hzcz
  intro τ hτ
  rw [Finset.mem_Icc] at hτ
  exact hzcz τ (Finset.mem_Icc.mpr ⟨hτ.1, by omega⟩)

/-- Concrete non-degenerate joint witness at $N = 4$, $L = 2$ using the unimodular sequence
$\mathbf{a} = [1, 1, -1, 1]^\mathrm{T}$ (showing `IsUnimodular`, `criterionCR1 = 0`, `IsZCZ`, and
nonsingular `gramMatrix` jointly on explicit numbers). -/
theorem zcPilotSeq_four_one_witness :
    let a : Fin 4 → ℂ := ![1, 1, -1, 1]
    IsUnimodular a ∧ criterionCR1 2 a = 0 ∧ IsZCZ a 1 ∧
      (gramMatrix (pilotCyclicMatrix 2 a)).det ≠ 0 := by
  dsimp only
  set a : Fin 4 → ℂ := ![1, 1, -1, 1]
  have ha : IsUnimodular a := by
    rw [isUnimodular_iff]
    intro k
    fin_cases k
    · change ‖(1 : ℂ)‖ = 1; exact norm_one
    · change ‖(1 : ℂ)‖ = 1; exact norm_one
    · change ‖(-1 : ℂ)‖ = 1; exact (norm_neg (1 : ℂ)).trans norm_one
    · change ‖(1 : ℂ)‖ = 1; exact norm_one
  have hc0 : cyclicIdx 4 0 = 0 := cyclicIdx_zero 4
  have hc1 : cyclicIdx 4 1 = 1 := cyclicIdx_natCast_of_lt (by decide)
  have hc2 : cyclicIdx 4 2 = 2 := cyclicIdx_natCast_of_lt (by decide)
  have hc3 : cyclicIdx 4 3 = 3 := cyclicIdx_natCast_of_lt (by decide)
  have hc4 : cyclicIdx 4 4 = 0 := by
    change cyclicIdx 4 (0 + 1 * ((4 : ℕ) : ℤ)) = 0
    rw [cyclicIdx_add_mul_right, hc0]
  have ha0 : a 0 = 1 := rfl
  have ha1 : a 1 = 1 := rfl
  have ha2 : a 2 = -1 := rfl
  have ha3 : a 3 = 1 := rfl
  have hpacf1 : pacf a 1 = 0 := by
    rw [pacf_def, pccf_def, Fin.sum_univ_four]
    change a 0 * star (a (cyclicIdx 4 1)) + a 1 * star (a (cyclicIdx 4 2)) +
      a 2 * star (a (cyclicIdx 4 3)) + a 3 * star (a (cyclicIdx 4 4)) = 0
    rw [hc1, hc2, hc3, hc4, ha0, ha1, ha2, ha3]
    norm_num
  have hzcz : IsZCZ a 1 := by
    rw [isZCZ_iff_forall_pacf_eq_zero]
    intro τ hτ
    have hτ1 : τ = 1 := by rw [Finset.mem_Icc] at hτ; omega
    subst hτ1
    exact hpacf1
  have hcr1 : criterionCR1 2 a = 0 := ha.criterionCR1_eq_zero_iff_isZCZ.mpr hzcz
  exact ⟨ha, hcr1, hzcz, gramMatrix_det_ne_zero_of_criterionCR1_eq_zero hcr1⟩

end Papers.arxiv_2409_17707
