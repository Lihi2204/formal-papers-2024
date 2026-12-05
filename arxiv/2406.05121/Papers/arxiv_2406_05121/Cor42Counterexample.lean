module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartmut Führ, Max Getter, "Energy
   Propagation in Scattering Convolution Networks Can Be Arbitrarily Slow", arXiv:2406.05121v2,
   https://arxiv.org/abs/2406.05121, DOI: https://doi.org/10.1016/j.acha.2025.101790. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05121.Defs
import Papers.arxiv_2406_05121.CuspSignal
import Papers.arxiv_2406_05121.EnergyDecomposition
import Papers.arxiv_2406_05121.FourierOperators
import Papers.arxiv_2406_05121.IntegralBounds
import Papers.arxiv_2406_05121.ParsevalFrame
import Papers.arxiv_2406_05121.SmoothWavelets
import Papers.arxiv_2406_05121.UfcBank
import Papers.arxiv_2406_05121.WeightCriteria
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Counterexamples to the Literal Prefactor in Corollary 4.2

Complete standard-Lean-axioms refutations (`not_cor_4_2_N1` and `not_cor_4_2_N2`) of the literal
explicit inequality stated in Corollary 4.2 (`ACHA_FuGe25.tex`, line 1577):
$$W_N(f) \le \max\{1, \frac{2(\lfloor d/2 \rfloor + 1)}{\alpha r_1}\} D_\Psi
(\|f\|_2^2 - \|f * \chi\|_2^2) \alpha^N.$$

* At $N = 1$, `not_cor_4_2_N1` refutes the bound on the concrete smooth UFC bank `ufcBank (1 / 4)`
  (`D_\Psi \le 1 / 4`, $\alpha = 1 / 5$, $r_1 = 1$, where the literal prefactor evaluates to
  $1/2 < 1$ on any high-pass filter with $f * \chi = 0$).
* At $N = 2$, `not_cor_4_2_N2` refutes the $\alpha r_1$ denominator by constructing a smooth
  piecewise geometric/arithmetic UFC filter bank (`c42Bank`) with $r_1 = 1$, $D_\Psi \le 1$, and
  $\alpha \to 0^+$, paired with a modulated dilated `cuspSignal1D` whose $W_2(f)$ stays bounded
  below by a uniform positive constant while the literal bound shrinks as $\mathcal{O}(\alpha)$.

## Main declarations

* `Papers.arxiv_2406_05121.not_cor_4_2_N1`: refutation of literal Corollary 4.2 at depth $N = 1$.
* `Papers.arxiv_2406_05121.not_cor_4_2_N2`: refutation of literal Corollary 4.2 at depth $N = 2$.

## Source correspondence

* Section 4.1 (`ACHA_FuGe25.tex`, lines 1573–1594): Corollary 4.2.

## Formalization notes

* Corollary 4.2 (`ACHA_FuGe25.tex`, line 1577): at $N = 1$,
  $W_1(f) = \|f\|_2^2 - \|f * \chi\|_2^2$ cannot be bounded by a factor $< 1$ times
  $\|f\|_2^2 - \|f * \chi\|_2^2$; for $N \ge 2$, the shifted Step-1 bound applies Theorem 3.5 at
  depth $N - 1$, introducing $\alpha^{N-2}$ so the denominator requires $\alpha^2 r_1$ instead of
  $\alpha r_1$.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter FourierTransform
open scoped Topology Matrix FourierTransform InnerProductSpace ENNReal Convolution Pointwise

/-! ### Depth $N = 1$ Counterexample (`not_cor_4_2_N1`) -/

/-- Refutation of literal Corollary 4.2 at depth $N = 1$ in dimension $d = 1$ on the smooth
uniform-bandwidth filter bank `ufcBank (1 / 4)`. -/
theorem not_cor_4_2_N1 :
    ∃ (χ : FilterFun 1) (Ψ : Set (FilterFun 1))
      (κ : ℕ) (r : ℕ → ℝ) (γ ρ : ℝ) (f : L2Signal 1),
      IsScatteringFilterBank χ Ψ ∧ HasUniformFreqConcentration Ψ κ r γ ρ ∧
      let α : ℝ := decayFactor γ ρ
      max 1 (2 * ((⌊(1 : ℝ) / 2⌋ : ℝ) + 1) / (α * r 1)) *
        ufcBound Ψ * (‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2) * α ^ (1 : ℕ) <
        energyRemainder Ψ 1 f := by
  let s : ℝ := 1 / 4
  have hs : 0 < s := by norm_num
  let χ : FilterFun 1 := ufcFather s hs
  let Ψ : Set (FilterFun 1) := ufcBank s hs
  let _instBank : IsScatteringFilterBank χ Ψ := isScatteringFilterBank_ufc s hs
  have hufc := hasUniformFreqConcentration_ufcBank s hs
  let f : L2Signal 1 := (ufcPosFilter s hs 1).1
  have hconv_χ : convL2 f χ = 0 := by
    apply (Lp.fourierTransformₗᵢ (Eucl 1) ℂ).injective
    have hzero : 𝓕 (0 : L2Signal 1) = 0 := (Lp.fourierTransformₗᵢ (Eucl 1) ℂ).map_zero
    change 𝓕 (convL2 f χ) = 𝓕 (0 : L2Signal 1)
    rw [hzero, Lp.ext_iff]
    filter_upwards [fourier_convL2 f χ,
      fourier_L2_ae_eq_fourier_L1 (ufcPosFilter s hs 1).1 (ufcPosFilter s hs 1).2,
      Lp.coeFn_zero ℂ 2 (volume : Measure (Eucl 1))] with ξ h1 h2 h3
    rw [h1, h2, h3, Pi.zero_apply]
    by_cases hmem : ‖ξ‖ ≤ 1 + s / 2
    · have hf0 : 𝓕 (⇑(ufcPosFilter s hs 1).1) ξ = 0 := by
        by_contra hne
        have hsupp := (tsupport_fourier_ufcPosFilter_subset s hs 1)
          (subset_tsupport _ (Function.mem_support.mpr hne))
        have hle : |ξ 0| ≤ 1 + s / 2 := norm_eucl1_eq ξ ▸ hmem
        have hxi : ξ 0 ≤ 1 + s / 2 := (abs_le.mp hle).2
        have h1s : 1 + s ≤ ξ 0 := by simpa [Nat.cast_one, one_mul] using hsupp.1
        have hbad : 1 + s ≤ 1 + s / 2 := h1s.trans hxi
        linarith
      rw [hf0, zero_mul]
    · have hχ0 : 𝓕 (⇑χ.1) ξ = 0 := by
        by_contra hne
        have hsupp := (tsupport_fourier_ufcFather_subset s hs)
          (subset_tsupport _ (Function.mem_support.mpr hne))
        rw [Metric.mem_closedBall, dist_zero_right] at hsupp
        exact hmem hsupp
      rw [hχ0, mul_zero]
  have hf_ne0 : f ≠ 0 := by
    intro h0
    let ξ₀ : Eucl 1 := eucl1CLE.symm (1 + (1 : ℝ) * s + s / 2)
    have hξ₀_lo : 1 + ((1 : ℕ) : ℝ) * s + s / 2 ≤ ξ₀ 0 := by
      rw [Nat.cast_one, eucl1CLE_symm_apply]
    have hξ₀_hi : ξ₀ 0 ≤ 1 + (((1 : ℕ) : ℝ) + 1) * s := by
      rw [Nat.cast_one, eucl1CLE_symm_apply]; linarith
    have hval := fourier_ufcPosFilter_eq_one s hs 1 hξ₀_lo hξ₀_hi
    have hzero : 𝓕 (⇑f) ξ₀ = 0 := by
      rw [fourier_congr_ae (h0 ▸ Lp.coeFn_zero ℂ 2 volume :
        (⇑f : Eucl 1 → ℂ) =ᵐ[volume] 0) ξ₀]
      simp [Real.fourier_eq]
    rw [show (ufcPosFilter s hs 1).1 = f from rfl, hzero] at hval
    exact zero_ne_one hval
  have hf_sq : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf_ne0)
  have hw1 : energyRemainder Ψ 1 f = ‖f‖ ^ 2 := by
    rw [energyRemainder_succ_cons χ Ψ (subset_insert χ Ψ) 0 f]
    have hterm : (fun ψ : Ψ ↦ energyRemainder Ψ 0 (stepPropagator ψ.1 f)) =
        fun ψ : Ψ ↦ ‖convL2 f ψ.1‖ ^ 2 := by
      ext ψ; rw [energyRemainder_zero, stepPropagator_apply, norm_modulusL2]
    rw [hterm, (IsScatteringFilterBank.hasSum_filter_norm_sq (χ := χ) (Ψ := Ψ) f).tsum_eq,
      hconv_χ, norm_zero, zero_pow two_ne_zero, sub_zero]
  let γ : ℝ := 1 / (1 + 2 * s)
  let α : ℝ := decayFactor γ 0
  have hα_eq : α = 1 / 5 := by
    have hγ_eq : γ = 2 / 3 := by dsimp only [γ, s]; norm_num
    rw [show α = decayFactor γ 0 from rfl, decayFactor_def, hγ_eq]
    rw [show (1 : ℝ) - 4 * (2 / 3) / (1 + 2 / 3) ^ 2 * (1 - 0) ^ 2 = (1 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hfl : (⌊(1 : ℝ) / 2⌋ : ℝ) = 0 := by
    have : ⌊(1 : ℝ) / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    exact_mod_cast this
  have hr1 : ufcScale s 1 = 1 := by simp [ufcScale_def]
  have hufc_bd := ufcBound_ufcBank_le s hs
  have hD_nn : 0 ≤ ufcBound Ψ := by
    rw [ufcBound_def]
    exact Real.sSup_nonneg (by rintro _ ⟨ψ, _, rfl⟩; exact freqRadius_nonneg ψ)
  have hpre : max 1 (2 * ((⌊(1 : ℝ) / 2⌋ : ℝ) + 1) / (α * ufcScale s 1)) = 10 := by
    rw [hfl, hα_eq, hr1]
    norm_num
  refine ⟨χ, Ψ, 2, ufcScale s, γ, 0, f, _instBank, hufc, ?_⟩
  change max 1 (2 * ((⌊(1 : ℝ) / 2⌋ : ℝ) + 1) / (α * ufcScale s 1)) *
      ufcBound Ψ * (‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2) * α ^ (1 : ℕ) < energyRemainder Ψ 1 f
  rw [hpre, hconv_χ, norm_zero, zero_pow two_ne_zero, sub_zero, pow_one, hα_eq, hw1]
  have hmul_le : 10 * ufcBound Ψ * ‖f‖ ^ 2 * (1 / 5) ≤ (1 / 2 : ℝ) * ‖f‖ ^ 2 := by
    have h1 : 10 * ufcBound Ψ * (1 / 5) ≤ 1 / 2 := by
      dsimp only [Ψ, s] at hufc_bd ⊢
      linarith
    nlinarith
  linarith

/-! ### Piecewise Scale & Smooth Bank for Depth $N = 2$ Counterexample (`not_cor_4_2_N2`) -/

private lemma exists_piecewise_threshold {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 4) :
    let b : ℝ := 1 + ε
    ∃ M : ℕ, 3 ≤ M ∧ 1 / 2 ≤ b ^ (M - 1) * ε ∧ b ^ (M - 2) * ε < 1 / 2 := by
  intro b
  have hb : 1 < b := by linarith
  have hten : Tendsto (fun m : ℕ ↦ b ^ (m - 1) * ε) atTop atTop := by
    have h1 : Tendsto (fun m : ℕ ↦ b ^ (m - 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hb).comp (tendsto_sub_atTop_nat 1)
    exact h1.atTop_mul_const hε0
  have hex : ∃ m : ℕ, 2 ≤ m ∧ 1 / 2 ≤ b ^ (m - 1) * ε :=
    (eventually_atTop.mp ((eventually_ge_atTop 2).and (hten.eventually_ge_atTop (1 / 2)))).elim
      fun m hm ↦ ⟨m, hm m le_rfl⟩
  classical
  let M : ℕ := Nat.find hex
  have hM_spec := Nat.find_spec hex
  have hM_gt2 : 2 < M := by
    by_contra hle
    have hM_eq2 : M = 2 := by omega
    have hval : 1 / 2 ≤ b ^ (M - 1) * ε := hM_spec.2
    rw [hM_eq2] at hval
    have : b ^ (2 - 1) * ε ≤ (5 / 4) * (1 / 4) := by
      have : b ≤ 5 / 4 := by dsimp only [b]; linarith
      nlinarith
    linarith
  have hM_pred_lt : b ^ (M - 2) * ε < 1 / 2 := by
    by_contra! hge
    have hlt := Nat.find_min hex (show M - 1 < M by omega)
    apply hlt
    exact ⟨by omega, by simpa [show M - 1 - 1 = M - 2 by omega] using hge⟩
  exact ⟨M, by omega, hM_spec.2, hM_pred_lt⟩

private def c42Scale (b : ℝ) (M j : ℕ) : ℝ :=
  if j ≤ M then b ^ ((j : ℝ) - 1) else b ^ ((M : ℝ) - 1) + ((j - M : ℕ) : ℝ) * (1 / 2)

private lemma c42Scale_one {b : ℝ} {M : ℕ} (hM : 1 ≤ M) : c42Scale b M 1 = 1 := by
  simp [c42Scale, hM]

private lemma c42Scale_pos {b : ℝ} (hb : 1 < b) (M : ℕ) {j : ℕ} (_hj : 1 ≤ j) :
    0 < c42Scale b M j := by
  dsimp only [c42Scale]
  split_ifs
  · exact Real.rpow_pos_of_pos (by linarith) _
  · have := Real.rpow_pos_of_pos (by linarith : 0 < b) ((M : ℝ) - 1)
    positivity

private lemma c42Scale_strictMonoOn {b : ℝ} (hb : 1 < b) (M : ℕ) :
    StrictMonoOn (c42Scale b M) (Ici 1) := by
  intro i _ j _ hij
  dsimp only [c42Scale]
  split_ifs with hi hj hj
  · exact Real.rpow_lt_rpow_of_exponent_lt hb (sub_lt_sub_right (Nat.cast_lt.mpr hij) 1)
  · have h1 : b ^ ((i : ℝ) - 1) ≤ b ^ ((M : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le hb.le (sub_le_sub_right (Nat.cast_le.mpr hi) 1)
    have hj_sub : (0 : ℝ) < ((j - M : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  · omega
  · have hlt : ((i - M : ℕ) : ℝ) < ((j - M : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
    linarith

private lemma c42Scale_step_gt {b : ℝ} (hb : 1 < b) (M j : ℕ) :
    c42Scale b M j < c42Scale b M (j + 1) := by
  by_cases hj0 : j = 0
  · subst hj0
    dsimp only [c42Scale]
    split_ifs with h0 h1
    · have hlt : (-1 : ℝ) < 0 := by norm_num
      simpa using Real.rpow_lt_rpow_of_exponent_lt hb hlt
    · have h0_eq : b ^ ((0 : ℝ) - 1) = b⁻¹ := by
        rw [zero_sub, Real.rpow_neg_one]
      have hM0 : M = 0 := by omega
      subst hM0
      simp only [Nat.cast_zero, zero_sub, Real.rpow_neg_one, tsub_zero]
      linarith
    · omega
    · omega
  · exact c42Scale_strictMonoOn hb M (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) (by omega)

private lemma c42Scale_sInf_ratio {ε : ℝ} (hε0 : 0 < ε) (M : ℕ) (hM : 3 ≤ M)
    (hM_lo : 1 / 2 ≤ (1 + ε) ^ (M - 1) * ε) :
    let b : ℝ := 1 + ε
    b ^ (-2 : ℝ) = sInf ((fun j : ℕ ↦ c42Scale b M j / c42Scale b M (j + 2)) '' Ici 1) := by
  intro b
  have hb : 1 < b := by linarith
  have hb_pos : 0 < b := by linarith
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨1, mem_Ici.mpr le_rfl, ?_⟩, ?_⟩
  · dsimp only [c42Scale]
    simp only [show 1 ≤ M by omega, ↓reduceIte, hM]
    push_cast
    rw [← Real.rpow_sub hb_pos]
    congr 1; norm_num
  · rintro _ ⟨j, hj, rfl⟩
    rw [mem_Ici] at hj
    have hr_pos1 := c42Scale_pos hb M hj
    have hr_pos2 := c42Scale_pos hb M (show 1 ≤ j + 2 by omega)
    have hpow2 : b ^ (-2 : ℝ) = (b ^ 2)⁻¹ := by rw [Real.rpow_neg hb_pos.le, Real.rpow_two]
    suffices h : c42Scale b M (j + 2) ≤ b ^ 2 * c42Scale b M j by
      rw [hpow2, le_div_iff₀ hr_pos2]
      calc (b ^ 2)⁻¹ * c42Scale b M (j + 2)
          ≤ (b ^ 2)⁻¹ * (b ^ 2 * c42Scale b M j) :=
            mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (sq_nonneg _))
        _ = c42Scale b M j := inv_mul_cancel_left₀ (sq_pos_of_pos hb_pos).ne' _
    by_cases hj2 : j + 2 ≤ M
    · simp only [c42Scale, hj2, ↓reduceIte, show j ≤ M by omega]
      rw [← Real.rpow_natCast b 2, ← Real.rpow_add hb_pos]
      apply Real.rpow_le_rpow_of_exponent_le hb.le
      push_cast; linarith
    · by_cases hj_eq : j + 1 = M
      · have hjM : j = M - 1 := by omega
        subst hjM
        have hle1 : M - 1 ≤ M := by omega
        simp only [c42Scale, hj2, hle1, ↓reduceIte]
        have hM_add : M - 1 + 2 - M = 1 := by omega
        rw [hM_add, Nat.cast_one, one_mul]
        have heq1 : b ^ ((M : ℝ) - 1) = b ^ (M - 1) := by
          rw [← Real.rpow_natCast b (M - 1), Nat.cast_sub (by omega), Nat.cast_one]
        have heq2 : b ^ (((M - 1 : ℕ) : ℝ) - 1) = b ^ (M - 2) := by
          rw [← Real.rpow_natCast b (M - 2), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          congr 1; ring
        have hM_mul : b ^ (M - 1) = b * b ^ (M - 2) := by
          have hsub : M - 1 = (M - 2) + 1 := by omega
          rw [hsub, pow_succ']
        have hb2 : b ^ 2 * b ^ (M - 2) = b * b ^ (M - 1) := by
          rw [hM_mul]; ring
        rw [heq1, heq2, hb2]
        have hdiff : b * b ^ (M - 1) - b ^ (M - 1) = b ^ (M - 1) * ε := by
          dsimp only [b]; ring
        linarith
      · have hjM : M ≤ j := by omega
        simp only [c42Scale, hj2, ↓reduceIte]
        have hdiff_one : c42Scale b M (j + 2) = c42Scale b M j + 1 := by
          dsimp only [c42Scale]
          split_ifs with hj_le
          · have hj_eqM : j = M := by omega
            subst hj_eqM
            rw [Nat.add_sub_cancel_left]
            norm_num
          · have hsub : j + 2 - M = (j - M) + 2 := by omega
            rw [hsub, Nat.cast_add, Nat.cast_ofNat]
            ring
        have hM_le_r : b ^ (M - 1) ≤ c42Scale b M j := by
          have heq : b ^ (M - 1) = c42Scale b M M := by
            dsimp only [c42Scale]
            simp only [le_rfl, ↓reduceIte]
            rw [← Real.rpow_natCast b (M - 1), Nat.cast_sub (by omega), Nat.cast_one]
          rw [heq]
          exact (c42Scale_strictMonoOn hb M).monotoneOn (mem_Ici.mpr (by omega))
            (mem_Ici.mpr (by omega)) hjM
        have h1_le_diff : 1 ≤ (b ^ 2 - 1) * b ^ (M - 1) := by
          have hid : (b ^ 2 - 1) * b ^ (M - 1) = (b + 1) * (b ^ (M - 1) * ε) := by
            dsimp only [b]; ring
          rw [hid]
          nlinarith
        have h2 : (b ^ 2 - 1) * b ^ (M - 1) ≤ (b ^ 2 - 1) * c42Scale b M j :=
          mul_le_mul_of_nonneg_left hM_le_r (by nlinarith)
        have hgoal : c42Scale b M (j + 2) ≤ b ^ 2 * c42Scale b M j := by linarith [hdiff_one]
        by_cases hj_eqM : j = M
        · subst hj_eqM
          simpa only [c42Scale, hj2, le_rfl, ↓reduceIte] using hgoal
        · simpa only [c42Scale, hj2, show ¬ j ≤ M by omega, ↓reduceIte] using hgoal

private lemma c42Scale_diff_le_two {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 4) (M : ℕ)
    (hM : 3 ≤ M) (hM_hi : (1 + ε) ^ (M - 2) * ε < 1 / 2) (j : ℕ) (_hj : 1 ≤ j) :
    let b : ℝ := 1 + ε
    c42Scale b M (j + 2) - c42Scale b M j ≤ 2 := by
  intro b
  have hb : 1 < b := by linarith
  have hb_le : b ≤ 5 / 4 := by linarith
  by_cases hj2 : j + 2 ≤ M
  · simp only [c42Scale, hj2, show j ≤ M by omega, ↓reduceIte]
    have heq1 : b ^ (((j + 2 : ℕ) : ℝ) - 1) = b ^ 2 * b ^ ((j : ℝ) - 1) := by
      rw [← Real.rpow_natCast b 2, ← Real.rpow_add (by linarith)]
      congr 1; push_cast; ring
    have hj_le_M2 : b ^ ((j : ℝ) - 1) ≤ b ^ (M - 2) := by
      rw [← Real.rpow_natCast b (M - 2)]
      apply Real.rpow_le_rpow_of_exponent_le hb.le
      have hcast : (j : ℝ) + 2 ≤ (M : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ M)
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
      linarith
    have hmul : (b ^ 2 - 1) * b ^ ((j : ℝ) - 1) ≤ (b ^ 2 - 1) * b ^ (M - 2) :=
      mul_le_mul_of_nonneg_left hj_le_M2 (by nlinarith)
    have hid : (b ^ 2 - 1) * b ^ (M - 2) = (b + 1) * (b ^ (M - 2) * ε) := by
      dsimp only [b]; ring
    rw [heq1]
    nlinarith
  · by_cases hj_eq : j + 1 = M
    · have hjM : j = M - 1 := by omega
      subst hjM
      simp only [c42Scale, hj2, show M - 1 ≤ M by omega, ↓reduceIte,
        show M - 1 + 2 - M = 1 by omega, Nat.cast_one, one_mul]
      have heq1 : b ^ ((M : ℝ) - 1) = b ^ (M - 1) := by
        rw [← Real.rpow_natCast b (M - 1), Nat.cast_sub (by omega), Nat.cast_one]
      have heq2 : b ^ (((M - 1 : ℕ) : ℝ) - 1) = b ^ (M - 2) := by
        rw [← Real.rpow_natCast b (M - 2), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        congr 1; ring
      have hdiff : b ^ (M - 1) - b ^ (M - 2) = b ^ (M - 2) * ε := by
        have hsub : M - 1 = (M - 2) + 1 := by omega
        rw [hsub, pow_succ']; dsimp only [b]; ring
      rw [heq1, heq2]
      linarith
    · have hM_le_j : M ≤ j := by omega
      simp only [c42Scale, hj2, ↓reduceIte]
      split_ifs with hjm
      · have hj_eqM : j = M := by omega
        subst hj_eqM
        rw [Nat.add_sub_cancel_left]
        norm_num
      · have hsub : j + 2 - M = (j - M) + 2 := by omega
        rw [hsub, Nat.cast_add, Nat.cast_ofNat]
        linarith

private noncomputable def c42Mid (b : ℝ) (M k : ℕ) : ℝ :=
  (c42Scale b M (k + 1) + c42Scale b M (k + 2)) / 2

private def c42Cutoff {b : ℝ} (hb : 1 < b) (M k : ℕ) : ℝ → ℝ :=
  let r₁ := c42Scale b M (k + 1)
  let m := c42Mid b M k
  bumpSin r₁ m (c42Scale_pos hb M (by omega))
    (by dsimp only [r₁, m, c42Mid]; linarith [c42Scale_step_gt hb M (k + 1)])

private def c42PosProfile {b : ℝ} (hb : 1 < b) (M k : ℕ) : ℝ → ℝ :=
  let r₁ := c42Scale b M (k + 1)
  let m₁ := c42Mid b M k
  let r₂ := c42Scale b M (k + 2)
  let m₂ := c42Mid b M (k + 1)
  windowCosSin r₁ m₁ r₂ m₂ (c42Scale_pos hb M (by omega))
    (by dsimp only [r₁, m₁, c42Mid]; linarith [c42Scale_step_gt hb M (k + 1)])
    (by dsimp only [r₂, m₂, c42Mid]; linarith [c42Scale_step_gt hb M (k + 2)])
    (by dsimp only [m₁, r₂, c42Mid]; linarith [c42Scale_step_gt hb M (k + 1)])

private def c42Father {b : ℝ} (hb : 1 < b) (M : ℕ) : FilterFun 1 :=
  smoothRealFreqFilter1D (c42Cutoff hb M 0)
    (contDiff_bumpSin _ _ _ _) (hasCompactSupport_bumpSin _ _ _ _)

private def c42PosFilter {b : ℝ} (hb : 1 < b) (M k : ℕ) : FilterFun 1 :=
  smoothRealFreqFilter1D (c42PosProfile hb M k)
    (contDiff_windowCosSin _ _ _ _ _ _ _ _) (hasCompactSupport_windowCosSin _ _ _ _ _ _ _ _)

private def c42NegFilter {b : ℝ} (hb : 1 < b) (M k : ℕ) : FilterFun 1 :=
  reflectFilter (c42PosFilter hb M k)

private def c42Bank {b : ℝ} (hb : 1 < b) (M : ℕ) : Set (FilterFun 1) :=
  Set.range (c42PosFilter hb M) ∪ Set.range (c42NegFilter hb M)

private lemma fourier_c42Father {b : ℝ} (hb : 1 < b) (M : ℕ) (ξ : Eucl 1) :
    𝓕 (⇑(c42Father hb M).1) ξ = ((c42Cutoff hb M 0 (ξ 0) : ℝ) : ℂ) :=
  fourier_smoothRealFreqFilter1D _ _ _ ξ

private lemma fourier_c42PosFilter {b : ℝ} (hb : 1 < b) (M k : ℕ) (ξ : Eucl 1) :
    𝓕 (⇑(c42PosFilter hb M k).1) ξ = ((c42PosProfile hb M k (ξ 0) : ℝ) : ℂ) :=
  fourier_smoothRealFreqFilter1D _ _ _ ξ

private lemma fourier_c42NegFilter {b : ℝ} (hb : 1 < b) (M k : ℕ) (ξ : Eucl 1) :
    𝓕 (⇑(c42NegFilter hb M k).1) ξ = ((c42PosProfile hb M k ((-ξ) 0) : ℝ) : ℂ) := by
  rw [c42NegFilter, fourier_reflectFilter, fourier_c42PosFilter]

private lemma injective_c42_elim {b : ℝ} (hb : 1 < b) (M : ℕ) :
    Function.Injective (Sum.elim (c42PosFilter hb M) (c42NegFilter hb M)) := by
  have hpos_inj : Function.Injective (c42PosFilter hb M) := by
    intro k₁ k₂ heq
    by_contra hne
    let t₀ : ℝ := (c42Mid b M k₁ + c42Scale b M (k₁ + 2)) / 2
    let ξ := eucl1CLE.symm t₀
    have hf := congr_fun (congr_arg (fun ψ : FilterFun 1 ↦ 𝓕 (⇑ψ.1)) heq) ξ
    have h1 : 𝓕 (⇑(c42PosFilter hb M k₁).1) ξ = 1 := by
      rw [fourier_c42PosFilter, c42PosProfile,
        windowCosSin_eq_one _ _ _ _ _ _ _ _
          (by
            simp only [ξ, eucl1CLE_symm_apply, t₀, c42Mid]
            linarith [c42Scale_step_gt hb M (k₁ + 1)])
          (by
            simp only [ξ, eucl1CLE_symm_apply, t₀, c42Mid]
            linarith [c42Scale_step_gt hb M (k₁ + 1)]),
        Complex.ofReal_one]
    have h0 : 𝓕 (⇑(c42PosFilter hb M k₂).1) ξ = 0 := by
      rw [fourier_c42PosFilter, c42PosProfile]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ξ 0 ≤ c42Scale b M (k₂ + 1) := by
          have hk : k₁ + 2 ≤ k₂ + 1 := by omega
          have hle2 := (c42Scale_strictMonoOn hb M).monotoneOn
            (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) hk
          simp only [ξ, eucl1CLE_symm_apply, t₀, c42Mid]
          linarith [c42Scale_step_gt hb M (k₁ + 1)]
        rw [windowCosSin_eq_zero_of_le _ _ _ _ _ _ _ _ hle, Complex.ofReal_zero]
      · have hge : c42Mid b M (k₂ + 1) ≤ ξ 0 := by
          have hk : k₂ + 3 ≤ k₁ + 2 := by omega
          have hle1 : c42Scale b M (k₂ + 3) ≤ c42Scale b M (k₁ + 2) :=
            (c42Scale_strictMonoOn hb M).monotoneOn
              (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) hk
          have hle2 : c42Scale b M (k₂ + 2) ≤ c42Scale b M (k₁ + 1) :=
            (c42Scale_strictMonoOn hb M).monotoneOn
              (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) (by omega)
          have hmid_le : c42Mid b M (k₂ + 1) ≤ c42Mid b M k₁ := by
            dsimp only [c42Mid]
            linarith
          simp only [ξ, eucl1CLE_symm_apply, t₀]
          linarith [show c42Mid b M k₁ ≤ c42Scale b M (k₁ + 2) by
            dsimp only [c42Mid]; linarith [c42Scale_step_gt hb M (k₁ + 1)]]
        rw [windowCosSin_eq_zero_of_ge _ _ _ _ _ _ _ _ hge, Complex.ofReal_zero]
    rw [h1, h0] at hf
    exact one_ne_zero hf
  have hdisj : ∀ {k₁ k₂ : ℕ}, c42PosFilter hb M k₁ ≠ c42NegFilter hb M k₂ := by
    intro k₁ k₂ heq
    let t₀ : ℝ := (c42Mid b M k₁ + c42Scale b M (k₁ + 2)) / 2
    let ξ := eucl1CLE.symm t₀
    have hf := congr_fun (congr_arg (fun ψ : FilterFun 1 ↦ 𝓕 (⇑ψ.1)) heq) ξ
    have h1 : 𝓕 (⇑(c42PosFilter hb M k₁).1) ξ = 1 := by
      rw [fourier_c42PosFilter, c42PosProfile,
        windowCosSin_eq_one _ _ _ _ _ _ _ _
          (by
            simp only [ξ, eucl1CLE_symm_apply, t₀, c42Mid]
            linarith [c42Scale_step_gt hb M (k₁ + 1)])
          (by
            simp only [ξ, eucl1CLE_symm_apply, t₀, c42Mid]
            linarith [c42Scale_step_gt hb M (k₁ + 1)]),
        Complex.ofReal_one]
    have h0 : 𝓕 (⇑(c42NegFilter hb M k₂).1) ξ = 0 := by
      rw [fourier_c42NegFilter, c42PosProfile]
      have ht0_pos : 0 < t₀ := by
        have := c42Scale_pos hb M (show 1 ≤ k₁ + 1 by omega)
        dsimp only [t₀, c42Mid]
        linarith [c42Scale_step_gt hb M (k₁ + 1)]
      have hneg_le : (-ξ) 0 ≤ c42Scale b M (k₂ + 1) := by
        simp only [PiLp.neg_apply, ξ, eucl1CLE_symm_apply]
        linarith [c42Scale_pos hb M (show 1 ≤ k₂ + 1 by omega)]
      rw [windowCosSin_eq_zero_of_le _ _ _ _ _ _ _ _ hneg_le, Complex.ofReal_zero]
    rw [h1, h0] at hf
    exact one_ne_zero hf
  rintro (k₁ | k₁) (k₂ | k₂) heq
  · exact congr_arg Sum.inl (hpos_inj heq)
  · exact absurd heq hdisj
  · exact absurd heq.symm hdisj
  · congr 1
    apply hpos_inj
    apply filterFun_ext_of_fourier_eq
    ext ξ
    have hf := congr_fun (congr_arg (fun ψ : FilterFun 1 ↦ 𝓕 (⇑ψ.1)) heq) (-ξ)
    simpa [c42NegFilter, fourier_reflectFilter] using hf

private lemma isScatteringFilterBank_c42 {b : ℝ} (hb : 1 < b) (M : ℕ) :
    IsScatteringFilterBank (c42Father hb M) (c42Bank hb M) := by
  have hnotmem : c42Father hb M ∉ c42Bank hb M := by
    rw [c42Bank]
    rintro (⟨k, heq⟩ | ⟨k, heq⟩)
    · have hf := congr_fun (congr_arg (fun ψ : FilterFun 1 ↦ 𝓕 (⇑ψ.1)) heq) 0
      rw [fourier_c42Father, c42Cutoff,
        bumpSin_eq_one _ _ _ _ (by
          simp only [PiLp.zero_apply, abs_zero]
          exact (c42Scale_pos hb M le_rfl).le),
        fourier_c42PosFilter, c42PosProfile,
        windowCosSin_eq_zero_of_le _ _ _ _ _ _ _ _ (by
          simp only [PiLp.zero_apply]
          exact (c42Scale_pos hb M (by omega)).le),
        Complex.ofReal_one, Complex.ofReal_zero] at hf
      exact zero_ne_one hf
    · have hf := congr_fun (congr_arg (fun ψ : FilterFun 1 ↦ 𝓕 (⇑ψ.1)) heq) 0
      rw [fourier_c42Father, c42Cutoff,
        bumpSin_eq_one _ _ _ _ (by
          simp only [PiLp.zero_apply, abs_zero]
          exact (c42Scale_pos hb M le_rfl).le),
        fourier_c42NegFilter, c42PosProfile,
        windowCosSin_eq_zero_of_le _ _ _ _ _ _ _ _ (by
          simp only [PiLp.zero_apply, neg_zero]
          exact (c42Scale_pos hb M (by omega)).le),
        Complex.ofReal_one, Complex.ofReal_zero] at hf
      exact zero_ne_one hf
  refine isScatteringFilterBank_range_union (c42Father hb M) (c42PosFilter hb M)
    (c42NegFilter hb M) (c42Bank hb M) rfl (injective_c42_elim hb M) hnotmem
    (Eventually.of_forall fun ξ ↦ ?_)
  have htele := hasSum_telescoping_profiles (c42Cutoff hb M) (c42PosProfile hb M)
    (fun k t ↦ bumpSin_neg _ _ _ _ t)
    (bumpSin_eq_one _ _ _ _ (by simp [(c42Scale_pos hb M le_rfl).le]))
    (fun t ↦ by
      have hten : Tendsto (fun n : ℕ ↦ c42Scale b M (n + 1)) atTop atTop := by
        have hlin : ∀ n : ℕ, M ≤ n →
            b ^ ((M : ℝ) - 1) + ((n + 1 - M : ℕ) : ℝ) * (1 / 2) ≤ c42Scale b M (n + 1) := by
          intro n hn
          simp only [c42Scale, show ¬ (n + 1 ≤ M) by omega, ↓reduceIte, le_rfl]
        have hten_m : Tendsto (fun n : ℕ ↦
            b ^ ((M : ℝ) - 1) + ((n + 1 - M : ℕ) : ℝ) * (1 / 2)) atTop atTop := by
          have hsub : Tendsto (fun n : ℕ ↦ ((n + 1 - M : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp
              ((tendsto_sub_atTop_nat M).comp (tendsto_add_atTop_nat 1))
          exact tendsto_const_nhds.add_atTop (hsub.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))
        exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨M, hlin⟩) hten_m
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hten.eventually_ge_atTop |t|)
      refine ⟨N, fun n hn ↦ bumpSin_eq_one _ _ _ _ (hN n hn)⟩)
    (fun k {t} ht ↦ windowCosSin_eq_zero_of_le _ _ _ _ _ _ _ _
      (ht.trans (c42Scale_pos hb M (by omega)).le))
    (fun k {t} ht ↦ by
      dsimp only [c42PosProfile, c42Cutoff]
      rw [windowCosSin_sq_of_pos _ _ _ _ _ _ _ _ ht])
    (ξ 0)
  have hrhs : 1 - c42Cutoff hb M 0 (ξ 0) ^ 2 = 1 - ‖𝓕 (⇑(c42Father hb M).1) ξ‖ ^ 2 := by
    rw [fourier_c42Father, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hrhs] at htele
  refine htele.congr_fun fun k ↦ ?_
  rw [fourier_c42PosFilter, fourier_c42NegFilter, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  rfl

private lemma hasUniformFreqConcentration_c42Bank {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (M : ℕ) (hM : 3 ≤ M) (hM_lo : 1 / 2 ≤ (1 + ε) ^ (M - 1) * ε)
    (hM_hi : (1 + ε) ^ (M - 2) * ε < 1 / 2) :
    let b : ℝ := 1 + ε
    let hb : 1 < b := by linarith
    HasUniformFreqConcentration (c42Bank hb M) 2 (c42Scale b M) (b ^ (-2 : ℝ)) 0 ∧
      ufcBound (c42Bank hb M) ≤ 1 := by
  intro b hb
  have hb_pos : 0 < b := by linarith
  have hsupp_pos : ∀ k : ℕ, tsupport (𝓕 (⇑(c42PosFilter hb M k).1)) ⊆
      {ξ : Eucl 1 | c42Scale b M (k + 1) ≤ ξ 0 ∧ ξ 0 ≤ c42Scale b M (k + 3)} := by
    intro k
    have hcont : Continuous fun ξ : Eucl 1 ↦ ξ 0 := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
    refine closure_minimal (fun ξ hξ ↦ ?_)
      ((isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const))
    rw [Function.mem_support, fourier_c42PosFilter] at hξ
    have hmem := tsupport_windowCosSin_subset _ _ _ _ _ _ _ _
      (subset_tsupport _ (Function.mem_support.mpr fun h0 ↦
        hξ (by rw [c42PosProfile, h0, Complex.ofReal_zero])))
    refine ⟨hmem.1, hmem.2.trans ?_⟩
    dsimp only [c42Mid]
    linarith [c42Scale_step_gt hb M (k + 2)]
  have hloc : IsConeAnnulusLocalized (c42Bank hb M) 2 (c42Scale b M) (b ^ (-2 : ℝ)) 0 :=
    isConeAnnulusLocalized_of_pos_neg_range (c42PosFilter hb M) (c42Bank hb M) (c42Scale b M)
      (b ^ (-2 : ℝ)) rfl (injective_c42_elim hb M) (fun j hj ↦ c42Scale_pos hb M hj)
      (c42Scale_strictMonoOn hb M) (c42Scale_sInf_ratio hε0 M hM hM_lo)
      (Real.rpow_pos_of_pos hb_pos _) hsupp_pos
  have hrad_le : ∀ ψ ∈ c42Bank hb M, freqRadius ψ ≤ 1 := by
    intro ψ hψ
    rw [c42Bank] at hψ
    rcases hψ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine freqRadius_le_of_tsupport_subset_closedBall _
        (eucl1CLE.symm ((c42Scale b M (k + 1) + c42Scale b M (k + 3)) / 2)) zero_le_one
        fun ξ hξ ↦ ?_
      rcases hsupp_pos k hξ with ⟨hlo, hhi⟩
      have hdiff := c42Scale_diff_le_two hε0 hε_le M hM hM_hi (k + 1) (by omega)
      rw [Metric.mem_closedBall, dist_eq_norm, norm_eucl1_eq]
      simp only [PiLp.sub_apply, eucl1CLE_symm_apply]
      rw [abs_le]
      constructor <;> linarith
    · refine freqRadius_le_of_tsupport_subset_closedBall _
        (eucl1CLE.symm (-((c42Scale b M (k + 1) + c42Scale b M (k + 3)) / 2))) zero_le_one
        fun ξ hξ ↦ ?_
      rw [c42NegFilter, tsupport_fourier_reflectFilter] at hξ
      rcases hsupp_pos k hξ with ⟨hlo, hhi⟩
      change c42Scale b M (k + 1) ≤ -ξ 0 at hlo
      change -ξ 0 ≤ c42Scale b M (k + 3) at hhi
      have hdiff := c42Scale_diff_le_two hε0 hε_le M hM hM_hi (k + 1) (by omega)
      rw [Metric.mem_closedBall, dist_eq_norm, norm_eucl1_eq]
      simp only [PiLp.sub_apply, eucl1CLE_symm_apply]
      rw [abs_le]
      constructor <;> linarith
  have hufc : HasUniformFreqConcentration (c42Bank hb M) 2 (c42Scale b M) (b ^ (-2 : ℝ)) 0 := by
    rw [hasUniformFreqConcentration_def]
    exact ⟨hloc, ⟨1, by rintro _ ⟨ψ, hψ, rfl⟩; exact hrad_le ψ hψ⟩⟩
  have hbd : ufcBound (c42Bank hb M) ≤ 1 := by
    rw [ufcBound_def]
    exact csSup_le ⟨freqRadius (c42PosFilter hb M 0), c42PosFilter hb M 0, Or.inl ⟨0, rfl⟩, rfl⟩
      (by rintro _ ⟨ψ, hψ, rfl⟩; exact hrad_le ψ hψ)
  exact ⟨hufc, hbd⟩

private def c42BaseFilter : FilterFun 1 :=
  let L_s := scaleOrthogonalGL (1 / 4 : ℝ) (by norm_num) (1 : Matrix.orthogonalGroup (Fin 1) ℝ)
  ⟨dilateL2 L_s cuspSignal1D.1, by
    have hdet : |(L_s : Matrix (Fin 1) (Fin 1) ℝ).det| = 1 / 4 := by
      rw [coe_scaleOrthogonalGL, Matrix.det_smul, Submonoid.coe_one, Matrix.det_one,
        Fintype.card_fin, pow_one, mul_one, abs_of_pos (by norm_num)]
    have hsmul : dilateL2 L_s cuspSignal1D.1 =
        (((1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • (dilateFilter1 L_s cuspSignal1D).1 := by
      rw [val_dilateFilter1, dilateSignal1_def, hdet, smul_smul, ← Complex.ofReal_mul,
        ← Real.rpow_add (by norm_num)]
      norm_num
    rw [hsmul]
    exact ((dilateFilter1 L_s cuspSignal1D).2.smul _).congr (Lp.coeFn_smul _ _).symm⟩

private def c42ModFun (m_freq : ℝ) (x : Eucl 1) : ℂ :=
  𝐞 (⟪x, eucl1CLE.symm m_freq⟫_ℝ) • c42BaseFilter.1 x

private lemma c42ModFun_memLp (m_freq : ℝ) : MemLp (c42ModFun m_freq) 2 volume := by
  refine (Lp.memLp c42BaseFilter.1).mono
    (((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const))).aestronglyMeasurable).smul
      (Lp.aestronglyMeasurable _)) (Eventually.of_forall fun x ↦ ?_)
  simp [c42ModFun, Circle.norm_smul]

private lemma c42ModFun_integrable (m_freq : ℝ) : Integrable (c42ModFun m_freq) volume := by
  refine c42BaseFilter.2.mono
    (((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_id.inner continuous_const))).aestronglyMeasurable).smul
      c42BaseFilter.2.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  simp [c42ModFun, Circle.norm_smul]

private def c42ModSignal (m_freq : ℝ) : L2Signal 1 :=
  (c42ModFun_memLp m_freq).toLp (c42ModFun m_freq)

private lemma c42ModSignal_norm (m_freq : ℝ) : ‖c42ModSignal m_freq‖ = ‖cuspSignal1D.1‖ := by
  have hae := (c42ModFun_memLp m_freq).coeFn_toLp
  have h1 : ‖c42ModSignal m_freq‖ ^ 2 = ‖c42BaseFilter.1‖ ^ 2 := by
    rw [norm_sq_l2Signal, norm_sq_l2Signal]
    refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
    change ‖(c42ModFun_memLp m_freq).toLp (c42ModFun m_freq) x‖ ^ 2 = _
    rw [hx, c42ModFun, Circle.norm_smul]
  have h2 : ‖c42ModSignal m_freq‖ = ‖c42BaseFilter.1‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  simpa [c42BaseFilter, LinearIsometryEquiv.norm_map] using h2

private lemma c42_scale_quarter_inv (ξ : Eucl 1) :
    (transposeGL (scaleOrthogonalGL (1 / 4 : ℝ) (by norm_num)
      (1 : Matrix.orthogonalGroup (Fin 1) ℝ))⁻¹ :
      Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin ξ = (4 : ℝ) • ξ := by
  let L_s := scaleOrthogonalGL (1 / 4 : ℝ) (by norm_num) (1 : Matrix.orthogonalGroup (Fin 1) ℝ)
  have hLinv : transposeGL L_s⁻¹ =
      scaleOrthogonalGL (4 : ℝ) (by norm_num) (1 : Matrix.orthogonalGroup (Fin 1) ℝ) := by
    apply Units.ext
    have h1 : (L_s⁻¹ : Matrix.GeneralLinearGroup (Fin 1) ℝ) =
        scaleOrthogonalGL (4 : ℝ) (by norm_num) 1 := by
      apply inv_eq_of_mul_eq_one_right
      apply Units.ext
      rw [Units.val_mul, Units.val_one, coe_scaleOrthogonalGL, coe_scaleOrthogonalGL,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
    rw [coe_transposeGL, h1, coe_scaleOrthogonalGL, Matrix.transpose_smul, Submonoid.coe_one,
      Matrix.transpose_one]
  rw [hLinv, coe_scaleOrthogonalGL, OneMemClass.coe_one, ← Matrix.toEuclideanCLM_apply, map_smul]
  simp

private lemma c42ModSignal_fourier_ae (m_freq : ℝ) :
    (𝓕 (c42ModSignal m_freq) : L2Signal 1) =ᵐ[volume] fun ξ : Eucl 1 ↦
      ((2 : ℝ) : ℂ) * 𝓕 (⇑cuspSignal1D.1) ((4 : ℝ) • (ξ - eucl1CLE.symm m_freq)) := by
  let L_s := scaleOrthogonalGL (1 / 4 : ℝ) (by norm_num) (1 : Matrix.orthogonalGroup (Fin 1) ℝ)
  let ξ_shift : Eucl 1 := eucl1CLE.symm m_freq
  have hf_ae : (c42ModSignal m_freq : Eucl 1 → ℂ) =ᵐ[volume] c42ModFun m_freq :=
    (c42ModFun_memLp m_freq).coeFn_toLp
  have hf_int : Integrable (⇑(c42ModSignal m_freq)) volume :=
    (c42ModFun_integrable m_freq).congr hf_ae.symm
  filter_upwards [fourier_L2_ae_eq_fourier_L1 (c42ModSignal m_freq) hf_int] with ξ hξ
  rw [hξ, fourier_congr_ae hf_ae ξ]
  have hmod : 𝓕 (c42ModFun m_freq) ξ = 𝓕 (⇑c42BaseFilter.1) (ξ - ξ_shift) := by
    rw [Real.fourier_eq, Real.fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [c42ModFun]
    rw [Circle.smul_def, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, Real.fourierChar_apply, Real.fourierChar_apply,
      Real.fourierChar_apply, ← Complex.exp_add, inner_sub_right]
    congr 2; push_cast; ring
  have hdet : |(L_s : Matrix (Fin 1) (Fin 1) ℝ).det| = 1 / 4 := by
    rw [coe_scaleOrthogonalGL, Matrix.det_smul, Submonoid.coe_one, Matrix.det_one,
      Fintype.card_fin, pow_one, mul_one, abs_of_pos (by norm_num)]
  have hsmul : c42BaseFilter.1 = ((2 : ℝ) : ℂ) • (dilateFilter1 L_s cuspSignal1D).1 := by
    change dilateL2 L_s cuspSignal1D.1 = _
    rw [val_dilateFilter1, dilateSignal1_def, hdet, smul_smul, ← Complex.ofReal_mul]
    have hpow : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast (1 / 2) 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hpow]
    norm_num
  have hF_smul : 𝓕 (⇑c42BaseFilter.1) (ξ - ξ_shift) =
      ((2 : ℝ) : ℂ) * 𝓕 (⇑(dilateFilter1 L_s cuspSignal1D).1) (ξ - ξ_shift) := by
    have hae_s : (⇑c42BaseFilter.1 : Eucl 1 → ℂ) =ᵐ[volume]
        fun x ↦ ((2 : ℝ) : ℂ) * (dilateFilter1 L_s cuspSignal1D).1 x := by
      filter_upwards [Lp.coeFn_smul ((2 : ℝ) : ℂ) (dilateFilter1 L_s cuspSignal1D).1] with x hx
      rw [hsmul, hx, Pi.smul_apply, smul_eq_mul]
    rw [fourier_congr_ae hae_s (ξ - ξ_shift), Real.fourier_eq, Real.fourier_eq,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
    ring
  rw [hmod, hF_smul, fourier_dilateFilter1, c42_scale_quarter_inv (ξ - ξ_shift)]

private lemma c42ModSignal_supp (m_freq : ℝ) (ξ : Eucl 1) :
    𝓕 (⇑cuspSignal1D.1) ((4 : ℝ) • (ξ - eucl1CLE.symm m_freq)) ≠ 0 →
    m_freq - 1 / 16 ≤ ξ 0 ∧ ξ 0 ≤ m_freq + 1 / 16 := by
  intro hne
  have hmem := tsupport_fourier_cuspSignal1D (subset_tsupport _ (Function.mem_support.mpr hne))
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (by norm_num), norm_eucl1_eq] at hmem
  simp only [PiLp.sub_apply] at hmem
  have hle : |ξ 0 - m_freq| ≤ 1 / 16 := by
    change 4 * |ξ 0 - (eucl1CLE.symm m_freq) 0| ≤ 1 / 4 at hmem
    simp only [eucl1CLE_symm_apply] at hmem
    linarith
  rw [abs_le] at hle
  exact ⟨by linarith, by linarith⟩

private lemma c42_modulus_eq (m_freq : ℝ) :
    modulusL2 (c42ModSignal m_freq) =
      dilateL2 (scaleOrthogonalGL (1 / 4 : ℝ) (by norm_num) 1) (modulusL2 cuspSignal1D.1) := by
  let L_s := scaleOrthogonalGL (1 / 4 : ℝ) (by norm_num) (1 : Matrix.orthogonalGroup (Fin 1) ℝ)
  have hdet : |(L_s : Matrix (Fin 1) (Fin 1) ℝ).det| ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [coe_scaleOrthogonalGL, Matrix.det_smul, Submonoid.coe_one, Matrix.det_one,
      Fintype.card_fin, pow_one, mul_one, abs_of_pos (by norm_num),
      show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast (1 / 2) 2,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [Lp.ext_iff]
  filter_upwards [coeFn_modulusL2 (c42ModSignal m_freq), (c42ModFun_memLp m_freq).coeFn_toLp,
    coeFn_dilateL2 L_s (modulusL2 cuspSignal1D.1),
    coeFn_dilateL2 L_s cuspSignal1D.1,
    ae_comp_glEquiv L_s (coeFn_modulusL2 cuspSignal1D.1)] with x hm hmod hd1 hd2 hcomp
  have hmod' : (c42ModSignal m_freq : Eucl 1 → ℂ) x = c42ModFun m_freq x := hmod
  rw [hm, hmod', c42ModFun, Circle.norm_smul, hd1, hdet, hcomp]
  change ((‖(c42BaseFilter : FilterFun 1).1 x‖ : ℝ) : ℂ) =
    ((1 / 2 : ℝ) : ℂ) * ((‖cuspSignal1D.1 _‖ : ℝ) : ℂ)
  rw [show (c42BaseFilter : FilterFun 1).1 = dilateL2 L_s cuspSignal1D.1 from rfl,
    hd2, hdet, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
    ← Complex.ofReal_mul]

private lemma c42_conv_facts {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 4) (M : ℕ) (hM : 3 ≤ M)
    (_hM_lo : 1 / 2 ≤ (1 + ε) ^ (M - 1) * ε) :
    let b : ℝ := 1 + ε
    let hb : 1 < b := by linarith
    let m_freq : ℝ := b ^ ((M : ℝ) - 1) + 3 / 8
    let f := c42ModSignal m_freq
    let p₀ := c42PosFilter hb M (M - 1)
    p₀ ∈ c42Bank hb M ∧
      convL2 f p₀ = f ∧
      (∀ ψ ∈ c42Bank hb M, ψ ≠ p₀ → convL2 f ψ = 0) ∧
      convL2 f (c42Father hb M) = 0 := by
  intro b hb m_freq f p₀
  have hp₀_mem : p₀ ∈ c42Bank hb M := Or.inl ⟨M - 1, rfl⟩
  have hr_M : c42Scale b M M = b ^ ((M : ℝ) - 1) := by
    simp only [c42Scale, le_rfl, ↓reduceIte]
  have hr_M1 : c42Scale b M (M + 1) = b ^ ((M : ℝ) - 1) + 1 / 2 := by
    simp only [c42Scale, show ¬ (M + 1 ≤ M) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, Nat.cast_one, one_mul]
  have hmid_M : c42Mid b M (M - 1) = b ^ ((M : ℝ) - 1) + 1 / 4 := by
    dsimp only [c42Mid]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M), show M - 1 + 2 = M + 1 by omega, hr_M, hr_M1]
    ring
  have hF_ae := c42ModSignal_fourier_ae m_freq
  have hconv_p₀ : convL2 f p₀ = f := by
    apply (Lp.fourierTransformₗᵢ (Eucl 1) ℂ).injective
    change 𝓕 (convL2 f p₀) = 𝓕 f
    rw [Lp.ext_iff]
    filter_upwards [fourier_convL2 f p₀, hF_ae] with ξ h1 h2
    rw [h1, h2]
    by_cases h0 : 𝓕 (⇑cuspSignal1D.1) ((4 : ℝ) • (ξ - eucl1CLE.symm m_freq)) = 0
    · rw [h0]; simp
    · obtain ⟨hlo, hhi⟩ := c42ModSignal_supp m_freq ξ h0
      have hp₀_eq : 𝓕 (⇑p₀.1) ξ = 1 := by
        rw [show p₀ = c42PosFilter hb M (M - 1) from rfl, fourier_c42PosFilter, c42PosProfile,
          windowCosSin_eq_one _ _ _ _ _ _ _ _
            (by rw [hmid_M]; dsimp only [m_freq] at hlo; linarith)
            (by rw [show M - 1 + 2 = M + 1 by omega, hr_M1]
                dsimp only [m_freq] at hhi; linarith),
          Complex.ofReal_one]
      rw [hp₀_eq, mul_one]
  have hconv_other : ∀ ψ ∈ c42Bank hb M, ψ ≠ p₀ → convL2 f ψ = 0 := by
    intro ψ hψ hne
    apply (Lp.fourierTransformₗᵢ (Eucl 1) ℂ).injective
    have hzero : 𝓕 (0 : L2Signal 1) = 0 := (Lp.fourierTransformₗᵢ (Eucl 1) ℂ).map_zero
    change 𝓕 (convL2 f ψ) = 𝓕 (0 : L2Signal 1)
    rw [hzero, Lp.ext_iff]
    filter_upwards [fourier_convL2 f ψ, hF_ae,
      Lp.coeFn_zero ℂ 2 (volume : Measure (Eucl 1))] with ξ h1 h2 h3
    rw [h1, h2, h3, Pi.zero_apply]
    by_cases h0 : 𝓕 (⇑cuspSignal1D.1) ((4 : ℝ) • (ξ - eucl1CLE.symm m_freq)) = 0
    · rw [h0]; simp
    · obtain ⟨hlo, hhi⟩ := c42ModSignal_supp m_freq ξ h0
      have hm_gt : 1 < b ^ ((M : ℝ) - 1) := Real.one_lt_rpow hb (by
        have : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        linarith)
      have hξ_pos : 0 < ξ 0 := by dsimp only [m_freq] at hlo; linarith
      have hψ0 : 𝓕 (⇑ψ.1) ξ = 0 := by
        rw [c42Bank] at hψ
        rcases hψ with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hk_ne : k ≠ M - 1 := by rintro rfl; exact hne rfl
          rw [fourier_c42PosFilter, c42PosProfile]
          rcases lt_or_gt_of_ne hk_ne with hk_lt | hk_gt
          · have hge : c42Mid b M (k + 1) ≤ ξ 0 := by
              have hle1 : c42Scale b M (k + 2) ≤ c42Scale b M M :=
                (c42Scale_strictMonoOn hb M).monotoneOn
                  (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) (by omega)
              have hle2 : c42Scale b M (k + 3) ≤ c42Scale b M (M + 1) :=
                (c42Scale_strictMonoOn hb M).monotoneOn
                  (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) (by omega)
              have hmid_le : c42Mid b M (k + 1) ≤ c42Mid b M (M - 1) := by
                dsimp only [c42Mid]
                rw [Nat.sub_add_cancel (by omega : 1 ≤ M), show M - 1 + 2 = M + 1 by omega]
                linarith
              dsimp only [m_freq] at hlo
              linarith [hmid_M]
            rw [windowCosSin_eq_zero_of_ge _ _ _ _ _ _ _ _ hge, Complex.ofReal_zero]
          · have hle : ξ 0 ≤ c42Scale b M (k + 1) := by
              have hle1 : c42Scale b M (M + 1) ≤ c42Scale b M (k + 1) :=
                (c42Scale_strictMonoOn hb M).monotoneOn
                  (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) (by omega)
              dsimp only [m_freq] at hhi
              linarith [hr_M1]
            rw [windowCosSin_eq_zero_of_le _ _ _ _ _ _ _ _ hle, Complex.ofReal_zero]
        · rw [fourier_c42NegFilter, c42PosProfile]
          have hle : (-ξ) 0 ≤ c42Scale b M (k + 1) := by
            simp only [PiLp.neg_apply]
            linarith [c42Scale_pos hb M (show 1 ≤ k + 1 by omega)]
          rw [windowCosSin_eq_zero_of_le _ _ _ _ _ _ _ _ hle, Complex.ofReal_zero]
      rw [hψ0, mul_zero]
  have hconv_χ : convL2 f (c42Father hb M) = 0 := by
    apply (Lp.fourierTransformₗᵢ (Eucl 1) ℂ).injective
    have hzero : 𝓕 (0 : L2Signal 1) = 0 := (Lp.fourierTransformₗᵢ (Eucl 1) ℂ).map_zero
    change 𝓕 (convL2 f (c42Father hb M)) = 𝓕 (0 : L2Signal 1)
    rw [hzero, Lp.ext_iff]
    filter_upwards [fourier_convL2 f (c42Father hb M), hF_ae,
      Lp.coeFn_zero ℂ 2 (volume : Measure (Eucl 1))] with ξ h1 h2 h3
    rw [h1, h2, h3, Pi.zero_apply]
    by_cases h0 : 𝓕 (⇑cuspSignal1D.1) ((4 : ℝ) • (ξ - eucl1CLE.symm m_freq)) = 0
    · rw [h0]; simp
    · obtain ⟨hlo, _⟩ := c42ModSignal_supp m_freq ξ h0
      have hmid0_le : c42Mid b M 0 ≤ (5 / 4 : ℝ) := by
        dsimp only [c42Mid]
        simp only [c42Scale, show 0 + 1 ≤ M by omega, show 0 + 2 ≤ M by omega, ↓reduceIte]
        have hb_le : b ≤ 5 / 4 := by dsimp only [b]; linarith
        norm_num
        linarith
      have hb_M_gt1 : 1 ≤ b ^ ((M : ℝ) - 1) := by
        refine Real.one_le_rpow hb.le ?_
        have : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        linarith
      have hge : c42Mid b M 0 ≤ |ξ 0| := by
        dsimp only [m_freq] at hlo
        exact hmid0_le.trans ((by linarith : (5 / 4 : ℝ) ≤ ξ 0).trans (le_abs_self _))
      have hχ0 : 𝓕 (⇑(c42Father hb M).1) ξ = 0 := by
        rw [fourier_c42Father, c42Cutoff, bumpSin_eq_zero _ _ _ _ hge, Complex.ofReal_zero]
      rw [hχ0, mul_zero]
  exact ⟨hp₀_mem, hconv_p₀, hconv_other, hconv_χ⟩

private lemma c42_energyRemainder_two_ge {c₀ M₀ ε : ℝ} (_hc₀ : 0 < c₀) (_hM₀ : 1 ≤ M₀)
    (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 4) (M : ℕ) (hM : 3 ≤ M)
    (hM_lo : 1 / 2 ≤ (1 + ε) ^ (M - 1) * ε)
    (htail : ∀ R ≥ M₀, c₀ * R ^ (-3 : ℝ) ≤
      ∫ ξ in {ξ : Eucl 1 | R ≤ ‖ξ‖}, ‖(𝓕 (modulusL2 cuspSignal1D.1) : L2Signal 1) ξ‖ ^ 2) :
    let b : ℝ := 1 + ε
    let hb : 1 < b := by linarith
    let m_freq : ℝ := b ^ ((M : ℝ) - 1) + 3 / 8
    let f := c42ModSignal m_freq
    let M_tail : ℝ := max M₀ 5
    c₀ * M_tail ^ (-3 : ℝ) ≤ energyRemainder (c42Bank hb M) 2 f := by
  intro b hb m_freq f M_tail
  let _instBank := isScatteringFilterBank_c42 hb M
  obtain ⟨hp₀_mem, hconv_p₀, hconv_other, _⟩ := c42_conv_facts hε0 hε_le M hM hM_lo
  have hmod0 : modulusL2 (0 : L2Signal 1) = 0 :=
    norm_eq_zero.mp (by rw [norm_modulusL2, norm_zero])
  have hw2_eq : energyRemainder (c42Bank hb M) 2 f =
      energyRemainder (c42Bank hb M) 1 (modulusL2 f) := by
    rw [energyRemainder_succ_cons (c42Father hb M) (c42Bank hb M) (subset_insert _ _) 1 f,
      tsum_eq_single ⟨c42PosFilter hb M (M - 1), hp₀_mem⟩]
    · rw [stepPropagator_apply, hconv_p₀]
    · intro ψ hne
      have hne' : ψ.1 ≠ c42PosFilter hb M (M - 1) := fun h ↦ hne (Subtype.ext h)
      have hrem0 : energyRemainder (c42Bank hb M) 1 0 = 0 :=
        le_antisymm
          ((energyRemainder_le_norm_sq (c42Father hb M) (c42Bank hb M)
            (subset_insert _ _) 1 0).trans_eq (by rw [norm_zero, zero_pow two_ne_zero]))
          (energyRemainder_nonneg _ _ _)
      rw [stepPropagator_apply, hconv_other ψ.1 ψ.2 hne', hmod0, hrem0]
  have hw1_eq : energyRemainder (c42Bank hb M) 1 (modulusL2 f) =
      ∫ ξ : Eucl 1, ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 *
        (1 - ‖𝓕 (⇑(c42Father hb M).1) ξ‖ ^ 2) := by
    rw [energyRemainder_succ_cons (c42Father hb M) (c42Bank hb M) (subset_insert _ _) 0
      (modulusL2 f)]
    have hterm : (fun ψ : c42Bank hb M ↦
        energyRemainder (c42Bank hb M) 0 (stepPropagator ψ.1 (modulusL2 f))) =
        fun ψ : c42Bank hb M ↦ ‖convL2 (modulusL2 f) ψ.1‖ ^ 2 := by
      ext ψ; rw [energyRemainder_zero, stepPropagator_apply, norm_modulusL2]
    rw [hterm, (IsScatteringFilterBank.hasSum_filter_norm_sq
      (χ := c42Father hb M) (Ψ := c42Bank hb M) (modulusL2 f)).tsum_eq]
    have hsub : (fun ξ : Eucl 1 ↦ ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 *
          (1 - ‖𝓕 (⇑(c42Father hb M).1) ξ‖ ^ 2)) =
        fun ξ ↦ ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 -
          ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 * ‖𝓕 (⇑(c42Father hb M).1) ξ‖ ^ 2 := by
      ext ξ; ring
    rw [congr_arg (integral volume) hsub,
      integral_sub (integrable_norm_sq_l2Signal _) (integrable_fourier_sq_mul_filter_sq _ _),
      ← norm_sq_l2Signal, Lp.norm_fourier_eq, norm_convL2_sq]
  have hmid0_le : c42Mid b M 0 ≤ (5 / 4 : ℝ) := by
    dsimp only [c42Mid]
    simp only [c42Scale, show 0 + 1 ≤ M by omega, show 0 + 2 ≤ M by omega, ↓reduceIte]
    have : b ≤ 5 / 4 := by dsimp only [b]; linarith
    norm_num; linarith
  have hχ_van : ∀ ξ : Eucl 1, 5 / 4 ≤ ‖ξ‖ → 𝓕 (⇑(c42Father hb M).1) ξ = 0 := fun ξ hξ ↦ by
    rw [fourier_c42Father, c42Cutoff,
      bumpSin_eq_zero _ _ _ _ (norm_eucl1_eq ξ ▸ hmid0_le.trans hξ), Complex.ofReal_zero]
  have hint_full : Integrable (fun ξ : Eucl 1 ↦ ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 *
      (1 - ‖𝓕 (⇑(c42Father hb M).1) ξ‖ ^ 2)) volume := by
    have hsub : (fun ξ : Eucl 1 ↦ ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 *
          (1 - ‖𝓕 (⇑(c42Father hb M).1) ξ‖ ^ 2)) =
        fun ξ ↦ ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 -
          ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 * ‖𝓕 (⇑(c42Father hb M).1) ξ‖ ^ 2 := by
      ext ξ; ring
    rw [hsub]
    exact (integrable_norm_sq_l2Signal _).sub (integrable_fourier_sq_mul_filter_sq _ _)
  have hS_meas : MeasurableSet {ξ : Eucl 1 | M_tail / 4 ≤ ‖ξ‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hge_set : ∫ ξ in {ξ : Eucl 1 | M_tail / 4 ≤ ‖ξ‖},
      ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 ≤
      energyRemainder (c42Bank hb M) 2 f := by
    rw [hw2_eq, hw1_eq]
    have hcongr : ∫ ξ in {ξ : Eucl 1 | M_tail / 4 ≤ ‖ξ‖},
        ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 =
        ∫ ξ in {ξ : Eucl 1 | M_tail / 4 ≤ ‖ξ‖}, ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 *
          (1 - ‖𝓕 (⇑(c42Father hb M).1) ξ‖ ^ 2) := by
      refine setIntegral_congr_fun hS_meas fun ξ hξ ↦ ?_
      have h5 : 5 / 4 ≤ ‖ξ‖ := by linarith [le_max_right M₀ 5, show M_tail / 4 ≤ ‖ξ‖ from hξ]
      rw [hχ_van ξ h5, norm_zero, zero_pow two_ne_zero, sub_zero, mul_one]
    rw [hcongr]
    exact setIntegral_le_integral hint_full (Eventually.of_forall fun ξ ↦
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _)
        (norm_fourier_window_le_one (c42Father hb M) (c42Bank hb M) ξ))))
  have hF_mod : (𝓕 (modulusL2 f) : L2Signal 1) =
      dilateL2 (transposeGL (scaleOrthogonalGL (1 / 4 : ℝ) (by norm_num) 1)⁻¹)
        (𝓕 (modulusL2 cuspSignal1D.1)) := by
    rw [show f = c42ModSignal m_freq from rfl, c42_modulus_eq, fourier_dilateL2]
  have hdet : |(transposeGL (scaleOrthogonalGL (1 / 4 : ℝ) (by norm_num)
      (1 : Matrix.orthogonalGroup (Fin 1) ℝ))⁻¹ :
      Matrix (Fin 1) (Fin 1) ℝ).det| = 4 := by
    let L_s := scaleOrthogonalGL (1 / 4 : ℝ) (by norm_num) (1 : Matrix.orthogonalGroup (Fin 1) ℝ)
    have hmul : (L_s : Matrix (Fin 1) (Fin 1) ℝ).det *
        ((L_s⁻¹ : Matrix.GeneralLinearGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    have hLs : (L_s : Matrix (Fin 1) (Fin 1) ℝ).det = 1 / 4 := by
      rw [coe_scaleOrthogonalGL, Matrix.det_smul, Submonoid.coe_one, Matrix.det_one,
        Fintype.card_fin, pow_one, mul_one]
    rw [coe_transposeGL, Matrix.det_transpose, eq_inv_of_mul_eq_one_right hmul, hLs]
    norm_num
  have hcongr_dil : (fun ξ : Eucl 1 ↦ ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ ↦ (4 : ℝ) * ‖(𝓕 (modulusL2 cuspSignal1D.1) : L2Signal 1) ((4 : ℝ) • ξ)‖ ^ 2 := by
    filter_upwards [hF_mod ▸ coeFn_dilateL2
      (transposeGL (scaleOrthogonalGL (1 / 4 : ℝ) (by norm_num) 1)⁻¹)
      (𝓕 (modulusL2 cuspSignal1D.1))] with ξ hξ
    rw [hξ, hdet, c42_scale_quarter_inv ξ, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), mul_pow,
      ← Real.rpow_natCast ((4 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have htail_f : c₀ * M_tail ^ (-3 : ℝ) ≤
      ∫ ξ in {ξ : Eucl 1 | M_tail / 4 ≤ ‖ξ‖}, ‖(𝓕 (modulusL2 f) : L2Signal 1) ξ‖ ^ 2 := by
    rw [setIntegral_congr_ae hS_meas (hcongr_dil.mono fun ξ hξ _ ↦ hξ), integral_const_mul]
    have hcomp := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Eucl 1))
      (fun ζ : Eucl 1 ↦ ‖(𝓕 (modulusL2 cuspSignal1D.1) : L2Signal 1) ζ‖ ^ 2)
      {ξ : Eucl 1 | M_tail / 4 ≤ ‖ξ‖} (by norm_num : (0 : ℝ) < 4)
    have hset_eq : (4 : ℝ) • {ξ : Eucl 1 | M_tail / 4 ≤ ‖ξ‖} =
        {ζ : Eucl 1 | M_tail ≤ ‖ζ‖} := by
      ext ζ
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by norm_num), mem_ofPred_eq, mem_ofPred_eq,
        norm_smul, Real.norm_of_nonneg (by norm_num), ← div_eq_inv_mul]
      constructor
      · intro h; linarith
      · intro h; linarith
    rw [hcomp, finrank_euclideanSpace_fin, pow_one, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (by norm_num), one_mul, hset_eq]
    exact htail M_tail (le_max_left M₀ 5)
  exact htail_f.trans hge_set

/-- Refutation of literal Corollary 4.2 at depth $N = 2$ in dimension $d = 1$: the missing
factor of $\alpha$ in the denominator causes the literal bound $\mathcal{O}(\alpha)$ to fall
below $W_2[\Psi](f) = \Omega(1)$ as $\alpha \to 0^+$. -/
theorem not_cor_4_2_N2 :
    ∃ (χ : FilterFun 1) (Ψ : Set (FilterFun 1))
      (κ : ℕ) (r : ℕ → ℝ) (γ ρ : ℝ) (f : L2Signal 1),
      IsScatteringFilterBank χ Ψ ∧ HasUniformFreqConcentration Ψ κ r γ ρ ∧
      let α : ℝ := decayFactor γ ρ
      max 1 (2 * ((⌊(1 : ℝ) / 2⌋ : ℝ) + 1) / (α * r 1)) *
        ufcBound Ψ * (‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2) * α ^ (2 : ℕ) <
        energyRemainder Ψ 2 f := by
  obtain ⟨c₀, hc₀, M₀, hM₀, htail⟩ := cuspSignal1D_mod_fourier_tail_lower
  let M_tail : ℝ := max M₀ 5
  let K_R : ℝ := c₀ * M_tail ^ (-3 : ℝ)
  have hM_tail_pos : 0 < M_tail := by positivity
  have hK_R : 0 < K_R := mul_pos hc₀ (Real.rpow_pos_of_pos hM_tail_pos _)
  let K_g : ℝ := ‖cuspSignal1D.1‖ ^ 2
  have hK_g : 0 < K_g := sq_pos_of_pos norm_cuspSignal1D_pos
  let ε : ℝ := min (1 / 4) (K_R / (8 * K_g))
  have hε0 : 0 < ε := lt_min (by norm_num) (div_pos hK_R (by positivity))
  have hε_le : ε ≤ 1 / 4 := min_le_left _ _
  have hε_gap : ε ≤ K_R / (8 * K_g) := min_le_right _ _
  obtain ⟨M, hM, hM_lo, hM_hi⟩ := exists_piecewise_threshold hε0 hε_le
  let b : ℝ := 1 + ε
  have hb : 1 < b := by linarith
  let χ := c42Father hb M
  let Ψ := c42Bank hb M
  let _instBank : IsScatteringFilterBank χ Ψ := isScatteringFilterBank_c42 hb M
  obtain ⟨hufc, hufc_bd⟩ := hasUniformFreqConcentration_c42Bank hε0 hε_le M hM hM_lo hM_hi
  let f := c42ModSignal (b ^ ((M : ℝ) - 1) + 3 / 8)
  have hconv_χ := (c42_conv_facts hε0 hε_le M hM hM_lo).2.2.2
  have hW2 : K_R ≤ energyRemainder Ψ 2 f :=
    c42_energyRemainder_two_ge hc₀ hM₀ hε0 hε_le M hM hM_lo htail
  let γ : ℝ := b ^ (-2 : ℝ)
  let α : ℝ := decayFactor γ 0
  have hγ0 : 0 < γ := Real.rpow_pos_of_pos (by linarith) _
  have hγ1 : γ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by norm_num)
  have hα_mem := decayFactor_mem_Ioo hγ0 hγ1 le_rfl zero_lt_one
  have hα_eq : α = (b ^ 2 - 1) / (b ^ 2 + 1) := by
    have hsq : 1 - 4 * γ / (1 + γ) ^ 2 * (1 - 0) ^ 2 = ((1 - γ) / (1 + γ)) ^ 2 := by
      field_simp [(by linarith : 1 + γ ≠ 0)]; ring
    rw [show α = decayFactor γ 0 from rfl, decayFactor_def, hsq,
      Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hγ1.le) (by linarith)),
      show γ = (b ^ 2)⁻¹ by dsimp only [γ]; rw [Real.rpow_neg (by linarith : 0 ≤ b), Real.rpow_two]]
    have hb2 : b ^ 2 ≠ 0 := (sq_pos_of_pos (by linarith : 0 < b)).ne'
    field_simp [hb2]
  have hα_hi : α ≤ 2 * ε := by
    rw [hα_eq, div_le_iff₀ (by positivity)]
    have hb2_ge : 2 ≤ b ^ 2 + 1 := by nlinarith
    have hb2_sub : b ^ 2 - 1 ≤ 3 * ε := by dsimp only [b]; nlinarith
    nlinarith
  have hfl : (⌊(1 : ℝ) / 2⌋ : ℝ) = 0 := by
    have : ⌊(1 : ℝ) / 2⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    exact_mod_cast this
  have hr1 : c42Scale b M 1 = 1 := c42Scale_one (by omega)
  have hD_nn : 0 ≤ ufcBound Ψ := by
    rw [ufcBound_def]
    exact Real.sSup_nonneg (by rintro _ ⟨ψ, _, rfl⟩; exact freqRadius_nonneg ψ)
  have hmax : max 1 (2 * ((⌊(1 : ℝ) / 2⌋ : ℝ) + 1) / (α * c42Scale b M 1)) = 2 / α := by
    rw [hfl, hr1]
    have h1 : 1 ≤ 2 / α := (one_le_div hα_mem.1).mpr (by linarith [hα_mem.2])
    simpa [one_mul, zero_add] using max_eq_right h1
  refine ⟨χ, Ψ, 2, c42Scale b M, γ, 0, f, _instBank, hufc, ?_⟩
  change max 1 (2 * ((⌊(1 : ℝ) / 2⌋ : ℝ) + 1) / (α * c42Scale b M 1)) *
      ufcBound Ψ * (‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2) * α ^ (2 : ℕ) < energyRemainder Ψ 2 f
  rw [hmax, hconv_χ, norm_zero, zero_pow two_ne_zero, sub_zero, c42ModSignal_norm]
  have hLHS : 2 / α * ufcBound Ψ * K_g * α ^ (2 : ℕ) ≤ 2 * K_g * α := by
    have halg : 2 / α * ufcBound Ψ * K_g * α ^ (2 : ℕ) = ufcBound Ψ * (2 * K_g * α) := by
      field_simp [hα_mem.1.ne']
    rw [halg]
    exact mul_le_of_le_one_left
      (mul_nonneg (mul_nonneg (by positivity) hK_g.le) hα_mem.1.le) hufc_bd
  have hstrict : 2 * K_g * α < K_R := by
    have h1 : 2 * K_g * α ≤ 4 * K_g * ε := by nlinarith
    have h2 : 8 * K_g * ε ≤ K_R :=
      (mul_comm ε (8 * K_g)) ▸ (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * K_g)).mp hε_gap
    have hε_kg : 0 < 4 * K_g * ε := by positivity
    linarith
  exact hLHS.trans_lt (hstrict.trans_le hW2)

end Papers.arxiv_2406_05121
