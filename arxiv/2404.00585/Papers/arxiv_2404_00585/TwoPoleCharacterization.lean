module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Openness of the frame set
   on the hyperbolas", arXiv:2404.00585v1, https://arxiv.org/abs/2404.00585v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00585.TwoPoleNecessity

import PaperLib.Analysis.Gabor.MatrixLowerBound
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Belov–Kulikov Frame-Set Characterization for the Two-Pole Window

Proof of Theorem 1.4 (`main.tex:239-241`) characterizing the Gabor frame set of
`g(x) = 1 / (x + i) + 1 / (x + i + 1)` in the subcritical region `α > 0, β > 0, α β < 1`, together
with the subcritical non-openness consequences in Section 1, Example 2 (`main.tex:238-242`) of
Aleksei Kulikov, *Openness of the frame set on the hyperbolas* (`arXiv:2404.00585v1`).

## Main declarations

- `Papers.arxiv_2404_00585.belov_kulikov_twoPole_characterization`: Theorem 1.4
  (`main.tex:239-241`), characterizing `(α, β) ∉ ℱ_g` in `{α > 0, β > 0 | α β < 1}`.
- `Papers.arxiv_2404_00585.twoPole_one_mem_gaborFrameSet_iff`: for `0 < β < 1`,
  `(1, β) ∈ ℱ_g ↔ β ≤ 1 / 2` (`main.tex:242`).
- `Papers.arxiv_2404_00585.twoPole_critical_point_not_interior`: every coprime pair `n, m ≥ 1`
  (`gcd(m, 2n) = 1`) whose critical point `(α₀, β₀)` lies in `{α β < 1}` yields a point of `ℱ_g`
  outside the interior of `ℱ_g ∩ {α β < 1}` (`main.tex:242`).
- `Papers.arxiv_2404_00585.not_isOpen_twoPole_frameSet_subcritical`: `ℱ_g ∩ {α β < 1}` is not
  open (`main.tex:242`).

## Source correspondence

From `main.tex`:
- Theorem 1.4 (`main.tex:239-241`): `belov_kulikov_twoPole_characterization`.
- Section 1, Example 2 consequences (`main.tex:242`): `twoPole_one_mem_gaborFrameSet_iff`,
  `twoPole_critical_point_not_interior`, `not_isOpen_twoPole_frameSet_subcritical`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2404_00585

/-! ### Private Helpers for Finite Sums and Parity Obstruction -/

private def hasParityObstruction' (α β : ℝ) : Prop :=
  ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧
    β + (n : ℝ) * (1 / α - β) = (m : ℝ) ∧
    if m % 2 = 1 then
      ((m / 2 : ℕ) : ℝ) + 1 / 2 < β
    else
      ((m / 2 : ℕ) : ℝ) + 1 / 2 ≤ β

private lemma tendsto_sum_Icc_int {f : ℤ → ℝ} (hf : Summable f) :
    Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, f k) atTop (nhds (∑' k : ℤ, f k)) :=
  hf.hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun M hM k hk ↦
    have : k.natAbs ≤ M := (Finset.le_sup (f := Int.natAbs) hk).trans hM
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩)

private lemma continuous_sum_finset' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have hcongr : (fun x : X ↦ ∑ i ∈ insert a t, f i x) =
        fun x : X ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun _ ↦ Finset.sum_insert hat
    rw [hcongr]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma norm_const_one_fin (M : ℕ) : ‖(fun _ : Fin (M + 1) ↦ (1 : ℂ))‖ = 1 :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp)
    (by simp)

/-! ### Sufficiency Subcase S1: `1 / α ∈ ℕ` -/

private lemma mem_of_inv_alpha_nat {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsub : α * β < 1)
    {m : ℕ} (hm1 : 1 ≤ m) (hm : 1 / α = (m : ℝ))
    (hβ_not_nat : ¬ ∃ k : ℕ, 1 ≤ k ∧ β = (k : ℝ))
    (hno_par : ¬ hasParityObstruction' α β) :
    (α, β) ∈ Gabor.gaborFrameSet twoPoleWindow := by
  let δ : ℝ := 1 / α - β
  have hpair_pos : ∀ θ ∈ Icc (0 : ℝ) β,
      0 < ‖twoPoleCoeffA θ‖ ^ 2 + ‖twoPoleCoeffA (θ + β)‖ ^ 2 := by
    intro θ _
    by_contra hle
    push Not at hle
    have h1 : ‖twoPoleCoeffA θ‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg (‖twoPoleCoeffA θ‖), sq_nonneg (‖twoPoleCoeffA (θ + β)‖)]
    have h2 : ‖twoPoleCoeffA (θ + β)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg (‖twoPoleCoeffA θ‖), sq_nonneg (‖twoPoleCoeffA (θ + β)‖)]
    obtain ⟨s₁, hs₁⟩ := (twoPoleCoeffA_eq_zero_iff θ).mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
    obtain ⟨s₂, hs₂⟩ := (twoPoleCoeffA_eq_zero_iff (θ + β)).mp
      (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))
    have hβ_int : β = ((s₂ - s₁ : ℤ) : ℝ) := by push_cast; linarith
    have hs_pos : (1 : ℤ) ≤ s₂ - s₁ := by
      have : (0 : ℝ) < ((s₂ - s₁ : ℤ) : ℝ) := by linarith
      have h0 : (0 : ℤ) < s₂ - s₁ := Int.cast_pos.mp this
      omega
    exact hβ_not_nat ⟨(s₂ - s₁).toNat, by omega, by
      rw [hβ_int]; exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm⟩
  have hcont_pair : Continuous (fun θ : ℝ ↦
      ‖twoPoleCoeffA θ‖ ^ 2 + ‖twoPoleCoeffA (θ + β)‖ ^ 2) :=
    (continuous_twoPoleCoeffA.norm.pow 2).add
      ((continuous_twoPoleCoeffA.comp (continuous_id.add continuous_const)).norm.pow 2)
  obtain ⟨θ_p, hθ_p_mem, hθ_p_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hβ.le) hcont_pair.continuousOn
  let c_pair : ℝ := ‖twoPoleCoeffA θ_p‖ ^ 2 + ‖twoPoleCoeffA (θ_p + β)‖ ^ 2
  have hc_pair_pos : 0 < c_pair := hpair_pos θ_p hθ_p_mem
  have h1m_not : ¬ (if m % 2 = 1 then ((m / 2 : ℕ) : ℝ) + 1 / 2 < β
      else ((m / 2 : ℕ) : ℝ) + 1 / 2 ≤ β) := fun hc ↦
    hno_par ⟨1, m, le_rfl, hm1, by rw [Nat.cast_one, one_mul, hm]; ring, hc⟩
  have hsing_const : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (ξ : ℝ) (w : ℤ → ℂ) (k : ℤ),
      c₀ * ‖w k - (Real.exp (-2 * Real.pi / α) : ℂ) * w (k + 1)‖ ^ 2 ≤
        twoPoleBlockSum α β ξ w k := by
    have hfactor_row : ∀ (ξ : ℝ) (w : ℤ → ℂ) (j : ℤ),
        twoPoleCoeffA (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j) +
          twoPoleCoeffB α (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j + 1) =
        twoPoleCoeffA (twoPoleTau α β ξ j) *
          (w (twoPoleColIndex α β ξ j) -
            (Real.exp (-2 * Real.pi / α) : ℂ) * w (twoPoleColIndex α β ξ j + 1)) := by
      intro ξ w j
      have hb_eq : twoPoleCoeffB α (twoPoleTau α β ξ j) =
          -(Real.exp (-2 * Real.pi / α) : ℂ) * twoPoleCoeffA (twoPoleTau α β ξ j) := by
        rw [twoPoleCoeffB_def, twoPoleCoeffA_def, hm,
          show -(2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ)) =
            ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      rw [hb_eq]; ring
    by_cases hm_odd : m % 2 = 1
    · rw [ite_eq_left hm_odd, not_lt] at h1m_not
      have hm_eq : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : m = 2 * (m / 2) + 1)
      have hβ_le_δ : β ≤ δ := by dsimp only [δ]; linarith [hm, hm_eq]
      refine ⟨c_pair, hc_pair_pos, fun ξ w k ↦ ?_⟩
      obtain ⟨hcol0, hIoc0⟩ := twoPoleJMax_spec hα hβ hsub ξ k
      have hle_δ : twoPoleTau α β ξ (twoPoleJMax α β ξ k) ≤ δ := hIoc0.2.trans hβ_le_δ
      obtain ⟨hcol1, htau1⟩ := twoPoleJMax_sub_one_of_le_delta hα hβ hsub ξ k hle_δ
      rw [twoPoleBlockSum_def]
      dsimp only
      rw [ite_eq_left hle_δ, hfactor_row, hfactor_row, hcol0, hcol1, htau1, norm_mul, norm_mul,
        mul_pow, mul_pow, ← add_mul]
      exact mul_le_mul_of_nonneg_right
        (hθ_p_min ⟨hIoc0.1.le, hIoc0.2⟩) (sq_nonneg _)
    · rw [ite_eq_right hm_odd, not_le] at h1m_not
      have hm_eq : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : m = 2 * (m / 2))
      by_cases hδ_lt : δ < β
      · have hsing_pos : ∀ θ ∈ Icc (max (0 : ℝ) δ) β, 0 < ‖twoPoleCoeffA θ‖ ^ 2 := by
          intro θ hθ
          rw [sq_pos_iff]
          intro hzero
          obtain ⟨s, hs⟩ := (twoPoleCoeffA_eq_zero_iff θ).mp (norm_eq_zero.mp hzero)
          have hlo_d : ((m / 2 : ℕ) : ℝ) - 1 / 2 < θ := by
            have hge_δ : δ ≤ θ := (le_max_right 0 δ).trans hθ.1
            dsimp only [δ] at hge_δ
            linarith [hm, hm_eq, h1m_not]
          have hhi_d : θ < ((m / 2 : ℕ) : ℝ) + 1 / 2 := hθ.2.trans_lt h1m_not
          let q_int : ℤ := ((m / 2 : ℕ) : ℤ)
          have hq_r : (q_int : ℝ) = ((m / 2 : ℕ) : ℝ) := Int.cast_natCast (m / 2)
          have hs1 : ((q_int - 1 : ℤ) : ℝ) < (s : ℝ) := by push_cast; linarith [hs, hlo_d, hq_r]
          have hs2 : (s : ℝ) < (q_int : ℝ) := by linarith [hs, hhi_d, hq_r]
          have hi1 : q_int - 1 < s := Int.cast_lt.mp hs1
          have hi2 : s < q_int := Int.cast_lt.mp hs2
          omega
        obtain ⟨θ_s, hθ_s_mem, hθ_s_min⟩ := isCompact_Icc.exists_isMinOn
          (nonempty_Icc.mpr (max_lt hβ hδ_lt).le)
          (continuous_twoPoleCoeffA.norm.pow 2).continuousOn
        let c₀ : ℝ := min c_pair (‖twoPoleCoeffA θ_s‖ ^ 2)
        have hc₀_pos : 0 < c₀ := lt_min hc_pair_pos (hsing_pos θ_s hθ_s_mem)
        refine ⟨c₀, hc₀_pos, fun ξ w k ↦ ?_⟩
        obtain ⟨hcol0, hIoc0⟩ := twoPoleJMax_spec hα hβ hsub ξ k
        rw [twoPoleBlockSum_def]
        dsimp only
        by_cases hle_δ : twoPoleTau α β ξ (twoPoleJMax α β ξ k) ≤ δ
        · obtain ⟨hcol1, htau1⟩ := twoPoleJMax_sub_one_of_le_delta hα hβ hsub ξ k hle_δ
          rw [ite_eq_left hle_δ, hfactor_row, hfactor_row, hcol0, hcol1, htau1, norm_mul, norm_mul,
            mul_pow, mul_pow, ← add_mul]
          exact mul_le_mul_of_nonneg_right
            ((min_le_left _ _).trans (hθ_p_min ⟨hIoc0.1.le, hIoc0.2⟩)) (sq_nonneg _)
        · rw [ite_eq_right hle_δ, hfactor_row, hcol0, norm_mul, mul_pow]
          push Not at hle_δ
          exact mul_le_mul_of_nonneg_right
            ((min_le_right _ _).trans (hθ_s_min ⟨max_le hIoc0.1.le hle_δ.le, hIoc0.2⟩))
            (sq_nonneg _)
      · push Not at hδ_lt
        refine ⟨c_pair, hc_pair_pos, fun ξ w k ↦ ?_⟩
        obtain ⟨hcol0, hIoc0⟩ := twoPoleJMax_spec hα hβ hsub ξ k
        have hle_δ : twoPoleTau α β ξ (twoPoleJMax α β ξ k) ≤ δ := hIoc0.2.trans hδ_lt
        obtain ⟨hcol1, htau1⟩ := twoPoleJMax_sub_one_of_le_delta hα hβ hsub ξ k hle_δ
        rw [twoPoleBlockSum_def]
        dsimp only
        rw [ite_eq_left hle_δ, hfactor_row, hfactor_row, hcol0, hcol1, htau1, norm_mul, norm_mul,
          mul_pow, mul_pow, ← add_mul]
        exact mul_le_mul_of_nonneg_right
          (hθ_p_min ⟨hIoc0.1.le, hIoc0.2⟩) (sq_nonneg _)
  obtain ⟨c₀, hc₀_pos, hc₀_block⟩ := hsing_const
  let q : ℝ := Real.exp (-2 * Real.pi / α)
  have hq_lt1 : q < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hα)
  have hC_pos : 0 < c₀ * (1 - q) ^ 2 := mul_pos hc₀_pos (pow_pos (sub_pos.mpr hq_lt1) 2)
  refine mem_gaborFrameSet_twoPoleWindow_of_bidiag_lowerBound hα hβ hC_pos fun ξ w hw ↦ ?_
  let u : ℤ → ℂ := fun k ↦ w k - (q : ℂ) * w (k + 1)
  have hw_shift : Summable (fun k : ℤ ↦ ‖w (k + 1)‖ ^ 2) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr hw
  have hu_sum : Summable (fun k : ℤ ↦ ‖u k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
      have htri := norm_sub_le (w k) ((q : ℂ) * w (k + 1))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)] at htri
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖w k‖ - q * ‖w (k + 1)‖)])
      ((hw.mul_left 2).add (hw_shift.mul_left (2 * q ^ 2)))
  have hshift_lb : (1 - q) ^ 2 * ∑' k : ℤ, ‖w k‖ ^ 2 ≤ ∑' k : ℤ, ‖u k‖ ^ 2 := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    let wLp : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨w, memℓp_gen (by simpa [h2] using hw)⟩
    let uLp := Gabor.bilateralShiftOp (q : ℂ) wLp
    have hw_n : ‖wLp‖ ^ 2 = ∑' k : ℤ, ‖w k‖ ^ 2 := by
      simpa [h2, wLp] using lp.norm_rpow_eq_tsum (by rw [h2]; positivity) wLp
    have hu_n : ‖uLp‖ ^ 2 = ∑' k : ℤ, ‖u k‖ ^ 2 := by
      simpa [h2, uLp, Gabor.bilateralShiftOp_apply, wLp, u] using
        lp.norm_rpow_eq_tsum (by rw [h2]; positivity) uLp
    have hqn : ‖(q : ℂ)‖ = q := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have htri : (1 - q) * ‖wLp‖ ≤ ‖uLp‖ := by
      dsimp only [uLp]; rw [Gabor.bilateralShiftOp_def]
      change (1 - q) * ‖wLp‖ ≤ ‖wLp - (q : ℂ) • Gabor.bilateralShiftLp wLp‖
      have h1 := norm_sub_norm_le wLp ((q : ℂ) • Gabor.bilateralShiftLp wLp)
      rw [norm_smul, hqn, Gabor.bilateralShiftLp.norm_map] at h1
      linarith
    rw [← hw_n, ← hu_n, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hq_lt1.le) (norm_nonneg _)) htri 2
  have hu_tsum_le : c₀ * ∑' k : ℤ, ‖u k‖ ^ 2 ≤
      ∑' j : ℤ,
        ‖twoPoleCoeffA (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j) +
          twoPoleCoeffB α (twoPoleTau α β ξ j) * w (twoPoleColIndex α β ξ j + 1)‖ ^ 2 := by
    refine le_of_tendsto ((tendsto_sum_Icc_int hu_sum).const_mul c₀)
      (Filter.Eventually.of_forall fun M ↦ ?_)
    calc c₀ * ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ‖u k‖ ^ 2
        = ∑ k ∈ Finset.Icc (-(M : ℤ)) M, c₀ * ‖u k‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, twoPoleBlockSum α β ξ w k :=
          Finset.sum_le_sum fun k _ ↦ hc₀_block ξ w k
      _ ≤ _ := sum_twoPoleBlockSum_le_tsum hα hβ hsub ξ hw _
  calc c₀ * (1 - q) ^ 2 * ∑' k : ℤ, ‖w k‖ ^ 2
      = c₀ * ((1 - q) ^ 2 * ∑' k : ℤ, ‖w k‖ ^ 2) := by ring
    _ ≤ c₀ * ∑' k : ℤ, ‖u k‖ ^ 2 := mul_le_mul_of_nonneg_left hshift_lb hc₀_pos.le
    _ ≤ _ := hu_tsum_le

/-! ### Sufficiency Subcase S2: `1 / α ∉ ℕ` -/

private lemma pair_block_coercive_of_inv_alpha_not_nat {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hα_not_nat : ¬ ∃ m : ℕ, 1 ≤ m ∧ 1 / α = (m : ℝ))
    (hβ_not_nat : ¬ ∃ k : ℕ, 1 ≤ k ∧ β = (k : ℝ)) :
    ∃ c_pair : ℝ, 0 < c_pair ∧ ∀ θ ∈ Icc (0 : ℝ) β, ∀ z₀ z₁ : ℂ,
      c_pair * (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2) ≤
        ‖twoPoleCoeffA θ * z₀ + twoPoleCoeffB α θ * z₁‖ ^ 2 +
          ‖twoPoleCoeffA (θ + β) * z₀ + twoPoleCoeffB α (θ + β) * z₁‖ ^ 2 := by
  let F : ℝ × (Fin 2 → ℂ) → ℝ := fun p ↦
    ‖twoPoleCoeffA p.1 * p.2 0 + twoPoleCoeffB α p.1 * p.2 1‖ ^ 2 +
      ‖twoPoleCoeffA (p.1 + β) * p.2 0 + twoPoleCoeffB α (p.1 + β) * p.2 1‖ ^ 2
  have hF_cont : Continuous F := by
    refine Continuous.add (Continuous.pow (Continuous.norm ?_) 2)
      (Continuous.pow (Continuous.norm ?_) 2)
    · exact (continuous_twoPoleCoeffA.comp continuous_fst).mul
        ((continuous_apply 0).comp continuous_snd) |>.add
        (((continuous_twoPoleCoeffB α).comp continuous_fst).mul
          ((continuous_apply 1).comp continuous_snd))
    · exact (continuous_twoPoleCoeffA.comp (continuous_fst.add continuous_const)).mul
        ((continuous_apply 0).comp continuous_snd) |>.add
        (((continuous_twoPoleCoeffB α).comp (continuous_fst.add continuous_const)).mul
          ((continuous_apply 1).comp continuous_snd))
  let K : Set (ℝ × (Fin 2 → ℂ)) := Icc (0 : ℝ) β ×ˢ Metric.sphere (0 : Fin 2 → ℂ) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_sphere _ _)
  have hK_ne : K.Nonempty := by
    refine ⟨(0, fun _ ↦ 1), ⟨le_rfl, hβ.le⟩, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_const_one_fin 1
  have hF_pos : ∀ p ∈ K, 0 < F p := by
    rintro ⟨θ, v⟩ ⟨_, hv⟩
    rw [Metric.mem_sphere, dist_zero_right] at hv
    by_contra hle
    push Not at hle
    have h1 : twoPoleCoeffA θ * v 0 + twoPoleCoeffB α θ * v 1 = 0 := by
      have hsq : ‖twoPoleCoeffA θ * v 0 + twoPoleCoeffB α θ * v 1‖ ^ 2 = 0 := by
        dsimp only [F] at hle
        nlinarith [sq_nonneg (‖twoPoleCoeffA θ * v 0 + twoPoleCoeffB α θ * v 1‖),
          sq_nonneg (‖twoPoleCoeffA (θ + β) * v 0 + twoPoleCoeffB α (θ + β) * v 1‖)]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have h2 : twoPoleCoeffA (θ + β) * v 0 + twoPoleCoeffB α (θ + β) * v 1 = 0 := by
      have hsq : ‖twoPoleCoeffA (θ + β) * v 0 + twoPoleCoeffB α (θ + β) * v 1‖ ^ 2 = 0 := by
        dsimp only [F] at hle
        nlinarith [sq_nonneg (‖twoPoleCoeffA θ * v 0 + twoPoleCoeffB α θ * v 1‖),
          sq_nonneg (‖twoPoleCoeffA (θ + β) * v 0 + twoPoleCoeffB α (θ + β) * v 1‖)]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    let det : ℂ := twoPoleCoeffA θ * twoPoleCoeffB α (θ + β) -
      twoPoleCoeffA (θ + β) * twoPoleCoeffB α θ
    have hdet_v0 : det * v 0 = 0 := by
      dsimp only [det]; linear_combination twoPoleCoeffB α (θ + β) * h1 - twoPoleCoeffB α θ * h2
    have hdet_v1 : det * v 1 = 0 := by
      dsimp only [det]; linear_combination -twoPoleCoeffA (θ + β) * h1 + twoPoleCoeffA θ * h2
    have hdet_zero : det = 0 := by
      by_contra hdnz
      have hv0 : v 0 = 0 := (mul_eq_zero.mp hdet_v0).resolve_left hdnz
      have hv1 : v 1 = 0 := (mul_eq_zero.mp hdet_v1).resolve_left hdnz
      have hv_eq : v = 0 := by
        ext i; fin_cases i
        · exact hv0
        · exact hv1
      rw [hv_eq, norm_zero] at hv
      norm_num at hv
    have hdet_fac : det =
        -(Real.exp (-2 * Real.pi / α) : ℂ) *
          Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))) *
          (1 - Complex.exp (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ)))) *
          (Complex.exp (-(2 * Real.pi * Complex.I * (β : ℂ))) - 1) := by
      dsimp only [det]
      rw [twoPoleCoeffA_def, twoPoleCoeffA_def, twoPoleCoeffB_def, twoPoleCoeffB_def,
        show -(2 * (Real.pi : ℂ) * Complex.I * ((θ + β : ℝ) : ℂ)) =
          -(2 * Real.pi * Complex.I * (θ : ℂ)) + -(2 * Real.pi * Complex.I * (β : ℂ)) by
          push_cast; ring,
        Complex.exp_add]
      ring
    rw [hdet_fac] at hdet_zero
    have hnz1 : -(Real.exp (-2 * Real.pi / α) : ℂ) *
        Complex.exp (-(2 * Real.pi * Complex.I * (θ : ℂ))) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'))
        (Complex.exp_ne_zero _)
    have hprod_zero : (1 - Complex.exp (-(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ)))) *
        (Complex.exp (-(2 * Real.pi * Complex.I * (β : ℂ))) - 1) = 0 := by
      rwa [mul_assoc, mul_eq_zero, or_iff_right hnz1] at hdet_zero
    have h2pi_nz : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    rcases mul_eq_zero.mp hprod_zero with hα_exp | hβ_exp
    · have hexp1 : Complex.exp (((-(1 / α) : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
        rw [show ((-(1 / α) : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          -(2 * Real.pi * Complex.I * ((1 / α : ℝ) : ℂ)) by push_cast; ring]
        linear_combination -hα_exp
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
      have hr : -(1 / α) = (n : ℝ) :=
        Complex.ofReal_injective (by simpa using mul_right_cancel₀ h2pi_nz hn)
      have hinv_eq : 1 / α = ((-n : ℤ) : ℝ) := by push_cast; linarith
      have hn_pos : (1 : ℤ) ≤ -n := by
        have hpos : (0 : ℝ) < ((-n : ℤ) : ℝ) := hinv_eq ▸ one_div_pos.mpr hα
        have h0 : (0 : ℤ) < -n := Int.cast_pos.mp hpos
        omega
      exact hα_not_nat ⟨(-n).toNat, by omega, by
        rw [hinv_eq]; exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm⟩
    · have hexp1 : Complex.exp (((-β : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
        rw [show ((-β : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          -(2 * Real.pi * Complex.I * (β : ℂ)) by push_cast; ring]
        linear_combination hβ_exp
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
      have hr : -β = (n : ℝ) :=
        Complex.ofReal_injective (by simpa using mul_right_cancel₀ h2pi_nz hn)
      have hβ_eq : β = ((-n : ℤ) : ℝ) := by push_cast; linarith
      have hn_pos : (1 : ℤ) ≤ -n := by
        have hpos : (0 : ℝ) < ((-n : ℤ) : ℝ) := hβ_eq ▸ hβ
        have h0 : (0 : ℤ) < -n := Int.cast_pos.mp hpos
        omega
      exact hβ_not_nat ⟨(-n).toNat, by omega, by
        rw [hβ_eq]; exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm⟩
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK_comp.exists_isMinOn hK_ne hF_cont.continuousOn
  have hc0 : 0 < F p₀ := hF_pos p₀ hp₀_mem
  refine ⟨F p₀ / 2, half_pos hc0, fun θ hθ z₀ z₁ ↦ ?_⟩
  let v : Fin 2 → ℂ := ![z₀, z₁]
  by_cases hv0 : ‖v‖ = 0
  · have hz0 : z₀ = 0 := norm_eq_zero.mp
      (le_antisymm ((norm_le_pi_norm v 0).trans_eq hv0) (norm_nonneg _))
    have hz1 : z₁ = 0 := norm_eq_zero.mp
      (le_antisymm ((norm_le_pi_norm v 1).trans_eq hv0) (norm_nonneg _))
    simp [hz0, hz1]
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
    let u : Fin 2 → ℂ := (‖v‖⁻¹ : ℝ) • v
    have hu_sph : u ∈ Metric.sphere (0 : Fin 2 → ℂ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hmin_u : F p₀ ≤ F (θ, u) := hp₀_min ⟨hθ, hu_sph⟩
    have hv_eq0 : z₀ = (‖v‖ : ℂ) * u 0 := by
      dsimp only [u, v]
      simp only [Pi.smul_apply, Matrix.cons_val_zero, Complex.real_smul, Complex.ofReal_inv]
      rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hv_pos.ne')]
    have hv_eq1 : z₁ = (‖v‖ : ℂ) * u 1 := by
      dsimp only [u, v]
      simp only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.real_smul,
        Complex.ofReal_inv]
      rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hv_pos.ne')]
    have hscale : ‖twoPoleCoeffA θ * z₀ + twoPoleCoeffB α θ * z₁‖ ^ 2 +
        ‖twoPoleCoeffA (θ + β) * z₀ + twoPoleCoeffB α (θ + β) * z₁‖ ^ 2 =
        ‖v‖ ^ 2 * F (θ, u) := by
      dsimp only [F]
      rw [hv_eq0, hv_eq1,
        show twoPoleCoeffA θ * ((‖v‖ : ℂ) * u 0) + twoPoleCoeffB α θ * ((‖v‖ : ℂ) * u 1) =
          (‖v‖ : ℂ) * (twoPoleCoeffA θ * u 0 + twoPoleCoeffB α θ * u 1) by ring,
        show twoPoleCoeffA (θ + β) * ((‖v‖ : ℂ) * u 0) +
          twoPoleCoeffB α (θ + β) * ((‖v‖ : ℂ) * u 1) =
          (‖v‖ : ℂ) * (twoPoleCoeffA (θ + β) * u 0 + twoPoleCoeffB α (θ + β) * u 1) by ring,
        norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
        mul_pow, mul_pow, ← mul_add]
    have hsum_le : ‖z₀‖ ^ 2 + ‖z₁‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
      have h0 : ‖z₀‖ ^ 2 ≤ ‖v‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v 0) 2
      have h1 : ‖z₁‖ ^ 2 ≤ ‖v‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v 1) 2
      linarith
    rw [hscale]
    calc F p₀ / 2 * (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2)
        ≤ F p₀ / 2 * (2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hsum_le (half_pos hc0).le
      _ = ‖v‖ ^ 2 * F p₀ := by ring
      _ ≤ ‖v‖ ^ 2 * F (θ, u) := mul_le_mul_of_nonneg_left hmin_u (sq_nonneg _)

private lemma singleton_chain_coercive {α β : ℝ} (hα : 0 < α) (hsub : α * β < 1)
    (hno_par : ¬ hasParityObstruction' α β)
    {N : ℕ} (hN2 : 2 ≤ N) (hNδ : (N : ℝ) * (1 / α - β) < β) :
    let δ : ℝ := 1 / α - β
    ∃ c_chain : ℝ, 0 < c_chain ∧
      ∀ θ ∈ Icc δ (β - ((N : ℝ) - 1) * δ), ∀ v : Fin (N + 1) → ℂ,
        c_chain * (∑ i : Fin (N + 1), ‖v i‖ ^ 2) ≤
          ‖v 0‖ ^ 2 + ‖v (Fin.last N)‖ ^ 2 +
            ∑ r : Fin N,
              ‖twoPoleCoeffA (θ + (r.1 : ℝ) * δ) * v r.castSucc +
                twoPoleCoeffB α (θ + (r.1 : ℝ) * δ) * v r.succ‖ ^ 2 := by
  intro δ
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have : β < 1 / α := (lt_div_iff₀' hα).mpr hsub
    linarith
  have hIcc_le : δ ≤ β - ((N : ℝ) - 1) * δ := by linarith
  let F : ℝ × (Fin (N + 1) → ℂ) → ℝ := fun p ↦
    ‖p.2 0‖ ^ 2 + ‖p.2 (Fin.last N)‖ ^ 2 +
      ∑ r : Fin N,
        ‖twoPoleCoeffA (p.1 + (r.1 : ℝ) * δ) * p.2 r.castSucc +
          twoPoleCoeffB α (p.1 + (r.1 : ℝ) * δ) * p.2 r.succ‖ ^ 2
  have hF_cont : Continuous F := by
    refine Continuous.add
      (Continuous.add (((continuous_apply 0).comp continuous_snd).norm.pow 2)
        (((continuous_apply (Fin.last N)).comp continuous_snd).norm.pow 2))
      (continuous_sum_finset' _ _ fun r _ ↦ Continuous.pow (Continuous.norm ?_) 2)
    exact (continuous_twoPoleCoeffA.comp (continuous_fst.add continuous_const)).mul
      ((continuous_apply r.castSucc).comp continuous_snd) |>.add
      (((continuous_twoPoleCoeffB α).comp (continuous_fst.add continuous_const)).mul
        ((continuous_apply r.succ).comp continuous_snd))
  let K : Set (ℝ × (Fin (N + 1) → ℂ)) :=
    Icc δ (β - ((N : ℝ) - 1) * δ) ×ˢ Metric.sphere (0 : Fin (N + 1) → ℂ) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_sphere _ _)
  have hK_ne : K.Nonempty := by
    refine ⟨(δ, fun _ ↦ 1), ⟨le_rfl, hIcc_le⟩, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_const_one_fin N
  have hF_pos : ∀ p ∈ K, 0 < F p := by
    rintro ⟨θ, u⟩ ⟨hθ, hu⟩
    rw [Metric.mem_sphere, dist_zero_right] at hu
    by_contra hle
    push Not at hle
    dsimp only [F] at hle
    have hsum_nn : 0 ≤ ∑ r : Fin N,
        ‖twoPoleCoeffA (θ + (r.1 : ℝ) * δ) * u r.castSucc +
          twoPoleCoeffB α (θ + (r.1 : ℝ) * δ) * u r.succ‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hu0 : u 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg (‖u 0‖), sq_nonneg (‖u (Fin.last N)‖)]))
    have huN : u (Fin.last N) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      nlinarith [sq_nonneg (‖u 0‖), sq_nonneg (‖u (Fin.last N)‖)]))
    have hsum_zero : ∑ r : Fin N,
        ‖twoPoleCoeffA (θ + (r.1 : ℝ) * δ) * u r.castSucc +
          twoPoleCoeffB α (θ + (r.1 : ℝ) * δ) * u r.succ‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg (‖u 0‖), sq_nonneg (‖u (Fin.last N)‖)]
    have hrow_z : ∀ r : Fin N,
        twoPoleCoeffA (θ + (r.1 : ℝ) * δ) * u r.castSucc +
          twoPoleCoeffB α (θ + (r.1 : ℝ) * δ) * u r.succ = 0 := fun r ↦ by
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum_zero r
        (Finset.mem_univ r)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    let supp : Finset (Fin (N + 1)) := Finset.univ.filter (fun i ↦ u i ≠ 0)
    have hsupp_ne : supp.Nonempty := by
      by_contra hempty
      have hu_eq0 : u = 0 := by
        ext i
        by_contra hne
        exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
      rw [hu_eq0, norm_zero] at hu
      norm_num at hu
    let i_min : Fin (N + 1) := supp.min' hsupp_ne
    let i_max : Fin (N + 1) := supp.max' hsupp_ne
    have himin_mem : i_min ∈ supp := Finset.min'_mem supp hsupp_ne
    have himax_mem : i_max ∈ supp := Finset.max'_mem supp hsupp_ne
    have himin_nz : u i_min ≠ 0 := (Finset.mem_filter.mp himin_mem).2
    have himax_nz : u i_max ≠ 0 := (Finset.mem_filter.mp himax_mem).2
    have himin_le_imax : i_min ≤ i_max := Finset.min'_le supp i_max himax_mem
    have himin_pos : 0 < i_min.1 := by
      by_contra h0
      have hi0 : i_min = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      exact himin_nz (hi0 ▸ hu0)
    have himax_lt : i_max.1 < N := by
      by_contra hge
      have hi_lt := i_max.2
      have hiN : i_max = Fin.last N := Fin.ext (by rw [Fin.val_last]; omega)
      exact himax_nz (hiN ▸ huN)
    let r₀ : Fin N := ⟨i_min.1 - 1, by omega⟩
    let r₁ : Fin N := ⟨i_max.1, himax_lt⟩
    have hu_r0_cast : u r₀.castSucc = 0 := by
      by_contra hnz
      have hle_min := Finset.min'_le supp r₀.castSucc
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
      have hval : i_min.1 ≤ r₀.castSucc.1 := Fin.le_iff_val_le_val.mp hle_min
      dsimp only [r₀, Fin.val_castSucc] at hval
      omega
    have hr0_succ : r₀.succ = i_min := Fin.ext (by dsimp only [r₀, Fin.val_succ]; omega)
    have hb_r0 : twoPoleCoeffB α (θ + (r₀.1 : ℝ) * δ) = 0 := by
      have eq0 := hrow_z r₀
      rw [hu_r0_cast, mul_zero, zero_add, hr0_succ] at eq0
      exact (mul_eq_zero.mp eq0).resolve_right himin_nz
    have hu_r1_succ : u r₁.succ = 0 := by
      by_contra hnz
      have hge_max := Finset.le_max' supp r₁.succ
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
      have hval : r₁.succ.1 ≤ i_max.1 := Fin.le_iff_val_le_val.mp hge_max
      dsimp only [r₁, Fin.val_succ] at hval
      omega
    have hr1_cast : r₁.castSucc = i_max := Fin.ext rfl
    have ha_r1 : twoPoleCoeffA (θ + (r₁.1 : ℝ) * δ) = 0 := by
      have eq1 := hrow_z r₁
      rw [hu_r1_succ, mul_zero, add_zero, hr1_cast] at eq1
      exact (mul_eq_zero.mp eq1).resolve_right himax_nz
    obtain ⟨s₀, hs₀⟩ := (twoPoleCoeffB_eq_zero_iff α (θ + (r₀.1 : ℝ) * δ)).mp hb_r0
    obtain ⟨s₁, hs₁⟩ := (twoPoleCoeffA_eq_zero_iff (θ + (r₁.1 : ℝ) * δ)).mp ha_r1
    have hr0_lt_r1 : r₀.1 < r₁.1 := by
      have h1 : i_min.1 ≤ i_max.1 := Fin.le_iff_val_le_val.mp himin_le_imax
      dsimp only [r₀, r₁]; omega
    have hs0_ub : (s₀ : ℝ) + 1 / 2 ≤ β := by
      have hinv : 1 / α = β + δ := by dsimp only [δ]; ring
      have hnn : 0 ≤ (r₀.1 : ℝ) * δ := by positivity
      linarith [hθ.1]
    have hs0_pos : 0 < (s₀ : ℝ) + 1 / 2 := by
      have hinv : 1 / α = β + δ := by dsimp only [δ]; ring
      have hr0_le : (r₀.1 : ℝ) ≤ (N : ℝ) - 1 := by
        have hN1 : 1 ≤ N := by omega
        have h : r₀.1 ≤ N - 1 := by omega
        have hc : (r₀.1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast h
        rwa [Nat.cast_sub hN1, Nat.cast_one] at hc
      nlinarith [hθ.2]
    have hs0_nn : 0 ≤ s₀ := by
      by_contra hlt
      have : (s₀ : ℝ) ≤ -1 := by exact_mod_cast (by omega : s₀ ≤ -1)
      linarith
    have hs1_ub : (s₁ : ℝ) + 1 / 2 ≤ β := by
      have hr1_le : (r₁.1 : ℝ) ≤ (N : ℝ) - 1 := by
        have hN1 : 1 ≤ N := by omega
        have h : r₁.1 ≤ N - 1 := by omega
        have hc : (r₁.1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast h
        rwa [Nat.cast_sub hN1, Nat.cast_one] at hc
      nlinarith [hθ.2]
    have hs1_pos : 0 < (s₁ : ℝ) + 1 / 2 := by
      have hnn : 0 ≤ (r₁.1 : ℝ) * δ := by positivity
      linarith [hθ.1]
    have hs1_nn : 0 ≤ s₁ := by
      by_contra hlt
      have : (s₁ : ℝ) ≤ -1 := by exact_mod_cast (by omega : s₁ ≤ -1)
      linarith
    let a₀ : ℕ := s₀.toNat
    let a₁ : ℕ := s₁.toNat
    have ha0_eq : (a₀ : ℝ) = (s₀ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hs0_nn
    have ha1_eq : (a₁ : ℝ) = (s₁ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hs1_nn
    let n' : ℕ := r₁.1 - r₀.1 + 1
    let m' : ℕ := a₀ + a₁ + 1
    have hn'2 : 2 ≤ n' := by dsimp only [n']; omega
    have hn'_le_N : n' ≤ N := by dsimp only [n']; omega
    have hm'_eq : β + (n' : ℝ) * δ = (m' : ℝ) := by
      have hn'_r : (n' : ℝ) = (r₁.1 : ℝ) - (r₀.1 : ℝ) + 1 := by
        dsimp only [n']
        rw [Nat.cast_add, Nat.cast_sub (by omega : r₀.1 ≤ r₁.1), Nat.cast_one]
      have hm'_r : (m' : ℝ) = (a₀ : ℝ) + (a₁ : ℝ) + 1 := by dsimp only [m']; push_cast; ring
      dsimp only [δ] at hs₀ hs₁ ⊢
      nlinarith [hs₀, hs₁, ha0_eq, ha1_eq, hn'_r, hm'_r]
    apply hno_par
    refine ⟨n', m', by omega, by dsimp only [m']; omega, hm'_eq, ?_⟩
    by_cases hm'_odd : m' % 2 = 1
    · rw [ite_eq_left hm'_odd]
      have hm'_div : (m' : ℝ) = 2 * ((m' / 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : m' = 2 * (m' / 2) + 1)
      have hm'_le_2β : (m' : ℝ) ≤ 2 * β := by
        have hm'_r : (m' : ℝ) = (a₀ : ℝ) + (a₁ : ℝ) + 1 := by dsimp only [m']; push_cast; ring
        linarith [hs0_ub, hs1_ub, ha0_eq, ha1_eq]
      have hn'δ_lt : (n' : ℝ) * δ < β := by
        have hn'_r : (n' : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn'_le_N
        exact (mul_le_mul_of_nonneg_right hn'_r hδ_pos.le).trans_lt hNδ
      linarith
    · rw [ite_eq_right hm'_odd]
      have hm'_even : m' % 2 = 0 := by omega
      have hmax_ge : m' / 2 ≤ max a₀ a₁ := by
        dsimp only [m'] at hm'_even ⊢
        omega
      have hmax_ub : ((max a₀ a₁ : ℕ) : ℝ) + 1 / 2 ≤ β := by
        rcases max_choice a₀ a₁ with hmax | hmax <;> rw [hmax]
        · linarith [hs0_ub, ha0_eq]
        · linarith [hs1_ub, ha1_eq]
      have hle_r : ((m' / 2 : ℕ) : ℝ) ≤ ((max a₀ a₁ : ℕ) : ℝ) := by exact_mod_cast hmax_ge
      linarith
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := hK_comp.exists_isMinOn hK_ne hF_cont.continuousOn
  have hc0 : 0 < F p₀ := hF_pos p₀ hp₀_mem
  refine ⟨F p₀ / ((N : ℝ) + 1), div_pos hc0 (by positivity), fun θ hθ v ↦ ?_⟩
  by_cases hv0 : ‖v‖ = 0
  · have hv_eq : ∀ i : Fin (N + 1), v i = 0 := fun i ↦
      norm_eq_zero.mp (le_antisymm ((norm_le_pi_norm v i).trans_eq hv0) (norm_nonneg _))
    simp [hv_eq]
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
    let u : Fin (N + 1) → ℂ := (‖v‖⁻¹ : ℝ) • v
    have hu_sph : u ∈ Metric.sphere (0 : Fin (N + 1) → ℂ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hmin_u : F p₀ ≤ F (θ, u) := hp₀_min ⟨hθ, hu_sph⟩
    have hv_i : ∀ i : Fin (N + 1), v i = (‖v‖ : ℂ) * u i := fun i ↦ by
      dsimp only [u]
      simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_inv]
      rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hv_pos.ne')]
    have hscale : ‖v 0‖ ^ 2 + ‖v (Fin.last N)‖ ^ 2 +
        (∑ r : Fin N,
          ‖twoPoleCoeffA (θ + (r.1 : ℝ) * δ) * v r.castSucc +
            twoPoleCoeffB α (θ + (r.1 : ℝ) * δ) * v r.succ‖ ^ 2) =
        ‖v‖ ^ 2 * F (θ, u) := by
      dsimp only [F]
      have h0 : ‖v 0‖ ^ 2 = ‖v‖ ^ 2 * ‖u 0‖ ^ 2 := by
        rw [hv_i 0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv_pos.le, mul_pow]
      have hlast : ‖v (Fin.last N)‖ ^ 2 = ‖v‖ ^ 2 * ‖u (Fin.last N)‖ ^ 2 := by
        rw [hv_i (Fin.last N), norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hv_pos.le, mul_pow]
      have hsum_eq : (∑ r : Fin N,
          ‖twoPoleCoeffA (θ + (r.1 : ℝ) * δ) * v r.castSucc +
            twoPoleCoeffB α (θ + (r.1 : ℝ) * δ) * v r.succ‖ ^ 2) =
          ‖v‖ ^ 2 * ∑ r : Fin N,
            ‖twoPoleCoeffA (θ + (r.1 : ℝ) * δ) * u r.castSucc +
              twoPoleCoeffB α (θ + (r.1 : ℝ) * δ) * u r.succ‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hv_i r.castSucc, hv_i r.succ,
          show twoPoleCoeffA (θ + (r.1 : ℝ) * δ) * ((‖v‖ : ℂ) * u r.castSucc) +
            twoPoleCoeffB α (θ + (r.1 : ℝ) * δ) * ((‖v‖ : ℂ) * u r.succ) =
            (‖v‖ : ℂ) * (twoPoleCoeffA (θ + (r.1 : ℝ) * δ) * u r.castSucc +
              twoPoleCoeffB α (θ + (r.1 : ℝ) * δ) * u r.succ) by ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hv_pos.le, mul_pow]
      rw [h0, hlast, hsum_eq]
      ring
    have hsum_v : (∑ i : Fin (N + 1), ‖v i‖ ^ 2) ≤ ((N : ℝ) + 1) * ‖v‖ ^ 2 := by
      calc ∑ i : Fin (N + 1), ‖v i‖ ^ 2
          ≤ ∑ _ : Fin (N + 1), ‖v‖ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦
              pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
        _ = ((N : ℝ) + 1) * ‖v‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; rfl
    rw [hscale]
    calc F p₀ / ((N : ℝ) + 1) * ∑ i : Fin (N + 1), ‖v i‖ ^ 2
        ≤ F p₀ / ((N : ℝ) + 1) * (((N : ℝ) + 1) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_v (div_nonneg hc0.le (by positivity))
      _ = ‖v‖ ^ 2 * F p₀ := by field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]
      _ ≤ ‖v‖ ^ 2 * F (θ, u) := mul_le_mul_of_nonneg_left hmin_u (sq_nonneg _)

private lemma mem_of_inv_alpha_not_nat {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hsub : α * β < 1)
    (hα_not_nat : ¬ ∃ m : ℕ, 1 ≤ m ∧ 1 / α = (m : ℝ))
    (hβ_not_nat : ¬ ∃ k : ℕ, 1 ≤ k ∧ β = (k : ℝ))
    (hno_par : ¬ hasParityObstruction' α β) :
    (α, β) ∈ Gabor.gaborFrameSet twoPoleWindow := by
  let δ : ℝ := 1 / α - β
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have : β < 1 / α := (lt_div_iff₀' hα).mpr hsub
    linarith
  obtain ⟨c_pair, hc_pair_pos, hc_pair⟩ :=
    pair_block_coercive_of_inv_alpha_not_nat hα hβ hα_not_nat hβ_not_nat
  let K : ℕ := ⌊β / δ⌋₊
  have hK_gt : β < ((K + 1 : ℕ) : ℝ) * δ := by
    dsimp only [K]; push_cast
    exact (div_lt_iff₀ hδ_pos).mp (Nat.lt_floor_add_one (β / δ))
  let chainConst : ℕ → ℝ := fun N ↦
    if h : 2 ≤ N ∧ (N : ℝ) * δ < β then
      Classical.choose (singleton_chain_coercive hα hsub hno_par h.1 h.2)
    else
      1
  have hchainConst_pos : ∀ N : ℕ, 0 < chainConst N := fun N ↦ by
    dsimp only [chainConst]
    split_ifs with h
    · exact (Classical.choose_spec (singleton_chain_coercive hα hsub hno_par h.1 h.2)).1
    · exact zero_lt_one
  let c_chain_min : ℝ := (Finset.Icc 0 K).inf' ⟨0, by simp⟩ chainConst
  have hc_chain_pos : 0 < c_chain_min :=
    (Finset.lt_inf'_iff _).mpr fun N _ ↦ hchainConst_pos N
  let c_star : ℝ := min c_pair (c_chain_min * min 1 c_pair)
  have hc_star_pos : 0 < c_star :=
    lt_min hc_pair_pos (mul_pos hc_chain_pos (lt_min zero_lt_one hc_pair_pos))
  have hC_pos : 0 < c_star / (2 * (K : ℝ) + 2) :=
    div_pos hc_star_pos (by positivity)
  refine mem_gaborFrameSet_twoPoleWindow_of_bidiag_lowerBound hα hβ hC_pos fun ξ w hw ↦ ?_
  let ξ' : ℝ := ξ
  have hpair_at : ∀ k : ℤ, twoPoleTau α β ξ' (twoPoleJMax α β ξ' k) ≤ δ →
      c_pair * (‖w k‖ ^ 2 + ‖w (k + 1)‖ ^ 2) ≤ twoPoleBlockSum α β ξ' w k := by
    intro k hle
    obtain ⟨hcol0, hIoc0⟩ := twoPoleJMax_spec hα hβ hsub ξ' k
    obtain ⟨hcol1, htau1⟩ := twoPoleJMax_sub_one_of_le_delta hα hβ hsub ξ' k hle
    rw [twoPoleBlockSum_def]
    dsimp only
    rw [ite_eq_left hle, hcol0, hcol1, htau1]
    exact hc_pair _ ⟨hIoc0.1.le, hIoc0.2⟩ (w k) (w (k + 1))
  have hno_long_run : ∀ k₀ : ℤ, ∃ r ∈ Finset.range (K + 1),
      twoPoleTau α β ξ' (twoPoleJMax α β ξ' (k₀ + r)) ≤ δ := by
    intro k₀
    by_contra hnone
    push Not at hnone
    have hrun : ∀ r : ℕ, r < K + 1 → δ < twoPoleTau α β ξ' (twoPoleJMax α β ξ' (k₀ + r)) :=
      fun r hr ↦ hnone r (Finset.mem_range.mpr hr)
    have htheta := twoPoleTau_jMax_add_nat_of_run hα hβ hsub ξ' k₀ hrun K (by omega)
    have htop := (twoPoleJMax_spec hα hβ hsub ξ' (k₀ + K)).2.2
    have hlo0 := hrun 0 (by omega)
    simp only [Nat.cast_zero, add_zero] at hlo0
    have hsum_gt : ((K + 1 : ℕ) : ℝ) * δ < twoPoleTau α β ξ' (twoPoleJMax α β ξ' (k₀ + K)) := by
      rw [htheta]; dsimp only [δ] at *; push_cast; linarith
    linarith [hK_gt, htop]
  have hlocal_bound : ∀ r : ℤ,
      c_star * ‖w r‖ ^ 2 ≤
        ∑ k ∈ Finset.Icc (r - ((K : ℤ) + 1)) (r + (K : ℤ)), twoPoleBlockSum α β ξ' w k := by
    intro r
    have hmem_self : r ∈ Finset.Icc (r - ((K : ℤ) + 1)) (r + (K : ℤ)) := by
      rw [Finset.mem_Icc]; omega
    have hmem_prev : r - 1 ∈ Finset.Icc (r - ((K : ℤ) + 1)) (r + (K : ℤ)) := by
      rw [Finset.mem_Icc]; omega
    by_cases hp0 : twoPoleTau α β ξ' (twoPoleJMax α β ξ' r) ≤ δ
    · calc c_star * ‖w r‖ ^ 2
          ≤ c_pair * (‖w r‖ ^ 2 + ‖w (r + 1)‖ ^ 2) := by
            have h1 : c_star ≤ c_pair := min_le_left _ _
            nlinarith [h1, sq_nonneg (‖w r‖), sq_nonneg (‖w (r + 1)‖)]
        _ ≤ twoPoleBlockSum α β ξ' w r := hpair_at r hp0
        _ ≤ _ := Finset.single_le_sum (f := twoPoleBlockSum α β ξ' w)
            (fun k _ ↦ twoPoleBlockSum_nonneg α β ξ' w k) hmem_self
    · by_cases hp1 : twoPoleTau α β ξ' (twoPoleJMax α β ξ' (r - 1)) ≤ δ
      · calc c_star * ‖w r‖ ^ 2
            ≤ c_pair * (‖w (r - 1)‖ ^ 2 + ‖w r‖ ^ 2) := by
              have h1 : c_star ≤ c_pair := min_le_left _ _
              nlinarith [h1, sq_nonneg (‖w (r - 1)‖), sq_nonneg (‖w r‖)]
          _ ≤ twoPoleBlockSum α β ξ' w (r - 1) := by
              simpa only [sub_add_cancel] using hpair_at (r - 1) hp1
          _ ≤ _ := Finset.single_le_sum (f := twoPoleBlockSum α β ξ' w)
              (fun k _ ↦ twoPoleBlockSum_nonneg α β ξ' w k) hmem_prev
      · push Not at hp0 hp1
        let L_set : Finset ℤ := (Finset.Icc (r - ((K : ℤ) + 1)) (r - 2)).filter
          (fun k ↦ twoPoleTau α β ξ' (twoPoleJMax α β ξ' k) ≤ δ)
        have hL_ne : L_set.Nonempty := by
          obtain ⟨t, ht_mem, ht_le⟩ := hno_long_run (r - ((K : ℤ) + 1))
          rw [Finset.mem_range] at ht_mem
          have ht_ne : r - ((K : ℤ) + 1) + (t : ℤ) ≠ r - 1 := by
            intro heq; rw [heq] at ht_le; linarith
          exact ⟨r - ((K : ℤ) + 1) + t, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ht_le⟩⟩
        let a : ℤ := L_set.max' hL_ne
        have ha_mem : a ∈ L_set := Finset.max'_mem L_set hL_ne
        have ha_Icc : a ∈ Finset.Icc (r - ((K : ℤ) + 1)) (r - 2) :=
          (Finset.mem_filter.mp ha_mem).1
        have ha_pair : twoPoleTau α β ξ' (twoPoleJMax α β ξ' a) ≤ δ :=
          (Finset.mem_filter.mp ha_mem).2
        let R_set : Finset ℤ := (Finset.Icc (r + 1) (r + (K : ℤ))).filter
          (fun k ↦ twoPoleTau α β ξ' (twoPoleJMax α β ξ' k) ≤ δ)
        have hR_ne : R_set.Nonempty := by
          obtain ⟨t, ht_mem, ht_le⟩ := hno_long_run r
          rw [Finset.mem_range] at ht_mem
          have ht_pos : 1 ≤ t := by
            by_contra ht0
            have ht_eq : t = 0 := by omega
            subst ht_eq; simp only [Nat.cast_zero, add_zero] at ht_le; linarith
          exact ⟨r + t, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ht_le⟩⟩
        let b : ℤ := R_set.min' hR_ne
        have hb_mem : b ∈ R_set := Finset.min'_mem R_set hR_ne
        have hb_Icc : b ∈ Finset.Icc (r + 1) (r + (K : ℤ)) :=
          (Finset.mem_filter.mp hb_mem).1
        have hb_pair : twoPoleTau α β ξ' (twoPoleJMax α β ξ' b) ≤ δ :=
          (Finset.mem_filter.mp hb_mem).2
        rw [Finset.mem_Icc] at ha_Icc hb_Icc
        let k_star : ℤ := a + 1
        let N : ℕ := (b - k_star).toNat
        have hN_eq : (N : ℤ) = b - k_star := Int.toNat_of_nonneg (by dsimp only [k_star]; omega)
        have hN2 : 2 ≤ N := by dsimp only [k_star] at hN_eq; omega
        have hrun_N : ∀ m : ℕ, m < N →
            δ < twoPoleTau α β ξ' (twoPoleJMax α β ξ' (k_star + m)) := by
          intro m hm
          let km : ℤ := k_star + m
          change δ < twoPoleTau α β ξ' (twoPoleJMax α β ξ' km)
          have hkm_gt_a : a < km := by dsimp only [km, k_star]; omega
          have hkm_lt_b : km < b := by dsimp only [km]; omega
          by_cases hkm_le : km ≤ r - 2
          · by_contra hle
            push Not at hle
            have hmem : km ∈ L_set := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, hkm_le⟩, hle⟩
            have := Finset.le_max' L_set km hmem
            omega
          · by_cases hkm_r1 : km = r - 1
            · rw [hkm_r1]; exact hp1
            · by_cases hkm_r : km = r
              · rw [hkm_r]; exact hp0
              · by_contra hle
                push Not at hle
                have hmem : km ∈ R_set := Finset.mem_filter.mpr
                  ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩
                have := Finset.min'_le R_set km hmem
                omega
        have htheta_N := twoPoleTau_jMax_add_nat_of_run hα hβ hsub ξ' k_star hrun_N
        let θ_star : ℝ := twoPoleTau α β ξ' (twoPoleJMax α β ξ' k_star)
        have hθ_lo : δ < θ_star := by
          simpa only [θ_star, Nat.cast_zero, add_zero] using hrun_N 0 (by omega)
        have hθ_top : θ_star + ((N : ℝ) - 1) * δ ≤ β := by
          have hm1 : N - 1 < N := by omega
          have heq := htheta_N (N - 1) hm1
          have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          rw [hcast] at heq
          have htop := (twoPoleJMax_spec hα hβ hsub ξ' (k_star + (N - 1 : ℕ))).2.2
          dsimp only [θ_star, δ] at *
          linarith
        have hNδ : (N : ℝ) * δ < β := by linarith
        have hN_le_K : N ≤ K := by
          by_contra hgt
          have hge : ((K + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ N)
          have := mul_le_mul_of_nonneg_right hge hδ_pos.le
          linarith [hK_gt, hNδ]
        have hchain_spec : chainConst N *
            (∑ i : Fin (N + 1), ‖w (k_star + i.1)‖ ^ 2) ≤
            ‖w k_star‖ ^ 2 + ‖w b‖ ^ 2 +
              ∑ m ∈ Finset.range N, twoPoleBlockSum α β ξ' w (k_star + m) := by
          have hspec := (Classical.choose_spec
            (singleton_chain_coercive hα hsub hno_par hN2 hNδ)).2
            θ_star ⟨hθ_lo.le, by dsimp only [δ] at hθ_top ⊢; linarith⟩
            (fun i : Fin (N + 1) ↦ w (k_star + i.1))
          have hcc_eq : chainConst N = Classical.choose
              (singleton_chain_coercive hα hsub hno_par hN2 hNδ) := by
            simp only [chainConst, hN2, hNδ, and_self, ↓reduceDIte]
          rw [hcc_eq]
          refine hspec.trans ?_
          have h0 : k_star + ((0 : Fin (N + 1)).1 : ℤ) = k_star := by simp
          have hlast : k_star + ((Fin.last N).1 : ℤ) = b := by
            simp only [Fin.val_last]; omega
          rw [h0, hlast, ← Fin.sum_univ_eq_sum_range
            (fun m ↦ twoPoleBlockSum α β ξ' w (k_star + m)) N]
          refine add_le_add le_rfl (Finset.sum_le_sum fun m _ ↦ ?_)
          have hm_gt := hrun_N m.1 m.2
          have hcol := (twoPoleJMax_spec hα hβ hsub ξ' (k_star + m.1)).1
          have htau := htheta_N m.1 m.2
          rw [twoPoleBlockSum_def]
          dsimp only
          rw [ite_eq_right (not_le.mpr hm_gt), hcol, htau]
          simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_assoc]
          exact le_rfl
        have hc_min_le : c_chain_min ≤ chainConst N :=
          Finset.inf'_le chainConst (Finset.mem_Icc.mpr ⟨by omega, hN_le_K⟩)
        let idx_r : Fin (N + 1) := ⟨(r - k_star).toNat, by dsimp only [k_star] at hN_eq ⊢; omega⟩
        have hidx_r_eq : k_star + (idx_r.1 : ℤ) = r := by
          dsimp only [idx_r]
          rw [Int.toNat_of_nonneg (by dsimp only [k_star]; omega)]
          ring
        have hwr_le_sum : ‖w r‖ ^ 2 ≤ ∑ i : Fin (N + 1), ‖w (k_star + i.1)‖ ^ 2 := by
          calc ‖w r‖ ^ 2 = ‖w (k_star + idx_r.1)‖ ^ 2 := by rw [hidx_r_eq]
            _ ≤ ∑ i : Fin (N + 1), ‖w (k_star + i.1)‖ ^ 2 :=
                Finset.single_le_sum (f := fun i : Fin (N + 1) ↦ ‖w (k_star + i.1)‖ ^ 2)
                  (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ idx_r)
        have hwk_le_a : min 1 c_pair * ‖w k_star‖ ^ 2 ≤ twoPoleBlockSum α β ξ' w a := by
          calc min 1 c_pair * ‖w k_star‖ ^ 2
              ≤ c_pair * (‖w a‖ ^ 2 + ‖w (a + 1)‖ ^ 2) := by
                have h1 : min 1 c_pair ≤ c_pair := min_le_right _ _
                dsimp only [k_star]
                nlinarith [h1, sq_nonneg (‖w a‖), sq_nonneg (‖w (a + 1)‖)]
            _ ≤ twoPoleBlockSum α β ξ' w a := hpair_at a ha_pair
        have hwb_le_b : min 1 c_pair * ‖w b‖ ^ 2 ≤ twoPoleBlockSum α β ξ' w b := by
          calc min 1 c_pair * ‖w b‖ ^ 2
              ≤ c_pair * (‖w b‖ ^ 2 + ‖w (b + 1)‖ ^ 2) := by
                have h1 : min 1 c_pair ≤ c_pair := min_le_right _ _
                nlinarith [h1, sq_nonneg (‖w b‖), sq_nonneg (‖w (b + 1)‖)]
            _ ≤ twoPoleBlockSum α β ξ' w b := hpair_at b hb_pair
        have hrange_eq : ∑ m ∈ Finset.range N, twoPoleBlockSum α β ξ' w (k_star + m) =
            ∑ k ∈ Finset.Icc k_star (b - 1), twoPoleBlockSum α β ξ' w k := by
          refine Finset.sum_bij (fun (m : ℕ) _ ↦ k_star + (m : ℤ))
            (fun m hm ↦ by rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega)
            (fun m₁ _ m₂ _ h ↦ by omega)
            (fun k hk ↦ ⟨(k - k_star).toNat, by
              rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega, by
              rw [Finset.mem_Icc] at hk
              rw [Int.toNat_of_nonneg (by omega)]; ring⟩)
            (fun _ _ ↦ rfl)
        have hcomb_Icc : twoPoleBlockSum α β ξ' w a + twoPoleBlockSum α β ξ' w b +
            (∑ k ∈ Finset.Icc k_star (b - 1), twoPoleBlockSum α β ξ' w k) ≤
            ∑ k ∈ Finset.Icc a b, twoPoleBlockSum α β ξ' w k := by
          have ha_not : a ∉ insert b (Finset.Icc k_star (b - 1)) := by
            simp only [Finset.mem_insert, Finset.mem_Icc]; dsimp only [k_star]; omega
          have hb_not : b ∉ Finset.Icc k_star (b - 1) := by
            simp only [Finset.mem_Icc]; omega
          have hsub_ab : insert a (insert b (Finset.Icc k_star (b - 1))) ⊆ Finset.Icc a b := by
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_Icc] at hk ⊢
            rcases hk with rfl | rfl | ⟨h1, h2⟩ <;> dsimp only [k_star] at * <;> omega
          calc twoPoleBlockSum α β ξ' w a + twoPoleBlockSum α β ξ' w b +
                ∑ k ∈ Finset.Icc k_star (b - 1), twoPoleBlockSum α β ξ' w k
              = ∑ k ∈ insert a (insert b (Finset.Icc k_star (b - 1))),
                  twoPoleBlockSum α β ξ' w k := by
                rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not]; ring
            _ ≤ ∑ k ∈ Finset.Icc a b, twoPoleBlockSum α β ξ' w k :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_ab
                  (fun k _ _ ↦ twoPoleBlockSum_nonneg α β ξ' w k)
        have hab_sub : Finset.Icc a b ⊆ Finset.Icc (r - ((K : ℤ) + 1)) (r + (K : ℤ)) :=
          Finset.Icc_subset_Icc ha_Icc.1 hb_Icc.2
        have hmin1_le : min 1 c_pair ≤ 1 := min_le_left _ _
        have hmin1_pos : 0 < min 1 c_pair := lt_min zero_lt_one hc_pair_pos
        calc c_star * ‖w r‖ ^ 2
            ≤ (c_chain_min * min 1 c_pair) * ‖w r‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
          _ ≤ (chainConst N * min 1 c_pair) * ∑ i : Fin (N + 1), ‖w (k_star + i.1)‖ ^ 2 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hc_min_le hmin1_pos.le) hwr_le_sum
                (sq_nonneg _) (mul_nonneg (hchainConst_pos N).le hmin1_pos.le)
          _ = min 1 c_pair * (chainConst N * ∑ i : Fin (N + 1), ‖w (k_star + i.1)‖ ^ 2) := by ring
          _ ≤ min 1 c_pair * (‖w k_star‖ ^ 2 + ‖w b‖ ^ 2 +
                ∑ m ∈ Finset.range N, twoPoleBlockSum α β ξ' w (k_star + m)) :=
              mul_le_mul_of_nonneg_left hchain_spec hmin1_pos.le
          _ ≤ twoPoleBlockSum α β ξ' w a + twoPoleBlockSum α β ξ' w b +
                ∑ m ∈ Finset.range N, twoPoleBlockSum α β ξ' w (k_star + m) := by
              have hsum_nn : 0 ≤ ∑ m ∈ Finset.range N, twoPoleBlockSum α β ξ' w (k_star + m) :=
                Finset.sum_nonneg fun m _ ↦ twoPoleBlockSum_nonneg α β ξ' w _
              nlinarith [hwk_le_a, hwb_le_b, hmin1_le, hsum_nn]
          _ = twoPoleBlockSum α β ξ' w a + twoPoleBlockSum α β ξ' w b +
                ∑ k ∈ Finset.Icc k_star (b - 1), twoPoleBlockSum α β ξ' w k := by rw [hrange_eq]
          _ ≤ ∑ k ∈ Finset.Icc a b, twoPoleBlockSum α β ξ' w k := hcomb_Icc
          _ ≤ ∑ k ∈ Finset.Icc (r - ((K : ℤ) + 1)) (r + (K : ℤ)), twoPoleBlockSum α β ξ' w k :=
              Finset.sum_le_sum_of_subset_of_nonneg hab_sub
                (fun k _ _ ↦ twoPoleBlockSum_nonneg α β ξ' w k)
  refine le_of_tendsto ((tendsto_sum_Icc_int hw).const_mul (c_star / (2 * (K : ℝ) + 2)))
    (Filter.Eventually.of_forall fun M ↦ ?_)
  have hdouble_sum :
      ∑ r ∈ Finset.Icc (-(M : ℤ)) M,
        ∑ k ∈ Finset.Icc (r - ((K : ℤ) + 1)) (r + (K : ℤ)), twoPoleBlockSum α β ξ' w k ≤
      (2 * (K : ℝ) + 2) *
        ∑ k ∈ Finset.Icc (-(M : ℤ) - ((K : ℤ) + 1)) ((M : ℤ) + (K : ℤ)),
          twoPoleBlockSum α β ξ' w k := by
    let R_fin : Finset ℤ := Finset.Icc (-(M : ℤ)) M
    let K_fin : Finset ℤ := Finset.Icc (-(M : ℤ) - ((K : ℤ) + 1)) ((M : ℤ) + (K : ℤ))
    have hextend : ∀ r ∈ R_fin,
        ∑ k ∈ Finset.Icc (r - ((K : ℤ) + 1)) (r + (K : ℤ)), twoPoleBlockSum α β ξ' w k =
        ∑ k ∈ K_fin,
          if k ∈ Finset.Icc (r - ((K : ℤ) + 1)) (r + (K : ℤ)) then
            twoPoleBlockSum α β ξ' w k
          else 0 := by
      intro r hr
      rw [← Finset.sum_filter]
      have hsub_K : Finset.Icc (r - ((K : ℤ) + 1)) (r + (K : ℤ)) ⊆ K_fin := by
        dsimp only [R_fin] at hr; rw [Finset.mem_Icc] at hr
        exact Finset.Icc_subset_Icc (by omega) (by omega)
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_K]
    rw [Finset.sum_congr rfl hextend, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hrew : (∑ r ∈ R_fin,
        if k ∈ Finset.Icc (r - ((K : ℤ) + 1)) (r + (K : ℤ)) then
          twoPoleBlockSum α β ξ' w k
        else 0) =
        ((R_fin.filter (fun r ↦ k ∈ Finset.Icc (r - ((K : ℤ) + 1)) (r + (K : ℤ)))).card : ℝ) *
          twoPoleBlockSum α β ξ' w k := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hrew]
    refine mul_le_mul_of_nonneg_right ?_ (twoPoleBlockSum_nonneg α β ξ' w k)
    have hsub_r : R_fin.filter (fun r ↦ k ∈ Finset.Icc (r - ((K : ℤ) + 1)) (r + (K : ℤ))) ⊆
        Finset.Icc (k - (K : ℤ)) (k + (K : ℤ) + 1) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      omega
    have hcard : (R_fin.filter
        (fun r ↦ k ∈ Finset.Icc (r - ((K : ℤ) + 1)) (r + (K : ℤ)))).card ≤ 2 * K + 2 := by
      calc (R_fin.filter (fun r ↦ k ∈ Finset.Icc (r - ((K : ℤ) + 1)) (r + (K : ℤ)))).card
          ≤ (Finset.Icc (k - (K : ℤ)) (k + (K : ℤ) + 1)).card := Finset.card_le_card hsub_r
        _ = 2 * K + 2 := by rw [Int.card_Icc]; omega
    exact_mod_cast hcard
  have hfin_bound : c_star * ∑ r ∈ Finset.Icc (-(M : ℤ)) M, ‖w r‖ ^ 2 ≤
      (2 * (K : ℝ) + 2) *
        ∑' j : ℤ,
          ‖twoPoleCoeffA (twoPoleTau α β ξ' j) * w (twoPoleColIndex α β ξ' j) +
            twoPoleCoeffB α (twoPoleTau α β ξ' j) * w (twoPoleColIndex α β ξ' j + 1)‖ ^ 2 := by
    calc c_star * ∑ r ∈ Finset.Icc (-(M : ℤ)) M, ‖w r‖ ^ 2
        = ∑ r ∈ Finset.Icc (-(M : ℤ)) M, c_star * ‖w r‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ r ∈ Finset.Icc (-(M : ℤ)) M,
            ∑ k ∈ Finset.Icc (r - ((K : ℤ) + 1)) (r + (K : ℤ)), twoPoleBlockSum α β ξ' w k :=
          Finset.sum_le_sum fun r _ ↦ hlocal_bound r
      _ ≤ (2 * (K : ℝ) + 2) *
            ∑ k ∈ Finset.Icc (-(M : ℤ) - ((K : ℤ) + 1)) ((M : ℤ) + (K : ℤ)),
              twoPoleBlockSum α β ξ' w k := hdouble_sum
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (sum_twoPoleBlockSum_le_tsum hα hβ hsub ξ' hw _) (by positivity)
  dsimp only [ξ'] at hfin_bound
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ) + 2)]
  linarith [hfin_bound]

/-! ### Theorem 1.4 (`main.tex:239-241`) and Subcritical Non-Openness (`main.tex:242`) -/

/-- Theorem 1.4 (`main.tex:239-241`): Belov and Kulikov's characterization of the Gabor frame set
of `twoPoleWindow` (`g(x) = 1 / (x + i) + 1 / (x + i + 1)`) in the subcritical region
`α > 0, β > 0, α β < 1`. In the paper's convention, `ℕ = {1, 2, 3, ...}` and `[m / 2]` denotes
integer floor `m / 2`. -/
theorem belov_kulikov_twoPole_characterization {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hsub : α * β < 1) :
    (α, β) ∉ Gabor.gaborFrameSet twoPoleWindow ↔
      (∃ k : ℕ, 1 ≤ k ∧ β = (k : ℝ)) ∨
        ∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧
          (n : ℝ) / α = ((n : ℝ) - 1) * β + (m : ℝ) ∧
          if Nat.gcd m (2 * n) = 1 then
            ((m / 2 : ℕ) : ℝ) + 1 / 2 < β
          else
            ((m / 2 : ℕ) : ℝ) + 1 / 2 ≤ β := by
  constructor
  · intro hnot
    by_contra hnone
    push Not at hnone
    have hβ_not_nat : ¬ ∃ k : ℕ, 1 ≤ k ∧ β = (k : ℝ) := fun ⟨k, hk1, hk2⟩ ↦ hnone.1 k hk1 hk2
    have hno_par : ¬ hasParityObstruction' α β := by
      rintro ⟨n, m, hn1, hm1, hδ, hpar⟩
      apply hnone.2 n m hn1 hm1
      · rw [div_eq_mul_one_div]; linarith
      · by_cases hg1 : Nat.gcd m (2 * n) = 1
        · have hm_odd : m % 2 = 1 := by
            by_contra hme
            have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
            have h2g : 2 ∣ Nat.gcd m (2 * n) := Nat.dvd_gcd h2m (dvd_mul_right 2 n)
            rw [hg1] at h2g; omega
          rw [ite_eq_left hg1]
          rwa [ite_eq_left hm_odd] at hpar
        · rw [ite_eq_right hg1]
          split_ifs at hpar with hm_odd
          · exact hpar.le
          · exact hpar
    by_cases hα_nat : ∃ m : ℕ, 1 ≤ m ∧ 1 / α = (m : ℝ)
    · obtain ⟨m, hm1, hm⟩ := hα_nat
      exact hnot (mem_of_inv_alpha_nat hα hβ hsub hm1 hm hβ_not_nat hno_par)
    · exact hnot (mem_of_inv_alpha_not_nat hα hβ hsub hα_nat hβ_not_nat hno_par)
  · rintro (⟨k, hk1, hβk⟩ | ⟨n, m, hn1, hm1, heq, hcond⟩)
    · exact not_mem_gaborFrameSet_twoPoleWindow_of_nat_beta k hk1 hβk
    · exact not_mem_gaborFrameSet_twoPoleWindow_of_chain hα hβ hsub hn1 hm1 heq hcond

/-- Section 1, Example 2 (`main.tex:242`): for `0 < β < 1`, `(1, β)` belongs to the Gabor frame
set of `twoPoleWindow` if and only if `β ≤ 1 / 2`. -/
theorem twoPole_one_mem_gaborFrameSet_iff {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    (1, β) ∈ Gabor.gaborFrameSet twoPoleWindow ↔ β ≤ 1 / 2 := by
  have hchar := belov_kulikov_twoPole_characterization zero_lt_one hβ0 (by linarith)
  rw [← not_iff_not, not_le, hchar]
  constructor
  · rintro (⟨k, hk1, hβk⟩ | ⟨n, m, hn1, hm1, heq, hcond⟩)
    · have hk_ge : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
      linarith
    · rw [div_one] at heq
      rcases eq_or_lt_of_le hn1 with rfl | hn2
      · simp only [Nat.cast_one, sub_self, zero_mul, zero_add] at heq
        have hm_eq : m = 1 := by exact_mod_cast heq.symm
        subst hm_eq
        simp only [Nat.mul_one, Nat.gcd_one_left, ↓reduceIte] at hcond
        norm_num at hcond
        exact hcond
      · exfalso
        have hn_gt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
        have hm_gt : (1 : ℝ) < (m : ℝ) := by nlinarith
        have hm2 : 2 ≤ m := by exact_mod_cast hm_gt
        have hdiv1 : 1 ≤ m / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr hm2
        have hdiv_r : (1 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := Nat.one_le_cast.mpr hdiv1
        split_ifs at hcond <;> linarith
  · intro hgt
    refine Or.inr ⟨1, 1, le_rfl, le_rfl, by simp, ?_⟩
    simp only [Nat.mul_one, Nat.gcd_one_left, ↓reduceIte]
    norm_num
    exact hgt

/-- Section 1, Example 2 (`main.tex:242`): every coprime pair `n, m ≥ 1` (`gcd(m, 2n) = 1`) with
critical point `(α₀, β₀)` in `{α β < 1}` yields a point `(α₀, β₀) ∈ ℱ_g` that is not an interior
point of `ℱ_g ∩ {α β < 1}`. -/
theorem twoPole_critical_point_not_interior
    {n m : ℕ} (hn1 : 1 ≤ n) (hm1 : 1 ≤ m) (hgcd : Nat.gcd m (2 * n) = 1)
    (hsub : ((n : ℝ) / (((n : ℝ) - 1) * (((m / 2 : ℕ) : ℝ) + 1 / 2) + (m : ℝ))) *
      (((m / 2 : ℕ) : ℝ) + 1 / 2) < 1) :
    let β₀ : ℝ := ((m / 2 : ℕ) : ℝ) + 1 / 2
    let α₀ : ℝ := (n : ℝ) / (((n : ℝ) - 1) * β₀ + (m : ℝ))
    (α₀, β₀) ∈ Gabor.gaborFrameSet twoPoleWindow ∧
      (α₀, β₀) ∉ interior
        {p : ℝ × ℝ | p ∈ Gabor.gaborFrameSet twoPoleWindow ∧ p.1 * p.2 < 1} := by
  intro β₀ α₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ₀_pos : 0 < β₀ := by dsimp only [β₀]; positivity
  have hden_pos : 0 < ((n : ℝ) - 1) * β₀ + (m : ℝ) := by
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    nlinarith
  have hα₀_pos : 0 < α₀ := div_pos hn_pos hden_pos
  have hm_odd : m % 2 = 1 := by
    by_contra hmod
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have h2 : 2 ∣ Nat.gcd m (2 * n) := Nat.dvd_gcd h2m (dvd_mul_right 2 n)
    rw [hgcd] at h2
    omega
  have hm_eq : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
    have hnat : m = 2 * (m / 2) + 1 := by omega
    exact_mod_cast hnat
  have hmem0 : (α₀, β₀) ∈ Gabor.gaborFrameSet twoPoleWindow := by
    by_contra hnot
    obtain ⟨k, _, hβk⟩ | ⟨n', m', hn'1, hm'1, heq', hcond'⟩ :=
      (belov_kulikov_twoPole_characterization hα₀_pos hβ₀_pos hsub).mp hnot
    · dsimp only [β₀] at hβk
      have hreal : ((2 * (m / 2) + 1 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by
        push_cast; linarith
      have hnat : 2 * (m / 2) + 1 = 2 * k := Nat.cast_injective hreal
      omega
    · have hcross : (n' : ℝ) * (((n : ℝ) - 1) * β₀ + (m : ℝ)) =
          (n : ℝ) * (((n' : ℝ) - 1) * β₀ + (m' : ℝ)) := by
        dsimp only [α₀] at heq'
        rw [div_div_eq_mul_div, div_eq_iff hn_pos.ne'] at heq'
        linarith
      have h2β : 2 * β₀ = (m : ℝ) := by
        dsimp only [β₀]; linarith [hm_eq]
      have hnat_eq : n' * ((n - 1) * m + 2 * m) = n * ((n' - 1) * m + 2 * m') := by
        have h1 : (n' : ℝ) * (((n : ℝ) - 1) * (2 * β₀) + 2 * (m : ℝ)) =
            (n : ℝ) * (((n' : ℝ) - 1) * (2 * β₀) + 2 * (m' : ℝ)) := by linarith
        rw [h2β] at h1
        have hr : ((n' * ((n - 1) * m + 2 * m) : ℕ) : ℝ) =
            ((n * ((n' - 1) * m + 2 * m') : ℕ) : ℝ) := by
          push_cast [Nat.cast_sub hn1, Nat.cast_sub hn'1]
          exact h1
        exact Nat.cast_injective hr
      have hm_le : m' ≤ m := by
        have h1 : ((m' / 2 : ℕ) : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by
          split_ifs at hcond' <;> dsimp only [β₀] at hcond' <;> linarith
        have h2 : m' / 2 ≤ m / 2 := Nat.cast_le.mp h1
        omega
      have hdiv_m : m ∣ 2 * n * m' := by
        have h1 : m ∣ n' * ((n - 1) * m + 2 * m) :=
          dvd_mul_of_dvd_right (dvd_add (dvd_mul_left m _) (dvd_mul_left m 2)) n'
        rw [hnat_eq] at h1
        have h2 : n * ((n' - 1) * m + 2 * m') = m * (n * (n' - 1)) + 2 * n * m' := by ring
        rw [h2] at h1
        exact (Nat.dvd_add_right ⟨n * (n' - 1), rfl⟩).mp h1
      have hm_dvd_m' : m ∣ m' := Nat.Coprime.dvd_of_dvd_mul_left hgcd hdiv_m
      have hm'_eq_m : m' = m := by
        obtain ⟨c, rfl⟩ := hm_dvd_m'
        have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (by rintro rfl; omega)
        nlinarith
      rw [hm'_eq_m] at hnat_eq
      have hn'_eq_n : n' = n := by
        have hreal : ((n' * ((n + 1) * m) : ℕ) : ℝ) = ((n * ((n' + 1) * m) : ℕ) : ℝ) := by
          have h1 : ((n' * ((n - 1) * m + 2 * m) : ℕ) : ℝ) =
              ((n * ((n' - 1) * m + 2 * m) : ℕ) : ℝ) := by exact_mod_cast hnat_eq
          push_cast [Nat.cast_sub hn1, Nat.cast_sub hn'1] at h1 ⊢
          linarith
        have hnat2 : n' * ((n + 1) * m) = n * ((n' + 1) * m) := Nat.cast_injective hreal
        have hnat3 : n' * m = n * m := by
          have hexp : n' * n * m + n' * m = n * n' * m + n * m := by
            calc n' * n * m + n' * m = n' * ((n + 1) * m) := by ring
              _ = n * ((n' + 1) * m) := hnat2
              _ = n * n' * m + n * m := by ring
          have hcomm : n' * n * m = n * n' * m := by ring
          omega
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) hnat3
      subst hn'_eq_n hm'_eq_m
      simp only [hgcd, ↓reduceIte] at hcond'
      exact lt_irrefl _ hcond'
  refine ⟨hmem0, fun hint ↦ ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  obtain ⟨r, hr0, hr⟩ := hint
  let den : ℝ → ℝ := fun ε ↦ ((n : ℝ) - 1) * (β₀ + ε) + (m : ℝ)
  have hden0 : den 0 = ((n : ℝ) - 1) * β₀ + (m : ℝ) := by simp [den]
  have hden_cont : Continuous den := by dsimp only [den]; fun_prop
  have hα_cont : ContinuousAt (fun ε : ℝ ↦ (n : ℝ) / den ε) 0 :=
    continuousAt_const.div hden_cont.continuousAt (by rw [hden0]; exact hden_pos.ne')
  have hprod_cont : ContinuousAt (fun ε : ℝ ↦ ((n : ℝ) / den ε) * (β₀ + ε)) 0 :=
    hα_cont.mul (continuousAt_const.add continuousAt_id)
  obtain ⟨δ₁, hδ₁0, hδ₁⟩ := Metric.continuousAt_iff.mp hα_cont (r / 2) (half_pos hr0)
  obtain ⟨δ₂, hδ₂0, hδ₂⟩ := Metric.continuousAt_iff.mp hprod_cont (1 - α₀ * β₀) (sub_pos.mpr hsub)
  let ε : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (r / 2)
  have hε0 : 0 < ε := lt_min (lt_min (half_pos hδ₁0) (half_pos hδ₂0)) (half_pos hr0)
  have hdenε_pos : 0 < den ε := by
    dsimp only [den]
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    nlinarith
  let αε : ℝ := (n : ℝ) / den ε
  let βε : ℝ := β₀ + ε
  have hαε0 : 0 < αε := div_pos hn_pos hdenε_pos
  have hβε0 : 0 < βε := by dsimp only [βε]; linarith
  have hdist_α : dist αε α₀ < r / 2 := by
    have h1 := hδ₁ (x := ε) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₁0)))
    simpa [αε, α₀, hden0] using h1
  have hball : (αε, βε) ∈ Metric.ball (α₀, β₀) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨hdist_α.trans (half_lt_self hr0), ?_⟩
    simp only [βε, Real.dist_eq, add_sub_cancel_left, abs_of_pos hε0]
    exact (min_le_right _ _).trans_lt (half_lt_self hr0)
  have hsubε : αε * βε < 1 := by
    have h1 := hδ₂ (x := ε) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ₂0)))
    rw [Real.dist_eq, abs_lt] at h1
    dsimp only [αε, βε, α₀] at h1 ⊢
    rw [hden0] at h1
    linarith [h1.2]
  have hnot_mem : (αε, βε) ∉ Gabor.gaborFrameSet twoPoleWindow := by
    refine (belov_kulikov_twoPole_characterization hαε0 hβε0 hsubε).mpr
      (Or.inr ⟨n, m, hn1, hm1, ?_, ?_⟩)
    · dsimp only [αε, den]
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hn_pos.ne']
    · simp only [hgcd, ↓reduceIte]
      dsimp only [βε, β₀]
      linarith
  exact hnot_mem (hr hball).1

/-- Section 1, Example 2 (`main.tex:242`): the intersection of the Gabor frame set of
`twoPoleWindow` with `{(α, β) | α β < 1}` is not open (failing in particular at `(1, 1/2)`). -/
theorem not_isOpen_twoPole_frameSet_subcritical :
    ¬ IsOpen {p : ℝ × ℝ | p ∈ Gabor.gaborFrameSet twoPoleWindow ∧ p.1 * p.2 < 1} := by
  intro hopen
  have hcrit := twoPole_critical_point_not_interior (n := 1) (m := 1) le_rfl le_rfl
    (by decide) (by norm_num)
  rw [hopen.interior_eq] at hcrit
  exact hcrit.2 ⟨hcrit.1, by norm_num⟩

end Papers.arxiv_2404_00585
