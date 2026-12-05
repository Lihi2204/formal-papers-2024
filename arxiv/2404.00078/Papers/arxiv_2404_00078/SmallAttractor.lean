module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Circle.ConvergentError
public import Papers.arxiv_2404_00078.UnitTorusBarrier

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Section 3: Small Attractor Theorem on the Modified Unit Torus

This module formalizes the gap estimate, self-avoiding strip / pigeonhole construction, and
Small Attractor Theorem (`Theorem 3`) from Section 3 (`paper-ids-bcy.tex:1243–1474`) of
`arXiv:2404.00078` (J. Beck, W. W. L. Chen, Y. Yang, *Irreversible and dissipative systems*):

- `eq3_2_gap_bound`: continued-fraction vertical slice gap bound (eq. (3.2)), showing that
  for irrational `α`, `k : ℕ`, `1 ≤ n`, `0 ≤ j₁ < j₂ < convDen α k`, and any `β, i : ℝ`,
  `1 / convDen α k - 1 / convDen α (k + 1) < Real.distInt ((j₁ - j₂) * α)` and hence
  `|Int.fract (β + (i + j₁ * n) * α / n) - Int.fract (β + (i + j₂ * n) * α / n)|`.
- `exists_smallAttractor_rationalBarrier`: for any `α > 0` irrational with unbounded partial
  quotients and any `M ≥ 10`, constructs a rational barrier `x_B = d / M²` (`1 ≤ d < M²`),
  open vertical barrier `B = Ioo a b ⊆ Ioo (1 / 4) (3 / 4)`, and open wandering forward-flow
  strip `W ⊆ (0, 1)²` of area `> 1 - 4 / M`.
- `thmIDS_3`: the Small Attractor Theorem on `[0, 1)²`, yielding a sequence of vertical open
  interval barriers `B_σ` whose recurrent sets satisfy `volume (U_σ.recurrentSet α) → 0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter PaperLib
open scoped ENNReal Topology

section GapBound

private lemma distInt_neg_local (x : ℝ) : Real.distInt (-x) = Real.distInt x := by
  refine le_antisymm ?_ ?_
  · obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
    rw [hm]
    refine (Real.distInt_le_abs_sub_int (-x) (-m)).trans_eq ?_
    rw [Int.cast_neg, show -x - -(m : ℝ) = -(x - m) by ring, abs_neg]
  · obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq (-x)
    rw [hm]
    refine (Real.distInt_le_abs_sub_int x (-m)).trans_eq ?_
    rw [Int.cast_neg, show x - -(m : ℝ) = -(-x - m) by ring, abs_neg]

private lemma distInt_le_abs_fract_sub (γ₁ γ₂ : ℝ) :
    Real.distInt (γ₁ - γ₂) ≤ |Int.fract γ₁ - Int.fract γ₂| := by
  refine (Real.distInt_le_abs_sub_int (γ₁ - γ₂) (⌊γ₁⌋ - ⌊γ₂⌋)).trans_eq ?_
  rw [Int.fract, Int.fract]
  push_cast
  ring_nf

/-- **Equation (3.2) vertical-slice gap bound**: for irrational `α`, `k : ℕ`, `1 ≤ n`,
`0 ≤ j₁ < j₂ < Dynamics.convDen α k`, and any `β, i : ℝ`,
`1 / q_k - 1 / q_{k+1} < Real.distInt ((j₁ - j₂ : ℝ) * α)` and the modulo-`1` gap between
`β + (i + j₁ * n) * α / n` and `β + (i + j₂ * n) * α / n` strictly exceeds
`1 / q_k - 1 / q_{k+1}`. -/
theorem eq3_2_gap_bound {α : ℝ} (hα : Irrational α) (k : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {j₁ j₂ : ℕ} (hj12 : j₁ < j₂) (hj2 : j₂ < Dynamics.convDen α k) (β i : ℝ) :
    1 / (Dynamics.convDen α k : ℝ) - 1 / (Dynamics.convDen α (k + 1) : ℝ) <
        Real.distInt (((j₁ : ℝ) - (j₂ : ℝ)) * α) ∧
      1 / (Dynamics.convDen α k : ℝ) - 1 / (Dynamics.convDen α (k + 1) : ℝ) <
        |Int.fract (β + (i + (j₁ : ℝ) * (n : ℝ)) * α / (n : ℝ)) -
          Int.fract (β + (i + (j₂ : ℝ) * (n : ℝ)) * α / (n : ℝ))| := by
  let q := j₂ - j₁
  have hq1 : 1 ≤ q := Nat.sub_pos_of_lt hj12
  have hqk_lt : q < Dynamics.convDen α k := by dsimp only [q]; omega
  let qk := Dynamics.convDen α k
  let qk1 := Dynamics.convDen α (k + 1)
  let pk := Dynamics.convNum α k
  have hqk_pos : (0 : ℝ) < qk := by exact_mod_cast Dynamics.one_le_convDen hα k
  have hqk1_pos : (0 : ℝ) < qk1 := by exact_mod_cast Dynamics.one_le_convDen hα (k + 1)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq_cast : (q : ℝ) = (j₂ : ℝ) - (j₁ : ℝ) := by
    rw [Nat.cast_sub hj12.le]
  have hneg : Real.distInt (((j₁ : ℝ) - (j₂ : ℝ)) * α) = Real.distInt ((q : ℝ) * α) := by
    rw [hq_cast, show ((j₁ : ℝ) - (j₂ : ℝ)) * α = -(((j₂ : ℝ) - (j₁ : ℝ)) * α) by ring]
    exact distInt_neg_local _
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq ((q : ℝ) * α)
  have hcop : Nat.Coprime pk.natAbs qk := by
    dsimp only [pk, qk]
    rw [Dynamics.convNum_eq_num_convergent hα k, ← Dynamics.den_convergent_eq_convDen hα k]
    exact (α.convergent k).reduced
  have hndiv : ¬ ((qk : ℤ) ∣ (q : ℤ) * pk) := by
    intro hdvd
    have hcop' : IsCoprime (qk : ℤ) pk := by
      have h1 : Nat.Coprime qk pk.natAbs := hcop.symm
      simpa [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast] using h1
    have hdvd_q : (qk : ℤ) ∣ (q : ℤ) := hcop'.dvd_of_dvd_mul_right hdvd
    have hq_pos_z : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq1
    have hle := Int.le_of_dvd hq_pos_z hdvd_q
    omega
  have hnz : (q : ℤ) * pk - m * (qk : ℤ) ≠ 0 := fun h0 ↦
    hndiv ⟨m, by linarith⟩
  have h1_abs : (1 : ℝ) ≤ |(((q : ℤ) * pk - m * (qk : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hnz
  have hrat_lb : 1 / (qk : ℝ) ≤ |(q : ℝ) * (pk : ℝ) / (qk : ℝ) - (m : ℝ)| := by
    rw [show (q : ℝ) * (pk : ℝ) / (qk : ℝ) - (m : ℝ) =
        (((q : ℤ) * pk - m * (qk : ℤ) : ℤ) : ℝ) / (qk : ℝ) by
          push_cast; field_simp [hqk_pos.ne'],
      abs_div, abs_of_pos hqk_pos]
    exact div_le_div_of_nonneg_right h1_abs hqk_pos.le
  have herr_lt : |(q : ℝ) * α - (q : ℝ) * (pk : ℝ) / (qk : ℝ)| < 1 / (qk1 : ℝ) := by
    have herr_k : |(qk : ℝ) * α - (pk : ℝ)| < 1 / (qk1 : ℝ) :=
      (Dynamics.cfApproxDist_def α k) ▸ Dynamics.cfApproxDist_lt_one_div_convDen hα k
    have hmul : |(q : ℝ) * α - (q : ℝ) * (pk : ℝ) / (qk : ℝ)| =
        ((q : ℝ) / (qk : ℝ)) * |(qk : ℝ) * α - (pk : ℝ)| := by
      rw [show (q : ℝ) * α - (q : ℝ) * (pk : ℝ) / (qk : ℝ) =
          ((q : ℝ) / (qk : ℝ)) * ((qk : ℝ) * α - (pk : ℝ)) by field_simp [hqk_pos.ne'],
        abs_mul, abs_of_pos (div_pos hq_pos hqk_pos)]
    have hqqk : (q : ℝ) / (qk : ℝ) < 1 :=
      (div_lt_one hqk_pos).mpr (by exact_mod_cast hqk_lt)
    rw [hmul]
    calc ((q : ℝ) / (qk : ℝ)) * |(qk : ℝ) * α - (pk : ℝ)|
        < ((q : ℝ) / (qk : ℝ)) * (1 / (qk1 : ℝ)) :=
          mul_lt_mul_of_pos_left herr_k (div_pos hq_pos hqk_pos)
      _ < 1 * (1 / (qk1 : ℝ)) := mul_lt_mul_of_pos_right hqqk (one_div_pos.mpr hqk1_pos)
      _ = 1 / (qk1 : ℝ) := one_mul _
  have htri : |(q : ℝ) * (pk : ℝ) / (qk : ℝ) - (m : ℝ)| ≤
      |(q : ℝ) * α - (m : ℝ)| + |(q : ℝ) * α - (q : ℝ) * (pk : ℝ) / (qk : ℝ)| := by
    rw [show (q : ℝ) * (pk : ℝ) / (qk : ℝ) - (m : ℝ) =
        ((q : ℝ) * α - (m : ℝ)) - ((q : ℝ) * α - (q : ℝ) * (pk : ℝ) / (qk : ℝ)) by ring]
    exact abs_sub _ _
  have hmain : 1 / (qk : ℝ) - 1 / (qk1 : ℝ) < Real.distInt (((j₁ : ℝ) - (j₂ : ℝ)) * α) := by
    rw [hneg, hm]; linarith
  refine ⟨hmain, hmain.trans_le ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiff : (β + (i + (j₁ : ℝ) * (n : ℝ)) * α / (n : ℝ)) -
      (β + (i + (j₂ : ℝ) * (n : ℝ)) * α / (n : ℝ)) = ((j₁ : ℝ) - (j₂ : ℝ)) * α := by
    field_simp [hn_pos.ne']; ring
  exact hdiff ▸ distInt_le_abs_fract_sub _ _

end GapBound

section SmallAttractorConstruction

private lemma exists_large_index_and_partQuot {α : ℝ} (hα : Irrational α)
    (hunb : ∀ B : ℕ, ∃ k : ℕ, 1 ≤ k ∧ B < Dynamics.cfPartQuotNat α k) (M : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ M < Dynamics.cfPartQuotNat α (k + 1) ∧ max 8 M ≤ Dynamics.convDen α k := by
  let k₀ := 2 * (max 8 M)
  let B := max M (Finset.sup (Finset.range (k₀ + 2)) (fun j ↦ Dynamics.cfPartQuotNat α j))
  obtain ⟨m, _, hmB⟩ := hunb B
  have hm_ge : k₀ + 2 ≤ m := by
    by_contra hlt
    push Not at hlt
    have hle := Finset.le_sup (f := fun j ↦ Dynamics.cfPartQuotNat α j)
      (Finset.mem_range.mpr hlt)
    omega
  refine ⟨m - 1, by omega, ?_, ?_⟩
  · have hm_eq : m - 1 + 1 = m := by omega
    rw [hm_eq]; omega
  · have hk₀_pow : max 8 M ≤ Dynamics.convDen α k₀ := by
      have hgrow := Dynamics.two_pow_mul_convDen_le hα 0 (max 8 M)
      rw [Dynamics.convDen_zero, mul_one, zero_add] at hgrow
      exact (Nat.lt_two_pow_self.le).trans hgrow
    have hmono : ∀ a b : ℕ, a ≤ b → Dynamics.convDen α a ≤ Dynamics.convDen α b := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc]
        exact (ih (Nat.le_add_right a d)).trans (Dynamics.convDen_le_succ hα _)
    exact hk₀_pow.trans (hmono k₀ (m - 1) (by omega))

private lemma volume_circleInterval {c L : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (_hL0 : 0 < L)
    (hL1 : L < 1 / 4) :
    volume { z : ℝ | z ∈ Ioo (0 : ℝ) 1 ∧ ∃ m : ℤ, z + (m : ℝ) ∈ Ioo c (c + L) } =
      ENNReal.ofReal L := by
  by_cases hsum : c + L ≤ 1
  · have hJ : { z : ℝ | z ∈ Ioo (0 : ℝ) 1 ∧ ∃ m : ℤ, z + (m : ℝ) ∈ Ioo c (c + L) } =
        Ioo c (c + L) := by
      ext z; simp only [mem_ofPred_eq, mem_Ioo]
      refine ⟨fun ⟨⟨hz0, hz1⟩, m, hm1, hm2⟩ ↦ ?_, fun ⟨hz1, hz2⟩ ↦
        ⟨⟨hc0.trans_lt hz1, hz2.trans_le hsum⟩, 0, by simp [hz1, hz2]⟩⟩
      have hm0 : m = 0 := by
        have h1 : (-1 : ℝ) < (m : ℝ) := by linarith
        have h2 : (m : ℝ) < 1 := by linarith
        exact_mod_cast (by
          have : (-1 : ℤ) < m := by exact_mod_cast h1
          have : m < (1 : ℤ) := by exact_mod_cast h2
          omega : m = 0)
      subst hm0
      rw [Int.cast_zero, add_zero] at hm1 hm2
      exact ⟨hm1, hm2⟩
    rw [hJ, Real.volume_Ioo, add_sub_cancel_left]
  · push Not at hsum
    have hJ : { z : ℝ | z ∈ Ioo (0 : ℝ) 1 ∧ ∃ m : ℤ, z + (m : ℝ) ∈ Ioo c (c + L) } =
        Ioo c 1 ∪ Ioo 0 (c + L - 1) := by
      ext z; simp only [mem_ofPred_eq, mem_union, mem_Ioo]
      refine ⟨fun ⟨⟨hz0, hz1⟩, m, hm1, hm2⟩ ↦ ?_, ?_⟩
      · have hm_range : m = 0 ∨ m = 1 := by
          have h1 : (-1 : ℝ) < (m : ℝ) := by linarith
          have h2 : (m : ℝ) < 2 := by linarith
          exact_mod_cast (by
            have : (-1 : ℤ) < m := by exact_mod_cast h1
            have : m < (2 : ℤ) := by exact_mod_cast h2
            omega : m = 0 ∨ m = 1)
        rcases hm_range with rfl | rfl
        · rw [Int.cast_zero, add_zero] at hm1; exact Or.inl ⟨hm1, hz1⟩
        · push_cast at hm2; exact Or.inr ⟨hz0, by linarith⟩
      · rintro (⟨hzc, hz1⟩ | ⟨hz0, hz2⟩)
        · exact ⟨⟨hc0.trans_lt hzc, hz1⟩, 0, by simp [hzc, hz1.trans hsum]⟩
        · exact ⟨⟨hz0, by linarith⟩, 1, by push_cast; constructor <;> linarith⟩
    have hdisj : Disjoint (Ioo c 1) (Ioo 0 (c + L - 1)) := by
      rw [Set.disjoint_left]; intro z hz1 hz2; linarith [hz1.1, hz2.2]
    rw [hJ, measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring

private lemma pigeonhole_circle_slice {K M : ℕ} {c : ℕ → ℝ} {L : ℝ}
    (hc : ∀ ν, c ν ∈ Ico (0 : ℝ) 1) (hL0 : 0 < L) (hL1 : L < 1 / 4)
    (hKL : (M : ℝ) - 1 < (K : ℝ) * L) :
    ∃ z₀ ∈ Ioo (0 : ℝ) 1, ∃ T : Finset ℕ,
      T ⊆ Finset.Icc 1 K ∧ M ≤ T.card ∧
      ∀ ν ∈ T, ∃ m : ℤ, z₀ + (m : ℝ) ∈ Ioo (c ν) (c ν + L) := by
  classical
  let S := Finset.Icc 1 K
  let J (ν : ℕ) : Set ℝ :=
    { z : ℝ | z ∈ Ioo (0 : ℝ) 1 ∧ ∃ m : ℤ, z + (m : ℝ) ∈ Ioo (c ν) (c ν + L) }
  have hJ_meas (ν : ℕ) : MeasurableSet (J ν) := by
    have hopen : IsOpen (J ν) := by
      rw [show J ν = Ioo (0 : ℝ) 1 ∩ ⋃ m : ℤ, (fun z : ℝ ↦ z + (m : ℝ)) ⁻¹' Ioo (c ν) (c ν + L)
        from by
          ext z; simp only [J, mem_ofPred_eq, mem_inter_iff, mem_Ioo, mem_iUnion, mem_preimage]]
      exact isOpen_Ioo.inter (isOpen_iUnion fun m ↦
        isOpen_Ioo.preimage (continuous_id.add continuous_const))
    exact hopen.measurableSet
  have hJ_sub (ν : ℕ) : J ν ⊆ Ioo 0 1 := fun _ hz ↦ hz.1
  have hJ_vol (ν : ℕ) : volume (J ν) = ENNReal.ofReal L :=
    volume_circleInterval (hc ν).1 (hc ν).2 hL0 hL1
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hμ_univ : μ univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  have : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.one_lt_top⟩
  let g (ν : ℕ) (z : ℝ) : ℝ := (J ν).indicator (fun _ ↦ (1 : ℝ)) z
  have hg_int (ν : ℕ) : Integrable (g ν) μ := (integrable_const (1 : ℝ)).indicator (hJ_meas ν)
  have hint_g (ν : ℕ) : ∫ z, g ν z ∂μ = L := by
    rw [integral_indicator (hJ_meas ν), setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def, Measure.restrict_apply (hJ_meas ν), inter_eq_left.mpr (hJ_sub ν),
      hJ_vol ν, ENNReal.toReal_ofReal hL0.le]
  have hsum_int : Integrable (fun z ↦ ∑ ν ∈ S, g ν z) μ ∧
      ∫ z, (∑ ν ∈ S, g ν z) ∂μ = ∑ ν ∈ S, ∫ z, g ν z ∂μ := by
    refine Finset.induction_on S ⟨by simp, by simp⟩ ?_
    intro a s ha ⟨ih_int, ih_eq⟩
    simp_rw [Finset.sum_insert ha]
    exact ⟨(hg_int a).add ih_int, (integral_add (hg_int a) ih_int).trans (by rw [ih_eq])⟩
  have hsum_eq : ∫ z, (∑ ν ∈ S, g ν z) ∂μ = (K : ℝ) * L := by
    rw [hsum_int.2]
    simp only [hint_g, Finset.sum_const, S, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  by_contra hno
  have hno' : ∀ z ∈ Ioo (0 : ℝ) 1,
      (S.filter (fun ν ↦ ∃ m : ℤ, z + (m : ℝ) ∈ Ioo (c ν) (c ν + L))).card < M := by
    intro z hz
    by_contra! hM
    exact hno ⟨z, hz, S.filter (fun ν ↦ ∃ m : ℤ, z + (m : ℝ) ∈ Ioo (c ν) (c ν + L)),
      Finset.filter_subset _ _, hM, fun ν hν ↦ (Finset.mem_filter.mp hν).2⟩
  have hle_ae : ∀ᵐ z ∂μ, ∑ ν ∈ S, g ν z ≤ (M : ℝ) - 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    have hfilt : (S.filter (fun ν ↦ ∃ m : ℤ, z + (m : ℝ) ∈ Ioo (c ν) (c ν + L))).card ≤ M - 1 :=
      Nat.le_pred_of_lt (hno' z hz)
    have hcard_eq : ∑ ν ∈ S, g ν z =
        ((S.filter (fun ν ↦ ∃ m : ℤ, z + (m : ℝ) ∈ Ioo (c ν) (c ν + L))).card : ℝ) := by
      simp only [g, Set.indicator_apply, J, mem_ofPred_eq, hz, true_and, Finset.sum_boole]
    rw [hcard_eq]
    have hle_r : ((S.filter (fun ν ↦ ∃ m : ℤ, z + (m : ℝ) ∈ Ioo (c ν) (c ν + L))).card : ℝ) ≤
        ((M - 1 : ℕ) : ℝ) := by exact_mod_cast hfilt
    rcases M with _ | m
    · exact False.elim (Nat.not_lt_zero _ (hno' z hz))
    · rw [Nat.add_sub_cancel] at hle_r; push_cast at hle_r ⊢; linarith
  have hmono := integral_mono_ae hsum_int.1 (integrable_const ((M : ℝ) - 1)) hle_ae
  rw [hsum_eq, integral_const, smul_eq_mul, Measure.real_def, hμ_univ, ENNReal.toReal_one,
    one_mul] at hmono
  linarith

private lemma pigeonhole_interval_pair {T : Finset ℕ} {a : ℕ → ℝ} {lo L : ℝ} {M : ℕ}
    (hM : 2 ≤ M) (hT : M ≤ T.card) (hL : 0 < L) (ha : ∀ ν ∈ T, a ν ∈ Ioo lo (lo + L)) :
    ∃ ν₁ ∈ T, ∃ ν₂ ∈ T, ν₁ < ν₂ ∧ |a ν₂ - a ν₁| < L / ((M - 1 : ℕ) : ℝ) := by
  have hm1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
  let w : ℝ := L / ((M - 1 : ℕ) : ℝ)
  let bucket (ν : ℕ) : ℕ := min (M - 2) ⌊(a ν - lo) / w⌋.toNat
  have hbucket_mem : ∀ ν ∈ T, bucket ν ∈ Finset.range (M - 1) := fun ν _ ↦
    Finset.mem_range.mpr (by dsimp only [bucket]; omega)
  have hcard : (Finset.range (M - 1)).card < T.card := by
    rw [Finset.card_range]; omega
  obtain ⟨ν₁, hν₁, ν₂, hν₂, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hbucket_mem
  have hsame : |a ν₂ - a ν₁| < w := by
    have hfl_eq (ν : ℕ) (hν : ν ∈ T) :
        ((bucket ν : ℕ) : ℝ) ≤ (a ν - lo) / w ∧ (a ν - lo) / w < ((bucket ν : ℕ) : ℝ) + 1 := by
      have hdiv0 : 0 < (a ν - lo) / w := div_pos (sub_pos.mpr (ha ν hν).1) (div_pos hL hm1_pos)
      have hdiv_lt : (a ν - lo) / w < ((M - 1 : ℕ) : ℝ) := by
        rw [div_lt_iff₀ (div_pos hL hm1_pos)]
        have : ((M - 1 : ℕ) : ℝ) * w = L := mul_div_cancel₀ L hm1_pos.ne'
        linarith [(ha ν hν).2]
      have htoNat_lt : ⌊(a ν - lo) / w⌋.toNat < M - 1 := by
        have h1 : 0 ≤ ⌊(a ν - lo) / w⌋ := Int.floor_nonneg.mpr hdiv0.le
        have h2 : ⌊(a ν - lo) / w⌋ < ((M - 1 : ℕ) : ℤ) := by
          exact_mod_cast (Int.floor_le _).trans_lt hdiv_lt
        omega
      have hbuck_eq : bucket ν = ⌊(a ν - lo) / w⌋.toNat := by
        dsimp only [bucket]; omega
      rw [hbuck_eq, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hdiv0.le)]
      exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
    have h1 := hfl_eq ν₁ hν₁
    have h2 := hfl_eq ν₂ hν₂
    rw [heq] at h1
    have hsub_abs : |(a ν₂ - lo) / w - (a ν₁ - lo) / w| < 1 :=
      abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    rw [show (a ν₂ - lo) / w - (a ν₁ - lo) / w = (a ν₂ - a ν₁) / w by ring,
      abs_div, abs_of_pos (div_pos hL hm1_pos), div_lt_one (div_pos hL hm1_pos)] at hsub_abs
    exact hsub_abs
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨ν₁, hν₁, ν₂, hν₂, hlt, hsame⟩
  · exact ⟨ν₂, hν₂, ν₁, hν₁, hgt, by rwa [abs_sub_comm]⟩

private lemma measurePreserving_shear_add (x₀ α : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (x₀ + p.1, p.2 + α * p.1)) volume volume := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun p ↦ (x₀ + p.1, p.2 + α * p.1)
      invFun := fun q ↦ (q.1 - x₀, q.2 - α * (q.1 - x₀))
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> dsimp <;> ring
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> dsimp <;> ring
      measurable_toFun :=
        (measurable_const.add measurable_fst).prodMk
          (measurable_snd.add (measurable_const.mul measurable_fst))
      measurable_invFun :=
        (measurable_fst.sub measurable_const).prodMk
          (measurable_snd.sub (measurable_const.mul (measurable_fst.sub measurable_const))) }
  refine ⟨e.measurable, ?_⟩
  ext s hs
  change (Measure.map e volume) s = volume s
  rw [Measure.map_apply e.measurable hs, Measure.volume_eq_prod,
    Measure.prod_apply (e.measurable hs)]
  have hslice (x : ℝ) :
      (volume : Measure ℝ) (Prod.mk x ⁻¹' (e ⁻¹' s)) =
        (volume : Measure ℝ) (Prod.mk (x₀ + x) ⁻¹' s) := by
    rw [show Prod.mk x ⁻¹' (e ⁻¹' s) = (· + α * x) ⁻¹' (Prod.mk (x₀ + x) ⁻¹' s) from rfl,
      measure_preimage_add_right]
  simp_rw [hslice]
  have hpre : (fun x ↦ (volume : Measure ℝ) (Prod.mk (x₀ + x) ⁻¹' s)) =
      fun x ↦ (volume : Measure ℝ) (Prod.mk (x + x₀) ⁻¹' s) := by
    ext x; rw [add_comm]
  have hm : Measurable (fun x : ℝ ↦ x + x₀) := measurable_id.add_const x₀
  rw [hpre, ← lintegral_map (f := fun u ↦ (volume : Measure ℝ) (Prod.mk u ⁻¹' s))
      (measurable_measure_prodMk_left hs) hm,
    MeasureTheory.map_add_right_eq_self, ← Measure.prod_apply hs]

private lemma fract2_image_volume {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hinj : InjOn (fun p : ℝ × ℝ ↦ (Int.fract p.1, Int.fract p.2)) S) :
    volume ((fun p : ℝ × ℝ ↦ (Int.fract p.1, Int.fract p.2)) '' S) = volume S := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (Int.fract p.1, Int.fract p.2)
  let cell (m : ℤ × ℤ) : Set (ℝ × ℝ) :=
    Ico (m.1 : ℝ) ((m.1 : ℝ) + 1) ×ˢ Ico (m.2 : ℝ) ((m.2 : ℝ) + 1)
  have hcell_meas (m : ℤ × ℤ) : MeasurableSet (cell m) := measurableSet_Ico.prod measurableSet_Ico
  have hcell_cover : (⋃ m : ℤ × ℤ, S ∩ cell m) = S := by
    ext ⟨u, v⟩
    simp only [mem_iUnion, mem_inter_iff, mem_prod, mem_Ico, cell]
    refine ⟨fun ⟨_, hS, _⟩ ↦ hS, fun hS ↦ ⟨(⌊u⌋, ⌊v⌋), hS,
      ⟨Int.floor_le u, Int.lt_floor_add_one u⟩, ⟨Int.floor_le v, Int.lt_floor_add_one v⟩⟩⟩
  have hcell_disj : Pairwise (Function.onFun Disjoint fun m : ℤ × ℤ ↦ S ∩ cell m) :=
    fun m₁ m₂ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]
      rintro ⟨u, v⟩ ⟨_, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩ ⟨_, ⟨hu3, hu4⟩, ⟨hv3, hv4⟩⟩
      have hm1 : m₁.1 = m₂.1 := by
        exact_mod_cast (by
          have : m₁.1 < m₂.1 + 1 := by exact_mod_cast (by linarith : (m₁.1 : ℝ) < (m₂.1 : ℝ) + 1)
          have : m₂.1 < m₁.1 + 1 := by exact_mod_cast (by linarith : (m₂.1 : ℝ) < (m₁.1 : ℝ) + 1)
          omega : m₁.1 = m₂.1)
      have hm2 : m₁.2 = m₂.2 := by
        exact_mod_cast (by
          have : m₁.2 < m₂.2 + 1 := by exact_mod_cast (by linarith : (m₁.2 : ℝ) < (m₂.2 : ℝ) + 1)
          have : m₂.2 < m₁.2 + 1 := by exact_mod_cast (by linarith : (m₂.2 : ℝ) < (m₁.2 : ℝ) + 1)
          omega : m₁.2 = m₂.2)
      exact hne (Prod.ext hm1 hm2)
  have hf_piece (m : ℤ × ℤ) :
      f '' (S ∩ cell m) =
        (fun q : ℝ × ℝ ↦ (q.1 + (m.1 : ℝ), q.2 + (m.2 : ℝ))) ⁻¹' (S ∩ cell m) := by
    ext ⟨x, y⟩
    simp only [mem_image, mem_inter_iff, mem_preimage, mem_prod, mem_Ico, cell, f]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u, v⟩, ⟨huS, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hxy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      have hfu : ⌊u⌋ = m.1 := Int.floor_eq_iff.mpr ⟨hu1, hu2⟩
      have hfv : ⌊v⌋ = m.2 := Int.floor_eq_iff.mpr ⟨hv1, hv2⟩
      have hu_eq : Int.fract u + (m.1 : ℝ) = u := by rw [Int.fract, hfu]; ring
      have hv_eq : Int.fract v + (m.2 : ℝ) = v := by rw [Int.fract, hfv]; ring
      rw [hu_eq, hv_eq]
      exact ⟨huS, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    · rintro ⟨hS_add, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      refine ⟨(x + (m.1 : ℝ), y + (m.2 : ℝ)), ⟨hS_add, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, ?_⟩
      rw [Int.fract_add_intCast, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩,
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  have hf_meas (m : ℤ × ℤ) : MeasurableSet (f '' (S ∩ cell m)) := by
    rw [hf_piece m]
    exact (hS.inter (hcell_meas m)).preimage
      ((measurable_fst.add measurable_const).prodMk (measurable_snd.add measurable_const))
  have hf_vol (m : ℤ × ℤ) : volume (f '' (S ∩ cell m)) = volume (S ∩ cell m) := by
    rw [hf_piece m]
    let g : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1 + (m.1 : ℝ), q.2 + (m.2 : ℝ))
    have hmp : MeasurePreserving g volume volume := by
      have hg : g = Prod.map (· + (m.1 : ℝ)) (· + (m.2 : ℝ)) := rfl
      rw [hg, Measure.volume_eq_prod]
      exact (measurePreserving_add_right volume (m.1 : ℝ)).prod
        (measurePreserving_add_right volume (m.2 : ℝ))
    exact hmp.measure_preimage (hS.inter (hcell_meas m)).nullMeasurableSet
  have hf_disj : Pairwise (Function.onFun Disjoint fun m : ℤ × ℤ ↦ f '' (S ∩ cell m)) :=
    fun m₁ m₂ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]
      rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hfx⟩
      have hx_eq : x₁ = x₂ := hinj hx₁.1 hx₂.1 hfx.symm
      exact Set.disjoint_left.mp (hcell_disj hne) hx₁ (hx_eq ▸ hx₂)
  calc volume (f '' S)
      = volume (⋃ m : ℤ × ℤ, f '' (S ∩ cell m)) := by
        rw [← Set.image_iUnion, hcell_cover]
    _ = ∑' m : ℤ × ℤ, volume (f '' (S ∩ cell m)) := measure_iUnion hf_disj hf_meas
    _ = ∑' m : ℤ × ℤ, volume (S ∩ cell m) := by simp_rw [hf_vol]
    _ = volume (⋃ m : ℤ × ℤ, S ∩ cell m) :=
        (measure_iUnion hcell_disj (fun m ↦ hS.inter (hcell_meas m))).symm
    _ = volume S := by rw [hcell_cover]

/-- **Main Small-Attractor Rational-Barrier Construction**: for any `α > 0` irrational with
unbounded partial quotients and any integer `M ≥ 10`, there exist `1 ≤ d < M²`, an open interval
`B = Ioo a b ⊆ Ioo (1 / 4) (3 / 4)`, and a Euclidean open wandering subset `W ⊆ (0, 1)²` for the
unit torus barrier system `U` with `U.barrierX = d / M²` and `U.barrierSet = Ioo a b`, such that
`volume W > ENNReal.ofReal (1 - 4 / (M : ℝ))`. -/
theorem exists_smallAttractor_rationalBarrier {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (hunb : ∀ B : ℕ, ∃ k : ℕ, 1 ≤ k ∧ B < Dynamics.cfPartQuotNat α k)
    {M : ℕ} (hM : 10 ≤ M) :
    ∃ (d : ℕ) (hd1 : 1 ≤ d) (hdn : d < M ^ 2) (a b : ℝ)
      (ha : 0 < a) (hab : a < b) (hb : b < 1)
      (hB : IsFiniteIntervalUnion (Ioo a b)) (W : Set (ℝ × ℝ)),
      IsOpen W ∧ W ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧
      (∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ < t →
        let U : UnitTorusBarrierSystem :=
          ⟨(d : ℝ) / ((M ^ 2 : ℕ) : ℝ),
            div_pos (by exact_mod_cast hd1) (by positivity),
            (div_lt_one (by positivity)).mpr (by exact_mod_cast hdn), Ioo a b, hB⟩
        Disjoint W (U.flow α t '' W)) ∧
      1 - 4 / (M : ℝ) < (volume W).toReal := by
  classical
  obtain ⟨k, hk1, hpart, hq_ge⟩ := exists_large_index_and_partQuot hα hunb M
  let q := Dynamics.convDen α k
  let q' := Dynamics.convDen α (k + 1)
  let n : ℕ := M ^ 2
  have hn1 : 1 ≤ n := by dsimp only [n]; exact Nat.one_le_pow 2 M (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Dynamics.one_le_convDen hα k
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast Dynamics.one_le_convDen hα (k + 1)
  have hq_ge_8 : 8 ≤ q := le_trans (le_max_left 8 M) hq_ge
  have hq_ge_M : M ≤ q := le_trans (le_max_right 8 M) hq_ge
  have hq'_gt : M * q < q' := by
    have hrec := Dynamics.convDen_succ_eq α k
    have hpred := Dynamics.one_le_convDen hα (k - 1)
    have hpred_eq : Dynamics.convDenPred α k = Dynamics.convDen α (k - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      rfl
    have hmul : (M + 1) * q ≤ Dynamics.cfPartQuotNat α (k + 1) * q :=
      Nat.mul_le_mul_right q hpart
    calc M * q < (M + 1) * q := by nlinarith [Dynamics.one_le_convDen hα k]
      _ ≤ Dynamics.cfPartQuotNat α (k + 1) * q := hmul
      _ < q' := by dsimp only [q, q'] at hrec ⊢; omega
  let L : ℝ := 1 / (q : ℝ) - 1 / (q' : ℝ)
  have hL_gt : (1 - 1 / (M : ℝ)) / (q : ℝ) < L := by
    have h1 : (M : ℝ) * (q : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_gt
    have h2 : 1 / (q' : ℝ) < 1 / ((M : ℝ) * (q : ℝ)) :=
      one_div_lt_one_div_of_lt (mul_pos hM_pos hq_pos) h1
    have h3 : 1 / (q : ℝ) - 1 / ((M : ℝ) * (q : ℝ)) = (1 - 1 / (M : ℝ)) / (q : ℝ) := by
      field_simp [hq_pos.ne', hM_pos.ne']
    linarith
  have hL_pos : 0 < L := lt_trans (div_pos (sub_pos.mpr ((div_lt_one hM_pos).mpr
    (by exact_mod_cast (by omega : 1 < M)))) hq_pos) hL_gt
  have hL_lt_q : L < 1 / (q : ℝ) := sub_lt_self _ (one_div_pos.mpr hq'_pos)
  have hL_lt_quarter : L < 1 / 4 := hL_lt_q.trans_le (by
    rw [one_div_le_one_div hq_pos (by norm_num : (0 : ℝ) < 4)]
    exact_mod_cast (by omega : 4 ≤ q))
  let K : ℕ := M * q
  have hKL_gt : (M : ℝ) - 1 < (K : ℝ) * L := by
    have hq'r : (K : ℝ) < (q' : ℝ) := by exact_mod_cast hq'_gt
    have hdiv : (K : ℝ) / (q' : ℝ) < 1 := (div_lt_one hq'_pos).mpr hq'r
    have hKL_eq : (K : ℝ) * L = (M : ℝ) - (K : ℝ) / (q' : ℝ) := by
      dsimp only [K, L]; push_cast; field_simp [hq_pos.ne']
    linarith
  let c₀ (ν : ℕ) : ℝ := Int.fract ((ν : ℝ) * α / (n : ℝ))
  obtain ⟨z₀, hz₀_ioo, T, hT_sub, hz₀_cnt, hT_mem⟩ := pigeonhole_circle_slice
    (c := c₀) (fun _ ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) hL_pos hL_lt_quarter hKL_gt
  let β : ℝ := 1 / 2 - z₀
  let a_seq (ν : ℕ) : ℝ := Int.fract (β + (ν : ℝ) * α / (n : ℝ))
  have ha_mem : ∀ ν ∈ T, a_seq ν ∈ Ioo (1 / 2 - L) (1 / 2) := fun ν hν ↦ by
    obtain ⟨m, hm1, hm2⟩ := hT_mem ν hν
    have hshift : β + c₀ ν - (m : ℝ) ∈ Ioo (1 / 2 - L) (1 / 2) := by
      dsimp only [β]; constructor <;> linarith
    have hIco : β + c₀ ν - (m : ℝ) ∈ Ico (0 : ℝ) 1 :=
      ⟨by linarith [hshift.1, hL_lt_quarter], by linarith [hshift.2]⟩
    have heq : β + (ν : ℝ) * α / (n : ℝ) =
        (β + c₀ ν - (m : ℝ)) + ((⌊(ν : ℝ) * α / (n : ℝ)⌋ + m : ℤ) : ℝ) := by
      dsimp only [c₀]; rw [Int.fract]; push_cast; ring
    have ha_eq : a_seq ν = β + c₀ ν - (m : ℝ) := by
      dsimp only [a_seq]
      rw [heq, Int.fract_add_intCast, Int.fract_eq_self.mpr hIco]
    rwa [ha_eq]
  obtain ⟨ν₁, hν₁T, ν₂, hν₂T, hν12, hgap⟩ :=
    pigeonhole_interval_pair (by omega : 2 ≤ M) hz₀_cnt hL_pos (lo := 1 / 2 - L)
      (fun ν hν ↦ by rw [sub_add_cancel]; exact ha_mem ν hν)
  have hν₁_mem := Finset.mem_Icc.mp (hT_sub hν₁T)
  have hν₂_mem := Finset.mem_Icc.mp (hT_sub hν₂T)
  have hK_lt_nq : K < n * q := by
    dsimp only [K, n]
    have hM_lt : M < M ^ 2 := by nlinarith
    exact Nat.mul_lt_mul_of_pos_right hM_lt (Dynamics.one_le_convDen hα k)
  have hmod_ne : ν₁ % n ≠ ν₂ % n := by
    intro hmod
    let i := ν₁ % n
    let j₁ := ν₁ / n
    let j₂ := ν₂ / n
    have hν₁_eq : (ν₁ : ℝ) = (i : ℝ) + (j₁ : ℝ) * (n : ℝ) := by
      have h := Nat.mod_add_div ν₁ n
      dsimp only [i, j₁]
      rw [mul_comm n (ν₁ / n)] at h
      exact_mod_cast h.symm
    have hν₂_eq : (ν₂ : ℝ) = (i : ℝ) + (j₂ : ℝ) * (n : ℝ) := by
      have h := Nat.mod_add_div ν₂ n
      dsimp only [i, j₂]
      rw [← hmod, mul_comm n (ν₂ / n)] at h
      exact_mod_cast h.symm
    have hj12 : j₁ < j₂ := by
      have h1 : ν₁ % n + n * j₁ = ν₁ := Nat.mod_add_div ν₁ n
      have h2 : ν₁ % n + n * j₂ = ν₂ := hmod.symm ▸ Nat.mod_add_div ν₂ n
      exact Nat.lt_of_mul_lt_mul_left (by omega : n * j₁ < n * j₂)
    have hj2_lt : j₂ < q := by
      dsimp only [j₂]
      exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < n)).mpr
        (hν₂_mem.2.trans_lt (mul_comm n q ▸ hK_lt_nq))
    have hlb := (eq3_2_gap_bound hα k hn1 hj12 hj2_lt β (i : ℝ)).2
    have h1 := ha_mem ν₁ hν₁T
    have h2 := ha_mem ν₂ hν₂T
    have habs_lt : |a_seq ν₁ - a_seq ν₂| < L := abs_sub_lt_iff.mpr ⟨by linarith [h1.2, h2.1],
      by linarith [h1.1, h2.2]⟩
    dsimp only [a_seq] at habs_lt
    rw [hν₁_eq, hν₂_eq] at habs_lt
    linarith
  let d : ℕ := (ν₂ - ν₁) % n
  have hd1 : 1 ≤ d := by
    dsimp only [d]
    refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun hd0 ↦ ?_)
    have hdvd : n ∣ (ν₂ - ν₁) := Nat.dvd_of_mod_eq_zero hd0
    obtain ⟨m, hm⟩ := hdvd
    have heq : ν₂ = ν₁ + n * m := by omega
    have hmod_eq : ν₂ % n = ν₁ % n := by rw [heq, Nat.add_mul_mod_self_left]
    exact hmod_ne hmod_eq.symm
  have hdn : d < M ^ 2 := Nat.mod_lt _ (by positivity)
  let a : ℝ := max (a_seq ν₁) (a_seq ν₂)
  let b : ℝ := min (a_seq ν₁) (a_seq ν₂) + L
  have ha_mem₁ := ha_mem ν₁ hν₁T
  have ha_mem₂ := ha_mem ν₂ hν₂T
  have ha_gt : 1 / 4 < a := by
    have : 1 / 4 < 1 / 2 - L := by linarith
    exact this.trans (lt_max_of_lt_left ha_mem₁.1)
  have hb_lt : b < 3 / 4 := by
    have : min (a_seq ν₁) (a_seq ν₂) < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) ha_mem₁.2
    linarith
  have ha_pos : 0 < a := by linarith
  have hb_lt1 : b < 1 := by linarith
  have hba_gt : (1 - 2 / (M : ℝ)) / (q : ℝ) < b - a := by
    have hdiff_eq : b - a = L - |a_seq ν₂ - a_seq ν₁| := by
      dsimp only [a, b]
      rcases le_total (a_seq ν₁) (a_seq ν₂) with hle | hle
      · rw [max_eq_right hle, min_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
      · rw [max_eq_left hle, min_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    have hL_sub : L * (1 - 1 / ((M - 1 : ℕ) : ℝ)) < L - |a_seq ν₂ - a_seq ν₁| := by
      have : L - L / ((M - 1 : ℕ) : ℝ) = L * (1 - 1 / ((M - 1 : ℕ) : ℝ)) := by ring
      linarith
    have hm1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
    have hm1_gt : (0 : ℝ) < 1 - 1 / ((M - 1 : ℕ) : ℝ) := by
      rw [sub_pos, div_lt_one hm1_pos]; exact_mod_cast (by omega : 1 < M - 1)
    have hprod : ((1 - 1 / (M : ℝ)) / (q : ℝ)) * (1 - 1 / ((M - 1 : ℕ) : ℝ)) =
        (1 - 2 / (M : ℝ)) / (q : ℝ) := by
      have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      rw [hcast]
      field_simp [hq_pos.ne', hM_pos.ne', show (M : ℝ) - 1 ≠ 0 by linarith]
      ring
    rw [hdiff_eq]
    exact hprod ▸ (mul_lt_mul_of_pos_right hL_gt hm1_gt).trans hL_sub
  have hab : a < b := by
    have : 0 < (1 - 2 / (M : ℝ)) / (q : ℝ) := div_pos (by
      rw [sub_pos, div_lt_one hM_pos]; exact_mod_cast (by omega : 2 < M)) hq_pos
    linarith
  let B : Set ℝ := Ioo a b
  have hB : IsFiniteIntervalUnion B :=
    (isFiniteIntervalUnion_def B).mpr ⟨1, fun _ ↦ B, fun _ ↦ ⟨ordConnected_Ioo,
      fun _ hz ↦ ⟨ha_pos.le.trans hz.1.le, hz.2.trans hb_lt1⟩⟩, (iUnion_const B).symm⟩
  let x_B : ℝ := (d : ℝ) / (n : ℝ)
  let U : UnitTorusBarrierSystem :=
    ⟨x_B, div_pos (by exact_mod_cast hd1) hn_pos,
      (div_lt_one hn_pos).mpr (by exact_mod_cast hdn), B, hB⟩
  let S_max : ℝ := (q : ℝ) - (ν₂ : ℝ) / (n : ℝ)
  have hS_max_lb : (q : ℝ) * (1 - 1 / (M : ℝ)) ≤ S_max := by
    have hν₂_le : (ν₂ : ℝ) ≤ (M : ℝ) * (q : ℝ) := by exact_mod_cast hν₂_mem.2
    have hn_eq : (n : ℝ) = (M : ℝ) * (M : ℝ) := by dsimp only [n]; push_cast; ring
    have hdiv_le : (ν₂ : ℝ) / (n : ℝ) ≤ (q : ℝ) / (M : ℝ) := by
      rw [hn_eq, div_le_div_iff₀ (mul_pos hM_pos hM_pos) hM_pos]
      nlinarith
    have hEq : (q : ℝ) * (1 - 1 / (M : ℝ)) = (q : ℝ) - (q : ℝ) / (M : ℝ) := by ring
    dsimp only [S_max]; linarith
  have hS_max_pos : 0 < S_max := by
    have : 0 < (q : ℝ) * (1 - 1 / (M : ℝ)) :=
      mul_pos hq_pos
        (sub_pos.mpr ((div_lt_one hM_pos).mpr (by exact_mod_cast (by omega : 1 < M))))
    linarith
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (Int.fract (x_B + p.1), Int.fract (p.2 + α * p.1))
  let W : Set (ℝ × ℝ) := (Φ '' (Ioo 0 S_max ×ˢ B)) ∩ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
  have hW_sub : W ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := inter_subset_right
  let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun p ↦ (x_B + p.1, p.2 + α * p.1)
      invFun := fun r ↦ (r.1 - x_B, r.2 - α * (r.1 - x_B))
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> dsimp <;> ring
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> dsimp <;> ring
      continuous_toFun :=
        (continuous_const.add continuous_fst).prodMk
          (continuous_snd.add (continuous_const.mul continuous_fst))
      continuous_invFun :=
        (continuous_fst.sub continuous_const).prodMk
          (continuous_snd.sub (continuous_const.mul (continuous_fst.sub continuous_const))) }
  let U₀ : Set (ℝ × ℝ) := e '' (Ioo 0 S_max ×ˢ B)
  have hU₀_open : IsOpen U₀ :=
    (e.isOpen_image).mpr (isOpen_Ioo.prod isOpen_Ioo)
  have hW_open : IsOpen W := by
    have hW_eq : W = (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ∩
        ⋃ (mx : ℤ) (my : ℤ), (fun p : ℝ × ℝ ↦ (p.1 + (mx : ℝ), p.2 + (my : ℝ))) ⁻¹' U₀ := by
      ext ⟨x, y⟩
      simp only [W, mem_inter_iff, mem_iUnion, mem_preimage, U₀, mem_image, mem_prod, mem_Ioo, Φ]
      refine ⟨fun ⟨⟨⟨s, w'⟩, hsw, hΦ⟩, hx, hy⟩ ↦ ?_,
        fun ⟨⟨hx, hy⟩, mx, my, ⟨s, w'⟩, hsw, heq⟩ ↦ ?_⟩
      · refine ⟨⟨hx, hy⟩, ⌊x_B + s⌋, ⌊w' + α * s⌋, (s, w'), hsw, ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hΦ
        exact Prod.ext
          (by change x_B + s = Int.fract (x_B + s) + (⌊x_B + s⌋ : ℝ); rw [Int.fract]; ring)
          (by change w' + α * s = Int.fract (w' + α * s) + (⌊w' + α * s⌋ : ℝ);
              rw [Int.fract]; ring)
      · refine ⟨⟨(s, w'), hsw, ?_⟩, ⟨hx, hy⟩⟩
        have h1 : x_B + s = x + (mx : ℝ) := congrArg Prod.fst heq
        have h2 : w' + α * s = y + (my : ℝ) := congrArg Prod.snd heq
        dsimp only
        rw [h1, h2, Int.fract_add_intCast, Int.fract_add_intCast,
          Int.fract_eq_self.mpr ⟨hx.1.le, hx.2⟩, Int.fract_eq_self.mpr ⟨hy.1.le, hy.2⟩]
    rw [hW_eq]
    exact (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_iUnion fun mx ↦ isOpen_iUnion fun my ↦
      hU₀_open.preimage ((continuous_fst.add continuous_const).prodMk
        (continuous_snd.add continuous_const)))
  have hB_sub_I₁ : B ⊆ Ioo (a_seq ν₁) (a_seq ν₁ + L) := fun y hy ↦
    ⟨lt_of_le_of_lt (le_max_left _ _) hy.1,
      by dsimp only [B, b] at hy; linarith [hy.2, min_le_left (a_seq ν₁) (a_seq ν₂)]⟩
  have hB_sub_I₂ : B ⊆ Ioo (a_seq ν₂) (a_seq ν₂ + L) := fun y hy ↦
    ⟨lt_of_le_of_lt (le_max_right _ _) hy.1,
      by dsimp only [B, b] at hy; linarith [hy.2, min_le_right (a_seq ν₁) (a_seq ν₂)]⟩
  have hnoA : ∀ w' ∈ B, ∀ s : ℝ, 0 < s → s < S_max → Int.fract (x_B + s) = 0 →
      Int.fract (w' + α * s) ∉ B := by
    intro w' hw' s hs0 hs_max hx0 hmemB
    obtain ⟨m_z, hm_eq⟩ := Int.fract_eq_zero_iff.mp hx0
    have hm_pos : 0 < m_z := by
      have hxb_lt : x_B < 1 := U.barrierX_lt_one
      have hxb_pos : 0 < x_B := U.barrierX_pos
      have : (0 : ℝ) < (m_z : ℝ) := by linarith only [hm_eq, hxb_lt, hxb_pos, hs0]
      exact_mod_cast this
    let m : ℕ := m_z.toNat
    have hm1 : 1 ≤ m := by omega
    have hm_cast : (m : ℝ) = (m_z : ℝ) := by exact_mod_cast (by omega : (m : ℤ) = m_z)
    have hs_eq : s = (m : ℝ) - (d : ℝ) / (n : ℝ) := by
      dsimp only [x_B] at hm_eq; linarith only [hm_eq, hm_cast]
    let q_diff : ℕ := (ν₂ - ν₁) / n
    have hq_diff_eq : ν₂ - ν₁ = q_diff * n + d := by
      have h := Nat.div_add_mod (ν₂ - ν₁) n
      dsimp only [q_diff, d]
      rw [mul_comm n ((ν₂ - ν₁) / n)] at h
      exact h.symm
    let i₁ : ℕ := ν₁ % n
    let j₁ : ℕ := ν₁ / n
    have hν₁_eq : ν₁ = i₁ + j₁ * n := by
      have h := Nat.mod_add_div ν₁ n
      dsimp only [i₁, j₁]
      rw [mul_comm n (ν₁ / n)] at h
      exact h.symm
    let j' : ℕ := j₁ + q_diff + m
    have hj1_lt : j₁ < j' := by
      dsimp only [j']
      rw [Nat.add_assoc]
      exact Nat.lt_add_of_pos_right (Nat.add_pos_right _ hm1)
    have hs_sum : (ν₂ : ℝ) / (n : ℝ) + s = (i₁ : ℝ) / (n : ℝ) + (j' : ℝ) := by
      have hν₂_r : (ν₂ : ℝ) = (ν₁ : ℝ) + (q_diff : ℝ) * (n : ℝ) + (d : ℝ) := by
        exact_mod_cast (by omega : ν₂ = ν₁ + q_diff * n + d)
      have hν₁_r : (ν₁ : ℝ) = (i₁ : ℝ) + (j₁ : ℝ) * (n : ℝ) := by exact_mod_cast hν₁_eq
      rw [hs_eq, hν₂_r, hν₁_r]
      dsimp only [j']; push_cast
      field_simp [hn_pos.ne']
      ring
    have hj'_lt : j' < q := by
      have hlt_q : (ν₂ : ℝ) / (n : ℝ) + s < (q : ℝ) := by
        dsimp only [S_max] at hs_max; linarith only [hs_max]
      rw [hs_sum] at hlt_q
      have hi1 : (0 : ℝ) ≤ (i₁ : ℝ) / (n : ℝ) := by positivity
      have h1 : (j' : ℝ) < (q : ℝ) := by linarith only [hlt_q, hi1]
      exact_mod_cast h1
    have hgap_bd := (eq3_2_gap_bound hα k hn1 hj1_lt hj'_lt β (i₁ : ℝ)).2
    have hν₁_cast : (i₁ : ℝ) + (j₁ : ℝ) * (n : ℝ) = (ν₁ : ℝ) := by exact_mod_cast hν₁_eq.symm
    have h_j'_cast : (i₁ : ℝ) + (j' : ℝ) * (n : ℝ) = ((ν₂ : ℝ) / (n : ℝ) + s) * (n : ℝ) := by
      have hmul := congrArg (· * (n : ℝ)) hs_sum.symm
      rw [add_mul, div_mul_cancel₀ _ hn_pos.ne'] at hmul
      exact hmul
    have hgap_bd' : L < |a_seq ν₁ - Int.fract (β + ((ν₂ : ℝ) / (n : ℝ) + s) * α)| := by
      have htmp := hgap_bd
      rw [hν₁_cast, h_j'_cast, show ((ν₂ : ℝ) / (n : ℝ) + s) * (n : ℝ) * α / (n : ℝ) =
        ((ν₂ : ℝ) / (n : ℝ) + s) * α by field_simp [hn_pos.ne']] at htmp
      exact htmp
    obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ, δ = w' - a_seq ν₂ := ⟨_, rfl⟩
    have hδ_range : 0 < δ ∧ δ < L := by
      have hw₂ := hB_sub_I₂ hw'
      exact ⟨by linarith only [hδ_eq, hw₂.1], by linarith only [hδ_eq, hw₂.2]⟩
    have hw'_eq : w' = a_seq ν₂ + δ := by linarith only [hδ_eq]
    let γ₂ := β + ((ν₂ : ℝ) / (n : ℝ) + s) * α
    have hfr_eq : Int.fract (w' + α * s) = Int.fract (Int.fract γ₂ + δ) := by
      rw [hw'_eq]
      dsimp only [a_seq, γ₂]
      rw [add_assoc (Int.fract _), UnitTorusBarrierSystem.fract_fract_add_local,
        UnitTorusBarrierSystem.fract_fract_add_local]
      congr 1; ring
    rw [hfr_eq] at hmemB
    by_cases hsum1 : Int.fract γ₂ + δ < 1
    · have hfr0 : Int.fract (Int.fract γ₂ + δ) = Int.fract γ₂ + δ :=
        Int.fract_eq_self.mpr ⟨add_nonneg (Int.fract_nonneg γ₂) hδ_range.1.le, hsum1⟩
      rw [hfr0] at hmemB
      have hmem₁ := hB_sub_I₁ hmemB
      have h1 : a_seq ν₁ - Int.fract γ₂ < L := by
        have hm1' : a_seq ν₁ < Int.fract γ₂ + δ := hmem₁.1
        have hd' : δ < L := hδ_range.2
        linarith only [hm1', hd']
      have h2 : -(a_seq ν₁ - Int.fract γ₂) < L := by
        have hm2' : Int.fract γ₂ + δ < a_seq ν₁ + L := hmem₁.2
        have hd' : 0 < δ := hδ_range.1
        linarith only [hm2', hd']
      have habs_lt : |a_seq ν₁ - Int.fract γ₂| < L := abs_lt.mpr ⟨by linarith only [h2], h1⟩
      have hgap_γ : L < |a_seq ν₁ - Int.fract γ₂| := hgap_bd'
      linarith only [hgap_γ, habs_lt]
    · push Not at hsum1
      have h1 : Int.fract γ₂ < 1 := Int.fract_lt_one γ₂
      have h2 : δ < L := hδ_range.2
      have h3 : L < 1 / 4 := hL_lt_quarter
      have hsum_nn : 0 ≤ Int.fract γ₂ + δ - 1 := by
        have hs1 : 1 ≤ Int.fract γ₂ + δ := hsum1
        linarith only [hs1]
      have hlt2 : Int.fract γ₂ + δ - 1 < 1 := by linarith only [h1, h2, h3]
      have hfr1 : Int.fract (Int.fract γ₂ + δ) = Int.fract γ₂ + δ - 1 := by
        rw [← Int.fract_sub_one, Int.fract_eq_self.mpr ⟨hsum_nn, hlt2⟩]
      rw [hfr1] at hmemB
      have hlt_quarter : Int.fract γ₂ + δ - 1 < 1 / 4 := by linarith only [h1, h2, h3]
      have hmemB' : a < Int.fract γ₂ + δ - 1 := hmemB.1
      linarith only [ha_gt, hlt_quarter, hmemB']
  have hwand : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t : ℝ, t₀ < t → Disjoint W (U.flow α t '' W) := by
    let sq := √(1 + α ^ 2)
    have hsq_pos : 0 < sq := Real.sqrt_pos.mpr (by positivity)
    refine ⟨(q : ℝ) * sq, by positivity, fun t ht ↦ ?_⟩
    rw [Set.disjoint_left]
    rintro q_pt hqW ⟨p, hpW, hflow⟩
    obtain ⟨⟨h', w'⟩, ⟨⟨hh'_pos, hh'_lt⟩, hw'B⟩, hq_eq⟩ := hqW.1
    have hH_gt : h' < t / sq := by
      have hq_lt : (q : ℝ) < t / sq := (lt_div_iff₀ hsq_pos).mpr ht
      have hS_le_q : S_max ≤ (q : ℝ) := by
        have hnn : 0 ≤ (ν₂ : ℝ) / (n : ℝ) := by positivity
        dsimp only [S_max]; linarith only [hnn]
      have hh'_q : h' < (q : ℝ) := hh'_lt.trans_le hS_le_q
      exact hh'_q.trans hq_lt
    have hp_Ico : p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 :=
      (Set.prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self) (hW_sub hpW)
    have hne := U.flowHoriz_ne_strip_of_gt α hh'_pos hH_gt hw'B
      (fun s hs0 hsh hx0 ↦ hnoA w' hw'B s hs0 (hsh.trans_lt hh'_lt) hx0) hp_Ico
    exact hne (by rw [← U.flow_def, hflow, ← hq_eq])
  have hinj_Φ : InjOn Φ (Ioo 0 S_max ×ˢ B) := by
    rintro ⟨s₁, w₁⟩ ⟨hs₁, hw₁⟩ ⟨s₂, w₂⟩ ⟨hs₂, hw₂⟩ hΦ
    have hΦ1 : Int.fract (x_B + s₁) = Int.fract (x_B + s₂) := congrArg Prod.fst hΦ
    have hΦ2 : Int.fract (w₁ + α * s₁) = Int.fract (w₂ + α * s₂) := congrArg Prod.snd hΦ
    have hs_eq : s₁ = s₂ := by
      by_contra hne
      have hsymm : ∀ {a₁ b₁ a₂ b₂ : ℝ}, a₁ ∈ Ioo 0 S_max → b₁ ∈ B → a₂ ∈ Ioo 0 S_max → b₂ ∈ B →
          Int.fract (x_B + a₁) = Int.fract (x_B + a₂) →
          Int.fract (b₁ + α * a₁) = Int.fract (b₂ + α * a₂) → a₁ < a₂ → False := by
        intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hf1 hf2 hlt
        have hdiff_int : ∃ m : ℤ, a₂ - a₁ = (m : ℝ) := by
          refine ⟨⌊x_B + a₂⌋ - ⌊x_B + a₁⌋, ?_⟩
          rw [Int.fract, Int.fract] at hf1; push_cast; linarith only [hf1]
        obtain ⟨m_z, hm_z⟩ := hdiff_int
        have hm_pos : 0 < m_z := by
          have : (0 : ℝ) < (m_z : ℝ) := by linarith only [hm_z, hlt]
          exact_mod_cast this
        let m : ℕ := m_z.toNat
        have hm0 : 0 < m := by omega
        have hm_cast_r : (m : ℝ) = a₂ - a₁ := by
          have h1 : (m : ℝ) = (m_z : ℝ) := by exact_mod_cast (by omega : (m : ℤ) = m_z)
          linarith only [h1, hm_z]
        have hm_lt : m < q := by
          have hS_le_q : S_max ≤ (q : ℝ) := by
            have hnn : 0 ≤ (ν₂ : ℝ) / (n : ℝ) := by positivity
            dsimp only [S_max]; linarith only [hnn]
          have h1 : (m : ℝ) < (q : ℝ) := by linarith only [ha₁.1, ha₂.2, hm_cast_r, hS_le_q]
          exact_mod_cast h1
        have ha₂_eq : a₂ = a₁ + (m : ℝ) := by linarith only [hm_cast_r]
        have hb_eq : b₁ = Int.fract (b₂ + (m : ℝ) * α) := by
          rw [ha₂_eq, show b₂ + α * (a₁ + (m : ℝ)) = (b₂ + (m : ℝ) * α) + α * a₁ by ring,
            ← UnitTorusBarrierSystem.fract_fract_add_local (a := b₂ + (m : ℝ) * α)] at hf2
          have hIco1 : b₁ ∈ Ico (0 : ℝ) 1 :=
            Ioo_subset_Ico_self ⟨ha_pos.trans hb₁.1, hb₁.2.trans hb_lt1⟩
          have hIco2 : Int.fract (b₂ + (m : ℝ) * α) ∈ Ico (0 : ℝ) 1 :=
            ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
          have hdif : b₁ - Int.fract (b₂ + (m : ℝ) * α) =
              ((⌊b₁ + α * a₁⌋ - ⌊Int.fract (b₂ + (m : ℝ) * α) + α * a₁⌋ : ℤ) : ℝ) := by
            rw [Int.fract, Int.fract] at hf2; push_cast; linarith only [hf2]
          have h0 : ⌊b₁ + α * a₁⌋ - ⌊Int.fract (b₂ + (m : ℝ) * α) + α * a₁⌋ = 0 := by
            have hlt1 : (-1 : ℝ) < ((⌊b₁ + α * a₁⌋ -
                ⌊Int.fract (b₂ + (m : ℝ) * α) + α * a₁⌋ : ℤ) : ℝ) := by
              linarith only [hIco1.1, hIco2.2, hdif]
            have hlt2 : ((⌊b₁ + α * a₁⌋ -
                ⌊Int.fract (b₂ + (m : ℝ) * α) + α * a₁⌋ : ℤ) : ℝ) < 1 := by
              linarith only [hIco1.2, hIco2.1, hdif]
            exact_mod_cast (by
              have : (-1 : ℤ) < ⌊b₁ + α * a₁⌋ - ⌊Int.fract (b₂ + (m : ℝ) * α) + α * a₁⌋ := by
                exact_mod_cast hlt1
              have : ⌊b₁ + α * a₁⌋ - ⌊Int.fract (b₂ + (m : ℝ) * α) + α * a₁⌋ < (1 : ℤ) := by
                exact_mod_cast hlt2
              omega : ⌊b₁ + α * a₁⌋ - ⌊Int.fract (b₂ + (m : ℝ) * α) + α * a₁⌋ = 0)
          rw [h0, Int.cast_zero] at hdif; linarith only [hdif]
        have hdist_lt : Real.distInt ((((0 : ℕ) : ℝ) - (m : ℝ)) * α) < L := by
          have h1 := hB_sub_I₂ hb₁
          have h2 := hB_sub_I₂ hb₂
          have hsub_int : (((0 : ℕ) : ℝ) - (m : ℝ)) * α =
              (b₂ - b₁) - (⌊b₂ + (m : ℝ) * α⌋ : ℝ) := by
            rw [hb_eq, Int.fract, Nat.cast_zero, zero_sub]
            ring
          have hd_le : Real.distInt ((((0 : ℕ) : ℝ) - (m : ℝ)) * α) ≤ |b₁ - b₂| := by
            refine (Real.distInt_le_abs_sub_int _ (-⌊b₂ + (m : ℝ) * α⌋)).trans_eq ?_
            rw [hsub_int]; push_cast
            rw [show (b₂ - b₁) - (⌊b₂ + (m : ℝ) * α⌋ : ℝ) - -(⌊b₂ + (m : ℝ) * α⌋ : ℝ) =
              -(b₁ - b₂) by ring, abs_neg]
          have hlo : -(L) < b₁ - b₂ := by linarith only [h1.1, h2.2]
          have hhi : b₁ - b₂ < L := by linarith only [h1.2, h2.1]
          exact hd_le.trans_lt (abs_lt.mpr ⟨hlo, hhi⟩)
        have hlb := (eq3_2_gap_bound hα k hn1 hm0 hm_lt 0 0).1
        have hlb' : L < Real.distInt ((((0 : ℕ) : ℝ) - (m : ℝ)) * α) := hlb
        linarith only [hlb', hdist_lt]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hsymm hs₁ hw₁ hs₂ hw₂ hΦ1 hΦ2 hlt
      · exact hsymm hs₂ hw₂ hs₁ hw₁ hΦ1.symm hΦ2.symm hgt
    subst hs_eq
    have hw_eq : w₁ = w₂ := by
      have hIco1 : w₁ ∈ Ico (0 : ℝ) 1 :=
        Ioo_subset_Ico_self ⟨ha_pos.trans hw₁.1, hw₁.2.trans hb_lt1⟩
      have hIco2 : w₂ ∈ Ico (0 : ℝ) 1 :=
        Ioo_subset_Ico_self ⟨ha_pos.trans hw₂.1, hw₂.2.trans hb_lt1⟩
      have hdif : w₁ - w₂ = ((⌊w₁ + α * s₁⌋ - ⌊w₂ + α * s₁⌋ : ℤ) : ℝ) := by
        rw [Int.fract, Int.fract] at hΦ2; push_cast; linarith only [hΦ2]
      have h0 : ⌊w₁ + α * s₁⌋ - ⌊w₂ + α * s₁⌋ = 0 := by
        have hlt1 : (-1 : ℝ) < ((⌊w₁ + α * s₁⌋ - ⌊w₂ + α * s₁⌋ : ℤ) : ℝ) := by
          linarith only [hIco1.1, hIco2.2, hdif]
        have hlt2 : ((⌊w₁ + α * s₁⌋ - ⌊w₂ + α * s₁⌋ : ℤ) : ℝ) < 1 := by
          linarith only [hIco1.2, hIco2.1, hdif]
        exact_mod_cast (by
          have : (-1 : ℤ) < ⌊w₁ + α * s₁⌋ - ⌊w₂ + α * s₁⌋ := by exact_mod_cast hlt1
          have : ⌊w₁ + α * s₁⌋ - ⌊w₂ + α * s₁⌋ < (1 : ℤ) := by exact_mod_cast hlt2
          omega : ⌊w₁ + α * s₁⌋ - ⌊w₂ + α * s₁⌋ = 0)
      rw [h0, Int.cast_zero] at hdif; linarith only [hdif]
    exact Prod.ext rfl hw_eq
  have hvol_W : volume W = ENNReal.ofReal (S_max * (b - a)) := by
    let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (Int.fract p.1, Int.fract p.2)
    have hf_U₀ : f '' U₀ = Φ '' (Ioo 0 S_max ×ˢ B) := by
      ext q
      simp only [U₀, mem_image]
      exact ⟨fun ⟨r, ⟨p, hp, hpr⟩, hq⟩ ↦ ⟨p, hp, by rw [← hpr] at hq; exact hq⟩,
        fun ⟨p, hp, hq⟩ ↦ ⟨e p, ⟨p, hp, rfl⟩, hq⟩⟩
    have hinj_U₀ : InjOn f U₀ := by
      rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hfx
      exact congrArg e (hinj_Φ hp₁ hp₂ hfx)
    have hvol_U₀ : volume U₀ = ENNReal.ofReal (S_max * (b - a)) := by
      have hmp := measurePreserving_shear_add x_B α
      have hpre : (fun p : ℝ × ℝ ↦ (x_B + p.1, p.2 + α * p.1)) ⁻¹' U₀ = Ioo 0 S_max ×ˢ B := by
        ext p
        change e p ∈ U₀ ↔ _
        simp only [U₀, mem_image]
        exact ⟨fun ⟨q, hq, hqe⟩ ↦ e.injective hqe ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩
      rw [← hmp.measure_preimage hU₀_open.measurableSet.nullMeasurableSet, hpre,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
        sub_zero, ← ENNReal.ofReal_mul hS_max_pos.le]
    have hdiff_null : volume ((Φ '' (Ioo 0 S_max ×ˢ B)) \ W) = 0 := by
      refine measure_mono_null (fun ⟨x, y⟩ ⟨hxΦ, hnotW⟩ ↦ ?_) (by
        have h1 : volume (({0} : Set ℝ) ×ˢ univ : Set (ℝ × ℝ)) = 0 := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
        have h2 : volume (univ ×ˢ ({0} : Set ℝ) : Set (ℝ × ℝ)) = 0 := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
        exact measure_union_null h1 h2)
      obtain ⟨p, hp_mem, hpq⟩ := hxΦ
      have hxI : x ∈ Ico (0 : ℝ) 1 := by
        rw [← (Prod.mk.inj hpq).1]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      have hyI : y ∈ Ico (0 : ℝ) 1 := by
        rw [← (Prod.mk.inj hpq).2]; exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      by_cases hx0 : x = 0
      · exact Or.inl ⟨hx0, mem_univ _⟩
      · right
        have hy0 : y = 0 := by
          by_contra hy_ne
          exact hnotW ⟨⟨p, hp_mem, hpq⟩, ⟨lt_of_le_of_ne hxI.1 (Ne.symm hx0), hxI.2⟩,
            ⟨lt_of_le_of_ne hyI.1 (Ne.symm hy_ne), hyI.2⟩⟩
        exact ⟨mem_univ _, hy0⟩
    have hvol_img : volume (Φ '' (Ioo 0 S_max ×ˢ B)) = volume W := by
      refine le_antisymm ?_ (measure_mono inter_subset_left)
      refine (measure_mono fun p hp ↦ ?_).trans
        ((measure_union_le W ((Φ '' (Ioo 0 S_max ×ˢ B)) \ W)).trans
          (by rw [hdiff_null, add_zero]))
      by_cases hpW : p ∈ W
      · exact Or.inl hpW
      · exact Or.inr ⟨hp, hpW⟩
    rw [← hvol_img, ← hf_U₀, fract2_image_volume hU₀_open.measurableSet hinj_U₀, hvol_U₀]
  have hprod_gt : 1 - 4 / (M : ℝ) < S_max * (b - a) := by
    have h1_lt : (1 - 1 / (M : ℝ)) * (1 - 2 / (M : ℝ)) < S_max * (b - a) := by
      have hba_pos : 0 < (1 - 2 / (M : ℝ)) / (q : ℝ) := div_pos (by
        rw [sub_pos, div_lt_one hM_pos]; exact_mod_cast (by omega : 2 < M)) hq_pos
      have hmul1 : ((q : ℝ) * (1 - 1 / (M : ℝ))) * ((1 - 2 / (M : ℝ)) / (q : ℝ)) =
          (1 - 1 / (M : ℝ)) * (1 - 2 / (M : ℝ)) := by field_simp [hq_pos.ne']
      calc (1 - 1 / (M : ℝ)) * (1 - 2 / (M : ℝ))
          = ((q : ℝ) * (1 - 1 / (M : ℝ))) * ((1 - 2 / (M : ℝ)) / (q : ℝ)) := hmul1.symm
        _ ≤ S_max * ((1 - 2 / (M : ℝ)) / (q : ℝ)) :=
            mul_le_mul_of_nonneg_right hS_max_lb hba_pos.le
        _ < S_max * (b - a) := mul_lt_mul_of_pos_left hba_gt hS_max_pos
    have h2 : 1 - 4 / (M : ℝ) < (1 - 1 / (M : ℝ)) * (1 - 2 / (M : ℝ)) := by
      have : (1 - 1 / (M : ℝ)) * (1 - 2 / (M : ℝ)) - (1 - 4 / (M : ℝ)) =
          1 / (M : ℝ) + 2 / ((M : ℝ) ^ 2) := by ring
      have hpos : 0 < 1 / (M : ℝ) + 2 / ((M : ℝ) ^ 2) := by positivity
      linarith only [this, hpos]
    exact h2.trans h1_lt
  refine ⟨d, hd1, hdn, a, b, ha_pos, hab, hb_lt1, hB, W, hW_open, hW_sub, hwand, ?_⟩
  rw [hvol_W, ENNReal.toReal_ofReal (mul_nonneg hS_max_pos.le (sub_pos.mpr hab).le)]
  exact hprod_gt

/-- **Theorem 3 (Small Attractor Theorem, `paper-ids-bcy.tex:1243–1261`)**: for any irrational
slope `α > 0` with unbounded continued fraction partial quotients, there exists a sequence of
unit-torus one-sided barrier systems `U : ℕ → UnitTorusBarrierSystem` with vertical open
interval barriers `B_σ = Ioo a_σ b_σ ⊆ [0, 1)` such that
`volume ((U σ).recurrentSet α) → 0` as `σ → ∞`. -/
theorem thmIDS_3 {α : ℝ} (hα0 : 0 < α) (hα : Irrational α)
    (hunb : ∀ B : ℕ, ∃ k : ℕ, 1 ≤ k ∧ B < Dynamics.cfPartQuotNat α k) :
    ∃ U : ℕ → UnitTorusBarrierSystem,
      (∀ σ : ℕ, ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ (U σ).barrierSet = Ioo a b) ∧
      Tendsto (fun σ ↦ (volume ((U σ).recurrentSet α)).toReal) atTop (𝓝 0) := by
  have hσ_exists : ∀ σ : ℕ, ∃ (U : UnitTorusBarrierSystem) (a b : ℝ),
      0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ U.barrierSet = Ioo a b ∧
      (volume (U.recurrentSet α)).toReal ≤ 4 / ((σ + 10 : ℕ) : ℝ) := by
    intro σ
    let M : ℕ := σ + 10
    obtain ⟨d, hd1, hdn, a, b, ha, hab, hb, hB, W, hW_open, hW_sub, ⟨t₀, ht₀, hdisj⟩, hvol⟩ :=
      exists_smallAttractor_rationalBarrier hα0 hα hunb (by omega : 10 ≤ M)
    let U : UnitTorusBarrierSystem :=
      ⟨(d : ℝ) / ((M ^ 2 : ℕ) : ℝ),
        div_pos (by exact_mod_cast hd1) (by positivity),
        (div_lt_one (by positivity)).mpr (by exact_mod_cast hdn), Ioo a b, hB⟩
    have hrec_sub : U.recurrentSet α ⊆ (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) \ W :=
      U.recurrentSet_subset_sdiff_of_wandering α hW_open hW_sub ht₀ hdisj
    have hvol_sq : volume (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) = 1 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero,
        ENNReal.ofReal_one, one_mul]
    have hW_Ico : W ⊆ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 :=
      hW_sub.trans (prod_mono Ioo_subset_Ico_self Ioo_subset_Ico_self)
    have hW_fin : volume W ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hvol_sq]; exact ENNReal.one_ne_top) (measure_mono hW_Ico)
    have hrec_fin : volume (U.recurrentSet α) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hvol_sq]; exact ENNReal.one_ne_top)
        (measure_mono (U.recurrentSet_subset_unitSquare α))
    have hle_diff : (volume (U.recurrentSet α)).toReal ≤ 1 - (volume W).toReal := by
      have h1 : volume (U.recurrentSet α) ≤ 1 - volume W := by
        calc volume (U.recurrentSet α)
            ≤ volume ((Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) \ W) := measure_mono hrec_sub
          _ = 1 - volume W := by
              rw [measure_sdiff hW_Ico hW_open.measurableSet.nullMeasurableSet hW_fin, hvol_sq]
      have h2 := ENNReal.toReal_mono (ENNReal.sub_ne_top ENNReal.one_ne_top) h1
      rwa [ENNReal.toReal_sub_of_le (by rw [← hvol_sq]; exact measure_mono hW_Ico)
        ENNReal.one_ne_top, ENNReal.toReal_one] at h2
    exact ⟨U, a, b, ha.le, hab, hb.le, rfl, by linarith only [hvol, hle_diff]⟩
  choose U a b ha hab hb hbar hbound using hσ_exists
  refine ⟨U, fun σ ↦ ⟨a σ, b σ, ha σ, hab σ, hb σ, hbar σ⟩, ?_⟩
  have hlim_hi : Tendsto (fun σ : ℕ ↦ 4 / ((σ + 10 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun σ : ℕ ↦ ((σ + 10 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 10)
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).div_atTop hnat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_hi
    (fun σ ↦ ENNReal.toReal_nonneg) hbound

end SmallAttractorConstruction

end Papers.arxiv_2404_00078
