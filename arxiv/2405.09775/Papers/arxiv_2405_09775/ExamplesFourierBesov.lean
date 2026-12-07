module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleh Lopushansky, "Some exact constants for
   bilateral approximations in quasi-normed groups", arXiv:2405.09775,
   https://arxiv.org/abs/2405.09775. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09775.ExamplesFourierTrig
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.FourierMultiplier
public import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
public import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
public import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar

/-!
# Coincidence of Exponential-Type Approximation Scales with Besov Spaces `B_{p,τ}^s(ℝ^d)`

This module completes Section 4, Example 1 of Oleh Lopushansky's paper
(`arXiv:2405.09775v2`, `oll2024.tex` lines 773–778) across **all** `0 < τ ≤ ∞` (`τ ≠ 0`,
including the quasi-Banach regime `0 < τ < 1`) and `s > 0`, `1 ≤ p < ∞`, `0 < d`:

* `besovQuasiNorm`: direct `ℓ^τ(2^{sj} ‖u.block j‖_{L^p})` quasi-norm on
  `TauCeti.BesovSpace ℂ φ s p τ` for all `0 < τ ≤ ∞`, matching `‖u‖` when `1 ≤ τ`
  (`besovQuasiNorm_eq_norm`).
* `mem_approxScaleSubgroup_expTypeLp_iff_memBesov`: set equality
  `ℬ_τ^s(ℰ_p(ℝ^d), L^p(ℝ^d)) = B_{p,τ}^s(ℝ^d)` for all `s > 0` and `τ ≠ 0`.
* `exists_norm_equiv_besovSpace_expTypeLp` (and `exists_norm_equiv_besovSpace_expTypeLp_normed`
  for `1 ≤ τ`): two-sided equivalence between `‖a‖_{L^p} + ‖a‖_{ℬ_τ^s}` and `besovQuasiNorm u`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2405_09775

open Filter Function MeasureTheory Set Topology
open scoped ComplexInnerProductSpace ENNReal FourierTransform SchwartzMap

/-! ### 1. Besov quasi-norm across all `0 < τ ≤ ∞` -/

section BesovQuasiNorm

/-- Direct `B_{p,τ}^s` quasi-norm on `TauCeti.BesovSpace ℂ φ s p τ` for `1 ≤ p ≤ ∞` and all
`0 < τ ≤ ∞` (coinciding with `‖u‖` whenever `1 ≤ τ`). -/
def besovQuasiNorm {d : ℕ} {φ : ContDiffBump (0 : Euc d)} {s : ℝ} {p τ : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : TauCeti.BesovSpace ℂ φ s p τ) : ℝ :=
  if τ = ∞ then ⨆ j : ℕ, 2 ^ (s * (j : ℝ)) * ‖u.block j‖
  else (∑' j : ℕ, (2 ^ (s * (j : ℝ)) * ‖u.block j‖) ^ τ.toReal) ^ (1 / τ.toReal)

theorem besovQuasiNorm_def {d : ℕ} {φ : ContDiffBump (0 : Euc d)} {s : ℝ} {p τ : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : TauCeti.BesovSpace ℂ φ s p τ) :
    besovQuasiNorm u = if τ = ∞ then ⨆ j : ℕ, 2 ^ (s * (j : ℝ)) * ‖u.block j‖
      else (∑' j : ℕ, (2 ^ (s * (j : ℝ)) * ‖u.block j‖) ^ τ.toReal) ^ (1 / τ.toReal) := by
  rfl

theorem besovQuasiNorm_nonneg {d : ℕ} {φ : ContDiffBump (0 : Euc d)} {s : ℝ} {p τ : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : TauCeti.BesovSpace ℂ φ s p τ) :
    0 ≤ besovQuasiNorm u := by
  rw [besovQuasiNorm_def]; split_ifs
  · exact Real.iSup_nonneg fun _ ↦ by positivity
  · exact Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _

theorem besovQuasiNorm_eq_norm {d : ℕ} {φ : ContDiffBump (0 : Euc d)} {s : ℝ} {p τ : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ τ)] (u : TauCeti.BesovSpace ℂ φ s p τ) :
    besovQuasiNorm u = ‖u‖ := by
  rw [besovQuasiNorm_def]; split_ifs with hτ
  · subst hτ; exact u.norm_eq_ciSup.symm
  · exact (u.norm_eq_tsum_rpow hτ).symm

theorem rpow_mul_norm_block_le_besovQuasiNorm {d : ℕ} {φ : ContDiffBump (0 : Euc d)} {s : ℝ}
    {p τ : ℝ≥0∞} [Fact (1 ≤ p)] (hτ : τ ≠ 0) (u : TauCeti.BesovSpace ℂ φ s p τ) (k : ℕ) :
    2 ^ (s * (k : ℝ)) * ‖u.block k‖ ≤ besovQuasiNorm u := by
  rw [besovQuasiNorm_def]; split_ifs with htop
  · subst htop
    have hbdd : BddAbove (Set.range fun j : ℕ ↦ 2 ^ (s * (j : ℝ)) * ‖u.block j‖) := by
      have hm := (memℓp_infty_iff).mp (lp.memℓp u.weightedBlocks)
      simpa only [u.norm_weightedBlocks_apply] using hm
    exact le_ciSup hbdd k
  · have hτr : 0 < τ.toReal := ENNReal.toReal_pos hτ htop
    have hsumm : Summable fun j : ℕ ↦ (2 ^ (s * (j : ℝ)) * ‖u.block j‖) ^ τ.toReal := by
      have hm := (memℓp_gen_iff hτr).mp (lp.memℓp u.weightedBlocks)
      refine hm.congr fun j ↦ ?_
      rw [u.norm_weightedBlocks_apply]
    have hle := hsumm.le_tsum k fun _ _ ↦ by positivity
    have hpow := Real.rpow_le_rpow (by positivity) hle (one_div_pos.mpr hτr).le
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hτr.ne', Real.rpow_one] at hpow

end BesovQuasiNorm

/-! ### 2. Littlewood–Paley and exponential-type approximation bounds (`0 < τ ≤ ∞`) -/

section BesovEquivalence

private lemma fourierMultiplierCLM_eq_zero_of_isVanishingOn {d : ℕ}
    {u : 𝓢'(Euc d, ℂ)} {s : Set (Euc d)} (hu : Distribution.IsVanishingOn (𝓕 u : 𝓢'(Euc d, ℂ)) s)
    {g : Euc d → ℂ} (hg : g.HasTemperateGrowth) (hgs : tsupport g ⊆ s) :
    TemperedDistribution.fourierMultiplierCLM ℂ g u = 0 := by
  have h1 : (fun _ : Euc d ↦ (1 : ℂ)).HasTemperateGrowth := by fun_prop
  have h1g : (fun ξ : Euc d ↦ (1 : ℂ) - g ξ).HasTemperateGrowth := h1.sub hg
  have hts : tsupport ((fun ξ : Euc d ↦ (1 : ℂ) - g ξ) - 1) ⊆ s := by
    have heq : (fun ξ : Euc d ↦ (1 : ℂ) - g ξ) - 1 = -g := by
      ext ξ; simp [sub_eq_add_neg]
    rw [heq, tsupport_neg]
    exact hgs
  have hfix := TemperedDistribution.fourierMultiplierCLM_eq_self_of_isVanishingOn hu h1g hts
  have hadd := TemperedDistribution.fourierMultiplierCLM_add (F := ℂ) h1g hg
  have hsum : (fun ξ : Euc d ↦ (1 : ℂ) - g ξ) + g = fun _ : Euc d ↦ (1 : ℂ) := by
    ext ξ; simp
  rw [hsum, TemperedDistribution.fourierMultiplierCLM_const] at hadd
  have happ := congrArg (fun T : 𝓢'(Euc d, ℂ) →L[ℂ] 𝓢'(Euc d, ℂ) ↦ T u) hadd
  simp only [one_smul, add_apply, hfix, ContinuousLinearMap.id_apply] at happ
  exact add_eq_left.mp happ.symm

private lemma littlewoodPaleyBlock_succ_eq_zero_of_expTypeRadius_lt {d : ℕ} {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] (φ : ContDiffBump (0 : Euc d)) (g : ExpTypeSpace d p) {j : ℕ}
    (hj : expTypeRadius g < 2 * Real.pi * 2 ^ j * φ.rIn) :
    TemperedDistribution.littlewoodPaleyBlock ℂ φ (j + 1) (g.toLp : 𝓢'(Euc d, ℂ)) = 0 := by
  rw [TemperedDistribution.littlewoodPaleyBlock_apply]
  refine fourierMultiplierCLM_eq_zero_of_isVanishingOn (isVanishingOn_fourier_expType g)
    (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley (j + 1)) ?_
  have hcomp : tsupport (fun ξ : Euc d ↦ (φ.inhomogeneousLittlewoodPaley (j + 1) ξ : ℂ)) ⊆
      tsupport (φ.inhomogeneousLittlewoodPaley (j + 1)) :=
    tsupport_comp_subset Complex.ofReal_zero _
  refine hcomp.trans ((φ.tsupport_inhomogeneousLittlewoodPaley_succ_subset j).trans ?_)
  intro ξ hξ hmem
  have hnorm : 2 ^ j * φ.rIn ≤ ‖ξ‖ := hξ.1
  have hball : ‖ξ‖ ≤ expTypeRadius g / (2 * Real.pi) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hlt : expTypeRadius g / (2 * Real.pi) < 2 ^ j * φ.rIn := by
    rw [div_lt_iff₀ Real.two_pi_pos]
    linarith [show (2 ^ j * φ.rIn) * (2 * Real.pi) = 2 * Real.pi * 2 ^ j * φ.rIn by ring]
  linarith

private lemma lintegral_Iic_rpow_multHaar_ex {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∫⁻ t in Iic a, ENNReal.ofReal (t ^ α) ∂TauCeti.multHaar = ENNReal.ofReal (a ^ α * α⁻¹) := by
  have h1 : ∫⁻ u in Iic (1 : ℝ), ENNReal.ofReal (u ^ α) ∂TauCeti.multHaar = ENNReal.ofReal α⁻¹ := by
    rw [← TauCeti.map_volume_exp,
      setLIntegral_map measurableSet_Iic (by fun_prop) Real.measurable_exp]
    have hpre : Real.exp ⁻¹' Iic (1 : ℝ) = Iic 0 := by ext x; simp [Real.exp_le_one_iff]
    rw [hpre]
    have hfun : ∀ x : ℝ, ENNReal.ofReal (Real.exp x ^ α) = ENNReal.ofReal (Real.exp (α * x)) :=
      fun x ↦ by rw [← Real.exp_mul, mul_comm]
    simp_rw [hfun]
    exact TauCeti.lintegral_Iic_ofReal_exp_mul hα
  conv_lhs => rw [← TauCeti.map_multHaar_mul_left ha]
  rw [setLIntegral_map measurableSet_Iic (by fun_prop) (measurable_const_mul a)]
  have hpre : (a * ·) ⁻¹' Iic a = Iic 1 := by ext u; simp [mul_le_iff_le_one_right ha]
  rw [hpre]
  have hcongr : ∀ᵐ u ∂TauCeti.multHaar.restrict (Iic 1),
      ENNReal.ofReal ((a * u) ^ α) = ENNReal.ofReal (a ^ α) * ENNReal.ofReal (u ^ α) := by
    filter_upwards [ae_restrict_of_ae TauCeti.ae_pos_multHaar] with u hu
    rw [Real.mul_rpow ha.le hu.le, ENNReal.ofReal_mul (by positivity)]
  rw [lintegral_congr_ae hcongr, lintegral_const_mul _ (by fun_prop), h1,
    ← ENNReal.ofReal_mul (by positivity)]

private lemma lpBlockBoundAux {d : ℕ} (φ : ContDiffBump (0 : Euc d)) :
    ∃ C : ℝ, ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)] (j : ℕ) (h : Lp ℂ q (volume : Measure (Euc d))),
      ∃ g : Lp ℂ q (volume : Measure (Euc d)),
        TemperedDistribution.littlewoodPaleyBlock ℂ φ j (h : 𝓢'(Euc d, ℂ)) = g ∧
          ‖g‖ ≤ C * ‖h‖ :=
  TemperedDistribution.exists_littlewoodPaleyBlock_eq_and_norm_le (E := Euc d) (F := ℂ) φ

private def lpBlockBound {d : ℕ} (φ : ContDiffBump (0 : Euc d)) : ℝ :=
  max (lpBlockBoundAux φ).choose 1

private lemma lpBlockBound_pos {d : ℕ} (φ : ContDiffBump (0 : Euc d)) : 0 < lpBlockBound φ :=
  lt_of_lt_of_le zero_lt_one (le_max_right _ 1)

private lemma exists_littlewoodPaleyBlock_eq_and_norm_le_bound {d : ℕ}
    (φ : ContDiffBump (0 : Euc d)) {q : ℝ≥0∞} [Fact (1 ≤ q)] (j : ℕ)
    (h : Lp ℂ q (volume : Measure (Euc d))) :
    ∃ g : Lp ℂ q (volume : Measure (Euc d)),
      TemperedDistribution.littlewoodPaleyBlock ℂ φ j (h : 𝓢'(Euc d, ℂ)) = g ∧
        ‖g‖ ≤ lpBlockBound φ * ‖h‖ := by
  have hspec : ∀ {q' : ℝ≥0∞} [Fact (1 ≤ q')] (j : ℕ) (h : Lp ℂ q' (volume : Measure (Euc d))),
      ∃ g : Lp ℂ q' (volume : Measure (Euc d)),
        TemperedDistribution.littlewoodPaleyBlock ℂ φ j (h : 𝓢'(Euc d, ℂ)) = g ∧
          ‖g‖ ≤ (lpBlockBoundAux φ).choose * ‖h‖ := (lpBlockBoundAux φ).choose_spec
  obtain ⟨g, hg, hgn⟩ := hspec j h
  exact ⟨g, hg, hgn.trans (mul_le_mul_of_nonneg_right (le_max_left _ 1) (norm_nonneg h))⟩

private def besovSumModulus (τ : ℝ≥0∞) : ℝ :=
  if τ = ∞ then 1 else max 1 ((2 : ℝ) ^ τ.toReal⁻¹)

private lemma one_le_besovSumModulus (τ : ℝ≥0∞) : 1 ≤ besovSumModulus τ := by
  dsimp only [besovSumModulus]; split_ifs
  · exact le_rfl
  · exact le_max_left 1 _

private lemma rpow_add_rpow_inv_le {τ : ℝ≥0∞} (hτ0 : τ ≠ 0) (hτtop : τ ≠ ∞) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (A ^ τ.toReal + B ^ τ.toReal) ^ (1 / τ.toReal) ≤ besovSumModulus τ * (A + B) := by
  have hτr : 0 < τ.toReal := ENNReal.toReal_pos hτ0 hτtop
  dsimp only [besovSumModulus]; simp only [hτtop, ↓reduceIte]
  rcases le_or_gt 1 τ.toReal with hge | _
  · have hbase := Real.rpow_add_le_add_rpow (Real.rpow_nonneg hA τ.toReal)
      (Real.rpow_nonneg hB τ.toReal) (one_div_pos.mpr hτr).le (div_le_one_of_le₀ hge hτr.le)
    rw [← Real.rpow_mul hA, mul_one_div_cancel hτr.ne', Real.rpow_one,
      ← Real.rpow_mul hB, mul_one_div_cancel hτr.ne', Real.rpow_one] at hbase
    exact hbase.trans (le_mul_of_one_le_left (add_nonneg hA hB) (le_max_left _ _))
  · have hsum_le : A ^ τ.toReal + B ^ τ.toReal ≤ 2 * (A + B) ^ τ.toReal := by
      have hA' : A ^ τ.toReal ≤ (A + B) ^ τ.toReal :=
        Real.rpow_le_rpow hA (le_add_of_nonneg_right hB) hτr.le
      have hB' : B ^ τ.toReal ≤ (A + B) ^ τ.toReal :=
        Real.rpow_le_rpow hB (le_add_of_nonneg_left hA) hτr.le
      linarith
    have hpow := Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _))
      hsum_le (one_div_pos.mpr hτr).le
    rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg (add_nonneg hA hB) _),
      ← Real.rpow_mul (add_nonneg hA hB), mul_one_div_cancel hτr.ne', Real.rpow_one] at hpow
    simp only [one_div] at hpow ⊢
    exact hpow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hA hB))

private lemma memBesov_and_norm_le_of_mem_approxScale {d : ℕ} {hd : 0 < d} {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] {hp_top : p ≠ ∞} {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ0 : τ ≠ 0)
    (φ : ContDiffBump (0 : Euc d)) (a : Lp ℂ p (volume : Measure (Euc d)))
    (ha : (expTypeLpCouple d hd p hp_top).sndToSum a ∈
      (expTypeLpCouple d hd p hp_top).approxScaleSubgroup s τ) :
    (a : 𝓢'(Euc d, ℂ)).MemBesov φ s p τ ∧
      ∀ u : TauCeti.BesovSpace ℂ φ s p τ, u.toDistr = (a : 𝓢'(Euc d, ℂ)) →
        besovQuasiNorm u ≤ besovSumModulus τ * (lpBlockBound φ * ‖a‖ +
          (2 / (Real.pi * φ.rIn)) ^ s * lpBlockBound φ *
            (if τ = ∞ then 1 else (Real.log 2) ^ (-τ.toReal⁻¹)) *
            ((expTypeLpCouple d hd p hp_top).approxScaleENorm s τ
              ((expTypeLpCouple d hd p hp_top).sndToSum a)).toReal) := by
  let C := expTypeLpCouple d hd p hp_top
  let M : ℝ := lpBlockBound φ
  have hM_pos : 0 < M := lpBlockBound_pos φ
  have hM : ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)] (j : ℕ) (h : Lp ℂ q (volume : Measure (Euc d))),
      ∃ g : Lp ℂ q (volume : Measure (Euc d)),
        TemperedDistribution.littlewoodPaleyBlock ℂ φ j (h : 𝓢'(Euc d, ℂ)) = g ∧
          ‖g‖ ≤ M * ‖h‖ := fun {q} _ j h ↦ exists_littlewoodPaleyBlock_eq_and_norm_le_bound φ j h
  choose b hb hb_norm using fun j : ℕ ↦ hM j a
  let c : ℝ := Real.pi * φ.rIn
  have hc_pos : 0 < c := mul_pos Real.pi_pos φ.rIn_pos
  have hblock_le : ∀ (j : ℕ) (r : ℝ), 0 < r → r ≤ 2 * Real.pi * 2 ^ j * φ.rIn →
      ENNReal.ofReal ‖b (j + 1)‖ ≤ ENNReal.ofReal M * C.eFunctionalStrict r (C.sndToSum a) := by
    intro j r hr hr_le
    rw [mul_comm (ENNReal.ofReal M),
      ← ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hM_pos).ne' ENNReal.ofReal_ne_top,
      C.eFunctionalStrict_def]
    refine le_iInf fun g ↦ le_iInf fun a₁ ↦ le_iInf fun hdecomp ↦ le_iInf fun hg ↦ ?_
    rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hM_pos).ne' ENNReal.ofReal_ne_top, mul_comm]
    have ha₁ : a₁ = a - g.toLp := by
      have hv := congrArg Subtype.val hdecomp
      simp only [C, AddSubgroup.coe_add, Interpolation.GroupCouple.coe_fstToSum,
        Interpolation.GroupCouple.coe_sndToSum, expTypeLpCouple_embed₀_apply,
        expTypeLpCouple_embed₁_apply] at hv
      exact eq_sub_of_add_eq' hv
    have hg_lt : expTypeRadius g < 2 * Real.pi * 2 ^ j * φ.rIn :=
      lt_of_lt_of_le (by simpa [ExpTypeSpace.norm_def] using hg) hr_le
    have hg_zero :
        TemperedDistribution.littlewoodPaleyBlock ℂ φ (j + 1) (g.toLp : 𝓢'(Euc d, ℂ)) = 0 :=
      littlewoodPaleyBlock_succ_eq_zero_of_expTypeRadius_lt φ g hg_lt
    obtain ⟨b', hb', hb'_norm⟩ := hM (j + 1) a₁
    have hbb' : b (j + 1) = b' :=
      LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
        rw [← hb (j + 1), ← hb', ha₁, Lp.toTemperedDistribution_sub, map_sub, hg_zero, sub_zero]
    rw [← ENNReal.ofReal_mul hM_pos.le]
    exact ENNReal.ofReal_le_ofReal (hbb' ▸ hb'_norm)
  have hinterval : ∀ (j : ℕ) (r : ℝ), r ∈ Ico (c * 2 ^ j) (c * 2 ^ (j + 1)) →
      ENNReal.ofReal (2 ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖b (j + 1)‖) ≤
        ENNReal.ofReal ((2 / c) ^ s * M) *
          (ENNReal.ofReal (r ^ s) * C.eFunctionalStrict r (C.sndToSum a)) := by
    intro j r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (mul_pos hc_pos (pow_pos two_pos j)) hr.1
    have hr_le : r ≤ 2 * Real.pi * 2 ^ j * φ.rIn := by
      have hup : c * 2 ^ (j + 1) = 2 * Real.pi * 2 ^ j * φ.rIn := by
        dsimp [c]; rw [pow_succ]; ring
      exact hr.2.le.trans_eq hup
    have hb_r := hblock_le j r hr_pos hr_le
    have hpow_le : 2 ^ (s * ((j + 1 : ℕ) : ℝ)) ≤ (2 / c) ^ s * r ^ s := by
      have h2r : (2 : ℝ) ^ (j + 1) ≤ (2 / c) * r := by
        calc (2 : ℝ) ^ (j + 1) = (2 / c) * (c * 2 ^ j) := by
              rw [pow_succ]; field_simp [hc_pos.ne']
          _ ≤ (2 / c) * r := mul_le_mul_of_nonneg_left hr.1 (by positivity)
      have hpow' : ((2 : ℝ) ^ (j + 1)) ^ s ≤ ((2 / c) * r) ^ s :=
        Real.rpow_le_rpow (by positivity) h2r hs.le
      rw [Real.mul_rpow (by positivity) hr_pos.le] at hpow'
      refine (le_of_eq ?_).trans hpow'
      rw [← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_mul zero_le_two, mul_comm s]
    calc ENNReal.ofReal (2 ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖b (j + 1)‖)
        ≤ ENNReal.ofReal (((2 / c) ^ s * r ^ s) * ‖b (j + 1)‖) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
      _ = ENNReal.ofReal ((2 / c) ^ s * r ^ s) * ENNReal.ofReal ‖b (j + 1)‖ :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal ((2 / c) ^ s * r ^ s) *
            (ENNReal.ofReal M * C.eFunctionalStrict r (C.sndToSum a)) := by gcongr
      _ = ENNReal.ofReal ((2 / c) ^ s * M) *
            (ENNReal.ofReal (r ^ s) * C.eFunctionalStrict r (C.sndToSum a)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]; ring
  have hmemBesov : (a : 𝓢'(Euc d, ℂ)).MemBesov φ s p τ := by
    rw [TemperedDistribution.memBesov_iff]
    refine ⟨b, hb, ?_⟩
    rcases eq_or_ne τ ∞ with rfl | hτtop
    · rw [memℓp_infty_iff]
      refine ⟨max (M * ‖a‖)
        ((2 / c) ^ s * M * (C.approxScaleENorm s ∞ (C.sndToSum a)).toReal), ?_⟩
      rintro _ ⟨k, rfl⟩; dsimp only; rw [Real.norm_of_nonneg (by positivity)]
      rcases k with _ | j
      · rw [Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul]
        exact (hb_norm 0).trans (le_max_left _ _)
      · have hr_mem : c * 2 ^ j ∈ Ico (c * 2 ^ j) (c * 2 ^ (j + 1)) :=
          ⟨le_rfl, mul_lt_mul_of_pos_left (by simp [pow_succ]) hc_pos⟩
        have hr_pos : 0 < c * 2 ^ j := mul_pos hc_pos (pow_pos two_pos j)
        have hsup : ENNReal.ofReal ((c * 2 ^ j) ^ s) *
              C.eFunctionalStrict (c * 2 ^ j) (C.sndToSum a) ≤
            C.approxScaleENorm s ∞ (C.sndToSum a) := by
          rw [C.approxScaleENorm_eq_strict hs]; simp only [ENNReal.top_ne_zero, ↓reduceIte]
          exact le_iSup₂_of_le (c * 2 ^ j) hr_pos le_rfl
        have hfin := (C.mem_approxScaleSubgroup_iff.mp ha).ne
        have h2 := (hinterval j (c * 2 ^ j) hr_mem).trans (by gcongr :
          ENNReal.ofReal ((2 / c) ^ s * M) *
            (ENNReal.ofReal ((c * 2 ^ j) ^ s) * C.eFunctionalStrict (c * 2 ^ j) (C.sndToSum a)) ≤
          ENNReal.ofReal ((2 / c) ^ s * M) * C.approxScaleENorm s ∞ (C.sndToSum a))
        rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
        exact h2.trans (le_max_right _ _)
    · have hτr : 0 < τ.toReal := ENNReal.toReal_pos hτ0 hτtop
      rw [memℓp_gen_iff hτr]
      have htsum_le : ENNReal.ofReal (Real.log 2) *
            ∑' j : ℕ, (ENNReal.ofReal (2 ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖b (j + 1)‖)) ^ τ.toReal ≤
          (ENNReal.ofReal ((2 / c) ^ s * M)) ^ τ.toReal *
            ∫⁻ r, (ENNReal.ofReal (r ^ s) * C.eFunctionalStrict r (C.sndToSum a)) ^ τ.toReal
              ∂TauCeti.multHaar := by
        have hmain := TauCeti.ofReal_mul_tsum_le_lintegral_multHaar (b := (2 : ℝ)) (c := c) (μ := 1)
          one_le_two hc_pos (f := fun r ↦
            (ENNReal.ofReal ((2 / c) ^ s * M) *
              (ENNReal.ofReal (r ^ s) * C.eFunctionalStrict r (C.sndToSum a))) ^ τ.toReal)
          (g := fun j ↦ (ENNReal.ofReal (2 ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖b (j + 1)‖)) ^ τ.toReal)
          fun j r hr ↦ by
            have hrm : r ∈ Ico (c * 2 ^ j) (c * 2 ^ (j + 1)) := by
              rwa [one_mul, abs_one, Real.rpow_natCast, Real.rpow_add two_pos, Real.rpow_natCast,
                Real.rpow_one, ← pow_succ] at hr
            exact ENNReal.rpow_le_rpow (hinterval j r hrm) hτr.le
        simp only [abs_one, one_mul] at hmain
        refine hmain.trans_eq ?_
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hτr.le]
        exact lintegral_const_mul _ (((ENNReal.measurable_ofReal.comp
          (measurable_id.pow_const s)).pow_const _).mul
            ((C.measurable_eFunctionalStrict _).pow_const _))
      have hint_lt : ∫⁻ r, (ENNReal.ofReal (r ^ s) * C.eFunctionalStrict r (C.sndToSum a)) ^
          τ.toReal ∂TauCeti.multHaar < ∞ := by
        have heq := C.approxScaleENorm_eq_strict hs τ (C.sndToSum a)
        simp only [hτ0, hτtop, ↓reduceIte] at heq
        have hE_lt : _ < ∞ := heq ▸ C.mem_approxScaleSubgroup_iff.mp ha
        by_contra htop; rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hτr)] at hE_lt
        exact lt_irrefl ∞ hE_lt
      have htsum_lt : ∑' j : ℕ,
          ENNReal.ofReal ((2 ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖b (j + 1)‖) ^ τ.toReal) < ∞ := by
        have hlog : ENNReal.ofReal (Real.log 2) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne'
        have hprod_lt : ENNReal.ofReal (Real.log 2) *
            ∑' j : ℕ, (ENNReal.ofReal (2 ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖b (j + 1)‖)) ^ τ.toReal <
            ∞ := htsum_le.trans_lt (ENNReal.mul_lt_top
              (ENNReal.rpow_lt_top_of_nonneg hτr.le ENNReal.ofReal_ne_top) hint_lt)
        have hsum_lt : ∑' j : ℕ,
            (ENNReal.ofReal (2 ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖b (j + 1)‖)) ^ τ.toReal < ∞ := by
          by_contra htop; rw [not_lt, top_le_iff] at htop
          rw [htop, ENNReal.mul_top hlog] at hprod_lt; exact lt_irrefl ∞ hprod_lt
        have htsum_eq : ∑' j : ℕ,
              ENNReal.ofReal ((2 ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖b (j + 1)‖) ^ τ.toReal) =
            ∑' j : ℕ,
              (ENNReal.ofReal (2 ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖b (j + 1)‖)) ^ τ.toReal :=
          tsum_congr fun j ↦ (ENNReal.ofReal_rpow_of_nonneg (by positivity) hτr.le).symm
        exact htsum_eq ▸ hsum_lt
      have hs1 : Summable fun j : ℕ ↦
          ‖2 ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖b (j + 1)‖‖ ^ τ.toReal := by
        let g : ℕ → NNReal := fun j ↦
          ⟨(2 ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖b (j + 1)‖) ^ τ.toReal, by positivity⟩
        have htsum_coe : ∑' j : ℕ, (g j : ℝ≥0∞) < ∞ := by
          rw [show (fun j : ℕ ↦ (g j : ℝ≥0∞)) = fun j ↦
              ENNReal.ofReal ((2 ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖b (j + 1)‖) ^ τ.toReal) from
            funext fun j ↦ (ENNReal.ofReal_coe_nnreal (p := g j)).symm]
          exact htsum_lt
        have hg_sum := ENNReal.tsum_coe_ne_top_iff_summable.mp htsum_coe.ne
        exact (NNReal.summable_coe.mpr hg_sum).congr fun j ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; rfl
      exact (summable_nat_add_iff 1).mp hs1
  refine ⟨hmemBesov, fun u hu ↦ ?_⟩
  have hub : ∀ j : ℕ, u.block j = b j := fun j ↦
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        TauCeti.BesovSpace.coe_block, hu, ← hb j]
  rw [besovQuasiNorm_def]
  rcases eq_or_ne τ ∞ with rfl | hτtop
  · simp only [↓reduceIte, besovSumModulus, mul_one, one_mul]
    have h0_le : 2 ^ (s * (0 : ℝ)) * ‖u.block 0‖ ≤
        M * ‖a‖ + (2 / c) ^ s * M * (C.approxScaleENorm s ∞ (C.sndToSum a)).toReal := by
      simpa [hub 0] using (hb_norm 0).trans (le_add_of_nonneg_right (by positivity))
    refine ciSup_le fun k ↦ ?_
    rcases k with _ | j
    · simpa using h0_le
    · have hr_mem : c * 2 ^ j ∈ Ico (c * 2 ^ j) (c * 2 ^ (j + 1)) :=
        ⟨le_rfl, mul_lt_mul_of_pos_left (by simp [pow_succ]) hc_pos⟩
      have hr_pos : 0 < c * 2 ^ j := mul_pos hc_pos (pow_pos two_pos j)
      have h1 := hinterval j (c * 2 ^ j) hr_mem
      have hsup : ENNReal.ofReal ((c * 2 ^ j) ^ s) *
            C.eFunctionalStrict (c * 2 ^ j) (C.sndToSum a) ≤
          C.approxScaleENorm s ∞ (C.sndToSum a) := by
        rw [C.approxScaleENorm_eq_strict hs]
        simp only [ENNReal.top_ne_zero, ↓reduceIte]
        exact le_iSup₂_of_le (c * 2 ^ j) hr_pos le_rfl
      have hfin : C.approxScaleENorm s ∞ (C.sndToSum a) ≠ ∞ :=
        (C.mem_approxScaleSubgroup_iff.mp ha).ne
      have h2 := h1.trans (by gcongr : ENNReal.ofReal ((2 / c) ^ s * M) *
        (ENNReal.ofReal ((c * 2 ^ j) ^ s) * C.eFunctionalStrict (c * 2 ^ j) (C.sndToSum a)) ≤
        ENNReal.ofReal ((2 / c) ^ s * M) * C.approxScaleENorm s ∞ (C.sndToSum a))
      rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
      rw [hub (j + 1)]
      exact h2.trans (le_add_of_nonneg_left (by positivity))
  · have hτr : 0 < τ.toReal := ENNReal.toReal_pos hτ0 hτtop
    simp only [hτtop, ↓reduceIte]
    have hsumm : Summable fun j : ℕ ↦ (2 ^ (s * (j : ℝ)) * ‖u.block j‖) ^ τ.toReal := by
      have hm := (memℓp_gen_iff hτr).mp (lp.memℓp u.weightedBlocks)
      refine hm.congr fun j ↦ ?_
      rw [u.norm_weightedBlocks_apply]
    have hsplit := hsumm.tsum_eq_zero_add
    have htail_le : ∑' j : ℕ, (2 ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖u.block (j + 1)‖) ^ τ.toReal ≤
        ((2 / c) ^ s * M * (Real.log 2) ^ (-τ.toReal⁻¹) *
          (C.approxScaleENorm s τ (C.sndToSum a)).toReal) ^ τ.toReal := by
      have hmain := TauCeti.ofReal_mul_tsum_le_lintegral_multHaar (b := (2 : ℝ)) (c := c) (μ := 1)
        one_le_two hc_pos (f := fun r ↦
          (ENNReal.ofReal ((2 / c) ^ s * M) *
            (ENNReal.ofReal (r ^ s) * C.eFunctionalStrict r (C.sndToSum a))) ^ τ.toReal)
        (g := fun j ↦ (ENNReal.ofReal (2 ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖b (j + 1)‖)) ^ τ.toReal)
        fun j r hr ↦ by
          have hrm : r ∈ Ico (c * 2 ^ j) (c * 2 ^ (j + 1)) := by
            rwa [one_mul, abs_one, Real.rpow_natCast, Real.rpow_add two_pos, Real.rpow_natCast,
              Real.rpow_one, ← pow_succ] at hr
          exact ENNReal.rpow_le_rpow (hinterval j r hrm) hτr.le
      simp only [abs_one, one_mul] at hmain
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hτr.le] at hmain
      have hconst : ∫⁻ r, ENNReal.ofReal ((2 / c) ^ s * M) ^ τ.toReal *
            (ENNReal.ofReal (r ^ s) ^ τ.toReal *
              C.eFunctionalStrict r (C.sndToSum a) ^ τ.toReal) ∂TauCeti.multHaar =
          ENNReal.ofReal ((2 / c) ^ s * M) ^ τ.toReal *
            ∫⁻ r, ENNReal.ofReal (r ^ s) ^ τ.toReal *
              C.eFunctionalStrict r (C.sndToSum a) ^ τ.toReal ∂TauCeti.multHaar :=
        lintegral_const_mul _ (((ENNReal.measurable_ofReal.comp
          (measurable_id.pow_const s)).pow_const _).mul
            ((C.measurable_eFunctionalStrict _).pow_const _))
      rw [hconst] at hmain
      have hE_eq : ∫⁻ r, ENNReal.ofReal (r ^ s) ^ τ.toReal *
            C.eFunctionalStrict r (C.sndToSum a) ^ τ.toReal ∂TauCeti.multHaar =
          ENNReal.ofReal ((C.approxScaleENorm s τ (C.sndToSum a)).toReal ^ τ.toReal) := by
        have heq := C.approxScaleENorm_eq_strict hs τ (C.sndToSum a)
        simp only [hτ0, hτtop, ↓reduceIte] at heq
        have hpow := congrArg (· ^ τ.toReal) heq
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hτr.ne', ENNReal.rpow_one] at hpow
        simp_rw [← ENNReal.mul_rpow_of_nonneg _ _ hτr.le]
        conv_lhs => rw [← hpow,
          ← ENNReal.ofReal_toReal (C.mem_approxScaleSubgroup_iff.mp ha).ne,
          ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hτr.le]
      rw [hE_eq] at hmain
      have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
      have htsum_eq : ∑' j : ℕ,
          (ENNReal.ofReal (2 ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖b (j + 1)‖)) ^ τ.toReal =
          ENNReal.ofReal (∑' j : ℕ,
            (2 ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖u.block (j + 1)‖) ^ τ.toReal) := by
        have hsumm1 : Summable fun j : ℕ ↦
            (2 ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖u.block (j + 1)‖) ^ τ.toReal :=
          (summable_nat_add_iff 1).mpr hsumm
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm1]
        refine tsum_congr fun j ↦ ?_
        rw [hub (j + 1), ENNReal.ofReal_rpow_of_nonneg (by positivity) hτr.le]
      rw [htsum_eq, ENNReal.ofReal_rpow_of_nonneg (by positivity) hτr.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmain
      have hlog_inv : ∑' j : ℕ, (2 ^ (s * ((j + 1 : ℕ) : ℝ)) * ‖u.block (j + 1)‖) ^ τ.toReal ≤
          (Real.log 2)⁻¹ *
            (((2 / c) ^ s * M) ^ τ.toReal * (C.approxScaleENorm s τ (C.sndToSum a)).toReal ^
              τ.toReal) := by
        have hmul := mul_le_mul_of_nonneg_left hmain (inv_pos.mpr hlog).le
        rwa [← mul_assoc, inv_mul_cancel₀ hlog.ne', one_mul] at hmul
      refine hlog_inv.trans_eq ?_
      conv_rhs =>
        rw [Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hlog.le, neg_mul, inv_mul_cancel₀ hτr.ne', Real.rpow_neg_one]
      ring
    have h0_le' : (2 ^ (s * ((0 : ℕ) : ℝ)) * ‖u.block 0‖) ^ τ.toReal ≤ (M * ‖a‖) ^ τ.toReal := by
      simpa only [Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul, hub 0] using
        Real.rpow_le_rpow (norm_nonneg _) (hb_norm 0) hτr.le
    have htot : (∑' j : ℕ, (2 ^ (s * (j : ℝ)) * ‖u.block j‖) ^ τ.toReal) ^ (1 / τ.toReal) ≤
        ((M * ‖a‖) ^ τ.toReal +
          ((2 / c) ^ s * M * (Real.log 2) ^ (-τ.toReal⁻¹) *
            (C.approxScaleENorm s τ (C.sndToSum a)).toReal) ^ τ.toReal) ^ (1 / τ.toReal) := by
      refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (one_div_pos.mpr hτr).le
      rw [hsplit]; exact add_le_add h0_le' htail_le
    exact htot.trans (rpow_add_rpow_inv_le hτ0 hτtop (by positivity) (by positivity))

private lemma finset_sum_rpow_le_sum_rpow {ι : Type*} (S : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ S, 0 ≤ f i) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑ i ∈ S, f i) ^ r ≤ ∑ i ∈ S, f i ^ r := by
  classical
  induction S using Finset.induction with
  | empty => simp [Real.zero_rpow hr0.ne']
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a S)
    have hS0 : 0 ≤ ∑ i ∈ S, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (Real.rpow_add_le_add_rpow ha0 hS0 hr0.le hr1).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma tsum_rpow_le_tsum_rpow_of_le_one {f : ℕ → ℝ} (hf : ∀ n : ℕ, 0 ≤ f n)
    (hs1 : Summable f) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hsr : Summable fun n ↦ f n ^ r) :
    (∑' n : ℕ, f n) ^ r ≤ ∑' n : ℕ, f n ^ r := by
  have hfin : ∀ N : ℕ, (∑ n ∈ Finset.range N, f n) ^ r ≤ ∑' n : ℕ, f n ^ r := fun N ↦
    (finset_sum_rpow_le_sum_rpow (Finset.range N) (fun n _ ↦ hf n) hr0 hr1).trans
      (hsr.sum_le_tsum (Finset.range N) fun n _ ↦ Real.rpow_nonneg (hf n) r)
  have htend : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, f n) ^ r) atTop
      (𝓝 ((∑' n : ℕ, f n) ^ r)) :=
    (Real.continuousAt_rpow_const (∑' n : ℕ, f n) r (Or.inr hr0.le)).tendsto.comp
      hs1.hasSum.tendsto_sum_nat
  exact le_of_tendsto htend (.of_forall hfin)

private lemma tsum_two_rpow_succ {a : ℝ} (ha : a < 0) :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ (a * ((k + 1 : ℕ) : ℝ))) ∧
      ∑' k : ℕ, (2 : ℝ) ^ (a * ((k + 1 : ℕ) : ℝ)) = 2 ^ a / (1 - 2 ^ a) := by
  have hlt : (2 : ℝ) ^ a < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ha
  have heq : (fun k : ℕ ↦ (2 : ℝ) ^ (a * ((k + 1 : ℕ) : ℝ))) =
      fun k ↦ 2 ^ a * (2 ^ a) ^ k := by
    ext k
    rw [← Real.rpow_natCast ((2 : ℝ) ^ a) k, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
    congr 1; push_cast; ring
  rw [heq]
  exact ⟨(summable_geometric_of_lt_one (by positivity) hlt).mul_left _,
    by rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt]; ring⟩

private lemma besov_tail_rpow_sum_le {s r Q : ℝ} (hs : 0 < s) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hQ : 0 ≤ Q) {w : ℕ → ℝ} (hw_nn : ∀ m, 0 ≤ w m) (hw_le : ∀ m, w m ≤ Q)
    (hw_sum : Summable fun m : ℕ ↦ w m ^ r) (hw_Q : ∑' m : ℕ, w m ^ r = Q ^ r) :
    ∑' j : ℕ, ENNReal.ofReal ((∑' k : ℕ, 2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * w (j + 1 + k)) ^ r) ≤
      ENNReal.ofReal ((2 ^ (-s * r) / (1 - 2 ^ (-s * r))) * Q ^ r) := by
  have hs_neg : -s < 0 := neg_lt_zero.mpr hs
  have hsr_neg : -s * r < 0 := mul_neg_of_neg_of_pos hs_neg hr0
  have hr_lt : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hs_neg
  have hsr_lt : (2 : ℝ) ^ (-s * r) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hsr_neg
  have hV_rpow_le : ∀ j : ℕ,
      ENNReal.ofReal ((∑' k : ℕ, 2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * w (j + 1 + k)) ^ r) ≤
        ∑' k : ℕ, ENNReal.ofReal (2 ^ (-s * r * ((k + 1 : ℕ) : ℝ))) *
          ENNReal.ofReal (w (j + 1 + k) ^ r) := fun j ↦ by
    let t : ℕ → ℝ := fun k ↦ 2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * w (j + 1 + k)
    have ht_nn : ∀ k : ℕ, 0 ≤ t k := fun k ↦ mul_nonneg (by positivity) (hw_nn _)
    have ht_bd : ∀ k : ℕ, t k ≤ (2 ^ (-s) * Q) * (2 ^ (-s)) ^ k := fun k ↦ by
      dsimp only [t]
      calc 2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * w (j + 1 + k)
          ≤ 2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * Q := mul_le_mul_of_nonneg_left (hw_le _) (by positivity)
        _ = (2 ^ (-s) * Q) * (2 ^ (-s)) ^ k := by
            rw [← Real.rpow_natCast (2 ^ (-s)) k, ← Real.rpow_mul zero_le_two, mul_right_comm,
              ← Real.rpow_add two_pos]
            congr 2; push_cast; ring
    have ht_sum : Summable t :=
      Summable.of_nonneg_of_le ht_nn ht_bd
        ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _)
    have htr_bd : ∀ k : ℕ, t k ^ r ≤
        (2 ^ (-s * r) * Q ^ r) * (2 ^ (-s * r)) ^ k := fun k ↦ by
      calc t k ^ r
          ≤ ((2 ^ (-s) * Q) * (2 ^ (-s)) ^ k) ^ r :=
            Real.rpow_le_rpow (ht_nn k) (ht_bd k) hr0.le
        _ = (2 ^ (-s * r) * Q ^ r) * (2 ^ (-s * r)) ^ k := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) hQ, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) k, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-s * r)) k,
              ← Real.rpow_mul zero_le_two, mul_assoc (-s) (k : ℝ) r,
              mul_comm (k : ℝ) r, ← mul_assoc (-s) r (k : ℝ)]
    have htr_sum : Summable fun k : ℕ ↦ t k ^ r :=
      Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (ht_nn k) _) htr_bd
        ((summable_geometric_of_lt_one (by positivity) hsr_lt).mul_left _)
    have hreal := tsum_rpow_le_tsum_rpow_of_le_one ht_nn ht_sum hr0 hr1 htr_sum
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ Real.rpow_nonneg (ht_nn k) _) htr_sum]
    refine tsum_congr fun k ↦ ?_
    dsimp only [t]
    rw [Real.mul_rpow (by positivity) (hw_nn _), ← Real.rpow_mul zero_le_two,
      ENNReal.ofReal_mul (by positivity), mul_assoc (-s), mul_comm ((k + 1 : ℕ) : ℝ) r,
      ← mul_assoc (-s) r]
  have hshift_le : ∀ k : ℕ, ∑' j : ℕ, ENNReal.ofReal (w (j + 1 + k) ^ r) ≤
      ENNReal.ofReal (Q ^ r) := fun k ↦ by
    have heq : (fun j : ℕ ↦ w (j + 1 + k) ^ r) = fun j ↦ w (j + (1 + k)) ^ r := by
      ext j; rw [Nat.add_assoc]
    have hshift : Summable fun j : ℕ ↦ w (j + 1 + k) ^ r := by
      rw [heq]; exact (summable_nat_add_iff (1 + k)).mpr hw_sum
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ Real.rpow_nonneg (hw_nn _) r) hshift]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hw_Q, show ∑' j : ℕ, w (j + 1 + k) ^ r = ∑' j : ℕ, w (j + (1 + k)) ^ r from
      tsum_congr fun j ↦ by rw [Nat.add_assoc]]
    have hsum_k := hw_sum.sum_add_tsum_nat_add (1 + k)
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (1 + k)) ↦
      Real.rpow_nonneg (hw_nn i) r]
  obtain ⟨hgeom_sum, hgeom_val⟩ := tsum_two_rpow_succ hsr_neg
  have hgeom_nn : 0 ≤ (2 : ℝ) ^ (-s * r) / (1 - (2 : ℝ) ^ (-s * r)) :=
    div_nonneg (Real.rpow_nonneg zero_le_two _) (sub_nonneg.mpr hsr_lt.le)
  calc ∑' j : ℕ, ENNReal.ofReal ((∑' k : ℕ, 2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * w (j + 1 + k)) ^ r)
      ≤ ∑' j : ℕ, ∑' k : ℕ, ENNReal.ofReal (2 ^ (-s * r * ((k + 1 : ℕ) : ℝ))) *
          ENNReal.ofReal (w (j + 1 + k) ^ r) := tsum_le_tsum hV_rpow_le
    _ = ∑' k : ℕ, ∑' j : ℕ, ENNReal.ofReal (2 ^ (-s * r * ((k + 1 : ℕ) : ℝ))) *
          ENNReal.ofReal (w (j + 1 + k) ^ r) := tsum_comm
    _ = ∑' k : ℕ, ENNReal.ofReal (2 ^ (-s * r * ((k + 1 : ℕ) : ℝ))) *
          ∑' j : ℕ, ENNReal.ofReal (w (j + 1 + k) ^ r) :=
          tsum_congr fun k ↦ ENNReal.tsum_mul_left
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 ^ (-s * r * ((k + 1 : ℕ) : ℝ))) * ENNReal.ofReal (Q ^ r) :=
          tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_left (hshift_le k) zero_le
    _ = ENNReal.ofReal ((2 ^ (-s * r) / (1 - 2 ^ (-s * r))) * Q ^ r) := by
          rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            hgeom_sum, hgeom_val, ← ENNReal.ofReal_mul hgeom_nn]

private lemma besov_rpow_k2_identity {A B G Q r : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hG : 0 ≤ G)
    (hQ : 0 ≤ Q) (hr : 0 < r) :
    B * A ^ r * (G * Q ^ r) = ((A * B ^ r⁻¹ * G ^ r⁻¹) * Q) ^ r := by
  have h1 : (B ^ r⁻¹) ^ r = B := by
    rw [← Real.rpow_mul hB.le, inv_mul_cancel₀ hr.ne', Real.rpow_one]
  have h2 : (G ^ r⁻¹) ^ r = G := by rw [← Real.rpow_mul hG, inv_mul_cancel₀ hr.ne', Real.rpow_one]
  rw [Real.mul_rpow (by positivity) hQ, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hA (by positivity), h1, h2]
  ring

private lemma besov_norm_and_eFunctional_bounds {d : ℕ} {hd : 0 < d} {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] {hp_top : p ≠ ∞} {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ0 : τ ≠ 0)
    (φ : ContDiffBump (0 : Euc d)) (a : Lp ℂ p (volume : Measure (Euc d)))
    (u : TauCeti.BesovSpace ℂ φ s p τ) (hu : u.toDistr = (a : 𝓢'(Euc d, ℂ))) :
    ‖a‖ ≤ (1 - 2 ^ (-s))⁻¹ * besovQuasiNorm u ∧
      (∀ (j : ℕ) {t : ℝ}, 2 * Real.pi * φ.rOut * 2 ^ j ≤ t →
        (expTypeLpCouple d hd p hp_top).eFunctional t
            ((expTypeLpCouple d hd p hp_top).sndToSum a) ≤
          ENNReal.ofReal (∑' k : ℕ, ‖u.block (j + 1 + k)‖)) ∧
      (∀ {t : ℝ}, 0 ≤ t →
        (expTypeLpCouple d hd p hp_top).eFunctional t
            ((expTypeLpCouple d hd p hp_top).sndToSum a) ≤
          ENNReal.ofReal ‖a‖) := by
  let C := expTypeLpCouple d hd p hp_top
  let R₀ : ℝ := 2 * Real.pi * φ.rOut
  have hR₀_pos : 0 < R₀ := by have := φ.rOut_pos; positivity
  have hr_lt : (2 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs)
  let Q : ℝ := besovQuasiNorm u
  have hblock_bd : ∀ k : ℕ, ‖u.block k‖ ≤ Q * ((2 : ℝ) ^ (-s)) ^ k := fun k ↦ by
    have hk := rpow_mul_norm_block_le_besovQuasiNorm hτ0 u k
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) k, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2)]
    have hmul : (2 : ℝ) ^ (-s * (k : ℝ)) * ((2 : ℝ) ^ (s * (k : ℝ)) * ‖u.block k‖) ≤
        (2 : ℝ) ^ (-s * (k : ℝ)) * Q := mul_le_mul_of_nonneg_left hk (by positivity)
    have h1 : (2 : ℝ) ^ (-s * (k : ℝ)) * (2 : ℝ) ^ (s * (k : ℝ)) = 1 := by
      rw [← Real.rpow_add two_pos, show -s * (k : ℝ) + s * (k : ℝ) = 0 by ring, Real.rpow_zero]
    rw [← mul_assoc, h1, one_mul, mul_comm ((2 : ℝ) ^ (-s * (k : ℝ))) Q] at hmul
    exact hmul
  have hsumm_norm : Summable fun k : ℕ ↦ ‖u.block k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hblock_bd
      ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left Q)
  have hsumm : Summable u.block := hsumm_norm.of_norm
  have hhasSum : HasSum u.block a := by
    have ha' := hsumm.hasSum
    set a' := ∑' k : ℕ, u.block k
    have hlim' : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (u.block k : 𝓢'(Euc d, ℂ))) atTop
        (𝓝 (a' : 𝓢'(Euc d, ℂ))) := by
      have ht := ((Lp.toTemperedDistributionCLM ℂ (volume : Measure (Euc d)) p).continuous.tendsto
        a').comp ha'.tendsto_sum_nat
      simpa only [Function.comp_def, map_sum, ContinuousLinearMap.coe_coe,
        Lp.toTemperedDistributionCLM_apply] using ht
    have hlim_a : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (u.block k : 𝓢'(Euc d, ℂ))) atTop
        (𝓝 (a : 𝓢'(Euc d, ℂ))) := by
      simp_rw [u.coe_block, hu]
      exact TemperedDistribution.tendsto_sum_littlewoodPaleyBlock φ (a : 𝓢'(Euc d, ℂ))
    have heqS : (a' : 𝓢'(Euc d, ℂ)) = (a : 𝓢'(Euc d, ℂ)) := tendsto_nhds_unique hlim' hlim_a
    have heq : a' = a :=
      LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot <| by
        simpa only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply] using heqS
    exact heq ▸ ha'
  have ha_le : ‖a‖ ≤ (1 - 2 ^ (-s))⁻¹ * Q := by
    have htsum_eq : a = ∑' k : ℕ, u.block k := hhasSum.tsum_eq.symm
    calc ‖a‖ = ‖∑' k : ℕ, u.block k‖ := by rw [htsum_eq]
      _ ≤ ∑' k : ℕ, ‖u.block k‖ := norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' k : ℕ, Q * ((2 : ℝ) ^ (-s)) ^ k :=
          hsumm_norm.tsum_le_tsum hblock_bd
            ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left Q)
      _ = (1 - 2 ^ (-s))⁻¹ * Q := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr_lt, mul_comm]
  let S : ℕ → Lp ℂ p (volume : Measure (Euc d)) := fun j ↦ ∑ k ∈ Finset.range (j + 1), u.block k
  have hS_band : ∀ j : ℕ, S j ∈ expTypeBandSubgroup d p (R₀ * 2 ^ j) := fun j ↦ by
    refine (expTypeBandSubgroup d p (R₀ * 2 ^ j)).sum_mem fun k hk ↦ ?_
    have hk_le : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hvan : Distribution.IsVanishingOn (𝓕 (u.block k : 𝓢'(Euc d, ℂ)) : 𝓢'(Euc d, ℂ))
        (Metric.closedBall (0 : Euc d) ((2 * Real.pi * 2 ^ k * φ.rOut) / (2 * Real.pi)))ᶜ := by
      rw [u.coe_block, show 2 * Real.pi * 2 ^ k * φ.rOut / (2 * Real.pi) = 2 ^ k * φ.rOut by
        field_simp [Real.two_pi_pos.ne']]
      exact TemperedDistribution.isVanishingOn_fourier_littlewoodPaleyBlock φ k u.toDistr
    have hband_k := (Complex.isVanishingOn_fourier_iff_exists_hasExpTypeOnBand
      (by have := φ.rOut_pos; positivity : 0 ≤ 2 * Real.pi * 2 ^ k * φ.rOut)
      (u.block k)).mp hvan
    refine expTypeBandSubgroup_mono ?_ ((mem_expTypeBandSubgroup_iff).mpr hband_k)
    have h2_le : (2 : ℝ) ^ k ≤ 2 ^ j := pow_le_pow_right₀ one_le_two hk_le
    calc 2 * Real.pi * 2 ^ k * φ.rOut = R₀ * 2 ^ k := by dsimp [R₀]; ring
      _ ≤ R₀ * 2 ^ j := mul_le_mul_of_nonneg_left h2_le hR₀_pos.le
  have htail_bd : ∀ j : ℕ, ‖a - S j‖ ≤ ∑' k : ℕ, ‖u.block (j + 1 + k)‖ := fun j ↦ by
    have hsum_split :
        ∑ k ∈ Finset.range (j + 1), u.block k + ∑' k : ℕ, u.block (k + (j + 1)) = a :=
      (hsumm.sum_add_tsum_nat_add (j + 1)).trans hhasSum.tsum_eq
    have hdiff : a - S j = ∑' k : ℕ, u.block (k + (j + 1)) := (eq_sub_of_add_eq' hsum_split).symm
    have hnorm_le : ‖a - S j‖ ≤ ∑' k : ℕ, ‖u.block (k + (j + 1))‖ := by
      rw [hdiff]
      exact norm_tsum_le_tsum_norm ((summable_nat_add_iff (j + 1)).mpr hsumm_norm)
    refine hnorm_le.trans_eq (tsum_congr fun k ↦ ?_)
    rw [Nat.add_comm k (j + 1)]
  have hE_tail : ∀ (j : ℕ) {t : ℝ}, R₀ * 2 ^ j ≤ t →
      C.eFunctional t (C.sndToSum a) ≤ ENNReal.ofReal (∑' k : ℕ, ‖u.block (j + 1 + k)‖) := by
    intro j t ht
    have ht_nn : 0 ≤ t := le_trans (mul_nonneg hR₀_pos.le (by positivity)) ht
    let g₀ : ExpTypeSpace d p := ExpTypeSpace.ofBand (by positivity) (hS_band j)
    have hdecomp : C.fstToSum g₀ + C.sndToSum (a - S j) = C.sndToSum a := by
      ext1; simp [C, g₀]
    have hg₀ : ‖g₀‖ ≤ t :=
      (expTypeRadius_le_of_mem (by positivity) (hS_band j)).trans ht
    exact (C.eFunctional_le_of_decomp hdecomp hg₀).trans (ENNReal.ofReal_le_ofReal (htail_bd j))
  have hE_zero : ∀ {t : ℝ}, 0 ≤ t → C.eFunctional t (C.sndToSum a) ≤ ENNReal.ofReal ‖a‖ := by
    intro t ht
    have hdecomp : C.fstToSum (0 : ExpTypeSpace d p) + C.sndToSum a = C.sndToSum a := by
      ext1; simp [C]
    exact C.eFunctional_le_of_decomp hdecomp (by simpa [ExpTypeSpace.norm_def] using ht)
  exact ⟨ha_le, hE_tail, hE_zero⟩

private lemma ici_subset_iUnion_dyadic {R₀ : ℝ} (hR₀ : 0 < R₀) :
    Ici R₀ ⊆ ⋃ j : ℕ, Ico (R₀ * 2 ^ j) (R₀ * 2 ^ (j + 1)) := by
  intro t ht
  obtain ⟨N, hN⟩ := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (t / R₀)
    |>.exists
  have hex : ∃ m : ℕ, t < R₀ * 2 ^ (m + 1) := by
    refine ⟨N, ?_⟩
    calc t = R₀ * (t / R₀) := by field_simp [hR₀.ne']
      _ ≤ R₀ * 2 ^ N := mul_le_mul_of_nonneg_left hN hR₀.le
      _ < R₀ * 2 ^ (N + 1) := mul_lt_mul_of_pos_left (by simp [pow_succ]) hR₀
  classical
  let m := Nat.find hex
  have hm : t < R₀ * 2 ^ (m + 1) := Nat.find_spec hex
  have hm_low : R₀ * 2 ^ m ≤ t := by
    rcases hm_eq : m with _ | m'
    · simpa using ht
    · exact not_lt.mp (Nat.find_min hex (by change m' < m; rw [hm_eq]; exact Nat.lt_succ_self m'))
  exact mem_iUnion.mpr ⟨m, hm_low, hm⟩

private lemma besov_dyadic_const_props {d : ℕ} (φ : ContDiffBump (0 : Euc d)) {s : ℝ} (hs : 0 < s) :
    0 < 2 * Real.pi * φ.rOut ∧ (2 : ℝ) ^ (-s) < 1 ∧ 0 < 1 - (2 : ℝ) ^ (-s) ∧ 0 < Real.log 2 := by
  have hR₀ : 0 < 2 * Real.pi * φ.rOut := by have := φ.rOut_pos; positivity
  have hr : (2 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs)
  exact ⟨hR₀, hr, sub_pos.mpr hr, Real.log_pos one_lt_two⟩

private lemma mem_approxScale_besov_top {d : ℕ} {hd : 0 < d} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    {hp_top : p ≠ ∞} {s : ℝ} (hs : 0 < s) (φ : ContDiffBump (0 : Euc d))
    (a : Lp ℂ p (volume : Measure (Euc d))) (u : TauCeti.BesovSpace ℂ φ s p ∞)
    (hu : u.toDistr = (a : 𝓢'(Euc d, ℂ))) :
    let R₀ : ℝ := 2 * Real.pi * φ.rOut
    let k_top : ℝ := R₀ ^ s * (1 - 2 ^ (-s))⁻¹ + (2 * R₀) ^ s * (2 ^ (-s) / (1 - 2 ^ (-s)))
    (expTypeLpCouple d hd p hp_top).sndToSum a ∈
        (expTypeLpCouple d hd p hp_top).approxScaleSubgroup s ∞ ∧
      ‖a‖ ≤ (1 - 2 ^ (-s))⁻¹ * besovQuasiNorm u ∧
      ((expTypeLpCouple d hd p hp_top).approxScaleENorm s ∞
        ((expTypeLpCouple d hd p hp_top).sndToSum a)).toReal ≤ k_top * besovQuasiNorm u := by
  intro R₀ k_top
  let C := expTypeLpCouple d hd p hp_top
  obtain ⟨hR₀_pos, hr_lt, -, -⟩ := besov_dyadic_const_props φ hs
  obtain ⟨ha_le, hE_tail, hE_zero⟩ :=
    besov_norm_and_eFunctional_bounds (hd := hd) (hp_top := hp_top) hs ENNReal.top_ne_zero φ a u hu
  let Q : ℝ := besovQuasiNorm u
  have hQ_nn : 0 ≤ Q := besovQuasiNorm_nonneg u
  let w : ℕ → ℝ := fun m ↦ 2 ^ (s * (m : ℝ)) * ‖u.block m‖
  have htail_w : ∀ j : ℕ, 2 ^ (s * (j : ℝ)) * ∑' k : ℕ, ‖u.block (j + 1 + k)‖ =
      ∑' k : ℕ, 2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * w (j + 1 + k) := fun j ↦ by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [w]
    rw [← mul_assoc, ← Real.rpow_add two_pos]
    congr 2; push_cast; ring
  have hsup_le : C.approxScaleENorm s ∞ (C.sndToSum a) ≤ ENNReal.ofReal (k_top * Q) := by
    rw [C.approxScaleENorm_top]
    refine iSup₂_le fun t ht ↦ ?_
    by_cases htR : t ≤ R₀
    · calc ENNReal.ofReal (t ^ s) * C.eFunctional t (C.sndToSum a)
          ≤ ENNReal.ofReal (t ^ s) * ENNReal.ofReal ‖a‖ := by gcongr; exact hE_zero ht.le
        _ ≤ ENNReal.ofReal (R₀ ^ s * ((1 - 2 ^ (-s))⁻¹ * Q)) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le s)]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul (Real.rpow_le_rpow ht.le htR hs.le) ha_le
              (norm_nonneg a) (Real.rpow_nonneg hR₀_pos.le s))
        _ ≤ ENNReal.ofReal (k_top * Q) := by
            refine ENNReal.ofReal_le_ofReal ?_
            dsimp only [k_top]
            nlinarith [hQ_nn, show (0 : ℝ) ≤ (2 * R₀) ^ s * (2 ^ (-s) / (1 - 2 ^ (-s))) by
              have := sub_pos.mpr hr_lt; positivity]
    · obtain ⟨j, hj_low, hj_up⟩ :=
        mem_iUnion.mp (ici_subset_iUnion_dyadic hR₀_pos (le_of_not_ge htR))
      have ht_le : t ^ s ≤ (2 * R₀) ^ s * 2 ^ (s * (j : ℝ)) := by
        have h1 : t ≤ (2 * R₀) * 2 ^ j := by
          refine hj_up.le.trans_eq ?_; rw [pow_succ]; ring
        refine (Real.rpow_le_rpow ht.le h1 hs.le).trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) j,
          ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ) s]
      have hw_le : ∀ m : ℕ, w m ≤ Q := fun m ↦
        rpow_mul_norm_block_le_besovQuasiNorm ENNReal.top_ne_zero u m
      have hgeom_sum : ∑' k : ℕ, 2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * w (j + 1 + k) ≤
          (2 ^ (-s) / (1 - 2 ^ (-s))) * Q := by
        obtain ⟨hsumm_g, hval_g⟩ := tsum_two_rpow_succ (neg_lt_zero.mpr hs)
        have hsumm_w : Summable fun k : ℕ ↦ 2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * w (j + 1 + k) :=
          (hsumm_g.mul_right Q).of_nonneg_of_le (fun _ ↦ by positivity)
            fun k ↦ mul_le_mul_of_nonneg_left (hw_le _) (by positivity)
        calc ∑' k : ℕ, 2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * w (j + 1 + k)
            ≤ ∑' k : ℕ, 2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * Q :=
              hsumm_w.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left (hw_le _) (by positivity))
                (hsumm_g.mul_right Q)
          _ = (2 ^ (-s) / (1 - 2 ^ (-s))) * Q := by rw [tsum_mul_right, hval_g]
      calc ENNReal.ofReal (t ^ s) * C.eFunctional t (C.sndToSum a)
          ≤ ENNReal.ofReal (t ^ s) * ENNReal.ofReal (∑' k : ℕ, ‖u.block (j + 1 + k)‖) := by
            gcongr; exact hE_tail j hj_low
        _ = ENNReal.ofReal (t ^ s * ∑' k : ℕ, ‖u.block (j + 1 + k)‖) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le s)]
        _ ≤ ENNReal.ofReal ((2 * R₀) ^ s *
              (2 ^ (s * (j : ℝ)) * ∑' k : ℕ, ‖u.block (j + 1 + k)‖)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right ht_le (tsum_nonneg fun _ ↦ norm_nonneg _)
        _ ≤ ENNReal.ofReal ((2 * R₀) ^ s * ((2 ^ (-s) / (1 - 2 ^ (-s))) * Q)) := by
            rw [htail_w j]
            exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hgeom_sum (by positivity))
        _ ≤ ENNReal.ofReal (k_top * Q) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hnn : 0 ≤ R₀ ^ s * (1 - 2 ^ (-s))⁻¹ * Q := by
              have := Real.rpow_nonneg hR₀_pos.le s
              have := sub_pos.mpr hr_lt
              positivity
            dsimp only [k_top]; linarith
  have hmemA : C.sndToSum a ∈ C.approxScaleSubgroup s ∞ :=
    C.mem_approxScaleSubgroup_iff.mpr (hsup_le.trans_lt ENNReal.ofReal_lt_top)
  have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_le
  rw [ENNReal.toReal_ofReal (by
    have := sub_pos.mpr hr_lt
    dsimp only [k_top]; positivity)] at hle'
  exact ⟨hmemA, ha_le, hle'⟩

private lemma besov_finite_lintegral_split {d : ℕ} {hd : 0 < d} {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] {hp_top : p ≠ ∞} {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ0 : τ ≠ 0)
    (hτtop : τ ≠ ∞) (φ : ContDiffBump (0 : Euc d)) (a : Lp ℂ p (volume : Measure (Euc d)))
    (u : TauCeti.BesovSpace ℂ φ s p τ) (hu : u.toDistr = (a : 𝓢'(Euc d, ℂ))) :
    let C := expTypeLpCouple d hd p hp_top
    let R₀ : ℝ := 2 * Real.pi * φ.rOut
    let k₁ : ℝ := R₀ ^ s * (s * τ.toReal) ^ (-τ.toReal⁻¹) * (1 - 2 ^ (-s))⁻¹
    let w : ℕ → ℝ := fun m ↦ 2 ^ (s * (m : ℝ)) * ‖u.block m‖
    let V_fun : ℕ → ℝ := fun j ↦ ∑' k : ℕ, 2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * w (j + 1 + k)
    let g_int : ℝ → ℝ≥0∞ := fun t ↦
      (ENNReal.ofReal (t ^ s) * C.eFunctional t (C.sndToSum a)) ^ τ.toReal
    ‖a‖ ≤ (1 - 2 ^ (-s))⁻¹ * besovQuasiNorm u ∧
      (∫⁻ t, g_int t ∂TauCeti.multHaar ≤
        ENNReal.ofReal ((k₁ * besovQuasiNorm u) ^ τ.toReal) +
          ∑' j : ℕ, ENNReal.ofReal (Real.log 2) *
            ENNReal.ofReal (((2 * R₀) ^ s * V_fun j) ^ τ.toReal)) := by
  intro C R₀ k₁ w V_fun g_int
  have hR₀_pos : 0 < R₀ := by have := φ.rOut_pos; positivity
  have hτr : 0 < τ.toReal := ENNReal.toReal_pos hτ0 hτtop
  obtain ⟨ha_le, hE_tail, hE_zero⟩ :=
    besov_norm_and_eFunctional_bounds (hd := hd) (hp_top := hp_top) hs hτ0 φ a u hu
  have htail_w : ∀ j : ℕ, 2 ^ (s * (j : ℝ)) * ∑' k : ℕ, ‖u.block (j + 1 + k)‖ = V_fun j :=
    fun j ↦ by
      rw [← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      dsimp only [w]
      rw [← mul_assoc, ← Real.rpow_add two_pos]
      congr 2; push_cast; ring
  have hleft_int : ∫⁻ t in Iic R₀, g_int t ∂TauCeti.multHaar ≤
      ENNReal.ofReal ((k₁ * besovQuasiNorm u) ^ τ.toReal) := by
    have h1 : ∫⁻ t in Iic R₀, g_int t ∂TauCeti.multHaar ≤
        ENNReal.ofReal ((R₀ ^ s * (s * τ.toReal) ^ (-τ.toReal⁻¹) * ‖a‖) ^ τ.toReal) := by
      calc ∫⁻ t in Iic R₀, g_int t ∂TauCeti.multHaar
          ≤ ∫⁻ t in Iic R₀, (ENNReal.ofReal (t ^ s) * ENNReal.ofReal ‖a‖) ^ τ.toReal
              ∂TauCeti.multHaar := by
            refine setLIntegral_mono_ae' measurableSet_Iic ?_
            filter_upwards [TauCeti.ae_pos_multHaar] with t ht _
            dsimp only [g_int]; gcongr; exact hE_zero ht.le
        _ = ENNReal.ofReal (‖a‖ ^ τ.toReal) *
              ∫⁻ t in Iic R₀, ENNReal.ofReal (t ^ (s * τ.toReal)) ∂TauCeti.multHaar := by
            have hcongr : ∀ᵐ t ∂TauCeti.multHaar.restrict (Iic R₀),
                (ENNReal.ofReal (t ^ s) * ENNReal.ofReal ‖a‖) ^ τ.toReal =
                  ENNReal.ofReal (‖a‖ ^ τ.toReal) * ENNReal.ofReal (t ^ (s * τ.toReal)) := by
              filter_upwards [ae_restrict_of_ae TauCeti.ae_pos_multHaar] with t ht
              rw [ENNReal.mul_rpow_of_nonneg _ _ hτr.le,
                ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht s), ← Real.rpow_mul ht.le,
                ENNReal.ofReal_rpow_of_nonneg (norm_nonneg a) hτr.le, mul_comm]
            rw [lintegral_congr_ae hcongr, lintegral_const_mul _ (by fun_prop)]
        _ = ENNReal.ofReal ((R₀ ^ s * (s * τ.toReal) ^ (-τ.toReal⁻¹) * ‖a‖) ^ τ.toReal) := by
            have hR0s_nn : 0 ≤ R₀ ^ s := Real.rpow_nonneg hR₀_pos.le s
            have hst_pos : 0 < s * τ.toReal := mul_pos hs hτr
            rw [lintegral_Iic_rpow_multHaar_ex hR₀_pos hst_pos,
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg a) _)]
            congr 1
            rw [Real.mul_rpow (mul_nonneg hR0s_nn (Real.rpow_nonneg hst_pos.le _)) (norm_nonneg a),
              Real.mul_rpow hR0s_nn (Real.rpow_nonneg hst_pos.le _),
              ← Real.rpow_mul hR₀_pos.le, ← Real.rpow_mul hst_pos.le,
              neg_mul, inv_mul_cancel₀ hτr.ne', Real.rpow_neg_one]
            ring
    refine h1.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hτr.le))
    exact (mul_le_mul_of_nonneg_left ha_le (by positivity)).trans_eq (by dsimp only [k₁]; ring)
  have hV_nonneg : ∀ j : ℕ, 0 ≤ V_fun j := fun j ↦
    tsum_nonneg fun k ↦ mul_nonneg (by positivity) (mul_nonneg (by positivity) (norm_nonneg _))
  have hV_ico : ∀ j : ℕ, ∫⁻ t in Ico (R₀ * 2 ^ j) (R₀ * 2 ^ (j + 1)), g_int t ∂TauCeti.multHaar ≤
      ENNReal.ofReal (Real.log 2) * ENNReal.ofReal (((2 * R₀) ^ s * V_fun j) ^ τ.toReal) := by
    intro j
    have hIco_meas : TauCeti.multHaar (Ico (R₀ * 2 ^ j) (R₀ * 2 ^ (j + 1))) =
        ENNReal.ofReal (Real.log 2) := by
      have hm := TauCeti.multHaar_Ico_mul_rpow (b := (2 : ℝ)) one_le_two hR₀_pos (j : ℝ) 1
      simpa [abs_one, one_mul, Real.rpow_natCast, Real.rpow_add two_pos, pow_succ] using hm
    have hpt : ∀ t ∈ Ico (R₀ * 2 ^ j) (R₀ * 2 ^ (j + 1)),
        g_int t ≤ ENNReal.ofReal (((2 * R₀) ^ s * V_fun j) ^ τ.toReal) := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos hR₀_pos (pow_pos two_pos j)) ht.1
      have ht_pow : t ^ s ≤ (2 * R₀) ^ s * 2 ^ (s * (j : ℝ)) := by
        have h1 : t ≤ (2 * R₀) * 2 ^ j := by refine ht.2.le.trans_eq ?_; rw [pow_succ]; ring
        refine (Real.rpow_le_rpow ht_pos.le h1 hs.le).trans_eq ?_
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) j,
          ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ) s]
      have hprod : ENNReal.ofReal (t ^ s) * C.eFunctional t (C.sndToSum a) ≤
          ENNReal.ofReal ((2 * R₀) ^ s * V_fun j) := by
        refine (mul_le_mul_of_nonneg_left (hE_tail j ht.1) zero_le).trans ?_
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le s)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc t ^ s * ∑' k : ℕ, ‖u.block (j + 1 + k)‖
            ≤ (2 * R₀) ^ s * (2 ^ (s * (j : ℝ)) * ∑' k : ℕ, ‖u.block (j + 1 + k)‖) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right ht_pow (tsum_nonneg fun _ ↦ norm_nonneg _)
          _ = (2 * R₀) ^ s * V_fun j := by rw [htail_w j]
      rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity) (hV_nonneg j)) hτr.le]
      exact ENNReal.rpow_le_rpow hprod hτr.le
    calc ∫⁻ t in Ico (R₀ * 2 ^ j) (R₀ * 2 ^ (j + 1)), g_int t ∂TauCeti.multHaar
        ≤ ∫⁻ _ in Ico (R₀ * 2 ^ j) (R₀ * 2 ^ (j + 1)),
            ENNReal.ofReal (((2 * R₀) ^ s * V_fun j) ^ τ.toReal) ∂TauCeti.multHaar :=
          setLIntegral_mono_ae' measurableSet_Ico (.of_forall hpt)
      _ = ENNReal.ofReal (Real.log 2) * ENNReal.ofReal (((2 * R₀) ^ s * V_fun j) ^ τ.toReal) := by
          rw [setLIntegral_const, hIco_meas, mul_comm]
  have huniv : ∫⁻ t, g_int t ∂TauCeti.multHaar ≤
      (∫⁻ t in Iic R₀, g_int t ∂TauCeti.multHaar) +
        ∫⁻ t in Ici R₀, g_int t ∂TauCeti.multHaar := by
    rw [← lintegral_add_compl g_int measurableSet_Iic, compl_Iic]
    exact add_le_add le_rfl (lintegral_mono_set Ioi_subset_Ici_self)
  have hsub_int : ∫⁻ t in Ici R₀, g_int t ∂TauCeti.multHaar ≤
      ∑' j : ℕ, ENNReal.ofReal (Real.log 2) *
        ENNReal.ofReal (((2 * R₀) ^ s * V_fun j) ^ τ.toReal) :=
    ((lintegral_mono_set (ici_subset_iUnion_dyadic hR₀_pos)).trans (lintegral_iUnion_le _ _)).trans
      (tsum_le_tsum hV_ico)
  exact ⟨ha_le, huniv.trans (add_le_add hleft_int hsub_int)⟩

private lemma mem_approxScale_besov_ge_one {d : ℕ} {hd : 0 < d} {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] {hp_top : p ≠ ∞} {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ0 : τ ≠ 0)
    (hτtop : τ ≠ ∞) (hτ_ge1 : 1 ≤ τ.toReal) (φ : ContDiffBump (0 : Euc d))
    (a : Lp ℂ p (volume : Measure (Euc d))) (u : TauCeti.BesovSpace ℂ φ s p τ)
    (hu : u.toDistr = (a : 𝓢'(Euc d, ℂ))) :
    let R₀ : ℝ := 2 * Real.pi * φ.rOut
    let k₁ : ℝ := R₀ ^ s * (s * τ.toReal) ^ (-τ.toReal⁻¹) * (1 - 2 ^ (-s))⁻¹
    let k₂_ge : ℝ := (2 * R₀) ^ s * Real.log 2 ^ τ.toReal⁻¹ * (2 ^ (-s) / (1 - 2 ^ (-s)))
    (expTypeLpCouple d hd p hp_top).sndToSum a ∈
        (expTypeLpCouple d hd p hp_top).approxScaleSubgroup s τ ∧
      ‖a‖ ≤ (1 - 2 ^ (-s))⁻¹ * besovQuasiNorm u ∧
      ((expTypeLpCouple d hd p hp_top).approxScaleENorm s τ
        ((expTypeLpCouple d hd p hp_top).sndToSum a)).toReal ≤
        (k₁ + k₂_ge) * besovQuasiNorm u := by
  intro R₀ k₁ k₂_ge
  let C := expTypeLpCouple d hd p hp_top
  obtain ⟨hR₀_pos, hr_lt, h1r_pos, hlog_pos⟩ := besov_dyadic_const_props φ hs
  have hτr : 0 < τ.toReal := ENNReal.toReal_pos hτ0 hτtop
  have h1leτ : 1 ≤ τ := by
    rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top hτtop, ENNReal.toReal_one]
    exact hτ_ge1
  have : Fact (1 ≤ τ) := ⟨h1leτ⟩
  let Q : ℝ := besovQuasiNorm u
  have hQ_nn : 0 ≤ Q := besovQuasiNorm_nonneg u
  let w : ℕ → ℝ := fun m ↦ 2 ^ (s * (m : ℝ)) * ‖u.block m‖
  let V_fun : ℕ → ℝ := fun j ↦ ∑' k : ℕ, 2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * w (j + 1 + k)
  have hV_nonneg : ∀ j : ℕ, 0 ≤ V_fun j := fun j ↦
    tsum_nonneg fun k ↦ mul_nonneg (by positivity) (mul_nonneg (by positivity) (norm_nonneg _))
  have h2R₀_pos : 0 < (2 * R₀) ^ s := Real.rpow_pos_of_pos (mul_pos two_pos hR₀_pos) s
  obtain ⟨ha_le, hsplit_int⟩ :=
    besov_finite_lintegral_split (hd := hd) (hp_top := hp_top) hs hτ0 hτtop φ a u hu
  have hk₁_nn : 0 ≤ k₁ := by dsimp only [k₁]; positivity
  have hk₂_nn : 0 ≤ k₂_ge := by dsimp only [k₂_ge]; positivity
  let v_lp : ℕ → lp (fun _ : ℕ ↦ ℝ) τ := fun k ↦
    ⟨fun j ↦ 2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * w (j + 1 + k), by
      have hw_mem := (memℓp_gen_iff hτr).mp (lp.memℓp u.weightedBlocks)
      have hw_shift : Summable fun j : ℕ ↦ ‖w (j + 1 + k)‖ ^ τ.toReal := by
        have heq : (fun j : ℕ ↦ ‖w (j + 1 + k)‖ ^ τ.toReal) =
            fun j ↦ ‖u.weightedBlocks (j + (1 + k))‖ ^ τ.toReal := by
          ext j; simp only [w, u.norm_weightedBlocks_apply, add_assoc]
          rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (norm_nonneg _))]
        rw [heq]; exact (summable_nat_add_iff (1 + k)).mpr hw_mem
      refine show Memℓp (E := fun _ : ℕ ↦ ℝ) _ τ from (memℓp_gen_iff hτr).mpr ?_
      have hconst : (fun j : ℕ ↦ ‖2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * w (j + 1 + k)‖ ^ τ.toReal) =
          fun j : ℕ ↦ (2 ^ (-s * ((k + 1 : ℕ) : ℝ))) ^ τ.toReal *
            ‖w (j + 1 + k)‖ ^ τ.toReal := by
        ext j; rw [norm_mul, Real.norm_of_nonneg (by positivity),
          Real.mul_rpow (by positivity) (norm_nonneg _)]
      rw [hconst]; exact hw_shift.mul_left _⟩
  have hv_norm : ∀ k : ℕ, ‖v_lp k‖ ≤ 2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * Q := fun k ↦ by
    rw [lp.norm_eq_tsum_rpow hτr]
    have htsum : ∑' j : ℕ, ‖v_lp k j‖ ^ τ.toReal ≤
        (2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * Q) ^ τ.toReal := by
      have hconst : (fun j : ℕ ↦ ‖v_lp k j‖ ^ τ.toReal) =
          fun j : ℕ ↦ (2 ^ (-s * ((k + 1 : ℕ) : ℝ))) ^ τ.toReal *
            (2 ^ (s * ((j + 1 + k : ℕ) : ℝ)) * ‖u.block (j + 1 + k)‖) ^ τ.toReal := by
        ext j; change ‖2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * w (j + 1 + k)‖ ^ τ.toReal = _
        rw [norm_mul, Real.norm_of_nonneg (by positivity),
          Real.mul_rpow (by positivity) (norm_nonneg _),
          Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (norm_nonneg _))]
      have hw_mem := (memℓp_gen_iff hτr).mp (lp.memℓp u.weightedBlocks)
      rw [hconst, tsum_mul_left, Real.mul_rpow (by positivity) hQ_nn]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hle_all : ∑' j : ℕ,
          (2 ^ (s * ((j + 1 + k : ℕ) : ℝ)) * ‖u.block (j + 1 + k)‖) ^ τ.toReal ≤
          ∑' m : ℕ, (2 ^ (s * (m : ℝ)) * ‖u.block m‖) ^ τ.toReal := by
        have heq1 : (fun j : ℕ ↦ (2 ^ (s * ((j + 1 + k : ℕ) : ℝ)) * ‖u.block (j + 1 + k)‖) ^
            τ.toReal) = fun j ↦ ‖u.weightedBlocks (j + (1 + k))‖ ^ τ.toReal := by
          ext j; simp only [u.norm_weightedBlocks_apply, add_assoc]
        have heq2 : (fun m : ℕ ↦ (2 ^ (s * (m : ℝ)) * ‖u.block m‖) ^ τ.toReal) =
            fun m ↦ ‖u.weightedBlocks m‖ ^ τ.toReal := by
          ext m; simp only [u.norm_weightedBlocks_apply]
        rw [heq1, heq2]
        have hsum_k := hw_mem.sum_add_tsum_nat_add (1 + k)
        linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range (1 + k)) ↦
          Real.rpow_nonneg (norm_nonneg (u.weightedBlocks i)) τ.toReal]
      refine hle_all.trans_eq ?_
      have hQ_eq : Q = (∑' m : ℕ, (2 ^ (s * (m : ℝ)) * ‖u.block m‖) ^ τ.toReal) ^
          (1 / τ.toReal) := by
        dsimp only [Q]; rw [besovQuasiNorm_def]; simp only [hτtop, ↓reduceIte]
      rw [hQ_eq, ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity),
        one_div_mul_cancel hτr.ne', Real.rpow_one]
    calc (∑' j : ℕ, ‖v_lp k j‖ ^ τ.toReal) ^ (1 / τ.toReal)
        ≤ ((2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * Q) ^ τ.toReal) ^ (1 / τ.toReal) :=
          Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) htsum (one_div_pos.mpr hτr).le
      _ = 2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * Q := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hτr.ne', Real.rpow_one]
  have hpow_step : ∀ k : ℕ, 2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * Q = (2 ^ (-s) * Q) * (2 ^ (-s)) ^ k :=
    fun k ↦ by
      rw [← Real.rpow_natCast (2 ^ (-s)) k, ← Real.rpow_mul zero_le_two, mul_right_comm,
        ← Real.rpow_add two_pos]
      congr 2; push_cast; ring
  have hsumm_v_norm : Summable fun k : ℕ ↦ ‖v_lp k‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ (hv_norm k).trans_eq (hpow_step k))
      ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _)
  have hsumm_v : Summable v_lp := hsumm_v_norm.of_norm
  let V := ∑' k : ℕ, v_lp k
  have hV_norm : ‖V‖ ≤ (2 ^ (-s) / (1 - 2 ^ (-s))) * Q := by
    calc ‖V‖ ≤ ∑' k : ℕ, ‖v_lp k‖ := norm_tsum_le_tsum_norm hsumm_v_norm
      _ ≤ ∑' k : ℕ, (2 ^ (-s) * Q) * (2 ^ (-s)) ^ k :=
          hsumm_v_norm.tsum_le_tsum (fun k ↦ (hv_norm k).trans_eq (hpow_step k))
            ((summable_geometric_of_lt_one (by positivity) hr_lt).mul_left _)
      _ = (2 ^ (-s) / (1 - 2 ^ (-s))) * Q := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr_lt]; ring
  have hV_apply : ∀ j : ℕ, V j = V_fun j :=
    fun j ↦ ContinuousLinearMap.map_tsum (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) τ j) hsumm_v
  have heq_V : (fun j : ℕ ↦ ((2 * R₀) ^ s * V_fun j) ^ τ.toReal) =
      fun j : ℕ ↦ ((2 * R₀) ^ s) ^ τ.toReal * ‖V j‖ ^ τ.toReal := by
    ext j; rw [← hV_apply j, Real.mul_rpow h2R₀_pos.le (by rw [hV_apply]; exact hV_nonneg j),
      Real.norm_of_nonneg (by rw [hV_apply]; exact hV_nonneg j)]
  have hsumm_V : Summable fun j : ℕ ↦ ((2 * R₀) ^ s * V_fun j) ^ τ.toReal := by
    rw [heq_V]; exact ((memℓp_gen_iff hτr).mp (lp.memℓp V)).mul_left _
  have htsum_V : ∑' j : ℕ, ((2 * R₀) ^ s * V_fun j) ^ τ.toReal ≤
      ((2 * R₀) ^ s * (2 ^ (-s) / (1 - 2 ^ (-s))) * Q) ^ τ.toReal := by
    rw [heq_V, tsum_mul_left,
      show ∑' j : ℕ, ‖V j‖ ^ τ.toReal = ‖V‖ ^ τ.toReal by
        rw [lp.norm_eq_tsum_rpow hτr, ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity),
          one_div_mul_cancel hτr.ne', Real.rpow_one],
      ← Real.mul_rpow h2R₀_pos.le (norm_nonneg V), mul_assoc ((2 * R₀) ^ s)]
    exact Real.rpow_le_rpow (mul_nonneg h2R₀_pos.le (norm_nonneg V))
      (mul_le_mul_of_nonneg_left hV_norm h2R₀_pos.le) hτr.le
  have hright_int : ∑' j : ℕ, ENNReal.ofReal (Real.log 2) *
        ENNReal.ofReal (((2 * R₀) ^ s * V_fun j) ^ τ.toReal) ≤
      ENNReal.ofReal ((k₂_ge * Q) ^ τ.toReal) := by
    calc ∑' j : ℕ, ENNReal.ofReal (Real.log 2) *
          ENNReal.ofReal (((2 * R₀) ^ s * V_fun j) ^ τ.toReal)
        = ENNReal.ofReal (Real.log 2) *
            ENNReal.ofReal (∑' j : ℕ, ((2 * R₀) ^ s * V_fun j) ^ τ.toReal) := by
          rw [ENNReal.tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
            (fun j ↦ Real.rpow_nonneg (mul_nonneg h2R₀_pos.le (hV_nonneg j)) _) hsumm_V]
      _ ≤ ENNReal.ofReal (Real.log 2) *
            ENNReal.ofReal (((2 * R₀) ^ s * (2 ^ (-s) / (1 - 2 ^ (-s))) * Q) ^ τ.toReal) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal htsum_V) zero_le
      _ = ENNReal.ofReal ((k₂_ge * Q) ^ τ.toReal) := by
          rw [← ENNReal.ofReal_mul hlog_pos.le]; congr 1
          have h_log : (Real.log 2 ^ τ.toReal⁻¹) ^ τ.toReal = Real.log 2 := by
            rw [← Real.rpow_mul hlog_pos.le, inv_mul_cancel₀ hτr.ne', Real.rpow_one]
          have hk2 : k₂_ge * Q = Real.log 2 ^ τ.toReal⁻¹ *
              ((2 * R₀) ^ s * (2 ^ (-s) / (1 - 2 ^ (-s))) * Q) := by
            dsimp only [k₂_ge]; ring
          rw [hk2, Real.mul_rpow (Real.rpow_nonneg hlog_pos.le _) (by positivity), h_log]
  have hA₁_nn : 0 ≤ k₁ * Q := mul_nonneg hk₁_nn hQ_nn
  have hA₂_nn : 0 ≤ k₂_ge * Q := mul_nonneg hk₂_nn hQ_nn
  have hsum_pow : (k₁ * Q) ^ τ.toReal + (k₂_ge * Q) ^ τ.toReal ≤ ((k₁ + k₂_ge) * Q) ^ τ.toReal := by
    have h_base := Real.rpow_add_le_add_rpow (Real.rpow_nonneg hA₁_nn τ.toReal)
      (Real.rpow_nonneg hA₂_nn τ.toReal) (one_div_pos.mpr hτr).le (div_le_one_of_le₀ hτ_ge1 hτr.le)
    rw [← Real.rpow_mul hA₁_nn, mul_one_div_cancel hτr.ne', Real.rpow_one,
      ← Real.rpow_mul hA₂_nn, mul_one_div_cancel hτr.ne', Real.rpow_one] at h_base
    have hpow' := Real.rpow_le_rpow (Real.rpow_nonneg (add_nonneg
      (Real.rpow_nonneg hA₁_nn _) (Real.rpow_nonneg hA₂_nn _)) _) h_base hτr.le
    rw [← Real.rpow_mul (add_nonneg (Real.rpow_nonneg hA₁_nn _)
      (Real.rpow_nonneg hA₂_nn _)), one_div_mul_cancel hτr.ne', Real.rpow_one] at hpow'
    simpa [add_mul] using hpow'
  have hpow_tot : ∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t (C.sndToSum a)) ^ τ.toReal
        ∂TauCeti.multHaar ≤ ENNReal.ofReal (((k₁ + k₂_ge) * Q) ^ τ.toReal) :=
    hsplit_int.trans ((add_le_add le_rfl hright_int).trans <| by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hsum_pow)
  have hE_bd : C.approxScaleENorm s τ (C.sndToSum a) ≤ ENNReal.ofReal ((k₁ + k₂_ge) * Q) := by
    rw [C.approxScaleENorm_of_ne_zero_ne_top s hτ0 hτtop]
    refine (ENNReal.rpow_le_rpow hpow_tot (one_div_pos.mpr hτr).le).trans_eq ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (add_nonneg hk₁_nn hk₂_nn) hQ_nn) hτr.le,
      ← ENNReal.rpow_mul, mul_one_div_cancel hτr.ne', ENNReal.rpow_one]
  have hmemA : C.sndToSum a ∈ C.approxScaleSubgroup s τ := by
    rw [C.mem_approxScaleSubgroup_iff]; exact hE_bd.trans_lt ENNReal.ofReal_lt_top
  have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_bd
  rw [ENNReal.toReal_ofReal (mul_nonneg (add_nonneg hk₁_nn hk₂_nn) hQ_nn)] at hle'
  exact ⟨hmemA, ha_le, hle'⟩

private lemma mem_approxScale_besov_lt_one {d : ℕ} {hd : 0 < d} {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] {hp_top : p ≠ ∞} {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ0 : τ ≠ 0)
    (hτtop : τ ≠ ∞) (hτ_lt1 : τ.toReal < 1) (φ : ContDiffBump (0 : Euc d))
    (a : Lp ℂ p (volume : Measure (Euc d))) (u : TauCeti.BesovSpace ℂ φ s p τ)
    (hu : u.toDistr = (a : 𝓢'(Euc d, ℂ))) :
    let R₀ : ℝ := 2 * Real.pi * φ.rOut
    let k₁ : ℝ := R₀ ^ s * (s * τ.toReal) ^ (-τ.toReal⁻¹) * (1 - 2 ^ (-s))⁻¹
    let k₂_lt : ℝ := (2 * R₀) ^ s * Real.log 2 ^ τ.toReal⁻¹ *
      (2 ^ (-s * τ.toReal) / (1 - 2 ^ (-s * τ.toReal))) ^ τ.toReal⁻¹
    (expTypeLpCouple d hd p hp_top).sndToSum a ∈
        (expTypeLpCouple d hd p hp_top).approxScaleSubgroup s τ ∧
      ‖a‖ ≤ (1 - 2 ^ (-s))⁻¹ * besovQuasiNorm u ∧
      ((expTypeLpCouple d hd p hp_top).approxScaleENorm s τ
        ((expTypeLpCouple d hd p hp_top).sndToSum a)).toReal ≤
        2 ^ τ.toReal⁻¹ * (k₁ + k₂_lt) * besovQuasiNorm u := by
  intro R₀ k₁ k₂_lt
  let C := expTypeLpCouple d hd p hp_top
  obtain ⟨hR₀_pos, hr_lt, h1r_pos, hlog_pos⟩ := besov_dyadic_const_props φ hs
  have hτr : 0 < τ.toReal := ENNReal.toReal_pos hτ0 hτtop
  have hsr_lt : (2 : ℝ) ^ (-s * τ.toReal) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs) hτr)
  have h1sr_pos : 0 < 1 - (2 : ℝ) ^ (-s * τ.toReal) := sub_pos.mpr hsr_lt
  let Q : ℝ := besovQuasiNorm u
  have hQ_nn : 0 ≤ Q := besovQuasiNorm_nonneg u
  let w : ℕ → ℝ := fun m ↦ 2 ^ (s * (m : ℝ)) * ‖u.block m‖
  let V_fun : ℕ → ℝ := fun j ↦ ∑' k : ℕ, 2 ^ (-s * ((k + 1 : ℕ) : ℝ)) * w (j + 1 + k)
  have hV_nonneg : ∀ j : ℕ, 0 ≤ V_fun j := fun j ↦
    tsum_nonneg fun k ↦ mul_nonneg (by positivity) (mul_nonneg (by positivity) (norm_nonneg _))
  have h2R₀_pos : 0 < (2 * R₀) ^ s := Real.rpow_pos_of_pos (mul_pos two_pos hR₀_pos) s
  obtain ⟨ha_le, hsplit_int⟩ :=
    besov_finite_lintegral_split (hd := hd) (hp_top := hp_top) hs hτ0 hτtop φ a u hu
  have hk₁_nn : 0 ≤ k₁ := by dsimp only [k₁]; positivity
  have hk₂_nn : 0 ≤ k₂_lt := by dsimp only [k₂_lt]; positivity
  have hw_nn : ∀ m : ℕ, 0 ≤ w m := fun m ↦ mul_nonneg (by positivity) (norm_nonneg _)
  have hw_mem : Summable fun m : ℕ ↦ w m ^ τ.toReal := by
    have hm := (memℓp_gen_iff hτr).mp (lp.memℓp u.weightedBlocks)
    refine hm.congr fun m ↦ ?_; rw [u.norm_weightedBlocks_apply]
  have hQ_rpow : ∑' m : ℕ, w m ^ τ.toReal = Q ^ τ.toReal := by
    have hQ_eq : Q = (∑' m : ℕ, w m ^ τ.toReal) ^ (1 / τ.toReal) := by
      dsimp only [Q, w]; rw [besovQuasiNorm_def]; simp only [hτtop, ↓reduceIte]
    rw [hQ_eq, ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity),
      one_div_mul_cancel hτr.ne', Real.rpow_one]
  have hw_le : ∀ m : ℕ, w m ≤ Q := fun m ↦ rpow_mul_norm_block_le_besovQuasiNorm hτ0 u m
  have htsum_V_rpow : ∑' j : ℕ, ENNReal.ofReal (V_fun j ^ τ.toReal) ≤
      ENNReal.ofReal ((2 ^ (-s * τ.toReal) / (1 - 2 ^ (-s * τ.toReal))) * Q ^ τ.toReal) :=
    besov_tail_rpow_sum_le hs hτr hτ_lt1.le hQ_nn hw_nn hw_le hw_mem hQ_rpow
  have hright_int : ∑' j : ℕ, ENNReal.ofReal (Real.log 2) *
        ENNReal.ofReal (((2 * R₀) ^ s * V_fun j) ^ τ.toReal) ≤
      ENNReal.ofReal ((k₂_lt * Q) ^ τ.toReal) := by
    have hfact : ∀ j : ℕ, ENNReal.ofReal (Real.log 2) *
          ENNReal.ofReal (((2 * R₀) ^ s * V_fun j) ^ τ.toReal) =
        ENNReal.ofReal (Real.log 2 * ((2 * R₀) ^ s) ^ τ.toReal) *
          ENNReal.ofReal (V_fun j ^ τ.toReal) := fun j ↦ by
      rw [Real.mul_rpow h2R₀_pos.le (hV_nonneg j), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hlog_pos.le, mul_assoc]
    have hk2_eq : Real.log 2 * ((2 * R₀) ^ s) ^ τ.toReal *
        (((2 : ℝ) ^ (-s * τ.toReal) / (1 - (2 : ℝ) ^ (-s * τ.toReal))) * Q ^ τ.toReal) =
        (k₂_lt * Q) ^ τ.toReal :=
      besov_rpow_k2_identity h2R₀_pos.le hlog_pos (by positivity) hQ_nn hτr
    calc ∑' j : ℕ, ENNReal.ofReal (Real.log 2) *
          ENNReal.ofReal (((2 * R₀) ^ s * V_fun j) ^ τ.toReal)
        = ENNReal.ofReal (Real.log 2 * ((2 * R₀) ^ s) ^ τ.toReal) *
            ∑' j : ℕ, ENNReal.ofReal (V_fun j ^ τ.toReal) := by
          simp_rw [hfact]; exact ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (Real.log 2 * ((2 * R₀) ^ s) ^ τ.toReal) *
            ENNReal.ofReal ((2 ^ (-s * τ.toReal) / (1 - 2 ^ (-s * τ.toReal))) * Q ^ τ.toReal) :=
          mul_le_mul_of_nonneg_left htsum_V_rpow zero_le
      _ = ENNReal.ofReal ((k₂_lt * Q) ^ τ.toReal) := by
          rw [← ENNReal.ofReal_mul (by positivity), hk2_eq]
  have hsum_pow : (k₁ * Q) ^ τ.toReal + (k₂_lt * Q) ^ τ.toReal ≤
      ((2 ^ τ.toReal⁻¹ * (k₁ + k₂_lt)) * Q) ^ τ.toReal := by
    have h1 : (k₁ * Q) ^ τ.toReal ≤ ((k₁ + k₂_lt) * Q) ^ τ.toReal :=
      Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hk₂_nn) hQ_nn) hτr.le
    have h2 : (k₂_lt * Q) ^ τ.toReal ≤ ((k₁ + k₂_lt) * Q) ^ τ.toReal :=
      Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hk₁_nn) hQ_nn) hτr.le
    calc (k₁ * Q) ^ τ.toReal + (k₂_lt * Q) ^ τ.toReal
        ≤ 2 * ((k₁ + k₂_lt) * Q) ^ τ.toReal := by linarith
      _ = ((2 : ℝ) ^ τ.toReal⁻¹) ^ τ.toReal * ((k₁ + k₂_lt) * Q) ^ τ.toReal := by
          rw [← Real.rpow_mul zero_le_two, inv_mul_cancel₀ hτr.ne', Real.rpow_one]
      _ = ((2 ^ τ.toReal⁻¹ * (k₁ + k₂_lt)) * Q) ^ τ.toReal := by
          rw [← Real.mul_rpow (by positivity) (by positivity), mul_assoc]
  have hpow_tot : ∫⁻ t, (ENNReal.ofReal (t ^ s) * C.eFunctional t (C.sndToSum a)) ^ τ.toReal
        ∂TauCeti.multHaar ≤
      ENNReal.ofReal (((2 ^ τ.toReal⁻¹ * (k₁ + k₂_lt)) * Q) ^ τ.toReal) :=
    hsplit_int.trans ((add_le_add le_rfl hright_int).trans <| by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hsum_pow)
  have hE_bd : C.approxScaleENorm s τ (C.sndToSum a) ≤
      ENNReal.ofReal ((2 ^ τ.toReal⁻¹ * (k₁ + k₂_lt)) * Q) := by
    rw [C.approxScaleENorm_of_ne_zero_ne_top s hτ0 hτtop]
    refine (ENNReal.rpow_le_rpow hpow_tot (one_div_pos.mpr hτr).le).trans_eq ?_
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hτr.le, ← ENNReal.rpow_mul,
      mul_one_div_cancel hτr.ne', ENNReal.rpow_one]
  have hmemA : C.sndToSum a ∈ C.approxScaleSubgroup s τ := by
    rw [C.mem_approxScaleSubgroup_iff]; exact hE_bd.trans_lt ENNReal.ofReal_lt_top
  have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_bd
  rw [ENNReal.toReal_ofReal (by positivity)] at hle'
  exact ⟨hmemA, ha_le, by simpa only [mul_assoc] using hle'⟩

/-- **Besov-to-approximation embedding on `expTypeLpCouple` (`s > 0`, `0 < τ ≤ ∞`)**
(Section 4, Example 1, `oll2024.tex` lines 773–778): every distribution `u ∈ B_{p,τ}^s(ℝ^d)`
representing `a ∈ L^p(ℝ^d)` lies in `(expTypeLpCouple d hd p hp_top).approxScaleSubgroup s τ`
with explicit `L^p` and `approxScaleENorm` upper bounds in terms of `besovQuasiNorm u`. -/
theorem mem_approxScale_and_norm_le_of_besov {d : ℕ} {hd : 0 < d} {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] {hp_top : p ≠ ∞} {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ0 : τ ≠ 0)
    (φ : ContDiffBump (0 : Euc d)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ (a : Lp ℂ p (volume : Measure (Euc d))) (u : TauCeti.BesovSpace ℂ φ s p τ),
        u.toDistr = (a : 𝓢'(Euc d, ℂ)) →
          (expTypeLpCouple d hd p hp_top).sndToSum a ∈
              (expTypeLpCouple d hd p hp_top).approxScaleSubgroup s τ ∧
            ‖a‖ ≤ (1 - 2 ^ (-s))⁻¹ * besovQuasiNorm u ∧
            ((expTypeLpCouple d hd p hp_top).approxScaleENorm s τ
              ((expTypeLpCouple d hd p hp_top).sndToSum a)).toReal ≤ C₂ * besovQuasiNorm u := by
  let R₀ : ℝ := 2 * Real.pi * φ.rOut
  obtain ⟨hR₀_pos, hr_lt, h1r_pos, hlog_pos⟩ := besov_dyadic_const_props φ hs
  rcases eq_or_ne τ ∞ with rfl | hτtop
  · let k_top : ℝ := R₀ ^ s * (1 - 2 ^ (-s))⁻¹ + (2 * R₀) ^ s * (2 ^ (-s) / (1 - 2 ^ (-s)))
    refine ⟨k_top, by dsimp only [k_top]; positivity, fun a u hu ↦
      mem_approxScale_besov_top (hd := hd) (hp_top := hp_top) hs φ a u hu⟩
  · have hτr : 0 < τ.toReal := ENNReal.toReal_pos hτ0 hτtop
    let k₁ : ℝ := R₀ ^ s * (s * τ.toReal) ^ (-τ.toReal⁻¹) * (1 - 2 ^ (-s))⁻¹
    rcases le_or_gt 1 τ.toReal with hτ_ge1 | hτ_lt1
    · let k₂_ge : ℝ := (2 * R₀) ^ s * Real.log 2 ^ τ.toReal⁻¹ * (2 ^ (-s) / (1 - 2 ^ (-s)))
      refine ⟨k₁ + k₂_ge, by dsimp only [k₁, k₂_ge]; positivity, fun a u hu ↦
        mem_approxScale_besov_ge_one (hd := hd) (hp_top := hp_top) hs hτ0 hτtop hτ_ge1 φ a u hu⟩
    · have hsr_lt : (2 : ℝ) ^ (-s * τ.toReal) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
        one_lt_two (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs) hτr)
      have h1sr : 0 < 1 - (2 : ℝ) ^ (-s * τ.toReal) := sub_pos.mpr hsr_lt
      let k₂_lt : ℝ := (2 * R₀) ^ s * Real.log 2 ^ τ.toReal⁻¹ *
        (2 ^ (-s * τ.toReal) / (1 - 2 ^ (-s * τ.toReal))) ^ τ.toReal⁻¹
      refine ⟨2 ^ τ.toReal⁻¹ * (k₁ + k₂_lt), by dsimp only [k₁, k₂_lt]; positivity, fun a u hu ↦
        mem_approxScale_besov_lt_one (hd := hd) (hp_top := hp_top) hs hτ0 hτtop hτ_lt1 φ a u hu⟩

/-- **Set equality for `s > 0` and all `0 < τ ≤ ∞` (Section 4, Example 1, `oll2024.tex` lines
773–778)**: for `0 < d`, `1 ≤ p < ∞`, `0 < s`, `τ ≠ 0`, and any bump
`φ : ContDiffBump (0 : Euc d)`, `a : Lp ℂ p volume` lies in
`(expTypeLpCouple d hd p hp_top).approxScaleSubgroup s τ` iff
`(a : 𝓢'(Euc d, ℂ)).MemBesov φ s p τ`. -/
theorem mem_approxScaleSubgroup_expTypeLp_iff_memBesov {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0)
    (φ : ContDiffBump (0 : Euc d)) (a : Lp ℂ p (volume : Measure (Euc d))) :
    (expTypeLpCouple d hd p hp_top).sndToSum a ∈
        (expTypeLpCouple d hd p hp_top).approxScaleSubgroup s τ ↔
      (a : 𝓢'(Euc d, ℂ)).MemBesov φ s p τ := by
  refine ⟨fun ha ↦ (memBesov_and_norm_le_of_mem_approxScale hs hτ φ a ha).1, fun ha ↦ ?_⟩
  obtain ⟨_, _, hmem⟩ := mem_approxScale_and_norm_le_of_besov (d := d) (hd := hd) (p := p)
    (hp_top := hp_top) hs hτ φ
  exact (hmem a ha.toBesovSpace ha.toDistr_toBesovSpace).1

/-- **Two-sided Besov quasi-norm comparison on `expTypeLpCouple` (`s > 0`, `0 < τ ≤ ∞`)**:
there exist explicit `0 < C₁, 0 < C₂` such that for every `a : Lp ℂ p volume` and
`u : TauCeti.BesovSpace ℂ φ s p τ` with `u.toDistr = (a : 𝓢'(Euc d, ℂ))`,
`C₁ * besovQuasiNorm u ≤ ‖a‖ + (approxScaleENorm s τ (sndToSum a)).toReal` and
`‖a‖ + (approxScaleENorm s τ (sndToSum a)).toReal ≤ (C₂ + (1 - 2 ^ (-s))⁻¹) * besovQuasiNorm u`. -/
theorem exists_norm_equiv_besovSpace_expTypeLp {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} (hτ : τ ≠ 0)
    (φ : ContDiffBump (0 : Euc d)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (a : Lp ℂ p (volume : Measure (Euc d))) (u : TauCeti.BesovSpace ℂ φ s p τ),
        u.toDistr = (a : 𝓢'(Euc d, ℂ)) →
          C₁ * besovQuasiNorm u ≤ ‖a‖ + ((expTypeLpCouple d hd p hp_top).approxScaleENorm s τ
            ((expTypeLpCouple d hd p hp_top).sndToSum a)).toReal ∧
          ((expTypeLpCouple d hd p hp_top).approxScaleENorm s τ
            ((expTypeLpCouple d hd p hp_top).sndToSum a)).toReal ≤ C₂ * besovQuasiNorm u ∧
          ‖a‖ + ((expTypeLpCouple d hd p hp_top).approxScaleENorm s τ
            ((expTypeLpCouple d hd p hp_top).sndToSum a)).toReal ≤
            (C₂ + (1 - 2 ^ (-s))⁻¹) * besovQuasiNorm u := by
  let M : ℝ := lpBlockBound φ
  let cE : ℝ := (2 / (Real.pi * φ.rIn)) ^ s * M *
    (if τ = ∞ then 1 else (Real.log 2) ^ (-τ.toReal⁻¹))
  let K₁ : ℝ := besovSumModulus τ * max M cE
  have hM_pos : 0 < M := lpBlockBound_pos φ
  have hcE_nn : 0 ≤ cE := by
    have := φ.rIn_pos; have := Real.log_pos one_lt_two
    dsimp only [cE]; split_ifs <;> positivity
  have hK₁_pos : 0 < K₁ :=
    mul_pos (lt_of_lt_of_le zero_lt_one (one_le_besovSumModulus τ))
      (lt_of_lt_of_le hM_pos (le_max_left _ _))
  obtain ⟨C₂, hC₂_pos, hbound⟩ := mem_approxScale_and_norm_le_of_besov (d := d) (hd := hd)
    (p := p) (hp_top := hp_top) hs hτ φ
  refine ⟨K₁⁻¹, C₂, inv_pos.mpr hK₁_pos, hC₂_pos, fun a u hu ↦ ?_⟩
  obtain ⟨ha_mem, ha_le, hE_le⟩ := hbound a u hu
  obtain ⟨-, hu_le⟩ := memBesov_and_norm_le_of_mem_approxScale hs hτ φ a ha_mem
  set E := ((expTypeLpCouple d hd p hp_top).approxScaleENorm s τ
    ((expTypeLpCouple d hd p hp_top).sndToSum a)).toReal
  have hu_le' : besovQuasiNorm u ≤ K₁ * (‖a‖ + E) := (hu_le u hu).trans <| by
    have hmod_nn : 0 ≤ besovSumModulus τ := le_trans zero_le_one (one_le_besovSumModulus τ)
    have hinner : M * ‖a‖ + cE * E ≤ max M cE * (‖a‖ + E) := by
      nlinarith [le_max_left M cE, le_max_right M cE, norm_nonneg a,
        (ENNReal.toReal_nonneg : 0 ≤ E)]
    calc besovSumModulus τ * (M * ‖a‖ + cE * E)
        ≤ besovSumModulus τ * (max M cE * (‖a‖ + E)) := mul_le_mul_of_nonneg_left hinner hmod_nn
      _ = K₁ * (‖a‖ + E) := by dsimp only [K₁]; ring
  have hlow : K₁⁻¹ * besovQuasiNorm u ≤ ‖a‖ + E :=
    (mul_le_mul_of_nonneg_left hu_le' (inv_pos.mpr hK₁_pos).le).trans_eq (by
      field_simp [hK₁_pos.ne'])
  exact ⟨hlow, hE_le, by linarith⟩

/-- Specialization of `exists_norm_equiv_besovSpace_expTypeLp` to `1 ≤ τ ≤ ∞` using the
`NormedAddCommGroup` norm `‖u‖` on `TauCeti.BesovSpace ℂ φ s p τ`. -/
theorem exists_norm_equiv_besovSpace_expTypeLp_normed {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞}
    [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) {s : ℝ} (hs : 0 < s) {τ : ℝ≥0∞} [hτ : Fact (1 ≤ τ)]
    (φ : ContDiffBump (0 : Euc d)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (a : Lp ℂ p (volume : Measure (Euc d))) (u : TauCeti.BesovSpace ℂ φ s p τ),
        u.toDistr = (a : 𝓢'(Euc d, ℂ)) →
          C₁ * ‖u‖ ≤ ‖a‖ + ((expTypeLpCouple d hd p hp_top).approxScaleENorm s τ
            ((expTypeLpCouple d hd p hp_top).sndToSum a)).toReal ∧
          ((expTypeLpCouple d hd p hp_top).approxScaleENorm s τ
            ((expTypeLpCouple d hd p hp_top).sndToSum a)).toReal ≤ C₂ * ‖u‖ ∧
          ‖a‖ + ((expTypeLpCouple d hd p hp_top).approxScaleENorm s τ
            ((expTypeLpCouple d hd p hp_top).sndToSum a)).toReal ≤
            (C₂ + (1 - 2 ^ (-s))⁻¹) * ‖u‖ := by
  have hτ0 : τ ≠ 0 := (zero_lt_one.trans_le hτ.out).ne'
  obtain ⟨C₁, C₂, hC₁, hC₂, h⟩ := exists_norm_equiv_besovSpace_expTypeLp hd hp_top hs hτ0 φ
  refine ⟨C₁, C₂, hC₁, hC₂, fun a u hu ↦ ?_⟩
  simpa only [besovQuasiNorm_eq_norm] using h a u hu

end BesovEquivalence

end Papers.arxiv_2405_09775
