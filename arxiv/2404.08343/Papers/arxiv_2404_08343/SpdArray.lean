module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Zhaolin Wang, Boqun Zhao,
   Xingqi Zhang, Yuanwei Liu, "On the Impact of Reactive Region on the Near-Field Channel Gain",
   arXiv:2404.08343 (v1), https://arxiv.org/abs/2404.08343. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08343.DiskIntegrals
public import Papers.arxiv_2404_08343.SystemModel

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spatially-Discrete (SPD) UPA Channel Gain and Reactive Region Analysis (arXiv:2404.08343v1)

Formalizes Section III.A and Section III.B of Ouyang et al. (arXiv:2404.08343v1), covering:
* Exact algebraic equivalence between the element-wise discrete Green's function power sum and
  the discrete SPD channel gain `spdDiscreteChannelGain` (equations (9)–(13)).
* Non-asymptotic 2D midpoint Riemann-sum approximation bound and fixed-aperture convergence to
  the continuous double integral (Theorem 1, equations (14)–(15)).
* Asymptotic SPD UPA near-field channel gains `G_{eva}^{upa}` and `G_{rad}^{upa}` as
  `(Mₓ, M_z) → (∞, ∞)` (Theorem 2, equations (16)–(18)).
* Far-field linear divergence, reactive-to-radiating ratio `rₛₚ𝒹`, reactive degradation
  threshold `r Ψ > √(3/20) (λ / π)`, wavelength evaluation `rₛₚ𝒹 ≈ 99.17%` at `r Ψ = λ`, and
  large-distance decay `lim_{r → ∞} rₛₚ𝒹 = 1` (equations (19)–(22), Remarks 1–4).

## Main declarations
* `Papers.arxiv_2404_08343.spdDiscreteChannelGain`: discrete element-wise SPD channel gain.
* `Papers.arxiv_2404_08343.spdDiscreteChannelGain_eq_green_sum`: exact Green's function sum
  identity (equations (9)–(13)).
* `Papers.arxiv_2404_08343.abs_spdDiscreteSum_sub_integral_le`,
  `tendsto_spdDiscreteSum_fixedAperture`: Theorem 1 Riemann-sum bound and convergence.
* `Papers.arxiv_2404_08343.tendsto_spdChannelGain`,
  `tendsto_spdRadiatingChannelGain`: Theorem 2 asymptotic SPD UPA channel gains.
* `Papers.arxiv_2404_08343.tendsto_spdFarFieldGain_atTop`,
  `spdAsymGainEva_div_spdAsymGainRad`, `spdReactiveRatio_pos`, `spdReactiveRatio_lt_one_iff`,
  `spdAsymGainEva_lt_spdAsymGainRad`, `spdReactiveRatio_at_wavelength`,
  `spdReactiveRatio_at_wavelength_bounds`, `tendsto_spdReactiveRatio_atTop`: Remarks 1–4.

## Source correspondence
* `Manuscript.tex`, Section III.A–III.B, equations (9)–(22),
  Theorem 1, Theorem 2, and Remarks 1–4.
-/

public section

namespace Papers.arxiv_2404_08343

open Real MeasureTheory Set Filter
open scoped BigOperators Topology

/-! ### Discrete SPD Channel Gain and Green's Function Identity (Section III.A, eqs. (9)–(13)) -/

/-- Discrete element-wise SPD channel gain prior to the 2D Riemann-integral approximation
(Section III.A, eqs. (12)–(13)). -/
noncomputable def spdDiscreteChannelGain
    (η Rrad A d r k₀ φ θ : ℝ) (MtildeX MtildeZ : ℕ) : ℝ :=
  let Φ := dirCosX φ θ
  let Ψ := dirCosY φ θ
  let Θ := dirCosZ θ
  let ε := d / r
  (η / (8 * Rrad)) * (A * Ψ / (4 * Real.pi * d ^ 2)) *
    (spdDiscreteSum Φ Ψ Θ 3 MtildeX MtildeZ ε -
      (1 / (k₀ ^ 2 * r ^ 2)) * spdDiscreteSum Φ Ψ Θ 5 MtildeX MtildeZ ε +
      (1 / (k₀ ^ 4 * r ^ 4)) * spdDiscreteSum Φ Ψ Θ 7 MtildeX MtildeZ ε)

theorem spdDiscreteChannelGain_def (η Rrad A d r k₀ φ θ : ℝ) (MtildeX MtildeZ : ℕ) :
    spdDiscreteChannelGain η Rrad A d r k₀ φ θ MtildeX MtildeZ =
      (η / (8 * Rrad)) * (A * dirCosY φ θ / (4 * Real.pi * d ^ 2)) *
        (spdDiscreteSum (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 3 MtildeX MtildeZ (d / r) -
          (1 / (k₀ ^ 2 * r ^ 2)) *
            spdDiscreteSum (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 5 MtildeX MtildeZ (d / r) +
          (1 / (k₀ ^ 4 * r ^ 4)) *
            spdDiscreteSum (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) 7 MtildeX MtildeZ (d / r)) := by
  unfold spdDiscreteChannelGain; rfl

private lemma rpow_neg_half_eq_sqrt_inv {u : ℝ} (hu : 0 < u) (n : ℕ) :
    u ^ (-(n : ℝ) / 2) = (Real.sqrt u)⁻¹ ^ n := by
  rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu.le, ← Real.rpow_neg hu.le]
  congr 1; ring

private lemma green_term_eq_kernel_combo
    {η Rrad A d r lam φ θ : ℝ} (hη : η ≠ 0) (hd : d ≠ 0) (hr : 0 < r) (hlam : lam ≠ 0)
    (hΨ : 0 < dirCosY φ θ) (mx mz : ℤ) :
    let As := lam ^ 2 / (4 * Real.pi)
    let k₀ := 2 * Real.pi / lam
    let Φ := dirCosX φ θ
    let Ψ := dirCosY φ θ
    let Θ := dirCosZ θ
    let ε := d / r
    (As * A / (2 * η * Rrad)) *
      (inner ℝ unitNormalY (userPos r φ θ - elementPos d mx mz) /
        ‖elementPos d mx mz - userPos r φ θ‖) *
      ‖scalarGreen k₀ η ‖elementPos d mx mz - userPos r φ θ‖‖ ^ 2 =
    (η / (8 * Rrad)) * (A * Ψ / (4 * Real.pi * d ^ 2)) *
      (kernelFn Φ Ψ Θ 3 ((mx : ℝ) * ε) ((mz : ℝ) * ε) * ε ^ 2 -
        (1 / (k₀ ^ 2 * r ^ 2)) * (kernelFn Φ Ψ Θ 5 ((mx : ℝ) * ε) ((mz : ℝ) * ε) * ε ^ 2) +
        (1 / (k₀ ^ 4 * r ^ 4)) * (kernelFn Φ Ψ Θ 7 ((mx : ℝ) * ε) ((mz : ℝ) * ε) * ε ^ 2)) := by
  dsimp only
  set Φ := dirCosX φ θ; set Ψ := dirCosY φ θ; set Θ := dirCosZ θ
  set ε := d / r; set k₀ := 2 * Real.pi / lam
  set u := ((mx : ℝ) * ε - Φ) ^ 2 + Ψ ^ 2 + ((mz : ℝ) * ε - Θ) ^ 2
  have hu : 0 < u := by positivity
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  rw [inner_unitNormalY_userPos_sub_elementPos, norm_elementPos_sub_userPos hr,
    normSq_scalarGreen, kernelFn_def, kernelFn_def, kernelFn_def]
  change ((lam ^ 2 / (4 * Real.pi)) * A / (2 * η * Rrad)) * (r * Ψ / (r * Real.sqrt u)) *
      ((k₀ ^ 2 * η ^ 2 / (16 * Real.pi ^ 2 * (r * Real.sqrt u) ^ 2)) *
        (1 - 1 / (k₀ ^ 2 * (r * Real.sqrt u) ^ 2) + 1 / (k₀ ^ 4 * (r * Real.sqrt u) ^ 4))) =
    (η / (8 * Rrad)) * (A * Ψ / (4 * Real.pi * d ^ 2)) *
      (u ^ (-(3 : ℝ) / 2) * ε ^ 2 -
        (1 / (k₀ ^ 2 * r ^ 2)) * (u ^ (-(5 : ℝ) / 2) * ε ^ 2) +
        (1 / (k₀ ^ 4 * r ^ 4)) * (u ^ (-(7 : ℝ) / 2) * ε ^ 2))
  have hk₀ : k₀ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hlam
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hr_ne : r ≠ 0 := hr.ne'
  have hs_ne : Real.sqrt u ≠ 0 := hsqrt_pos.ne'
  have hu3 : u ^ (-(3 : ℝ) / 2) = (Real.sqrt u)⁻¹ ^ 3 := by
    simpa using rpow_neg_half_eq_sqrt_inv hu 3
  have hu5 : u ^ (-(5 : ℝ) / 2) = (Real.sqrt u)⁻¹ ^ 5 := by
    simpa using rpow_neg_half_eq_sqrt_inv hu 5
  have hu7 : u ^ (-(7 : ℝ) / 2) = (Real.sqrt u)⁻¹ ^ 7 := by
    simpa using rpow_neg_half_eq_sqrt_inv hu 7
  rw [hu3, hu5, hu7]
  dsimp only [k₀, ε]
  field_simp [hη, hd, hr_ne, hlam, hpi, hs_ne]
  ring

/-- Exact algebraic equivalence between the element-wise discrete Green's function power sum
and `spdDiscreteChannelGain` when `|𝒜_S| = λ² / (4π)` and `k₀ = 2π / λ`
(Section III.A, eqs. (9)–(13)). -/
theorem spdDiscreteChannelGain_eq_green_sum
    {η Rrad A d r lam φ θ : ℝ} (hη : η ≠ 0) (hd : d ≠ 0) (hr : 0 < r) (hlam : lam ≠ 0)
    (hφ : φ ∈ Ioo 0 Real.pi) (hθ : θ ∈ Ioo 0 Real.pi) (MtildeX MtildeZ : ℕ) :
    let As := lam ^ 2 / (4 * Real.pi)
    let k₀ := 2 * Real.pi / lam
    (∑ mx ∈ Finset.Icc (-(MtildeX : ℤ)) (MtildeX : ℤ),
      ∑ mz ∈ Finset.Icc (-(MtildeZ : ℤ)) (MtildeZ : ℤ),
        (As * A / (2 * η * Rrad)) *
          (inner ℝ unitNormalY (userPos r φ θ - elementPos d mx mz) /
            ‖elementPos d mx mz - userPos r φ θ‖) *
          ‖scalarGreen k₀ η ‖elementPos d mx mz - userPos r φ θ‖‖ ^ 2) =
      spdDiscreteChannelGain η Rrad A d r k₀ φ θ MtildeX MtildeZ := by
  dsimp only
  have hΨ : 0 < dirCosY φ θ := dirCosY_pos hφ hθ
  rw [spdDiscreteChannelGain_def, spdDiscreteSum_def, spdDiscreteSum_def, spdDiscreteSum_def]
  simp_rw [green_term_eq_kernel_combo hη hd hr hlam hΨ]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-! ### Theorem 1: 2D Midpoint Riemann-Sum Approximation (Section III.A, eqs. (14)–(15)) -/

private noncomputable def subCellIoc (ε : ℝ) (mx mz : ℤ) : Set (ℝ × ℝ) :=
  Ioc (((mx : ℝ) - 1 / 2) * ε) (((mx : ℝ) + 1 / 2) * ε) ×ˢ
    Ioc (((mz : ℝ) - 1 / 2) * ε) (((mz : ℝ) + 1 / 2) * ε)

private lemma measurableSet_subCellIoc (ε : ℝ) (mx mz : ℤ) :
    MeasurableSet (subCellIoc ε mx mz) :=
  measurableSet_Ioc.prod measurableSet_Ioc

private lemma volume_real_subCellIoc {ε : ℝ} (hε : 0 < ε) (mx mz : ℤ) :
    volume.real (subCellIoc ε mx mz) = ε ^ 2 := by
  rw [subCellIoc, Measure.real, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_mul]
  have h1 : ((mx : ℝ) + 1 / 2) * ε - ((mx : ℝ) - 1 / 2) * ε = ε := by ring
  have h2 : ((mz : ℝ) + 1 / 2) * ε - ((mz : ℝ) - 1 / 2) * ε = ε := by ring
  rw [h1, h2, ENNReal.toReal_ofReal hε.le, sq]

private lemma disjoint_Ioc_subCell {ε : ℝ} (hε : 0 < ε) {a b : ℤ} (hab : a ≠ b) :
    Disjoint (Ioc (((a : ℝ) - 1 / 2) * ε) (((a : ℝ) + 1 / 2) * ε))
      (Ioc (((b : ℝ) - 1 / 2) * ε) (((b : ℝ) + 1 / 2) * ε)) := by
  rw [disjoint_left]
  intro x hxa hxb
  rw [mem_Ioc] at hxa hxb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have hle : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have : ((a : ℝ) + 1 / 2) * ε ≤ ((b : ℝ) - 1 / 2) * ε := by nlinarith
    linarith [hxa.2, hxb.1]
  · have hle : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have : ((b : ℝ) + 1 / 2) * ε ≤ ((a : ℝ) - 1 / 2) * ε := by nlinarith
    linarith [hxa.1, hxb.2]

private lemma pairwiseDisjoint_subCellIoc {ε : ℝ} (hε : 0 < ε) (S : Finset (ℤ × ℤ)) :
    (S : Set (ℤ × ℤ)).PairwiseDisjoint (fun idx ↦ subCellIoc ε idx.1 idx.2) := by
  intro a _ b _ hab
  dsimp only [Function.onFun]
  rw [disjoint_left]
  intro p hpa hpb
  rw [subCellIoc, mem_prod] at hpa hpb
  by_cases h1 : a.1 = b.1
  · exact disjoint_left.mp (disjoint_Ioc_subCell hε (fun h2 ↦ hab (Prod.ext h1 h2))) hpa.2 hpb.2
  · exact disjoint_left.mp (disjoint_Ioc_subCell hε h1) hpa.1 hpb.1

private lemma biUnion_Ioc_subCell_eq {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    (⋃ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        Ioc (((k : ℝ) - 1 / 2) * ε) (((k : ℝ) + 1 / 2) * ε)) =
      Ioc (-(2 * (M : ℝ) + 1) * ε / 2) ((2 * (M : ℝ) + 1) * ε / 2) := by
  ext x
  simp only [mem_iUnion, Finset.mem_Icc, mem_Ioc]
  constructor
  · rintro ⟨k, ⟨hk1, hk2⟩, hx1, hx2⟩
    have hk1' : -(M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hk2' : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk2
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hx1, hx2⟩
    let k : ℤ := ⌈x / ε - 1 / 2⌉
    have hk_ge : x / ε - 1 / 2 ≤ (k : ℝ) := Int.le_ceil _
    have hk_lt : (k : ℝ) < x / ε + 1 / 2 := by
      have := Int.ceil_lt_add_one (x / ε - 1 / 2); linarith
    have hx_div1 : -(M : ℝ) - 1 / 2 < x / ε := by rw [lt_div_iff₀ hε]; linarith
    have hx_div2 : x / ε ≤ (M : ℝ) + 1 / 2 := by rw [div_le_iff₀ hε]; linarith
    have hk_lower : -(M : ℤ) ≤ k := by
      have : ((-(M : ℤ) - 1 : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
      have hlt : -(M : ℤ) - 1 < k := Int.cast_lt.mp this
      omega
    have hk_upper : k ≤ (M : ℤ) := by
      have : (k : ℝ) < (((M : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
      have hlt : k < (M : ℤ) + 1 := Int.cast_lt.mp this
      omega
    exact ⟨k, ⟨hk_lower, hk_upper⟩, (lt_div_iff₀ hε).mp (by linarith),
      (div_le_iff₀ hε).mp (by linarith)⟩

private lemma biUnion_subCellIoc_eq {ε : ℝ} (hε : 0 < ε) (MtildeX MtildeZ : ℕ) :
    (⋃ idx ∈ (Finset.Icc (-(MtildeX : ℤ)) (MtildeX : ℤ) ×ˢ
        Finset.Icc (-(MtildeZ : ℤ)) (MtildeZ : ℤ)),
      subCellIoc ε idx.1 idx.2) =
      Ioc (-(2 * (MtildeX : ℝ) + 1) * ε / 2) ((2 * (MtildeX : ℝ) + 1) * ε / 2) ×ˢ
        Ioc (-(2 * (MtildeZ : ℝ) + 1) * ε / 2) ((2 * (MtildeZ : ℝ) + 1) * ε / 2) := by
  ext p
  simp only [mem_iUnion, Finset.mem_product, Finset.mem_Icc, subCellIoc, mem_prod, exists_prop]
  constructor
  · rintro ⟨⟨mx, mz⟩, ⟨hmx, hmz⟩, hp1, hp2⟩
    refine ⟨?_, ?_⟩
    · rw [← biUnion_Ioc_subCell_eq hε MtildeX, mem_iUnion]
      exact ⟨mx, mem_iUnion.mpr ⟨Finset.mem_Icc.mpr hmx, hp1⟩⟩
    · rw [← biUnion_Ioc_subCell_eq hε MtildeZ, mem_iUnion]
      exact ⟨mz, mem_iUnion.mpr ⟨Finset.mem_Icc.mpr hmz, hp2⟩⟩
  · rintro ⟨hp1, hp2⟩
    rw [← biUnion_Ioc_subCell_eq hε MtildeX, mem_iUnion] at hp1
    rw [← biUnion_Ioc_subCell_eq hε MtildeZ, mem_iUnion] at hp2
    rcases hp1 with ⟨mx, hmx⟩; rcases hp2 with ⟨mz, hmz⟩
    rw [mem_iUnion] at hmx hmz
    rcases hmx with ⟨hmx', hp1'⟩; rcases hmz with ⟨hmz', hp2'⟩
    exact ⟨(mx, mz), ⟨Finset.mem_Icc.mp hmx', Finset.mem_Icc.mp hmz'⟩, hp1', hp2'⟩

private lemma setIntegral_prod_Ioc_eq_Icc {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (a₁ b₁ a₂ b₂ : ℝ) :
    ∫ p in Ioc a₁ b₁ ×ˢ Ioc a₂ b₂, f p = ∫ p in Icc a₁ b₁ ×ˢ Icc a₂ b₂, f p := by
  have hint2 : IntegrableOn f (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint1 : IntegrableOn f (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂) :=
    hint2.mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [MeasureTheory.Measure.volume_eq_prod, setIntegral_prod _ hint1, setIntegral_prod _ hint2,
    setIntegral_congr_set Ioc_ae_eq_Icc]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ ↦ setIntegral_congr_set Ioc_ae_eq_Icc

private lemma setIntegral_biUnion_subCellIoc
    {f : ℝ × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (S : Finset (ℤ × ℤ))
    (hf : IntegrableOn f (⋃ idx ∈ S, subCellIoc ε idx.1 idx.2)) :
    MeasurableSet (⋃ idx ∈ S, subCellIoc ε idx.1 idx.2) ∧
      (∫ p in (⋃ idx ∈ S, subCellIoc ε idx.1 idx.2), f p) =
        ∑ idx ∈ S, ∫ p in subCellIoc ε idx.1 idx.2, f p := by
  have hdisj := pairwiseDisjoint_subCellIoc hε S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    have hsub : (⋃ idx ∈ S', subCellIoc ε idx.1 idx.2) ⊆
        ⋃ idx ∈ insert a S', subCellIoc ε idx.1 idx.2 := by
      intro p hp; rcases mem_iUnion₂.mp hp with ⟨idx, hidx, hp'⟩
      exact mem_iUnion₂.mpr ⟨idx, Finset.mem_insert_of_mem hidx, hp'⟩
    have ha_sub : subCellIoc ε a.1 a.2 ⊆ ⋃ idx ∈ insert a S', subCellIoc ε idx.1 idx.2 :=
      fun p hp ↦ mem_iUnion₂.mpr ⟨a, Finset.mem_insert_self a S', hp⟩
    obtain ⟨hmeasS', hintS'⟩ :=
      ih (hf.mono_set hsub) (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a S')))
    have heqU : (⋃ idx ∈ insert a S', subCellIoc ε idx.1 idx.2) =
        subCellIoc ε a.1 a.2 ∪ ⋃ idx ∈ S', subCellIoc ε idx.1 idx.2 := by
      ext p; simp
    have hdisj_a : Disjoint (subCellIoc ε a.1 a.2) (⋃ idx ∈ S', subCellIoc ε idx.1 idx.2) := by
      rw [disjoint_left]; intro p hpa hpS'
      rcases mem_iUnion₂.mp hpS' with ⟨idx, hidx, hpidx⟩
      exact disjoint_left.mp (hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a S'))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hidx)) (fun h ↦ ha (h ▸ hidx))) hpa hpidx
    rw [heqU, Finset.sum_insert ha]
    exact ⟨(measurableSet_subCellIoc ε a.1 a.2).union hmeasS',
      by rw [setIntegral_union hdisj_a hmeasS' (hf.mono_set ha_sub) (hf.mono_set hsub), hintS']⟩

/-- Non-asymptotic 2D midpoint Riemann-sum error bound over the SPD aperture
`ℋ = [-(2M̃ₓ + 1)ε/2, (2M̃ₓ + 1)ε/2] × [-(2M̃_z + 1)ε/2, (2M̃_z + 1)ε/2]`
(Section III.A, Theorem 1, eqs. (14)–(15)). -/
theorem abs_spdDiscreteSum_sub_integral_le
    (Φ : ℝ) {Ψ : ℝ} (hΨ : Ψ ≠ 0) (Θ : ℝ) (n MtildeX MtildeZ : ℕ)
    {ε δ : ℝ} (hε : 0 < ε)
    (hbound : ∀ mx ∈ Finset.Icc (-(MtildeX : ℤ)) (MtildeX : ℤ),
      ∀ mz ∈ Finset.Icc (-(MtildeZ : ℤ)) (MtildeZ : ℤ),
      ∀ p ∈ Icc (((mx : ℝ) - 1 / 2) * ε) (((mx : ℝ) + 1 / 2) * ε) ×ˢ
        Icc (((mz : ℝ) - 1 / 2) * ε) (((mz : ℝ) + 1 / 2) * ε),
      |kernelFn Φ Ψ Θ n p.1 p.2 - kernelFn Φ Ψ Θ n ((mx : ℝ) * ε) ((mz : ℝ) * ε)| ≤ δ) :
    |spdDiscreteSum Φ Ψ Θ n MtildeX MtildeZ ε -
      ∫ p in spdBox (2 * MtildeX + 1) (2 * MtildeZ + 1) ε, kernelFn Φ Ψ Θ n p.1 p.2| ≤
      δ * ((2 * (MtildeX : ℝ) + 1) * ε) * ((2 * (MtildeZ : ℝ) + 1) * ε) := by
  set Sx := Finset.Icc (-(MtildeX : ℤ)) (MtildeX : ℤ)
  set Sz := Finset.Icc (-(MtildeZ : ℤ)) (MtildeZ : ℤ)
  set S := Sx ×ˢ Sz
  have hcont : Continuous (fun p : ℝ × ℝ ↦ kernelFn Φ Ψ Θ n p.1 p.2) :=
    continuous_kernelFn Φ hΨ Θ n
  have hint_union :
      IntegrableOn (fun p : ℝ × ℝ ↦ kernelFn Φ Ψ Θ n p.1 p.2)
        (⋃ idx ∈ S, subCellIoc ε idx.1 idx.2) := by
    rw [biUnion_subCellIoc_eq hε MtildeX MtildeZ]
    exact (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have heq_set :
      (Ioc (-(((2 * MtildeX + 1 : ℕ) : ℝ)) * ε / 2) (((2 * MtildeX + 1 : ℕ) : ℝ) * ε / 2) ×ˢ
        Ioc (-(((2 * MtildeZ + 1 : ℕ) : ℝ)) * ε / 2) (((2 * MtildeZ + 1 : ℕ) : ℝ) * ε / 2)) =
        ⋃ idx ∈ S, subCellIoc ε idx.1 idx.2 := by
    rw [biUnion_subCellIoc_eq hε MtildeX MtildeZ]; push_cast; ring_nf
  have hint_split :
      (∫ p in spdBox (2 * MtildeX + 1) (2 * MtildeZ + 1) ε, kernelFn Φ Ψ Θ n p.1 p.2) =
        ∑ idx ∈ S, ∫ p in subCellIoc ε idx.1 idx.2, kernelFn Φ Ψ Θ n p.1 p.2 := by
    rw [spdBox_def, ← setIntegral_prod_Ioc_eq_Icc hcont, heq_set]
    exact (setIntegral_biUnion_subCellIoc hε S hint_union).2
  have hsum_eq :
      spdDiscreteSum Φ Ψ Θ n MtildeX MtildeZ ε =
        ∑ idx ∈ S,
          ∫ _p in subCellIoc ε idx.1 idx.2,
            kernelFn Φ Ψ Θ n ((idx.1 : ℝ) * ε) ((idx.2 : ℝ) * ε) := by
    rw [spdDiscreteSum_def, Finset.sum_product]
    refine Finset.sum_congr rfl fun mx _ ↦ Finset.sum_congr rfl fun mz _ ↦ ?_
    rw [setIntegral_const, smul_eq_mul, volume_real_subCellIoc hε mx mz, mul_comm]
  rw [hsum_eq, hint_split, ← Finset.sum_sub_distrib]
  have hcell_bound :
      ∀ idx ∈ S,
        |(∫ _p in subCellIoc ε idx.1 idx.2,
            kernelFn Φ Ψ Θ n ((idx.1 : ℝ) * ε) ((idx.2 : ℝ) * ε)) -
          (∫ p in subCellIoc ε idx.1 idx.2, kernelFn Φ Ψ Θ n p.1 p.2)| ≤ δ * ε ^ 2 := by
    intro idx hidx
    rcases Finset.mem_product.mp hidx with ⟨hmx, hmz⟩
    have hvol_lt : volume (subCellIoc ε idx.1 idx.2) < ⊤ := by
      rw [subCellIoc, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have : IsFiniteMeasure (volume.restrict (subCellIoc ε idx.1 idx.2)) := ⟨by simpa using hvol_lt⟩
    have hint_c :
        IntegrableOn (fun _p : ℝ × ℝ ↦ kernelFn Φ Ψ Θ n ((idx.1 : ℝ) * ε) ((idx.2 : ℝ) * ε))
          (subCellIoc ε idx.1 idx.2) := integrableOn_const (hs := hvol_lt.ne)
    have hint_f :
        IntegrableOn (fun p : ℝ × ℝ ↦ kernelFn Φ Ψ Θ n p.1 p.2)
          (subCellIoc ε idx.1 idx.2) :=
      (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [← integral_sub hint_c hint_f, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := δ) ?_).trans ?_
    · filter_upwards [ae_restrict_mem (measurableSet_subCellIoc ε idx.1 idx.2)] with p hp
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact hbound idx.1 hmx idx.2 hmz p (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self hp)
    · rw [Measure.real, Measure.restrict_apply_univ, ← Measure.real,
        volume_real_subCellIoc hε idx.1 idx.2, mul_comm]
  have hcardX : (Sx.card : ℝ) = 2 * (MtildeX : ℝ) + 1 := by
    have h1 : (MtildeX : ℤ) + 1 - -(MtildeX : ℤ) = ((2 * MtildeX + 1 : ℕ) : ℤ) := by omega
    simp only [Sx, Int.card_Icc, h1, Int.toNat_natCast]; push_cast; ring
  have hcardZ : (Sz.card : ℝ) = 2 * (MtildeZ : ℝ) + 1 := by
    have h1 : (MtildeZ : ℤ) + 1 - -(MtildeZ : ℤ) = ((2 * MtildeZ + 1 : ℕ) : ℤ) := by omega
    simp only [Sz, Int.card_Icc, h1, Int.toNat_natCast]; push_cast; ring
  calc
    |∑ idx ∈ S, ((∫ _p in subCellIoc ε idx.1 idx.2,
          kernelFn Φ Ψ Θ n ((idx.1 : ℝ) * ε) ((idx.2 : ℝ) * ε)) -
        (∫ p in subCellIoc ε idx.1 idx.2, kernelFn Φ Ψ Θ n p.1 p.2))|
      ≤ ∑ idx ∈ S, |(∫ _p in subCellIoc ε idx.1 idx.2,
          kernelFn Φ Ψ Θ n ((idx.1 : ℝ) * ε) ((idx.2 : ℝ) * ε)) -
        (∫ p in subCellIoc ε idx.1 idx.2, kernelFn Φ Ψ Θ n p.1 p.2)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _idx ∈ S, δ * ε ^ 2 := Finset.sum_le_sum hcell_bound
    _ = (S.card : ℝ) * (δ * ε ^ 2) := by simp
    _ = δ * ((2 * (MtildeX : ℝ) + 1) * ε) * ((2 * (MtildeZ : ℝ) + 1) * ε) := by
          rw [Finset.card_product, Nat.cast_mul, hcardX, hcardZ]; ring

private lemma spdBox_fixedAperture_eq_capBox {L r : ℝ} (N : ℕ) :
    spdBox (2 * N + 1) (2 * N + 1) ((L / r) / (2 * (N : ℝ) + 1)) = capBox L L r := by
  have hden : 2 * (N : ℝ) + 1 ≠ 0 := by positivity
  rw [spdBox_def, capBox_def]
  congr 1 <;>
  · congr 1 <;> (push_cast; field_simp [hden])

/-- Convergence of the 2D midpoint Riemann sum `spdDiscreteSum` to the continuous aperture
double integral `∬_{ℋ̃} fₙ(x, z) dx dz` as `N → ∞` for fixed physical aperture `L × L`
with grid spacing `ε_N = (L / r) / (2N + 1)` (Section III.A, Theorem 1, eq. (15)). -/
theorem tendsto_spdDiscreteSum_fixedAperture
    (Φ : ℝ) {Ψ : ℝ} (hΨ : Ψ ≠ 0) (Θ : ℝ) (n : ℕ) {L r : ℝ} (hL : 0 < L) (hr : 0 < r) :
    Tendsto (fun N : ℕ ↦ spdDiscreteSum Φ Ψ Θ n N N ((L / r) / (2 * (N : ℝ) + 1)))
      atTop (nhds (∫ p in capBox L L r, kernelFn Φ Ψ Θ n p.1 p.2)) := by
  rw [Metric.tendsto_atTop]
  intro η' hη'
  have hcont : Continuous (fun p : ℝ × ℝ ↦ kernelFn Φ Ψ Θ n p.1 p.2) :=
    continuous_kernelFn Φ hΨ Θ n
  have hcomp : IsCompact (capBox L L r) := by
    rw [capBox_def]; exact isCompact_Icc.prod isCompact_Icc
  have hunif : UniformContinuousOn (fun p : ℝ × ℝ ↦ kernelFn Φ Ψ Θ n p.1 p.2) (capBox L L r) :=
    hcomp.uniformContinuousOn_of_continuous hcont.continuousOn
  set δ := η' / ((L / r) ^ 2 + 1)
  have hδ : 0 < δ := div_pos hη' (by positivity)
  rw [Metric.uniformContinuousOn_iff] at hunif
  rcases hunif δ hδ with ⟨ρ, hρ, hρ_bound⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((L / r) / ρ)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  set ε : ℝ := (L / r) / (2 * (N : ℝ) + 1)
  have hε : 0 < ε := div_pos (div_pos hL hr) (by positivity)
  have hε_lt_ρ : ε < ρ := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * (N : ℝ) + 1)]
    have hN' : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    have hlt : L / r < (N₀ : ℝ) * ρ := (div_lt_iff₀ hρ).mp hN₀
    nlinarith
  have hbox_eq : spdBox (2 * N + 1) (2 * N + 1) ε = capBox L L r :=
    spdBox_fixedAperture_eq_capBox N
  have hbound :
      ∀ mx ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ∀ mz ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ∀ p ∈ Icc (((mx : ℝ) - 1 / 2) * ε) (((mx : ℝ) + 1 / 2) * ε) ×ˢ
        Icc (((mz : ℝ) - 1 / 2) * ε) (((mz : ℝ) + 1 / 2) * ε),
      |kernelFn Φ Ψ Θ n p.1 p.2 - kernelFn Φ Ψ Θ n ((mx : ℝ) * ε) ((mz : ℝ) * ε)| ≤ δ := by
    intro mx hmx mz hmz p hp
    rw [Finset.mem_Icc] at hmx hmz; rw [mem_prod, mem_Icc, mem_Icc] at hp
    have hmx' : -(N : ℝ) ≤ (mx : ℝ) ∧ (mx : ℝ) ≤ (N : ℝ) :=
      ⟨by exact_mod_cast hmx.1, by exact_mod_cast hmx.2⟩
    have hmz' : -(N : ℝ) ≤ (mz : ℝ) ∧ (mz : ℝ) ≤ (N : ℝ) :=
      ⟨by exact_mod_cast hmz.1, by exact_mod_cast hmz.2⟩
    have hp_in : p ∈ capBox L L r := by
      rw [← hbox_eq, spdBox_def, mem_prod, mem_Icc, mem_Icc]; push_cast
      exact ⟨⟨by nlinarith [hp.1.1], by nlinarith [hp.1.2]⟩,
        ⟨by nlinarith [hp.2.1], by nlinarith [hp.2.2]⟩⟩
    have hc_in : (((mx : ℝ) * ε, (mz : ℝ) * ε) : ℝ × ℝ) ∈ capBox L L r := by
      rw [← hbox_eq, spdBox_def, mem_prod, mem_Icc, mem_Icc]; push_cast
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    have hdist : dist p (((mx : ℝ) * ε, (mz : ℝ) * ε) : ℝ × ℝ) < ρ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
        (abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)
    exact le_of_lt (hρ_bound p hp_in ((mx : ℝ) * ε, (mz : ℝ) * ε) hc_in hdist)
  have herr := abs_spdDiscreteSum_sub_integral_le Φ hΨ Θ n N N hε hbound
  rw [hbox_eq] at herr
  rw [Real.dist_eq]
  have hwidth : (2 * (N : ℝ) + 1) * ε = L / r := by
    dsimp only [ε]; have hden : 2 * (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hden]
  rw [hwidth] at herr
  have hsmall : δ * (L / r) * (L / r) < η' := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < (L / r) ^ 2 + 1)]
    nlinarith [sq_nonneg (L / r)]
  exact lt_of_le_of_lt herr hsmall

/-! ### Theorem 2: Asymptotic SPD UPA Channel Gain (Section III.B, eqs. (16)–(18)) -/

/-- Asymptotic SPD UPA near-field channel gain `G_{eva}^{upa}` with reactive region included
as `(Mₓ, M_z) → (∞, ∞)` (Section III.B, Theorem 2, eq. (16), `SPD_Power_Gain_Asym_Theorem`). -/
theorem tendsto_spdChannelGain
    {η Rrad A d r k₀ φ θ : ℝ} (hφ : φ ∈ Ioo 0 Real.pi) (hθ : θ ∈ Ioo 0 Real.pi)
    (hd : 0 < d) (hr : 0 < r) (hk₀ : 0 < k₀) :
    Tendsto (fun p : ℕ × ℕ ↦ spdChannelGain η Rrad A d r k₀ φ θ p.1 p.2)
      (atTop ×ˢ atTop)
      (nhds (spdAsymGainEva η Rrad (A / d ^ 2) (2 * Real.pi / k₀) r φ θ)) := by
  have hΨ : 0 < dirCosY φ θ := dirCosY_pos hφ hθ
  have hΨ_ne : dirCosY φ θ ≠ 0 := hΨ.ne'
  set Φ := dirCosX φ θ; set Ψ := dirCosY φ θ; set Θ := dirCosZ θ
  have hint_eq :
      ∀ p : ℕ × ℕ,
        spdChannelGain η Rrad A d r k₀ φ θ p.1 p.2 =
          (η / (8 * Rrad)) * (A * Ψ / (4 * Real.pi * d ^ 2)) *
            ((∫ q in spdBox p.1 p.2 (d / r), kernelFn Φ Ψ Θ 3 q.1 q.2) -
              (1 / (k₀ ^ 2 * r ^ 2)) *
                (∫ q in spdBox p.1 p.2 (d / r), kernelFn Φ Ψ Θ 5 q.1 q.2) +
              (1 / (k₀ ^ 4 * r ^ 4)) *
                (∫ q in spdBox p.1 p.2 (d / r), kernelFn Φ Ψ Θ 7 q.1 q.2)) := by
    intro p
    rw [spdChannelGain_def]; congr 1
    have hcomp : IsCompact (spdBox p.1 p.2 (d / r)) := by
      rw [spdBox_def]; exact isCompact_Icc.prod isCompact_Icc
    have hint3 : IntegrableOn (fun q : ℝ × ℝ ↦ kernelFn Φ Ψ Θ 3 q.1 q.2) (spdBox p.1 p.2 (d / r)) :=
      (continuous_kernelFn Φ hΨ_ne Θ 3).continuousOn.integrableOn_compact hcomp
    have hint5 : IntegrableOn (fun q : ℝ × ℝ ↦ kernelFn Φ Ψ Θ 5 q.1 q.2) (spdBox p.1 p.2 (d / r)) :=
      (continuous_kernelFn Φ hΨ_ne Θ 5).continuousOn.integrableOn_compact hcomp
    have hint7 : IntegrableOn (fun q : ℝ × ℝ ↦ kernelFn Φ Ψ Θ 7 q.1 q.2) (spdBox p.1 p.2 (d / r)) :=
      (continuous_kernelFn Φ hΨ_ne Θ 7).continuousOn.integrableOn_compact hcomp
    have hint_sub :
        IntegrableOn
          (fun q : ℝ × ℝ ↦
            kernelFn Φ Ψ Θ 3 q.1 q.2 - (1 / (k₀ ^ 2 * r ^ 2)) * kernelFn Φ Ψ Θ 5 q.1 q.2)
          (spdBox p.1 p.2 (d / r)) := hint3.sub (hint5.const_mul _)
    rw [integral_add hint_sub (hint7.const_mul _), integral_sub hint3 (hint5.const_mul _),
      integral_const_mul, integral_const_mul]
  have hlim3 := tendsto_spdBox_kernelFn_integral hφ hθ hd hr (by decide : 3 ≤ 3)
  have hlim5 := tendsto_spdBox_kernelFn_integral hφ hθ hd hr (by decide : 3 ≤ 5)
  have hlim7 := tendsto_spdBox_kernelFn_integral hφ hθ hd hr (by decide : 3 ≤ 7)
  have hcomb :=
    ((hlim3.sub (hlim5.const_mul (1 / (k₀ ^ 2 * r ^ 2)))).add
      (hlim7.const_mul (1 / (k₀ ^ 4 * r ^ 4)))).const_mul
      ((η / (8 * Rrad)) * (A * Ψ / (4 * Real.pi * d ^ 2)))
  convert hcomb.congr' (Eventually.of_forall fun p ↦ (hint_eq p).symm) using 2
  rw [spdAsymGainEva_def]
  change (η * (A / d ^ 2) / (8 * Rrad)) *
      (1 / 2 - (2 * Real.pi / k₀) ^ 2 / (r ^ 2 * Ψ ^ 2) / (24 * Real.pi ^ 2) +
        (2 * Real.pi / k₀) ^ 4 / (r ^ 4 * Ψ ^ 4) / (160 * Real.pi ^ 4)) =
    (η / (8 * Rrad)) * (A * Ψ / (4 * Real.pi * d ^ 2)) *
      (Real.pi * Ψ ^ (2 - ((3 : ℕ) : ℤ)) / ((3 : ℝ) / 2 - 1) -
        1 / (k₀ ^ 2 * r ^ 2) * (Real.pi * Ψ ^ (2 - ((5 : ℕ) : ℤ)) / ((5 : ℝ) / 2 - 1)) +
        1 / (k₀ ^ 4 * r ^ 4) * (Real.pi * Ψ ^ (2 - ((7 : ℕ) : ℤ)) / ((7 : ℝ) / 2 - 1)))
  have hz3 : Ψ ^ (2 - ((3 : ℕ) : ℤ)) = (Ψ ^ 1)⁻¹ := by
    have : (2 - ((3 : ℕ) : ℤ)) = -1 := by decide
    rw [this, zpow_neg_one, pow_one]
  have hz5 : Ψ ^ (2 - ((5 : ℕ) : ℤ)) = (Ψ ^ 3)⁻¹ := by
    have : (2 - ((5 : ℕ) : ℤ)) = -((3 : ℕ) : ℤ) := by decide
    rw [this, zpow_neg, zpow_natCast]
  have hz7 : Ψ ^ (2 - ((7 : ℕ) : ℤ)) = (Ψ ^ 5)⁻¹ := by
    have : (2 - ((7 : ℕ) : ℤ)) = -((5 : ℕ) : ℤ) := by decide
    rw [this, zpow_neg, zpow_natCast]
  rw [hz3, hz5, hz7]
  have hd_ne : d ≠ 0 := hd.ne'; have hr_ne : r ≠ 0 := hr.ne'
  have hk₀_ne : k₀ ≠ 0 := hk₀.ne'; have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hd_ne, hr_ne, hk₀_ne, hΨ_ne, hpi_ne]; ring

/-- Asymptotic SPD UPA radiating-only channel gain `G_{rad}^{upa}` obtained by omitting the
reactive near-field terms as `(Mₓ, M_z) → (∞, ∞)` (Section III.B, eq. (18)). -/
theorem tendsto_spdRadiatingChannelGain
    {η Rrad A d r φ θ : ℝ} (hφ : φ ∈ Ioo 0 Real.pi) (hθ : θ ∈ Ioo 0 Real.pi)
    (hd : 0 < d) (hr : 0 < r) :
    Tendsto (fun p : ℕ × ℕ ↦ spdRadiatingChannelGain η Rrad A d r φ θ p.1 p.2)
      (atTop ×ˢ atTop)
      (nhds (spdAsymGainRad η Rrad (A / d ^ 2))) := by
  have hΨ : 0 < dirCosY φ θ := dirCosY_pos hφ hθ
  have hΨ_ne : dirCosY φ θ ≠ 0 := hΨ.ne'
  have hlim3 := tendsto_spdBox_kernelFn_integral hφ hθ hd hr (by decide : 3 ≤ 3)
  have hmul := hlim3.const_mul ((η / (8 * Rrad)) * (A * dirCosY φ θ / (4 * Real.pi * d ^ 2)))
  convert hmul.congr'
    (Eventually.of_forall fun p : ℕ × ℕ ↦
      (spdRadiatingChannelGain_def η Rrad A d r φ θ p.1 p.2).symm)
    using 2
  rw [spdAsymGainRad_def]
  have hz3 : dirCosY φ θ ^ (2 - ((3 : ℕ) : ℤ)) = (dirCosY φ θ)⁻¹ := by
    have : (2 - ((3 : ℕ) : ℤ)) = -1 := by decide
    rw [this, zpow_neg_one]
  rw [hz3]
  have hd_ne : d ≠ 0 := hd.ne'; have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hd_ne, hΨ_ne, hpi_ne]; ring

/-! ### Far-Field Divergence and Reactive-to-Radiating Ratio (Section III.B, eqs. (19)–(22)) -/

/-- Under the planar-wave far-field model, `G_{far}^{upa}` grows linearly with the antenna number
`M` and diverges to `+∞` as `M → ∞` (Section III.B, eq. (20), Remark 2). -/
theorem tendsto_spdFarFieldGain_atTop
    {η Rrad A r φ θ : ℝ} (hη : 0 < η) (hRrad : 0 < Rrad) (hA : 0 < A) (hr : 0 < r)
    (hφ : φ ∈ Ioo 0 Real.pi) (hθ : θ ∈ Ioo 0 Real.pi) :
    Tendsto (spdFarFieldGain η Rrad A r φ θ) atTop atTop := by
  have hΨ : 0 < dirCosY φ θ := dirCosY_pos hφ hθ
  have hpref : 0 < (η / (8 * Rrad)) * (A * dirCosY φ θ / (4 * Real.pi * r ^ 2)) := by positivity
  refine (Tendsto.const_mul_atTop hpref tendsto_natCast_atTop_atTop).congr fun M ↦ ?_
  rw [spdFarFieldGain_def]

/-- Exact ratio `rₛₚ𝒹 = G_{eva}^{upa} / G_{rad}^{upa}` of asymptotic SPD UPA channel gains
with and without the reactive region (Section III.B, eq. (21)). -/
theorem spdAsymGainEva_div_spdAsymGainRad
    {η Rrad μoc : ℝ} (hη : η ≠ 0) (hRrad : Rrad ≠ 0) (hμoc : μoc ≠ 0) (lam r φ θ : ℝ) :
    spdAsymGainEva η Rrad μoc lam r φ θ / spdAsymGainRad η Rrad μoc =
      spdReactiveRatio lam r φ θ := by
  rw [spdAsymGainEva_def, spdAsymGainRad_def, spdReactiveRatio_def]
  have hc : η * μoc / (8 * Rrad) ≠ 0 :=
    div_ne_zero (mul_ne_zero hη hμoc) (mul_ne_zero (by norm_num) hRrad)
  field_simp [hc]; ring

/-- Strict positivity of the reactive-to-radiating channel gain ratio `rₛₚ𝒹 > 0` for all
parameters. -/
theorem spdReactiveRatio_pos (lam r φ θ : ℝ) :
    0 < spdReactiveRatio lam r φ θ := by
  rw [spdReactiveRatio_def]
  set u := lam ^ 2 / (r ^ 2 * dirCosY φ θ ^ 2)
  have hu2 : lam ^ 4 / (r ^ 4 * dirCosY φ θ ^ 4) = u ^ 2 := by dsimp only [u]; ring
  rw [hu2]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hid :
      1 - (1 / (12 * Real.pi ^ 2)) * u + (1 / (80 * Real.pi ^ 4)) * u ^ 2 =
        (u - 10 * Real.pi ^ 2 / 3) ^ 2 / (80 * Real.pi ^ 4) + 31 / 36 := by
    field_simp [hpi_ne]; ring
  rw [hid]
  have hsq : 0 ≤ (u - 10 * Real.pi ^ 2 / 3) ^ 2 / (80 * Real.pi ^ 4) := by positivity
  linarith

/-- Necessary and sufficient perpendicular-distance threshold `r Ψ > √(3/20) (λ / π)` for
evanescent waves to reduce the asymptotic SPD UPA channel gain (`rₛₚ𝒹 < 1`)
(Section III.B, eq. (21), Remark 3). -/
theorem spdReactiveRatio_lt_one_iff
    {lam r φ θ : ℝ} (hlam : 0 < lam) (hr : 0 < r)
    (hφ : φ ∈ Ioo 0 Real.pi) (hθ : θ ∈ Ioo 0 Real.pi) :
    spdReactiveRatio lam r φ θ < 1 ↔
      Real.sqrt (3 / 20) * (lam / Real.pi) < r * dirCosY φ θ := by
  have hΨ : 0 < dirCosY φ θ := dirCosY_pos hφ hθ
  have ha : 0 < r * dirCosY φ θ := mul_pos hr hΨ
  have hb : 0 < lam / Real.pi := div_pos hlam Real.pi_pos
  have hsqrt_pos : 0 < Real.sqrt (3 / 20) := Real.sqrt_pos.mpr (by norm_num)
  rw [spdReactiveRatio_def]
  set q := (lam / Real.pi) / (r * dirCosY φ θ)
  have hq_pos : 0 < q := div_pos hb ha
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hr_ne : r ≠ 0 := hr.ne'; have hΨ_ne : dirCosY φ θ ≠ 0 := hΨ.ne'
  have hid :
      1 - (1 / (12 * Real.pi ^ 2)) * (lam ^ 2 / (r ^ 2 * dirCosY φ θ ^ 2)) +
        (1 / (80 * Real.pi ^ 4)) * (lam ^ 4 / (r ^ 4 * dirCosY φ θ ^ 4)) - 1 =
      q ^ 2 * (q ^ 2 / 80 - 1 / 12) := by
    dsimp only [q]; field_simp [hpi_ne, hr_ne, hΨ_ne]; ring
  constructor
  · intro hlt
    have hneg : q ^ 2 * (q ^ 2 / 80 - 1 / 12) < 0 := by linarith
    have hq_sq : q ^ 2 < 20 / 3 := by
      have : q ^ 2 / 80 - 1 / 12 < 0 := by nlinarith [sq_pos_of_pos hq_pos]
      linarith
    have hmul_sq : (Real.sqrt (3 / 20) * (lam / Real.pi)) ^ 2 < (r * dirCosY φ θ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have hq_unfold : (lam / Real.pi) ^ 2 < (20 / 3) * (r * dirCosY φ θ) ^ 2 := by
        dsimp only [q] at hq_sq; rwa [div_pow, div_lt_iff₀ (sq_pos_of_pos ha)] at hq_sq
      linarith
    nlinarith
  · intro hgt
    have hmul_sq : (Real.sqrt (3 / 20) * (lam / Real.pi)) ^ 2 < (r * dirCosY φ θ) ^ 2 :=
      pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hmul_sq
    have hq_sq : q ^ 2 < 20 / 3 := by
      dsimp only [q]; rw [div_pow, div_lt_iff₀ (sq_pos_of_pos ha)]; linarith
    have hneg : q ^ 2 * (q ^ 2 / 80 - 1 / 12) < 0 := by
      have : q ^ 2 / 80 - 1 / 12 < 0 := by linarith
      nlinarith [sq_pos_of_pos hq_pos]
    linarith

/-- In the regime `r Ψ > √(3/20) (λ / π)` (in particular `r ≫ λ`), including the reactive region
strictly reduces the asymptotic SPD UPA channel gain: `G_{eva}^{upa} < G_{rad}^{upa}`
(Section III.B, Remark 3). -/
theorem spdAsymGainEva_lt_spdAsymGainRad
    {η Rrad μoc lam r φ θ : ℝ} (hη : 0 < η) (hRrad : 0 < Rrad) (hμoc : 0 < μoc)
    (hlam : 0 < lam) (hr : 0 < r) (hφ : φ ∈ Ioo 0 Real.pi) (hθ : θ ∈ Ioo 0 Real.pi)
    (hdist : Real.sqrt (3 / 20) * (lam / Real.pi) < r * dirCosY φ θ) :
    spdAsymGainEva η Rrad μoc lam r φ θ < spdAsymGainRad η Rrad μoc := by
  have hrad_pos : 0 < spdAsymGainRad η Rrad μoc := by rw [spdAsymGainRad_def]; positivity
  have hratio : spdReactiveRatio lam r φ θ < 1 :=
    (spdReactiveRatio_lt_one_iff hlam hr hφ hθ).mpr hdist
  have hdiv := spdAsymGainEva_div_spdAsymGainRad hη.ne' hRrad.ne' hμoc.ne' lam r φ θ
  rw [← hdiv, div_lt_one hrad_pos] at hratio
  exact hratio

/-- Exact value `rₛₚ𝒹 = 1 - 1/(12π²) + 1/(80π⁴)` when the perpendicular distance equals one
wavelength `r Ψ = λ` (Section III.B, eq. (22)). -/
theorem spdReactiveRatio_at_wavelength
    {lam r φ θ : ℝ} (hlam : 0 < lam) (heq : r * dirCosY φ θ = lam) :
    spdReactiveRatio lam r φ θ = 1 - 1 / (12 * Real.pi ^ 2) + 1 / (80 * Real.pi ^ 4) := by
  rw [spdReactiveRatio_def]
  have hsq : r ^ 2 * dirCosY φ θ ^ 2 = lam ^ 2 := by
    calc r ^ 2 * dirCosY φ θ ^ 2 = (r * dirCosY φ θ) ^ 2 := by ring
      _ = lam ^ 2 := by rw [heq]
  have hfour : r ^ 4 * dirCosY φ θ ^ 4 = lam ^ 4 := by
    calc r ^ 4 * dirCosY φ θ ^ 4 = (r * dirCosY φ θ) ^ 4 := by ring
      _ = lam ^ 4 := by rw [heq]
  rw [hsq, hfour, div_self (pow_ne_zero 2 hlam.ne'), div_self (pow_ne_zero 4 hlam.ne')]
  ring

/-- Rigorous numerical enclosure `0.9916 < rₛₚ𝒹 < 0.9918` (≈ 99.17%) at perpendicular distance
`r Ψ = λ` (Section III.B, eq. (22), Remark 4). -/
theorem spdReactiveRatio_at_wavelength_bounds
    {lam r φ θ : ℝ} (hlam : 0 < lam) (heq : r * dirCosY φ θ = lam) :
    0.9916 < spdReactiveRatio lam r φ θ ∧ spdReactiveRatio lam r φ θ < 0.9918 := by
  rw [spdReactiveRatio_at_wavelength hlam heq]
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hpi2_lo : (3.14 : ℝ) ^ 2 < Real.pi ^ 2 := pow_lt_pow_left₀ hpi_lo (by norm_num) two_ne_zero
  have hpi2_hi : Real.pi ^ 2 < (3.15 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le two_ne_zero
  have hpi4_lo : (3.14 : ℝ) ^ 4 < Real.pi ^ 4 :=
    pow_lt_pow_left₀ hpi_lo (by norm_num) (by decide)
  have hpi4_hi : Real.pi ^ 4 < (3.15 : ℝ) ^ 4 :=
    pow_lt_pow_left₀ hpi_hi Real.pi_pos.le (by decide)
  have hterm2_hi : 1 / (12 * Real.pi ^ 2) < 1 / (12 * (3.14 : ℝ) ^ 2) :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hterm2_lo : 1 / (12 * (3.15 : ℝ) ^ 2) < 1 / (12 * Real.pi ^ 2) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hterm4_hi : 1 / (80 * Real.pi ^ 4) < 1 / (80 * (3.14 : ℝ) ^ 4) :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hterm4_lo : 1 / (80 * (3.15 : ℝ) ^ 4) < 1 / (80 * Real.pi ^ 4) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  constructor <;> linarith

/-- Rapid decay of the reactive region impact with propagation distance: `lim_{r → ∞} rₛₚ𝒹 = 1`
(Section III.B, eq. (22), Remark 4). -/
theorem tendsto_spdReactiveRatio_atTop
    (lam : ℝ) {φ θ : ℝ} (hφ : φ ∈ Ioo 0 Real.pi) (hθ : θ ∈ Ioo 0 Real.pi) :
    Tendsto (fun r : ℝ ↦ spdReactiveRatio lam r φ θ) atTop (nhds 1) := by
  have hΨ : 0 < dirCosY φ θ := dirCosY_pos hφ hθ
  have hr2 : Tendsto (fun r : ℝ ↦ r ^ 2 * dirCosY φ θ ^ 2) atTop atTop :=
    Tendsto.atTop_mul_const (sq_pos_of_pos hΨ) (tendsto_pow_atTop two_ne_zero)
  have hr4 : Tendsto (fun r : ℝ ↦ r ^ 4 * dirCosY φ θ ^ 4) atTop atTop :=
    Tendsto.atTop_mul_const (pow_pos hΨ 4) (tendsto_pow_atTop (by decide : 4 ≠ 0))
  have ht2 : Tendsto (fun r : ℝ ↦ lam ^ 2 / (r ^ 2 * dirCosY φ θ ^ 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hr2
  have ht4 : Tendsto (fun r : ℝ ↦ lam ^ 4 / (r ^ 4 * dirCosY φ θ ^ 4)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hr4
  have hcomb :=
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (ht2.const_mul (1 / (12 * Real.pi ^ 2)))).add
      (ht4.const_mul (1 / (80 * Real.pi ^ 4)))
  convert hcomb.congr' (Eventually.of_forall fun r ↦ (spdReactiveRatio_def lam r φ θ).symm) using 2
  ring

end Papers.arxiv_2404_08343
