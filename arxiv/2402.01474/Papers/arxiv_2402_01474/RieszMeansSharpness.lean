module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Baur, Timo Weidl, "Eigenvalues of
   the magnetic Dirichlet Laplacian with constant magnetic field on disks in the strong field
   limit", arXiv:2402.01474, https://arxiv.org/abs/2402.01474v3, DOI:
   https://doi.org/10.1007/s13324-024-01008-8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.MagneticRieszMeans
public import PaperLib.Analysis.Spectral.MagneticWeylAsymptotics
public import Papers.arxiv_2402_01474.PolyaSharpness

/-!
# Sharpness of Magnetic Riesz-Mean Bounds (`γ ≥ 0`) and Unit-Area Disk Non-Vacuity

This module formalizes the paper's cited spectral inequalities (Equations (4), (5), and (7)),
Corollary 2.3 (`\label{cor:magnetic_disk_trace}` / `\label{eq:cor_magnetic_disk_trace}` across
the three regimes `γ = 0`, `0 < γ < 1`, and `γ ≥ 1`), and explicit non-vacuity witnesses on the
unit-area disk `D_{1/√π}` from Figure 1 of Matthias Baur and Timo Weidl (`arXiv:2402.01474v3`,
`sn-article.tex`).

All declarations are proved under standard Lean axioms.

## Source correspondence

* `arXiv:2402.01474v3` (`2024-02-02`, `sn-article.tex`):
  - `\label{eq:riesz_means_bound_ML_known}` (`L197`): `riesz_means_bound_ML_known`.
  - `\label{eq:liyau_bound_ML}` (`L344`): `liyau_bound_ML`.
  - `\label{eq:lambda_n_bound_ML_known}` (`L350`): `lambda_n_bound_ML_known`.
  - `\label{cor:magnetic_disk_trace}`, `\label{eq:cor_magnetic_disk_trace}` (`L367–372`,
    proof `L914–955`): `cor_magnetic_disk_trace_zero`, `cor_magnetic_disk_trace_lt_one`,
    `cor_magnetic_disk_trace_ge_one`, `cor_magnetic_disk_trace`.
  - Figure 1 (`L297–314`): `unitAreaDisk`, `volume_real_unitAreaDisk`,
    `unitAreaDisk_nonempty_and_finite`, `unitAreaDisk_polya_sharpness_witness`,
    `unitAreaDisk_riesz_sharpness_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory TopologicalSpace

namespace Papers.arxiv_2402_01474

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ### Section 1: Magnetic Spectral Bounds (Equations (4), (5), and (7)) -/

/-- **Magnetic Riesz-mean upper bound with excess factor (Equation (4))**:
`tr (H_B^Ω - λ)_-^γ ≤ R_γ L_{γ, 2}^{cl} |Ω| λ^{1 + γ}` for `γ ≥ 0`, `λ ≥ 0`, `B ∈ ℝ`. -/
theorem riesz_means_bound_ML_known {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
    (B : ℝ) {γ lam : ℝ} (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) :
    MagneticDirichlet.rieszMean Ω B γ lam ≤
      MagneticDirichlet.excessFactor γ * MagneticDirichlet.semiclassicalConst2D γ *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * lam ^ (1 + γ) :=
  MagneticDirichlet.rieszMean_le_excess_weyl hfin B hγ hlam

/-- **Erdős–Loss–Vougalter magnetic Li–Yau eigenvalue sum lower bound (Equation (5))**:
`2 π n² / |Ω| ≤ ∑_{k = 1}^n λ_k(Ω, B)` for every nonempty finite-measure open set `Ω ⊆ ℝ²`,
`B ∈ ℝ`, and `n ∈ ℕ`. -/
theorem liyau_bound_ML {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) (B : ℝ) (n : ℕ) :
    2 * Real.pi * (n : ℝ) ^ 2 / volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≤
      ∑ k ∈ Finset.Icc 1 n, MagneticDirichlet.eigenvalue Ω B k :=
  MagneticDirichlet.sum_eigenvalue_ge_erdosLossVougalter hfin hne B n

/-- **Magnetic `1 / 2`-Pólya eigenvalue lower bound (Equation (7))**:
`(1 / 2) · (4 π n / |Ω|) ≤ λ_n(Ω, B)` for `n ≥ 1` and `B ∈ ℝ`. -/
theorem lambda_n_bound_ML_known {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty) (B : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * (4 * Real.pi * (n : ℝ) / volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ≤
      MagneticDirichlet.eigenvalue Ω B n :=
  MagneticDirichlet.eigenvalue_ge_polya_half hfin hne B hn

/-! ### Section 2: Sharpness of Riesz-Mean Excess Factors (Corollary 2.3) -/

/-- **Corollary 2.3 (`γ = 0`)**: sharpness of `R_0 = 2` on every nonempty finite-measure open set
`Ω ⊆ ℝ²`. -/
theorem cor_magnetic_disk_trace_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ B₀ > 0, ∀ B ≥ B₀, ∃ lam > 0,
      MagneticDirichlet.excessFactor 0 - η ≤
        MagneticDirichlet.rieszMean Ω B 0 lam /
          (MagneticDirichlet.semiclassicalConst2D 0 *
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * lam ^ (1 + (0 : ℝ))) ∧
      MagneticDirichlet.rieszMean Ω B 0 lam /
          (MagneticDirichlet.semiclassicalConst2D 0 *
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * lam ^ (1 + (0 : ℝ))) ≤
        MagneticDirichlet.excessFactor 0 := by
  have hV_pos : 0 < volume.real (Ω : Set R2) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin
  let η' : ℝ := η / 4
  have hη' : 0 < η' := by positivity
  let r : ℝ := 2 / (1 + 2 * η')
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hgap : 2 - η < r := by
    dsimp only [r, η']
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨B₀, hB₀, hpol⟩ := thm_magnetic_polya_general_set hne hfin hη'
  refine ⟨B₀, hB₀, fun B hB ↦ ?_⟩
  obtain ⟨n, hn, _, hhi⟩ := hpol B hB
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hlam_n_pos : 0 < MagneticDirichlet.eigenvalue Ω B n :=
    MagneticDirichlet.eigenvalue_pos hne hfin B hn
  have hbound : r ≤
      4 * Real.pi * (n : ℝ) / (volume.real (Ω : Set R2) * MagneticDirichlet.eigenvalue Ω B n) := by
    have h1 : MagneticDirichlet.eigenvalue Ω B n ≤
        (1 + 2 * η') / 2 * (4 * Real.pi * (n : ℝ) / volume.real (Ω : Set R2)) := by
      have h2 := (mul_inv_le_iff₀ (by positivity : 0 < 4 * Real.pi * (n : ℝ) /
        volume.real (Ω : Set R2))).mp hhi
      linarith
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    dsimp only [r]
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ volume.real (Ω : Set R2))
    field_simp at hmul ⊢
    linarith
  have hupper (lam : ℝ) (hlam : 0 < lam) :
      MagneticDirichlet.rieszMean Ω B 0 lam /
          (MagneticDirichlet.semiclassicalConst2D 0 * volume.real (Ω : Set R2) *
            lam ^ (1 + (0 : ℝ))) ≤
        MagneticDirichlet.excessFactor 0 := by
    have hden_pos : 0 < MagneticDirichlet.semiclassicalConst2D 0 * volume.real (Ω : Set R2) *
        lam ^ (1 + (0 : ℝ)) := by
      have := MagneticDirichlet.semiclassicalConst2D_pos le_rfl
      have := Real.rpow_pos_of_pos hlam (1 + (0 : ℝ))
      positivity
    rw [div_le_iff₀ hden_pos]
    simpa only [mul_assoc] using MagneticDirichlet.rieszMean_le_excess_weyl hfin B le_rfl hlam.le
  rcases le_or_gt (2 - η) 0 with hneg | hpos
  · let lam : ℝ := 2 * MagneticDirichlet.eigenvalue Ω B n
    have hlam : 0 < lam := by positivity
    refine ⟨lam, hlam, ?_, hupper lam hlam⟩
    rw [MagneticDirichlet.excessFactor_zero]
    have hnn : 0 ≤ MagneticDirichlet.rieszMean Ω B 0 lam /
        (MagneticDirichlet.semiclassicalConst2D 0 * volume.real (Ω : Set R2) *
          lam ^ (1 + (0 : ℝ))) := by
      have := MagneticDirichlet.semiclassicalConst2D_nonneg le_rfl
      have := Real.rpow_nonneg hlam.le (1 + (0 : ℝ))
      exact div_nonneg (MagneticDirichlet.rieszMean_nonneg Ω B 0 lam) (by positivity)
    exact hneg.trans hnn
  · let m : ℝ := (2 - η + r) / 2
    have hm_pos : 0 < m := by dsimp only [m]; linarith
    have hm_gt : 2 - η < m := by dsimp only [m]; linarith
    have hm_lt : m < r := by dsimp only [m]; linarith
    let lam : ℝ := MagneticDirichlet.eigenvalue Ω B n * (r / m)
    have hlam : 0 < lam := by positivity
    have hlam_gt : MagneticDirichlet.eigenvalue Ω B n < lam := by
      dsimp only [lam]
      exact lt_mul_of_one_lt_right hlam_n_pos ((one_lt_div hm_pos).mpr hm_lt)
    have hn_le : n ≤ MagneticDirichlet.countingLt Ω B lam :=
      (MagneticDirichlet.eigenvalue_lt_iff_le_countingLt hne hfin B lam hn).mp hlam_gt
    have hn_cast : (n : ℝ) ≤ (MagneticDirichlet.countingLt Ω B lam : ℝ) := by
      exact_mod_cast hn_le
    refine ⟨lam, hlam, ?_, hupper lam hlam⟩
    rw [MagneticDirichlet.excessFactor_zero, MagneticDirichlet.rieszMean_zero_order,
      MagneticDirichlet.semiclassicalConst2D_zero, add_zero, Real.rpow_one]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hquot : 4 * Real.pi * (n : ℝ) / (volume.real (Ω : Set R2) * lam) =
        (4 * Real.pi * (n : ℝ) / (volume.real (Ω : Set R2) * MagneticDirichlet.eigenvalue Ω B n)) *
          (m / r) := by
      dsimp only [lam]; field_simp
    have hstep1 : 2 - η ≤ 4 * Real.pi * (n : ℝ) / (volume.real (Ω : Set R2) * lam) := by
      calc 2 - η ≤ m := hm_gt.le
        _ = r * (m / r) := by field_simp
        _ ≤ (4 * Real.pi * (n : ℝ) /
              (volume.real (Ω : Set R2) * MagneticDirichlet.eigenvalue Ω B n)) * (m / r) :=
            mul_le_mul_of_nonneg_right hbound (by positivity)
        _ = 4 * Real.pi * (n : ℝ) / (volume.real (Ω : Set R2) * lam) := hquot.symm
    have hstep2 : 4 * Real.pi * (n : ℝ) / (volume.real (Ω : Set R2) * lam) ≤
        (MagneticDirichlet.countingLt Ω B lam : ℝ) /
          (1 / (4 * Real.pi) * volume.real (Ω : Set R2) * lam) := by
      rw [show (MagneticDirichlet.countingLt Ω B lam : ℝ) /
          (1 / (4 * Real.pi) * volume.real (Ω : Set R2) * lam) =
          4 * Real.pi * (MagneticDirichlet.countingLt Ω B lam : ℝ) /
            (volume.real (Ω : Set R2) * lam) by field_simp]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn_cast (by positivity))
        (by positivity)
    exact hstep1.trans hstep2

/-- **Corollary 2.3 (`0 < γ < 1`)**: sharpness of `R_γ = 2 (γ / (γ + 1))^γ` via Frank's
order-lowering lemma (Lemma 3.31) and contradiction against `γ = 0`. -/
theorem cor_magnetic_disk_trace_lt_one
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
    {γ η : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) :
    ∃ B₀ > 0, ∀ B ≥ B₀, ∃ lam > 0,
      MagneticDirichlet.excessFactor γ - η ≤
        MagneticDirichlet.rieszMean Ω B γ lam /
          (MagneticDirichlet.semiclassicalConst2D γ *
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * lam ^ (1 + γ)) ∧
      MagneticDirichlet.rieszMean Ω B γ lam /
          (MagneticDirichlet.semiclassicalConst2D γ *
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * lam ^ (1 + γ)) ≤
        MagneticDirichlet.excessFactor γ := by
  have hV_pos : 0 < volume.real (Ω : Set R2) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin
  have hLγ_pos : 0 < MagneticDirichlet.semiclassicalConst2D γ :=
    MagneticDirichlet.semiclassicalConst2D_pos hγ0.le
  have hL0_pos : 0 < MagneticDirichlet.semiclassicalConst2D 0 :=
    MagneticDirichlet.semiclassicalConst2D_pos le_rfl
  have hRγ_pos : 0 < MagneticDirichlet.excessFactor γ :=
    MagneticDirichlet.excessFactor_pos hγ0.le
  let η₀ : ℝ := η * (MagneticDirichlet.excessFactor γ)⁻¹ * MagneticDirichlet.excessFactor 0 / 2
  have hη₀ : 0 < η₀ := by
    have := MagneticDirichlet.excessFactor_pos le_rfl
    positivity
  obtain ⟨B₀, hB₀, hzero⟩ := cor_magnetic_disk_trace_zero hne hfin hη₀
  refine ⟨B₀, hB₀, fun B hB ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hlt_all : ∀ μ : ℝ, 0 < μ →
      MagneticDirichlet.rieszMean Ω B γ μ /
          (MagneticDirichlet.semiclassicalConst2D γ * volume.real (Ω : Set R2) * μ ^ (1 + γ)) <
        MagneticDirichlet.excessFactor γ - η := by
    intro μ hμ
    by_contra! hle
    have hden_pos : 0 < MagneticDirichlet.semiclassicalConst2D γ * volume.real (Ω : Set R2) *
        μ ^ (1 + γ) := by
      have := Real.rpow_pos_of_pos hμ (1 + γ)
      positivity
    have hub_μ : MagneticDirichlet.rieszMean Ω B γ μ /
        (MagneticDirichlet.semiclassicalConst2D γ * volume.real (Ω : Set R2) * μ ^ (1 + γ)) ≤
        MagneticDirichlet.excessFactor γ :=
      (div_le_iff₀ hden_pos).mpr
        (by simpa only [mul_assoc] using
          MagneticDirichlet.rieszMean_le_excess_weyl hfin B hγ0.le hμ.le)
    exact absurd hub_μ (hnot μ hμ hle).not_ge
  have hR_nn : 0 ≤ MagneticDirichlet.excessFactor γ - η := by
    have h1 := hlt_all 1 one_pos
    have hden_pos : 0 < MagneticDirichlet.semiclassicalConst2D γ * volume.real (Ω : Set R2) *
        (1 : ℝ) ^ (1 + γ) := by
      rw [Real.one_rpow, mul_one]; positivity
    have hnn : 0 ≤ MagneticDirichlet.rieszMean Ω B γ 1 /
        (MagneticDirichlet.semiclassicalConst2D γ * volume.real (Ω : Set R2) *
          (1 : ℝ) ^ (1 + γ)) :=
      div_nonneg (MagneticDirichlet.rieszMean_nonneg Ω B γ 1) hden_pos.le
    linarith
  let R : ℝ := MagneticDirichlet.excessFactor γ - η
  let C : ℝ := R * MagneticDirichlet.semiclassicalConst2D γ * volume.real (Ω : Set R2)
  have hC_nn : 0 ≤ C := by positivity
  have hub : ∀ μ : ℝ, 0 < μ → MagneticDirichlet.rieszMean Ω B γ μ ≤ C * μ ^ (1 + γ) := by
    intro μ hμ
    have hden_pos : 0 < MagneticDirichlet.semiclassicalConst2D γ * volume.real (Ω : Set R2) *
        μ ^ (1 + γ) := by
      have := Real.rpow_pos_of_pos hμ (1 + γ)
      positivity
    have h1 := ((div_lt_iff₀ hden_pos).mp (hlt_all μ hμ)).le
    exact h1.trans_eq (by dsimp only [C]; ring)
  obtain ⟨lam, hlam, hlow, _⟩ := hzero B hB
  have hfrank := MagneticDirichlet.rieszMean_le_of_upper_order hne hfin B hγ0 hC_nn hub hlam
  have hquot0 : MagneticDirichlet.rieszMean Ω B 0 lam /
      (MagneticDirichlet.semiclassicalConst2D 0 * volume.real (Ω : Set R2) * lam ^ (1 + (0 : ℝ))) ≤
      R * (MagneticDirichlet.frankConst γ (1 + γ))⁻¹ *
        (MagneticDirichlet.semiclassicalConst2D γ / MagneticDirichlet.semiclassicalConst2D 0) := by
    rw [MagneticDirichlet.rieszMean_zero_order, add_zero, Real.rpow_one]
    have hden0 : 0 < MagneticDirichlet.semiclassicalConst2D 0 * volume.real (Ω : Set R2) * lam := by
      positivity
    rw [div_le_iff₀ hden0]
    refine hfrank.trans_eq ?_
    dsimp only [C]
    field_simp [hL0_pos.ne']
  have hcancel := MagneticDirichlet.frankConst_self_add_one hγ0 hγ1
  have hstrict : R * (MagneticDirichlet.frankConst γ (1 + γ))⁻¹ *
      (MagneticDirichlet.semiclassicalConst2D γ / MagneticDirichlet.semiclassicalConst2D 0) =
      MagneticDirichlet.excessFactor 0 - 2 * η₀ := by
    dsimp only [R, η₀]
    have hcalc : (MagneticDirichlet.excessFactor γ - η) *
          (MagneticDirichlet.frankConst γ (1 + γ))⁻¹ *
          (MagneticDirichlet.semiclassicalConst2D γ / MagneticDirichlet.semiclassicalConst2D 0) =
        (MagneticDirichlet.excessFactor γ * (MagneticDirichlet.frankConst γ (1 + γ))⁻¹ *
            (MagneticDirichlet.semiclassicalConst2D γ / MagneticDirichlet.semiclassicalConst2D 0)) *
          (1 - η * (MagneticDirichlet.excessFactor γ)⁻¹) := by
      field_simp [hRγ_pos.ne']
    rw [hcalc, hcancel]
    ring
  rw [hstrict] at hquot0
  linarith

/-- **Corollary 2.3 (`1 ≤ γ`)**: sharpness of `R_γ = 1` via fixed-field magnetic Weyl Riesz-mean
asymptotics as `λ → +∞`. -/
theorem cor_magnetic_disk_trace_ge_one
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
    {γ η : ℝ} (hγ : 1 ≤ γ) (hη : 0 < η) :
    ∃ B₀ > 0, ∀ B ≥ B₀, ∃ lam > 0,
      MagneticDirichlet.excessFactor γ - η ≤
        MagneticDirichlet.rieszMean Ω B γ lam /
          (MagneticDirichlet.semiclassicalConst2D γ *
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * lam ^ (1 + γ)) ∧
      MagneticDirichlet.rieszMean Ω B γ lam /
          (MagneticDirichlet.semiclassicalConst2D γ *
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * lam ^ (1 + γ)) ≤
        MagneticDirichlet.excessFactor γ := by
  have hV_pos : 0 < volume.real (Ω : Set R2) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have hLγ_pos : 0 < MagneticDirichlet.semiclassicalConst2D γ :=
    MagneticDirichlet.semiclassicalConst2D_pos hγ_pos.le
  refine ⟨1, one_pos, fun B _ ↦ ?_⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (MagneticDirichlet.rieszMean_eventually_ge_weyl_of_pos hne hfin B hγ_pos hη)
  let lam : ℝ := max T 1
  have hlam : 0 < lam := lt_of_lt_of_le one_pos (le_max_right T 1)
  have hpow_pos : 0 < lam ^ (1 + γ) := Real.rpow_pos_of_pos hlam (1 + γ)
  have hden_pos : 0 < MagneticDirichlet.semiclassicalConst2D γ * volume.real (Ω : Set R2) *
      lam ^ (1 + γ) := by positivity
  have hlow_raw := hT lam (le_max_left T 1)
  rw [← MagneticDirichlet.semiclassicalConst2D_def γ, mul_assoc (1 - η)] at hlow_raw
  have hlow : 1 - η ≤ MagneticDirichlet.rieszMean Ω B γ lam /
      (MagneticDirichlet.semiclassicalConst2D γ * volume.real (Ω : Set R2) * lam ^ (1 + γ)) :=
    (le_div_iff₀ hden_pos).mpr (by simpa [mul_assoc] using hlow_raw)
  have hup : MagneticDirichlet.rieszMean Ω B γ lam /
      (MagneticDirichlet.semiclassicalConst2D γ * volume.real (Ω : Set R2) * lam ^ (1 + γ)) ≤
      MagneticDirichlet.excessFactor γ :=
    (div_le_iff₀ hden_pos).mpr
      (by simpa only [mul_assoc] using
        MagneticDirichlet.rieszMean_le_excess_weyl hfin B hγ_pos.le hlam.le)
  rw [MagneticDirichlet.excessFactor_of_one_le hγ] at hup ⊢
  exact ⟨lam, hlam, hlow, hup⟩

/-- **Corollary 2.3**:
for every nonempty finite-measure open set `Ω ⊆ ℝ²`, every `γ ≥ 0`, and every `η > 0`, the excess
factor `R_γ = excessFactor γ` in Equation (4) is sharp in the strong-field limit. -/
theorem cor_magnetic_disk_trace
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤)
    {γ η : ℝ} (hγ : 0 ≤ γ) (hη : 0 < η) :
    ∃ B₀ > 0, ∀ B ≥ B₀, ∃ lam > 0,
      MagneticDirichlet.excessFactor γ - η ≤
        MagneticDirichlet.rieszMean Ω B γ lam /
          (MagneticDirichlet.semiclassicalConst2D γ *
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * lam ^ (1 + γ)) ∧
      MagneticDirichlet.rieszMean Ω B γ lam /
          (MagneticDirichlet.semiclassicalConst2D γ *
            volume.real (Ω : Set (EuclideanSpace ℝ (Fin 2))) * lam ^ (1 + γ)) ≤
        MagneticDirichlet.excessFactor γ := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · exact cor_magnetic_disk_trace_zero hne hfin hη
  · rcases lt_or_ge γ 1 with hγ1 | hγ1
    · exact cor_magnetic_disk_trace_lt_one hne hfin hγ_pos hγ1 hη
    · exact cor_magnetic_disk_trace_ge_one hne hfin hγ1 hη

/-! ### Section 3: Unit-Area Disk Non-Vacuity Witnesses (Figure 1) -/

/-- Open disk `D_{1/√π}` of unit area `|D_{1/√π}| = 1` from Figure 1 (`sn-article.tex:313`). -/
def unitAreaDisk : Opens (EuclideanSpace ℝ (Fin 2)) :=
  diskDomain (1 / Real.sqrt Real.pi)

/-- `unitAreaDisk` has unit Lebesgue area `1`. -/
theorem volume_real_unitAreaDisk :
    volume.real (unitAreaDisk : Set (EuclideanSpace ℝ (Fin 2))) = 1 := by
  have hR : 0 ≤ 1 / Real.sqrt Real.pi := by positivity
  rw [unitAreaDisk, volume_real_diskDomain hR, one_div, inv_pow,
    Real.sq_sqrt Real.pi_pos.le, mul_inv_cancel₀ Real.pi_pos.ne']

/-- Non-emptiness and finite Lebesgue measure of `unitAreaDisk`. -/
theorem unitAreaDisk_nonempty_and_finite :
    (unitAreaDisk : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      volume (unitAreaDisk : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ := by
  have hR : 0 < 1 / Real.sqrt Real.pi := div_pos one_pos (Real.sqrt_pos.mpr Real.pi_pos)
  exact ⟨nonempty_diskDomain hR, volume_diskDomain_ne_top (1 / Real.sqrt Real.pi)⟩

/-- Non-vacuity witness instantiating `thm_magnetic_polya_general_set` on `unitAreaDisk` at
tolerance `η = 1 / 10`. -/
theorem unitAreaDisk_polya_sharpness_witness :
    ∃ B₀ > 0, ∀ B ≥ B₀, ∃ n : ℕ, 1 ≤ n ∧
      (1 / 2 : ℝ) ≤ MagneticDirichlet.eigenvalue unitAreaDisk B n * (4 * Real.pi * (n : ℝ))⁻¹ ∧
      MagneticDirichlet.eigenvalue unitAreaDisk B n * (4 * Real.pi * (n : ℝ))⁻¹ ≤
        1 / 2 + 1 / 10 := by
  obtain ⟨hne, hfin⟩ := unitAreaDisk_nonempty_and_finite
  simpa only [volume_real_unitAreaDisk, div_one] using
    thm_magnetic_polya_general_set hne hfin (by norm_num : (0 : ℝ) < 1 / 10)

/-- Non-vacuity witness instantiating `cor_magnetic_disk_trace` on `unitAreaDisk` at order
`γ = 1 / 2` and tolerance `η = 1 / 10`. -/
theorem unitAreaDisk_riesz_sharpness_witness :
    ∃ B₀ > 0, ∀ B ≥ B₀, ∃ lam > 0,
      MagneticDirichlet.excessFactor (1 / 2) - 1 / 10 ≤
        MagneticDirichlet.rieszMean unitAreaDisk B (1 / 2) lam /
          (MagneticDirichlet.semiclassicalConst2D (1 / 2) * lam ^ (3 / 2 : ℝ)) ∧
      MagneticDirichlet.rieszMean unitAreaDisk B (1 / 2) lam /
          (MagneticDirichlet.semiclassicalConst2D (1 / 2) * lam ^ (3 / 2 : ℝ)) ≤
        MagneticDirichlet.excessFactor (1 / 2) := by
  obtain ⟨hne, hfin⟩ := unitAreaDisk_nonempty_and_finite
  have hnorm : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
  simpa only [volume_real_unitAreaDisk, mul_one, hnorm] using
    cor_magnetic_disk_trace hne hfin (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 10)

end Papers.arxiv_2402_01474
