module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Yu. Osipenko, "Recovery of
   differential operators from a noisy Fourier transform", arXiv:2404.03917,
   https://arxiv.org/abs/2404.03917. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.SphericalCoordinates
public import Papers.arxiv_2404_03917.Defs
public import Papers.arxiv_2404_03917.GeneralHomogeneousMain

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2404_03917.GeneralizedLaplaceLp

/-!
# Fractional Derivatives ($2 < p \le \infty$): Spherical Weight and Corollary 3

Spherical integral formulas, finiteness on $\Pi^{d-1}$, almost-everywhere non-vanishing of
$(i\xi)^\alpha$, domain equivalence
$X_p = \{x \in \mathcal{S}' : \psi_\mu^{\nu/2} Fx \in L^2, Fx \in L^p\}$, and Corollary 3
(`\label{cor1}`, Section 4, lines 483–518) of K. Yu. Osipenko,
*Recovery of differential operators from a noisy Fourier transform* (`arXiv:2404.03917`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Spherical weight integrand and integral (`\eqref{IIa}`)**:
   `sphericalWeightIntegrandFracDiff`, `sphericalWeightIntegralFracDiff`,
   `sphericalWeightIntegrandFracDiff_eq_general`, and
   `sphericalWeightIntegralFracDiff_eq_general`.
2. **Integrability, symbol non-vanishing, and domain $X_p$ equivalence**:
   `integrableOn_sphericalWeightIntegrandFracDiff`, `measurable_fracDiffSymbol`,
   `fracDiffSymbol_eq_zero_iff`, `ae_fracDiffSymbol_ne_zero`, and
   `admissiblePoint_fracDiff_iff`.
3. **Corollary 3**:
   `optimalMethodFracDiff`, `optimalMethodFracDiff_eq_optimalMethodHomog`, and
   `corollary_3_fracDiff_Lp`.

## Main declarations

- `Papers.arxiv_2404_03917.sphericalWeightIntegrandFracDiff`,
  `Papers.arxiv_2404_03917.sphericalWeightIntegralFracDiff`,
  `Papers.arxiv_2404_03917.sphericalWeightIntegrandFracDiff_eq_general`,
  `Papers.arxiv_2404_03917.sphericalWeightIntegralFracDiff_eq_general`,
  `Papers.arxiv_2404_03917.integrableOn_sphericalWeightIntegrandFracDiff`,
  `Papers.arxiv_2404_03917.measurable_fracDiffSymbol`,
  `Papers.arxiv_2404_03917.fracDiffSymbol_eq_zero_iff`,
  `Papers.arxiv_2404_03917.ae_fracDiffSymbol_ne_zero`,
  `Papers.arxiv_2404_03917.admissiblePoint_fracDiff_iff`,
  `Papers.arxiv_2404_03917.optimalMethodFracDiff`,
  `Papers.arxiv_2404_03917.optimalMethodFracDiff_eq_optimalMethodHomog`,
  `Papers.arxiv_2404_03917.corollary_3_fracDiff_Lp`.

## Source correspondence

- `main.tex` (`arXiv:2404.03917`, Section 2, lines 87–101):
  `admissiblePoint_fracDiff_iff`.
- `main.tex` (`arXiv:2404.03917`, Section 4, lines 483–518,
  `\eqref{IIa}`):
  `sphericalWeightIntegrandFracDiff`, `sphericalWeightIntegralFracDiff`,
  `sphericalWeightIntegrandFracDiff_eq_general`,
  `sphericalWeightIntegralFracDiff_eq_general`,
  `integrableOn_sphericalWeightIntegrandFracDiff`, `ae_fracDiffSymbol_ne_zero`,
  `optimalMethodFracDiff`, `corollary_3_fracDiff_Lp`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology SchwartzMap

namespace Papers.arxiv_2404_03917

/-! ### Private Exponent, Sphere-Bound, and Hyperplane-Measure Helpers -/

section Helpers

private lemma half_sub_invP_pos_local {p : ℝ≥0∞} (hp : 2 < p) :
    0 < 1 / 2 - (if p = ⊤ then (0 : ℝ) else 1 / p.toReal) := by
  split_ifs with htop
  · norm_num
  · have hp2 : (2 : ℝ) < p.toReal := by
      have h := ENNReal.toReal_strict_mono htop hp
      simpa using h
    have hlt : 1 / p.toReal < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hp2
    linarith

private lemma gamma_bounds {d : ℕ} {p : ℝ≥0∞} {ν η : ℝ} (hd : 2 ≤ d) (hp : 2 < p)
    (hη : 0 ≤ η) (hν : η < ν) :
    let invP : ℝ := if p = ⊤ then 0 else 1 / p.toReal
    let γ : ℝ := (ν - η) / (ν + (d : ℝ) * (1 / 2 - invP))
    0 < γ ∧ γ < 1 := by
  dsimp only
  have hsp : 0 < 1 / 2 - (if p = ⊤ then (0 : ℝ) else 1 / p.toReal) := half_sub_invP_pos_local hp
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hden : 0 < ν + (d : ℝ) * (1 / 2 - (if p = ⊤ then (0 : ℝ) else 1 / p.toReal)) := by
    nlinarith
  refine ⟨div_pos (sub_pos.mpr hν) hden, ?_⟩
  rw [div_lt_one hden]
  nlinarith

private lemma volume_sphericalBox_lt_top (d : ℕ) :
    volume (MeasureTheory.sphericalBox d) < ⊤ := by
  have heq : MeasureTheory.sphericalBox d =
      Set.univ.pi (fun k : Fin (d - 1) ↦
        if k.1 + 1 < d - 1 then Set.Icc (0 : ℝ) Real.pi else Set.Icc (0 : ℝ) (2 * Real.pi)) := by
    ext ω
    simp only [MeasureTheory.mem_sphericalBox, Set.mem_pi, Set.mem_univ, forall_true_left]
    refine forall_congr' fun k ↦ ?_
    split_ifs <;> rfl
  rw [heq]
  change Measure.pi (fun _ : Fin (d - 1) ↦ (volume : Measure ℝ)) _ < ⊤
  rw [Measure.pi_pi]
  refine ENNReal.prod_lt_top fun k _ ↦ ?_
  by_cases hk : k.1 + 1 < d - 1
  · simp [hk]
  · simp [hk, ENNReal.mul_lt_top]

private lemma continuous_sphericalDir_local (d : ℕ) :
    Continuous (MeasureTheory.sphericalDir d) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  by_cases hj : j.1 + 1 < d
  · simp only [MeasureTheory.sphericalDir_apply_of_lt _ hj]
    fun_prop
  · have hfn : (fun ω : Fin (d - 1) → ℝ ↦ MeasureTheory.sphericalDir d ω j) =
        fun ω ↦
          if hj' : j.1 + 1 < d then
            (∏ i ∈ Finset.Iio (⟨j.1, by omega⟩ : Fin (d - 1)), Real.sin (ω i)) *
              Real.cos (ω ⟨j.1, by omega⟩)
          else
            ∏ i : Fin (d - 1), Real.sin (ω i) := by
      ext ω
      rw [MeasureTheory.sphericalDir_def]
    rw [hfn]
    simp only [hj, ↓reduceDIte]
    fun_prop

private lemma abs_sphericalDir_le_one_local {d : ℕ} (hd : 2 ≤ d) (ω : Fin (d - 1) → ℝ) (k : Fin d) :
    |MeasureTheory.sphericalDir d ω k| ≤ 1 := by
  have hsq : (MeasureTheory.sphericalDir d ω k) ^ 2 ≤ 1 := by
    rw [← MeasureTheory.sphericalDir_norm_sq hd ω]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have habs2 : |MeasureTheory.sphericalDir d ω k| ^ 2 ≤ 1 := by
    simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (MeasureTheory.sphericalDir d ω k)]

private lemma sphericalDir_rpow_sum_lower_bound_local {d : ℕ} (hd : 2 ≤ d) {μ : ℝ} (hμ : 0 < μ)
    (ω : Fin (d - 1) → ℝ) :
    (if μ ≤ 2 then (1 : ℝ) else (d : ℝ) ^ (1 - μ / 2)) ≤
      ∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ := by
  split_ifs with hμ2
  · calc
      (1 : ℝ) = ∑ k : Fin d, (MeasureTheory.sphericalDir d ω k) ^ 2 :=
            (MeasureTheory.sphericalDir_norm_sq hd ω).symm
      _ = ∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ (2 : ℝ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Real.rpow_two, sq_abs]
      _ ≤ ∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            by_cases h0 : |MeasureTheory.sphericalDir d ω k| = 0
            · rw [h0, Real.zero_rpow two_ne_zero]
              exact Real.rpow_nonneg le_rfl _
            · exact Real.rpow_le_rpow_of_exponent_ge
                (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0))
                (abs_sphericalDir_le_one_local hd ω k) hμ2
  · have hμ_gt : 2 < μ := not_le.mp hμ2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    set p0 : ℝ := μ / 2
    set q0 : ℝ := μ / (μ - 2)
    have hp0 : 1 < p0 := by dsimp [p0]; linarith
    have hpq : Real.HolderConjugate p0 q0 := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp0, ?_⟩
      dsimp [p0, q0]
      field_simp [hμ.ne', (sub_pos.mpr hμ_gt).ne']
      ring
    have hholder := Real.inner_le_Lp_mul_Lq (Finset.univ : Finset (Fin d))
      (fun k ↦ (MeasureTheory.sphericalDir d ω k) ^ 2) (fun _ ↦ (1 : ℝ)) hpq
    have hlhs : ∑ k : Fin d, (MeasureTheory.sphericalDir d ω k) ^ 2 * 1 = 1 := by
      simpa using MeasureTheory.sphericalDir_norm_sq hd ω
    have hsum1 : ∑ k : Fin d, |(MeasureTheory.sphericalDir d ω k) ^ 2| ^ p0 =
        ∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [abs_pow, ← Real.rpow_natCast |MeasureTheory.sphericalDir d ω k| 2,
        ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat]
      congr 1
      dsimp [p0]
      ring
    have hsum2 : (∑ _k : Fin d, |(1 : ℝ)| ^ q0) ^ (1 / q0) = (d : ℝ) ^ (1 - 2 / μ) := by
      simp only [abs_one, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      congr 1
      dsimp [q0]
      field_simp [hμ.ne']
    rw [hlhs, hsum1, hsum2] at hholder
    set S : ℝ := ∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hpow := Real.rpow_le_rpow zero_le_one hholder (by positivity : 0 ≤ μ / 2)
    rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hS_nonneg _) (Real.rpow_nonneg hd_pos.le _),
      ← Real.rpow_mul hS_nonneg, ← Real.rpow_mul hd_pos.le] at hpow
    have hexp1 : 1 / p0 * (μ / 2) = 1 := by
      dsimp [p0]
      field_simp [hμ.ne']
    have hexp2 : (1 - 2 / μ) * (μ / 2) = μ / 2 - 1 := by
      field_simp [hμ.ne']
    rw [hexp1, Real.rpow_one, hexp2] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hd_pos.le (1 - μ / 2))
    rw [mul_one, ← mul_assoc, mul_right_comm, ← Real.rpow_add hd_pos] at hmul
    have hexp3 : 1 - μ / 2 + (μ / 2 - 1) = 0 := by ring
    rw [hexp3, Real.rpow_zero, one_mul] at hmul
    exact hmul

private lemma volume_coord_eq_zero_euclidean (d : ℕ) (j : Fin d) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) {t | t j = 0} = 0 := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre : ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) ⁻¹' {x : Fin d → ℝ | x j = 0} =
      {t : EuclideanSpace ℝ (Fin d) | t j = 0} := by
    ext t
    rfl
  have hmeas : MeasurableSet {x : Fin d → ℝ | x j = 0} :=
    measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  rw [← hpre, hmp.measure_preimage hmeas.nullMeasurableSet]
  have heq : ({x : Fin d → ℝ | x j = 0}) =
      Set.univ.pi (Function.update (fun _ : Fin d ↦ (Set.univ : Set ℝ)) j {0}) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro h i
      by_cases hij : i = j
      · subst hij; simpa using h
      · simp [hij]
    · intro h; simpa using h j
  rw [heq]
  change Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ)) _ = 0
  rw [Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

end Helpers

/-! ### Spherical Weight Integrand and Integral (`\eqref{IIa}`) -/

section SphericalIntegral

/-- Spherical weight integrand (`\eqref{IIa}`) for $\Lambda = D^\alpha$ and
$D = \Lambda_\mu^{\nu/2}$ on $\Pi^{d-1}$:
$\frac{(\prod_{k=1}^d |\widetilde{t}_k(\omega)|^{\alpha_k})^{q_1}}
{(\sum_{k=1}^d |\widetilde{t}_k(\omega)|^\mu)^{\nu q_1(1-\gamma_1)/\mu}} J(\omega)$,
where $|\alpha| = \sum_{j=1}^d \alpha_j$. -/
@[expose] noncomputable def sphericalWeightIntegrandFracDiff (d : ℕ) (p : ℝ≥0∞) (ν : ℝ)
    (α : Fin d → ℝ) (μ : ℝ) (ω : Fin (d - 1) → ℝ) : ℝ :=
  let η : ℝ := ∑ j : Fin d, α j
  let invP : ℝ := if p = ⊤ then 0 else 1 / p.toReal
  let γ1 : ℝ := (ν - η) / (ν + (d : ℝ) * (1 / 2 - invP))
  let q1 : ℝ := 1 / (γ1 * (1 / 2 - invP))
  ((∏ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ (α k)) ^ q1 /
    (∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ) ^ (ν * q1 * (1 - γ1) / μ)) *
    MeasureTheory.sphericalJacobian d ω

/-- Spherical weight integral (`\eqref{IIa}`) for $\Lambda = D^\alpha$ and
$D = \Lambda_\mu^{\nu/2}$ over $\Pi^{d-1}$. -/
@[expose] noncomputable def sphericalWeightIntegralFracDiff (d : ℕ) (p : ℝ≥0∞) (ν : ℝ)
    (α : Fin d → ℝ) (μ : ℝ) : ℝ :=
  ∫ ω in MeasureTheory.sphericalBox d,
    sphericalWeightIntegrandFracDiff d p ν α μ ω

/-- Specialization of the general homogeneous spherical integrand to $\varphi = \psi_\mu^{\nu/2}$
and $\psi(\xi) = (i\xi)^\alpha$ for $\mu > 0$. -/
theorem sphericalWeightIntegrandFracDiff_eq_general {d : ℕ} (p : ℝ≥0∞) {ν : ℝ}
    (α : Fin d → ℝ) {μ : ℝ} (hμ : 0 < μ) (ω : Fin (d - 1) → ℝ) :
    let η : ℝ := ∑ j : Fin d, α j
    let invP : ℝ := if p = ⊤ then 0 else 1 / p.toReal
    let γ1 : ℝ := (ν - η) / (ν + (d : ℝ) * (1 / 2 - invP))
    let q1 : ℝ := 1 / (γ1 * (1 / 2 - invP))
    sphericalWeightIntegrandFracDiff d p ν α μ ω =
      (‖fracDiffSymbol d α (MeasureTheory.sphericalDir d ω)‖ ^ q1 /
        ‖genLaplaceSymbol d μ ν (MeasureTheory.sphericalDir d ω)‖ ^ (q1 * (1 - γ1))) *
        MeasureTheory.sphericalJacobian d ω := by
  dsimp only [sphericalWeightIntegrandFracDiff]
  set t := MeasureTheory.sphericalDir d ω
  set η : ℝ := ∑ j : Fin d, α j
  set invP : ℝ := if p = ⊤ then 0 else 1 / p.toReal
  set γ1 : ℝ := (ν - η) / (ν + (d : ℝ) * (1 / 2 - invP))
  set q1 : ℝ := 1 / (γ1 * (1 / 2 - invP))
  have hSμ : 0 ≤ ∑ k : Fin d, |t k| ^ μ :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hnum : ‖fracDiffSymbol d α t‖ ^ q1 =
      (∏ k : Fin d, |t k| ^ (α k)) ^ q1 := by
    rw [norm_fracDiffSymbol]
  have hden : ‖genLaplaceSymbol d μ ν t‖ ^ (q1 * (1 - γ1)) =
      (∑ k : Fin d, |t k| ^ μ) ^ (ν * q1 * (1 - γ1) / μ) := by
    rw [norm_genLaplaceSymbol]
    change (((∑ k : Fin d, |t k| ^ μ) ^ (2 / μ)) ^ (ν / 2)) ^ (q1 * (1 - γ1)) = _
    rw [← Real.rpow_mul hSμ, ← Real.rpow_mul hSμ]
    congr 1
    field_simp [hμ.ne']
  rw [hnum, hden]

/-- Specialization of the general homogeneous spherical integral (`\eqref{Ieq}`) to
multi-index differentiation (`\eqref{IIa}`) for $\mu > 0$. -/
theorem sphericalWeightIntegralFracDiff_eq_general {d : ℕ} (p : ℝ≥0∞) {ν : ℝ}
    (α : Fin d → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    let η : ℝ := ∑ j : Fin d, α j
    let invP : ℝ := if p = ⊤ then 0 else 1 / p.toReal
    let γ1 : ℝ := (ν - η) / (ν + (d : ℝ) * (1 / 2 - invP))
    let q1 : ℝ := 1 / (γ1 * (1 / 2 - invP))
    sphericalWeightIntegralFracDiff d p ν α μ =
      ∫ ω in MeasureTheory.sphericalBox d,
        (‖fracDiffSymbol d α (MeasureTheory.sphericalDir d ω)‖ ^ q1 /
          ‖genLaplaceSymbol d μ ν (MeasureTheory.sphericalDir d ω)‖ ^ (q1 * (1 - γ1))) *
          MeasureTheory.sphericalJacobian d ω := by
  dsimp only [sphericalWeightIntegralFracDiff]
  exact setIntegral_congr_fun (measurableSet_sphericalBox d) fun ω _ ↦
    sphericalWeightIntegrandFracDiff_eq_general p α hμ ω

end SphericalIntegral

/-! ### Integrability on $\Pi^{d-1}$ and Symbol Non-Vanishing -/

section IntegrabilityAndSymbol

/-- Finiteness ($I < \infty$) of the spherical weight integral (`\eqref{IIa}`) on
$\Pi^{d-1} = [0, \pi]^{d-2} \times [0, 2\pi]$ for $d \ge 2$, $2 < p \le \infty$,
$\alpha_j \ge 0$, $\nu > \sum_{j=1}^d \alpha_j \ge 0$, and $\mu > 0$. -/
theorem integrableOn_sphericalWeightIntegrandFracDiff {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ≥0∞} (hp : 2 < p) {ν : ℝ} {α : Fin d → ℝ}
    (hα : ∀ j : Fin d, 0 ≤ α j) (hν : ∑ j : Fin d, α j < ν) {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (sphericalWeightIntegrandFracDiff d p ν α μ)
      (MeasureTheory.sphericalBox d) volume := by
  set η : ℝ := ∑ j : Fin d, α j
  set invP : ℝ := if p = ⊤ then 0 else 1 / p.toReal
  set γ1 : ℝ := (ν - η) / (ν + (d : ℝ) * (1 / 2 - invP))
  set q1 : ℝ := 1 / (γ1 * (1 / 2 - invP))
  have hη : 0 ≤ η := Finset.sum_nonneg fun j _ ↦ hα j
  obtain ⟨hγ_pos, hγ_lt⟩ := gamma_bounds (p := p) (ν := ν) (η := η) hd hp hη hν
  have hsp : 0 < 1 / 2 - invP := half_sub_invP_pos_local hp
  have hq1_pos : 0 < q1 := one_div_pos.mpr (mul_pos hγ_pos hsp)
  have hν_pos : 0 < ν := lt_of_le_of_lt hη hν
  have hexp_den : 0 ≤ ν * q1 * (1 - γ1) / μ :=
    div_nonneg (mul_nonneg (mul_nonneg hν_pos.le hq1_pos.le) (sub_nonneg.mpr hγ_lt.le)) hμ.le
  set cLow : ℝ := if μ ≤ 2 then 1 else (d : ℝ) ^ (1 - μ / 2)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hcLow_pos : 0 < cLow := by
    dsimp [cLow]
    split_ifs
    · exact zero_lt_one
    · exact Real.rpow_pos_of_pos hd_pos _
  have hdir_cont := continuous_sphericalDir_local d
  have hcoord_cont : ∀ k : Fin d, Continuous (fun ω : Fin (d - 1) → ℝ ↦
      MeasureTheory.sphericalDir d ω k) := fun k ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).comp hdir_cont
  have hPα_cont : Continuous (fun ω : Fin (d - 1) → ℝ ↦
      ∏ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ (α k)) := by
    have hterm : ∀ k : Fin d, Continuous (fun ω : Fin (d - 1) → ℝ ↦
        |MeasureTheory.sphericalDir d ω k| ^ (α k)) := fun k ↦
      (continuous_abs.comp (hcoord_cont k)).rpow_const fun _ ↦ Or.inr (hα k)
    fun_prop
  have hSμ_cont : Continuous (fun ω : Fin (d - 1) → ℝ ↦
      ∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ) := by
    have hterm : ∀ k : Fin d, Continuous (fun ω : Fin (d - 1) → ℝ ↦
        |MeasureTheory.sphericalDir d ω k| ^ μ) := fun k ↦
      (continuous_abs.comp (hcoord_cont k)).rpow_const fun _ ↦ Or.inr hμ.le
    fun_prop
  have hjac_cont : Continuous (MeasureTheory.sphericalJacobian d) := by
    have hjac_fn : MeasureTheory.sphericalJacobian d =
        fun ω ↦ ∏ k : Fin (d - 2), (Real.sin (ω ⟨k.1, by omega⟩)) ^ (d - 2 - k.1) := by
      ext ω
      exact MeasureTheory.sphericalJacobian_def d ω
    rw [hjac_fn]
    fun_prop
  have hcont : Continuous (sphericalWeightIntegrandFracDiff d p ν α μ) := by
    change Continuous fun ω : Fin (d - 1) → ℝ ↦
      ((∏ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ (α k)) ^ q1 /
        (∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ) ^ (ν * q1 * (1 - γ1) / μ)) *
        MeasureTheory.sphericalJacobian d ω
    refine ((hPα_cont.rpow_const fun _ ↦ Or.inr hq1_pos.le).div
      (hSμ_cont.rpow_const fun _ ↦ Or.inr hexp_den) fun ω ↦ ?_).mul hjac_cont
    have hlow := sphericalDir_rpow_sum_lower_bound_local hd hμ ω
    exact (Real.rpow_pos_of_pos (lt_of_lt_of_le hcLow_pos hlow) _).ne'
  set M : ℝ := 1 / cLow ^ (ν * q1 * (1 - γ1) / μ)
  refine IntegrableOn.of_bound (volume_sphericalBox_lt_top d)
    hcont.aestronglyMeasurable M ?_
  refine (ae_restrict_iff' (measurableSet_sphericalBox d)).mpr
    (Filter.Eventually.of_forall fun ω hω ↦ ?_)
  have hPα_nn : 0 ≤ ∏ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ (α k) :=
    Finset.prod_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hPα_le_one : ∏ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ (α k) ≤ 1 := by
    refine (Finset.prod_induction _ (fun x : ℝ ↦ 0 ≤ x ∧ x ≤ 1)
      (fun a b ha hb ↦ ⟨mul_nonneg ha.1 hb.1,
        (mul_le_mul ha.2 hb.2 hb.1 zero_le_one).trans_eq (mul_one 1)⟩)
      ⟨zero_le_one, le_rfl⟩ fun k _ ↦ ?_).2
    exact ⟨Real.rpow_nonneg (abs_nonneg _) _,
      Real.rpow_le_one (abs_nonneg _) (abs_sphericalDir_le_one_local hd ω k) (hα k)⟩
  have hnum_le : (∏ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ (α k)) ^ q1 ≤ 1 :=
    Real.rpow_le_one hPα_nn hPα_le_one hq1_pos.le
  have hSμ_lb : cLow ≤ ∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ :=
    sphericalDir_rpow_sum_lower_bound_local hd hμ ω
  have hden_ge : cLow ^ (ν * q1 * (1 - γ1) / μ) ≤
      (∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ) ^ (ν * q1 * (1 - γ1) / μ) :=
    Real.rpow_le_rpow hcLow_pos.le hSμ_lb hexp_den
  have hjac_nn := MeasureTheory.sphericalJacobian_nonneg hd hω
  have hjac_le := MeasureTheory.sphericalJacobian_le_one hd hω
  have hval_nn : 0 ≤ sphericalWeightIntegrandFracDiff d p ν α μ ω := by
    dsimp only [sphericalWeightIntegrandFracDiff]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hPα_nn _)
      (Real.rpow_nonneg (le_trans hcLow_pos.le hSμ_lb) _)) hjac_nn
  rw [Real.norm_of_nonneg hval_nn]
  dsimp only [sphericalWeightIntegrandFracDiff, M]
  calc
    ((∏ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ (α k)) ^ q1 /
        (∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ) ^ (ν * q1 * (1 - γ1) / μ)) *
        MeasureTheory.sphericalJacobian d ω
        ≤ ((∏ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ (α k)) ^ q1 /
            (∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ) ^
              (ν * q1 * (1 - γ1) / μ)) * 1 :=
          mul_le_mul_of_nonneg_left hjac_le
            (div_nonneg (Real.rpow_nonneg hPα_nn _)
              (Real.rpow_nonneg (le_trans hcLow_pos.le hSμ_lb) _))
    _ = (∏ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ (α k)) ^ q1 /
          (∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ) ^ (ν * q1 * (1 - γ1) / μ) :=
          mul_one _
    _ ≤ 1 / cLow ^ (ν * q1 * (1 - γ1) / μ) :=
          div_le_div₀ zero_le_one hnum_le (Real.rpow_pos_of_pos hcLow_pos _) hden_ge

/-- Borel measurability of the multi-index fractional derivative symbol $(i\xi)^\alpha$. -/
theorem measurable_fracDiffSymbol (d : ℕ) (α : Fin d → ℝ) :
    Measurable (fracDiffSymbol d α) := by
  have hfn : fracDiffSymbol d α = fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ∏ j : Fin d, (Complex.I * (ξ j : ℂ)) ^ (α j : ℂ) := rfl
  rw [hfn]
  refine Finset.measurable_fun_prod Finset.univ fun j _ ↦ ?_
  have hcoord : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ Complex.I * (ξ j : ℂ)) :=
    measurable_const.mul (Complex.measurable_ofReal.comp
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable)
  exact hcoord.pow_const _

/-- Characterization of zeros of $(i t)^\alpha$ for $\alpha_j \ge 0$:
$(i t)^\alpha = 0$ if and only if $t_j = 0$ for some coordinate $j$ with $\alpha_j > 0$. -/
theorem fracDiffSymbol_eq_zero_iff {d : ℕ} {α : Fin d → ℝ} (hα : ∀ j : Fin d, 0 ≤ α j)
    (t : EuclideanSpace ℝ (Fin d)) :
    fracDiffSymbol d α t = 0 ↔ ∃ j : Fin d, 0 < α j ∧ t j = 0 := by
  change (∏ j : Fin d, (Complex.I * (t j : ℂ)) ^ (α j : ℂ)) = 0 ↔ _
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j, _, hj⟩
    rw [Complex.cpow_eq_zero_iff, mul_eq_zero, Complex.ofReal_eq_zero,
      Complex.ofReal_ne_zero] at hj
    rcases hj.1 with hI | htj
    · exact absurd hI Complex.I_ne_zero
    · exact ⟨j, lt_of_le_of_ne (hα j) (Ne.symm hj.2), htj⟩
  · rintro ⟨j, hαj, htj⟩
    refine ⟨j, Finset.mem_univ j, ?_⟩
    rw [Complex.cpow_eq_zero_iff]
    exact ⟨by simp [htj], Complex.ofReal_ne_zero.mpr hαj.ne'⟩

/-- For $\alpha_j \ge 0$, $(i t)^\alpha \ne 0$ for Lebesgue almost all
$t \in \mathbb{R}^d$. -/
theorem ae_fracDiffSymbol_ne_zero {d : ℕ} {α : Fin d → ℝ}
    (hα : ∀ j : Fin d, 0 ≤ α j) :
    ∀ᵐ t : EuclideanSpace ℝ (Fin d) ∂volume, fracDiffSymbol d α t ≠ 0 := by
  have hae_coord : ∀ᵐ t : EuclideanSpace ℝ (Fin d) ∂volume, ∀ j : Fin d, t j ≠ 0 :=
    ae_all_iff.mpr fun j ↦ ae_iff.mpr (by simpa using volume_coord_eq_zero_euclidean d j)
  filter_upwards [hae_coord] with t ht h0
  obtain ⟨j, _, htj⟩ := (fracDiffSymbol_eq_zero_iff hα t).mp h0
  exact ht j htj

end IntegrabilityAndSymbol

/-! ### Domain Equivalence $X_p$ for Fractional Derivatives -/

section DomainEquivalence

/-- Characterization of the admissible domain $X_p$ (`main.tex` lines 87–101) for fractional
derivatives $D^\alpha$ with $d \ge 1$, $2 \le p \le \infty$, $\alpha_j \ge 0$,
$\sum_{j=1}^d \alpha_j < \nu$, and $\mu > 0$: the condition $(i\xi)^\alpha Fx \in L^2(\mathbb{R}^d)$
is automatic from $Fx \in L^p$ and $\psi_\mu^{\nu/2} Fx \in L^2(\mathbb{R}^d)$. -/
theorem admissiblePoint_fracDiff_iff {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 ≤ p) {ν : ℝ} {α : Fin d → ℝ} (hα : ∀ j : Fin d, 0 ≤ α j)
    (hν : ∑ j : Fin d, α j < ν) {μ : ℝ} (hμ : 0 < μ)
    (x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    AdmissiblePoint (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) p x ↔
      ∃ (fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (φfx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        HasFourierRepLp p x fx ∧ (∀ᵐ ξ, φfx ξ = genLaplaceSymbol d μ ν ξ * fx ξ) := by
  constructor
  · rintro ⟨fx, φfx, _, hfx, hφ, _⟩
    exact ⟨fx, φfx, hfx, hφ⟩
  · rintro ⟨fx, φfx, hfx, hφ⟩
    set η : ℝ := ∑ j : Fin d, α j
    have hη : 0 ≤ η := Finset.sum_nonneg fun j _ ↦ hα j
    have hν_pos : 0 < ν := lt_of_le_of_lt hη hν
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    set cLow : ℝ := if μ ≤ 2 then 1 else (d : ℝ) ^ (1 - μ / 2)
    have hcLow_pos : 0 < cLow := by
      dsimp [cLow]; split_ifs
      · exact zero_lt_one
      · exact Real.rpow_pos_of_pos hd_pos _
    have hc_pow_pos : 0 < cLow ^ (ν / μ) := Real.rpow_pos_of_pos hcLow_pos _
    have hsym_unit : ∀ u : EuclideanSpace ℝ (Fin d), (∀ j, |u j| ≤ 1) →
        ‖fracDiffSymbol d α u‖ ≤ 1 := by
      intro u hu
      rw [norm_fracDiffSymbol]
      exact Finset.prod_le_one₀ (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (fun j _ ↦ Real.rpow_le_one (abs_nonneg _) (hu j) (hα j))
    have hM₁ : ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖fracDiffSymbol d α ξ‖ ≤ 1 := by
      intro ξ hξ
      have hlt : ‖ξ‖ < 1 := by simpa [dist_zero_right] using Metric.mem_ball.mp hξ
      exact hsym_unit ξ fun j ↦ (PiLp.norm_apply_le ξ j).trans hlt.le
    have hM₂ : ∀ ξ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖fracDiffSymbol d α ξ‖ ≤ (1 / cLow ^ (ν / μ)) * ‖genLaplaceSymbol d μ ν ξ‖ := by
      intro ξ hξ
      have hr : 1 ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hξ
      have hr_pos : 0 < ‖ξ‖ := lt_of_lt_of_le zero_lt_one hr
      set u : EuclideanSpace ℝ (Fin d) := ‖ξ‖⁻¹ • ξ
      have hu : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_cancel₀ hr_pos.ne']
      have hξ_eq : ξ = ‖ξ‖ • u := by dsimp only [u]; rw [smul_inv_smul₀ hr_pos.ne']
      have hu_coords : ∀ j, |u j| ≤ 1 := fun j ↦ by
        simpa [Real.norm_eq_abs, hu] using PiLp.norm_apply_le u j
      have hnum : ‖fracDiffSymbol d α ξ‖ ≤ ‖ξ‖ ^ ν * 1 := by
        have hhom : ‖fracDiffSymbol d α ξ‖ = ‖ξ‖ ^ η * ‖fracDiffSymbol d α u‖ := by
          conv_lhs => rw [hξ_eq]
          exact fracDiffSymbol_homog α ‖ξ‖ hr_pos u
        rw [hhom]
        exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hr hν.le)
          (hsym_unit u hu_coords) (norm_nonneg _) (Real.rpow_nonneg hr_pos.le _)
      have hden := genLaplaceSymbol_norm_ge_rpow hd hμ hν_pos.le ξ
      calc
        ‖fracDiffSymbol d α ξ‖ ≤ ‖ξ‖ ^ ν * 1 := hnum
        _ = (1 / cLow ^ (ν / μ)) * (cLow ^ (ν / μ) * ‖ξ‖ ^ ν) := by
              field_simp [hc_pow_pos.ne']
        _ ≤ (1 / cLow ^ (ν / μ)) * ‖genLaplaceSymbol d μ ν ξ‖ :=
              mul_le_mul_of_nonneg_left hden (div_nonneg zero_le_one hc_pow_pos.le)
    have hmem := memLp_mul_of_memLp_genLaplace_bound hp
      (measurable_fracDiffSymbol d α) hM₁ hM₂ hφ
    exact ⟨fx, φfx, hmem.toLp _, hfx, hφ, hmem.coeFn_toLp⟩

end DomainEquivalence

/-! ### Corollary 3: Optimal Recovery of $D^\alpha$ ($2 < p \le \infty$) -/

section Corollary3

/-- Optimal recovery method for $D^\alpha$ from a noisy Fourier transform
under the generalized Laplace constraint $\|\Lambda_\mu^{\nu/2} x\|_{L^2} \le 1$:
$\widehat{m}(y)(t) = F^{-1}\bigl((1 - \beta \psi_\mu^\nu(t) /
(|t_1|^{2\alpha_1}\cdots|t_d|^{2\alpha_d}))_+ (it)^\alpha y(t)\bigr)$. -/
noncomputable def optimalMethodFracDiff (d : ℕ) (p : ℝ≥0∞)
    (α : Fin d → ℝ) (μ ν β : ℝ)
    (y : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact if h : MemLp (fun t ↦
      ((max 0 (1 - β * (psiTheta d μ t) ^ ν /
        (∏ j : Fin d, |t j| ^ (2 * α j))) : ℝ) : ℂ) *
        fracDiffSymbol d α t * y t) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))) then
    nonUnitaryFourierInvL2 d (h.toLp _)
  else 0

/-- Equivalence between `optimalMethodFracDiff` and `optimalMethodHomog` applied to
$\psi_\mu^{\nu/2}$ and $(i\xi)^\alpha$. -/
theorem optimalMethodFracDiff_eq_optimalMethodHomog (d : ℕ) (p : ℝ≥0∞)
    (α : Fin d → ℝ) (μ ν β : ℝ) :
    optimalMethodFracDiff d p α μ ν β =
      optimalMethodHomog d p (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) β := by
  funext y
  have hfn : (fun t ↦ ((max 0 (1 - β * (psiTheta d μ t) ^ ν /
        (∏ j : Fin d, |t j| ^ (2 * α j))) : ℝ) : ℂ) * fracDiffSymbol d α t * y t) =
      fun t ↦ ((max 0 (1 - β * ‖genLaplaceSymbol d μ ν t‖ ^ 2 /
        ‖fracDiffSymbol d α t‖ ^ 2) : ℝ) : ℂ) * fracDiffSymbol d α t * y t := by
    ext t
    have hμ_sq : ‖genLaplaceSymbol d μ ν t‖ ^ 2 = (psiTheta d μ t) ^ ν := by
      rw [norm_genLaplaceSymbol, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (psiTheta_nonneg d μ t), Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
    have hα_sq : ‖fracDiffSymbol d α t‖ ^ 2 = ∏ j : Fin d, |t j| ^ (2 * α j) := by
      rw [norm_fracDiffSymbol, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, mul_comm]
    rw [hμ_sq, hα_sq]
  classical
  by_cases hmem : MemLp (fun t ↦
      ((max 0 (1 - β * (psiTheta d μ t) ^ ν /
        (∏ j : Fin d, |t j| ^ (2 * α j))) : ℝ) : ℂ) *
        fracDiffSymbol d α t * y t) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
  · have hmem' : MemLp (fun t ↦
        ((max 0 (1 - β * ‖genLaplaceSymbol d μ ν t‖ ^ 2 /
          ‖fracDiffSymbol d α t‖ ^ 2) : ℝ) : ℂ) * fracDiffSymbol d α t * y t) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := hfn ▸ hmem
    rw [optimalMethodHomog_eq_of_memLp hmem']
    simp only [optimalMethodFracDiff, hmem, ↓reduceDIte]
    congr 1
    apply Lp.ext
    filter_upwards [hmem.coeFn_toLp, hmem'.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2]
    exact congrFun hfn t
  · have hmem' : ¬ MemLp (fun t ↦
        ((max 0 (1 - β * ‖genLaplaceSymbol d μ ν t‖ ^ 2 /
          ‖fracDiffSymbol d α t‖ ^ 2) : ℝ) : ℂ) * fracDiffSymbol d α t * y t) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by rwa [← hfn]
    rw [optimalMethodHomog_eq_zero_of_not_memLp hmem']
    simp only [optimalMethodFracDiff, hmem, ↓reduceDIte]

/-- Unfolding `optimalMethodFracDiff` when the truncated multiplier product lies in $L^2$. -/
theorem optimalMethodFracDiff_eq_of_memLp {d : ℕ} {p : ℝ≥0∞}
    {α : Fin d → ℝ} {μ ν β : ℝ} {y : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h : MemLp (fun t ↦
      ((max 0 (1 - β * (psiTheta d μ t) ^ ν /
        (∏ j : Fin d, |t j| ^ (2 * α j))) : ℝ) : ℂ) *
        fracDiffSymbol d α t * y t) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    optimalMethodFracDiff d p α μ ν β y = nonUnitaryFourierInvL2 d (h.toLp _) := by
  classical simp [optimalMethodFracDiff, h]

/-- **Corollary 3**: For $d \ge 2$, $2 < p \le \infty$, $\alpha_j \ge 0$,
$\nu > |\alpha| = \sum_{j=1}^d \alpha_j \ge 0$, $\mu > 0$, and $\delta > 0$, specializes Theorem 1
to $\Lambda = D^\alpha$ and $D = \Lambda_\mu^{\nu/2}$ with spherical weight integral
`sphericalWeightIntegralFracDiff`: gives the exact optimal recovery error, optimality of
`optimalMethodFracDiff`, and the sharp Carlson/Gagliardo–Nirenberg-type inequality with optimal
constant. -/
theorem corollary_3_fracDiff_Lp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ν : ℝ} {α : Fin d → ℝ} {μ δ : ℝ} (hd : 2 ≤ d) (hp : 2 < p)
    (hα : ∀ j : Fin d, 0 ≤ α j) (hν : ∑ j : Fin d, α j < ν) (hμ : 0 < μ) (hδ : 0 < δ) :
    let η := ∑ j : Fin d, α j
    let I := sphericalWeightIntegralFracDiff d p ν α μ
    let β := betaHomog d p ν η δ I
    optimalRecoveryError (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) p δ =
      ENNReal.ofReal (optimalErrorHomog d p ν η δ I) ∧
    methodError (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) p δ
        (optimalMethodFracDiff d p α μ ν β) =
      optimalRecoveryError (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) p δ ∧
    (∀ x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
      AdmissiblePoint (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) p x →
      ∀ fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))),
        HasFourierRepLp p x fx →
        ‖opLambda (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) p x‖ ≤
          sharpConstHomog d p ν η I * ‖fx‖ ^ gammaHomog d p ν η *
            ‖opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) p x‖ ^
              (1 - gammaHomog d p ν η)) ∧
    (∀ C < sharpConstHomog d p ν η I,
      ¬ (∀ x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
          AdmissiblePoint (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) p x →
          ∀ fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))),
            HasFourierRepLp p x fx →
            ‖opLambda (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) p x‖ ≤
              C * ‖fx‖ ^ gammaHomog d p ν η *
                ‖opD (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) p x‖ ^
                  (1 - gammaHomog d p ν η))) := by
  set η : ℝ := ∑ j : Fin d, α j
  have hη : 0 ≤ η := Finset.sum_nonneg fun j _ ↦ hα j
  obtain ⟨hγ_pos, hγ_lt⟩ := gamma_bounds (p := p) (ν := ν) (η := η) hd hp hη hν
  have hγ_eq : gammaHomog d p ν η =
      (ν - η) / (ν + (d : ℝ) * (1 / 2 - if p = ⊤ then 0 else 1 / p.toReal)) := by
    simp [gammaHomog_def, invP_def]
  have hI_int_frac := integrableOn_sphericalWeightIntegrandFracDiff hd hp hα hν hμ
  have hI_int : IntegrableOn (sphericalWeightIntegrand d p ν η
      (genLaplaceSymbol d μ ν) (fracDiffSymbol d α)) (MeasureTheory.sphericalBox d) := by
    refine hI_int_frac.congr_fun (fun ω _ ↦ ?_) (measurableSet_sphericalBox d)
    rw [sphericalWeightIntegrand_def, sphericalWeightIntegrandFracDiff_eq_general p α hμ ω]
    simp only [gammaHomog_def, qStarHomog_def, invP_def, η]
  have hI_eq : sphericalWeightIntegralFracDiff d p ν α μ =
      sphericalWeightIntegral d p ν η (genLaplaceSymbol d μ ν) (fracDiffSymbol d α) := by
    rw [sphericalWeightIntegral_def]
    refine setIntegral_congr_fun (measurableSet_sphericalBox d) fun ω _ ↦ ?_
    rw [sphericalWeightIntegrand_def, sphericalWeightIntegrandFracDiff_eq_general p α hμ ω]
    simp only [gammaHomog_def, qStarHomog_def, invP_def, η]
  have hthm1 := theorem_1_optimalRecovery_homogeneous hd hp
    (fracDiffSymbol_homog α) (psiTheta_rpow_homog hμ ν)
    (measurable_genLaplaceSymbol d hμ ν) (measurable_fracDiffSymbol d α)
    (ae_fracDiffSymbol_ne_zero hα) (ae_genLaplaceSymbol_ne_zero hd hμ ν)
    (hγ_eq ▸ hγ_pos) (hγ_eq ▸ hγ_lt) hδ hI_int
  dsimp only at hthm1 ⊢
  rw [hI_eq, optimalMethodFracDiff_eq_optimalMethodHomog]
  exact hthm1

end Corollary3

end Papers.arxiv_2404_03917
