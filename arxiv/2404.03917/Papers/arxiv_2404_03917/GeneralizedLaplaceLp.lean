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

/-!
# Generalized Laplace Operators ($2 < p \le \infty$): Spherical Weight and Corollary 1

Spherical integral formulas, coordinate power bounds (`\eqref{etd1}`–`\eqref{etd2}`), finiteness on
$\Pi^{d-1}$, almost-everywhere non-vanishing of $\psi_\theta^{\eta/2}$, domain equivalence
$X_p = \{x \in \mathcal{S}' : \psi_\mu^{\nu/2} Fx \in L^2, Fx \in L^p\}$, and Corollary 1
(`\label{cor}`, Section 3, lines 193–258) of K. Yu. Osipenko,
*Recovery of differential operators from a noisy Fourier transform* (`arXiv:2404.03917`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Spherical weight integrand and integral (`\eqref{II}`)**:
   `sphericalWeightIntegrandGenLaplace`, `sphericalWeightIntegralGenLaplace`,
   `sphericalWeightIntegrandGenLaplace_eq_general`, and
   `sphericalWeightIntegralGenLaplace_eq_general`.
2. **Coordinate power bounds on $S^{d-1}$ (`\eqref{etd1}` and `\eqref{etd2}`)**:
   `abs_sphericalDir_le_one`, `sum_abs_sphericalDir_rpow_le`,
   `one_le_sum_abs_sphericalDir_rpow_of_le_two`, `rpow_le_sum_abs_sphericalDir_rpow_of_two_lt`,
   and `sphericalDir_rpow_sum_lower_bound`.
3. **Integrability, symbol non-vanishing, and domain $X_p$ equivalence**:
   `integrableOn_sphericalWeightIntegrandGenLaplace`, `measurable_genLaplaceSymbol`,
   `genLaplaceSymbol_eq_zero_imp`, `ae_genLaplaceSymbol_ne_zero`, and
   `admissiblePoint_genLaplace_iff`.
4. **Corollary 1**:
   `optimalMethodGenLaplace`, `optimalMethodGenLaplace_eq_optimalMethodHomog`, and
   `corollary_1_genLaplace_Lp`.

## Main declarations

- `Papers.arxiv_2404_03917.sphericalWeightIntegrandGenLaplace`,
  `Papers.arxiv_2404_03917.sphericalWeightIntegralGenLaplace`,
  `Papers.arxiv_2404_03917.sphericalWeightIntegrandGenLaplace_eq_general`,
  `Papers.arxiv_2404_03917.sphericalWeightIntegralGenLaplace_eq_general`,
  `Papers.arxiv_2404_03917.abs_sphericalDir_le_one`,
  `Papers.arxiv_2404_03917.sum_abs_sphericalDir_rpow_le`,
  `Papers.arxiv_2404_03917.one_le_sum_abs_sphericalDir_rpow_of_le_two`,
  `Papers.arxiv_2404_03917.rpow_le_sum_abs_sphericalDir_rpow_of_two_lt`,
  `Papers.arxiv_2404_03917.sphericalDir_rpow_sum_lower_bound`,
  `Papers.arxiv_2404_03917.integrableOn_sphericalWeightIntegrandGenLaplace`,
  `Papers.arxiv_2404_03917.measurable_genLaplaceSymbol`,
  `Papers.arxiv_2404_03917.genLaplaceSymbol_eq_zero_imp`,
  `Papers.arxiv_2404_03917.ae_genLaplaceSymbol_ne_zero`,
  `Papers.arxiv_2404_03917.admissiblePoint_genLaplace_iff`,
  `Papers.arxiv_2404_03917.optimalMethodGenLaplace`,
  `Papers.arxiv_2404_03917.optimalMethodGenLaplace_eq_optimalMethodHomog`,
  `Papers.arxiv_2404_03917.corollary_1_genLaplace_Lp`.

## Source correspondence

- `main.tex` (`arXiv:2404.03917`, Section 2, lines 87–101):
  `admissiblePoint_genLaplace_iff`.
- `main.tex` (`arXiv:2404.03917`, Section 3, lines 193–258,
  `\eqref{II}`, `\eqref{etd1}`, `\eqref{etd2}`):
  `sphericalWeightIntegrandGenLaplace`, `sphericalWeightIntegralGenLaplace`,
  `one_le_sum_abs_sphericalDir_rpow_of_le_two`, `rpow_le_sum_abs_sphericalDir_rpow_of_two_lt`,
  `integrableOn_sphericalWeightIntegrandGenLaplace`, `optimalMethodGenLaplace`,
  `corollary_1_genLaplace_Lp`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology SchwartzMap

namespace Papers.arxiv_2404_03917

/-! ### Private Exponent and Box-Measure Helpers -/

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

end Helpers

/-! ### Spherical Weight Integrand and Integral (`\eqref{II}`) -/

section SphericalIntegral

/-- Spherical weight integrand (`\eqref{II}`) for $\Lambda = \Lambda_\theta^{\eta/2}$ and
$D = \Lambda_\mu^{\nu/2}$ on $\Pi^{d-1}$:
$\frac{(\sum_{k=1}^d |\widetilde{t}_k(\omega)|^\theta)^{\eta q^*/\theta}}
{(\sum_{k=1}^d |\widetilde{t}_k(\omega)|^\mu)^{\nu q^*(1-\gamma)/\mu}} J(\omega)$. -/
@[expose] noncomputable def sphericalWeightIntegrandGenLaplace (d : ℕ) (p : ℝ≥0∞)
    (ν η θ μ : ℝ) (ω : Fin (d - 1) → ℝ) : ℝ :=
  let invP : ℝ := if p = ⊤ then 0 else 1 / p.toReal
  let γ : ℝ := (ν - η) / (ν + (d : ℝ) * (1 / 2 - invP))
  let qs : ℝ := 1 / (γ * (1 / 2 - invP))
  ((∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ θ) ^ (η * qs / θ) /
    (∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ) ^ (ν * qs * (1 - γ) / μ)) *
    MeasureTheory.sphericalJacobian d ω

/-- Spherical weight integral (`\eqref{II}`) for $\Lambda = \Lambda_\theta^{\eta/2}$ and
$D = \Lambda_\mu^{\nu/2}$ over $\Pi^{d-1}$. -/
@[expose] noncomputable def sphericalWeightIntegralGenLaplace (d : ℕ) (p : ℝ≥0∞)
    (ν η θ μ : ℝ) : ℝ :=
  ∫ ω in MeasureTheory.sphericalBox d,
    sphericalWeightIntegrandGenLaplace d p ν η θ μ ω

/-- Specialization of the general homogeneous spherical integrand to generalized Laplace
symbols $\varphi = \psi_\mu^{\nu/2}$ and $\psi = \psi_\theta^{\eta/2}$ for $\theta, \mu > 0$. -/
theorem sphericalWeightIntegrandGenLaplace_eq_general {d : ℕ} (p : ℝ≥0∞) {ν η θ μ : ℝ}
    (hθ : 0 < θ) (hμ : 0 < μ) (ω : Fin (d - 1) → ℝ) :
    let invP : ℝ := if p = ⊤ then 0 else 1 / p.toReal
    let γ : ℝ := (ν - η) / (ν + (d : ℝ) * (1 / 2 - invP))
    let qs : ℝ := 1 / (γ * (1 / 2 - invP))
    sphericalWeightIntegrandGenLaplace d p ν η θ μ ω =
      (‖genLaplaceSymbol d θ η (MeasureTheory.sphericalDir d ω)‖ ^ qs /
        ‖genLaplaceSymbol d μ ν (MeasureTheory.sphericalDir d ω)‖ ^ (qs * (1 - γ))) *
        MeasureTheory.sphericalJacobian d ω := by
  dsimp only [sphericalWeightIntegrandGenLaplace]
  set t := MeasureTheory.sphericalDir d ω
  set invP : ℝ := if p = ⊤ then 0 else 1 / p.toReal
  set γ : ℝ := (ν - η) / (ν + (d : ℝ) * (1 / 2 - invP))
  set qs : ℝ := 1 / (γ * (1 / 2 - invP))
  have hSθ : 0 ≤ ∑ k : Fin d, |t k| ^ θ :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hSμ : 0 ≤ ∑ k : Fin d, |t k| ^ μ :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hnum : ‖genLaplaceSymbol d θ η t‖ ^ qs =
      (∑ k : Fin d, |t k| ^ θ) ^ (η * qs / θ) := by
    rw [norm_genLaplaceSymbol]
    change (((∑ k : Fin d, |t k| ^ θ) ^ (2 / θ)) ^ (η / 2)) ^ qs = _
    rw [← Real.rpow_mul hSθ, ← Real.rpow_mul hSθ]
    congr 1
    field_simp [hθ.ne']
  have hden : ‖genLaplaceSymbol d μ ν t‖ ^ (qs * (1 - γ)) =
      (∑ k : Fin d, |t k| ^ μ) ^ (ν * qs * (1 - γ) / μ) := by
    rw [norm_genLaplaceSymbol]
    change (((∑ k : Fin d, |t k| ^ μ) ^ (2 / μ)) ^ (ν / 2)) ^ (qs * (1 - γ)) = _
    rw [← Real.rpow_mul hSμ, ← Real.rpow_mul hSμ]
    congr 1
    field_simp [hμ.ne']
  rw [hnum, hden]

/-- Specialization of the general homogeneous spherical integral (`\eqref{Ieq}`) to generalized
Laplace operators (`\eqref{II}`) for $\theta, \mu > 0$. -/
theorem sphericalWeightIntegralGenLaplace_eq_general {d : ℕ} (p : ℝ≥0∞) {ν η θ μ : ℝ}
    (hθ : 0 < θ) (hμ : 0 < μ) :
    let invP : ℝ := if p = ⊤ then 0 else 1 / p.toReal
    let γ : ℝ := (ν - η) / (ν + (d : ℝ) * (1 / 2 - invP))
    let qs : ℝ := 1 / (γ * (1 / 2 - invP))
    sphericalWeightIntegralGenLaplace d p ν η θ μ =
      ∫ ω in MeasureTheory.sphericalBox d,
        (‖genLaplaceSymbol d θ η (MeasureTheory.sphericalDir d ω)‖ ^ qs /
          ‖genLaplaceSymbol d μ ν (MeasureTheory.sphericalDir d ω)‖ ^ (qs * (1 - γ))) *
          MeasureTheory.sphericalJacobian d ω := by
  dsimp only [sphericalWeightIntegralGenLaplace]
  exact setIntegral_congr_fun (measurableSet_sphericalBox d) fun ω _ ↦
    sphericalWeightIntegrandGenLaplace_eq_general p hθ hμ ω

end SphericalIntegral

/-! ### Coordinate Power Bounds on $S^{d-1}$ (`\eqref{etd1}` and `\eqref{etd2}`) -/

section SphereBounds

/-- Each coordinate of the unit direction $\widetilde{t}(\omega) \in S^{d-1}$ satisfies
$|\widetilde{t}_k(\omega)| \le 1$. -/
theorem abs_sphericalDir_le_one {d : ℕ} (hd : 2 ≤ d) (ω : Fin (d - 1) → ℝ) (k : Fin d) :
    |MeasureTheory.sphericalDir d ω k| ≤ 1 := by
  have hsq : (MeasureTheory.sphericalDir d ω k) ^ 2 ≤ 1 := by
    rw [← MeasureTheory.sphericalDir_norm_sq hd ω]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have habs2 : |MeasureTheory.sphericalDir d ω k| ^ 2 ≤ 1 := by
    simpa [sq_abs] using hsq
  nlinarith [abs_nonneg (MeasureTheory.sphericalDir d ω k)]

/-- Upper bound $\sum_{k=1}^d |\widetilde{t}_k(\omega)|^\theta \le d$ for $d \ge 2$ and
$\theta > 0$. -/
theorem sum_abs_sphericalDir_rpow_le {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    (ω : Fin (d - 1) → ℝ) :
    ∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ θ ≤ (d : ℝ) := by
  calc
    ∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ θ
        ≤ ∑ _k : Fin d, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦
            Real.rpow_le_one (abs_nonneg _) (abs_sphericalDir_le_one hd ω k) hθ.le
    _ = (d : ℝ) := by simp

/-- Lower bound (`\eqref{etd1}`): for $d \ge 2$ and $\mu \le 2$,
$\sum_{k=1}^d |\widetilde{t}_k(\omega)|^\mu \ge \sum_{k=1}^d \widetilde{t}_k(\omega)^2 = 1$. -/
theorem one_le_sum_abs_sphericalDir_rpow_of_le_two {d : ℕ} (hd : 2 ≤ d) {μ : ℝ}
    (hμ2 : μ ≤ 2) (ω : Fin (d - 1) → ℝ) :
    1 ≤ ∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ := by
  calc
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
              (abs_sphericalDir_le_one hd ω k) hμ2

/-- Lower bound (`\eqref{etd2}`): for $d \ge 2$ and $\mu > 2$, Hölder's inequality yields
$\sum_{k=1}^d |\widetilde{t}_k(\omega)|^\mu \ge d^{1 - \mu/2}$. -/
theorem rpow_le_sum_abs_sphericalDir_rpow_of_two_lt {d : ℕ} (hd : 2 ≤ d) {μ : ℝ}
    (hμ2 : 2 < μ) (ω : Fin (d - 1) → ℝ) :
    (d : ℝ) ^ (1 - μ / 2) ≤ ∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ := by
  have hμ_pos : 0 < μ := by linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set p0 : ℝ := μ / 2
  set q0 : ℝ := μ / (μ - 2)
  have hp0 : 1 < p0 := by dsimp [p0]; linarith
  have hpq : Real.HolderConjugate p0 q0 := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp0, ?_⟩
    dsimp [p0, q0]
    field_simp [hμ_pos.ne', (sub_pos.mpr hμ2).ne']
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
    field_simp [hμ_pos.ne']
  rw [hlhs, hsum1, hsum2] at hholder
  set S : ℝ := ∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hpow := Real.rpow_le_rpow zero_le_one hholder (by positivity : 0 ≤ μ / 2)
  rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hS_nonneg _) (Real.rpow_nonneg hd_pos.le _),
    ← Real.rpow_mul hS_nonneg, ← Real.rpow_mul hd_pos.le] at hpow
  have hexp1 : 1 / p0 * (μ / 2) = 1 := by
    dsimp [p0]
    field_simp [hμ_pos.ne']
  have hexp2 : (1 - 2 / μ) * (μ / 2) = μ / 2 - 1 := by
    field_simp [hμ_pos.ne']
  rw [hexp1, Real.rpow_one, hexp2] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hd_pos.le (1 - μ / 2))
  rw [mul_one, ← mul_assoc, mul_right_comm, ← Real.rpow_add hd_pos] at hmul
  have hexp3 : 1 - μ / 2 + (μ / 2 - 1) = 0 := by ring
  rw [hexp3, Real.rpow_zero, one_mul] at hmul
  exact hmul

/-- Combined uniform positive lower bound on $\sum_{k=1}^d |\widetilde{t}_k(\omega)|^\mu$
for all $d \ge 2$ and $\mu \in \mathbb{R}$. -/
theorem sphericalDir_rpow_sum_lower_bound {d : ℕ} (hd : 2 ≤ d) {μ : ℝ}
    (ω : Fin (d - 1) → ℝ) :
    (if μ ≤ 2 then (1 : ℝ) else (d : ℝ) ^ (1 - μ / 2)) ≤
      ∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ := by
  split_ifs with hμ2
  · exact one_le_sum_abs_sphericalDir_rpow_of_le_two hd hμ2 ω
  · exact rpow_le_sum_abs_sphericalDir_rpow_of_two_lt hd (not_le.mp hμ2) ω

end SphereBounds

/-! ### Integrability on $\Pi^{d-1}$ and Symbol Non-Vanishing -/

section IntegrabilityAndSymbol

/-- Finiteness ($I < \infty$) of the spherical weight integral (`\eqref{II}`) on
$\Pi^{d-1} = [0, \pi]^{d-2} \times [0, 2\pi]$ for $d \ge 2$, $2 < p \le \infty$,
$\nu > \eta \ge 0$, and $\theta, \mu > 0$. -/
theorem integrableOn_sphericalWeightIntegrandGenLaplace {d : ℕ} (hd : 2 ≤ d)
    {p : ℝ≥0∞} (hp : 2 < p) {ν η θ μ : ℝ}
    (hη : 0 ≤ η) (hν : η < ν) (hθ : 0 < θ) (hμ : 0 < μ) :
    IntegrableOn (sphericalWeightIntegrandGenLaplace d p ν η θ μ)
      (MeasureTheory.sphericalBox d) volume := by
  set invP : ℝ := if p = ⊤ then 0 else 1 / p.toReal
  set γ : ℝ := (ν - η) / (ν + (d : ℝ) * (1 / 2 - invP))
  set qs : ℝ := 1 / (γ * (1 / 2 - invP))
  obtain ⟨hγ_pos, hγ_lt⟩ := gamma_bounds (p := p) (ν := ν) (η := η) hd hp hη hν
  have hsp : 0 < 1 / 2 - invP := half_sub_invP_pos_local hp
  have hqs_pos : 0 < qs := one_div_pos.mpr (mul_pos hγ_pos hsp)
  have hν_pos : 0 < ν := lt_of_le_of_lt hη hν
  have hexp_num : 0 ≤ η * qs / θ := div_nonneg (mul_nonneg hη hqs_pos.le) hθ.le
  have hexp_den : 0 ≤ ν * qs * (1 - γ) / μ :=
    div_nonneg (mul_nonneg (mul_nonneg hν_pos.le hqs_pos.le) (sub_nonneg.mpr hγ_lt.le)) hμ.le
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
  have hSθ_cont : Continuous (fun ω : Fin (d - 1) → ℝ ↦
      ∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ θ) := by
    have hterm : ∀ k : Fin d, Continuous (fun ω : Fin (d - 1) → ℝ ↦
        |MeasureTheory.sphericalDir d ω k| ^ θ) := fun k ↦
      (continuous_abs.comp (hcoord_cont k)).rpow_const fun _ ↦ Or.inr hθ.le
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
  have hcont : Continuous (sphericalWeightIntegrandGenLaplace d p ν η θ μ) := by
    change Continuous fun ω : Fin (d - 1) → ℝ ↦
      ((∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ θ) ^ (η * qs / θ) /
        (∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ) ^ (ν * qs * (1 - γ) / μ)) *
        MeasureTheory.sphericalJacobian d ω
    refine ((hSθ_cont.rpow_const fun _ ↦ Or.inr hexp_num).div
      (hSμ_cont.rpow_const fun _ ↦ Or.inr hexp_den) fun ω ↦ ?_).mul hjac_cont
    have hlow := sphericalDir_rpow_sum_lower_bound (μ := μ) hd ω
    exact (Real.rpow_pos_of_pos (lt_of_lt_of_le hcLow_pos hlow) _).ne'
  set M : ℝ := (d : ℝ) ^ (η * qs / θ) / cLow ^ (ν * qs * (1 - γ) / μ)
  refine IntegrableOn.of_bound (volume_sphericalBox_lt_top d)
    hcont.aestronglyMeasurable M ?_
  refine (ae_restrict_iff' (measurableSet_sphericalBox d)).mpr
    (Filter.Eventually.of_forall fun ω hω ↦ ?_)
  have hSθ_nn : 0 ≤ ∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ θ :=
    Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hSθ_ub := sum_abs_sphericalDir_rpow_le hd hθ ω
  have hSμ_lb : cLow ≤ ∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ :=
    sphericalDir_rpow_sum_lower_bound hd ω
  have hnum_le : (∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ θ) ^ (η * qs / θ) ≤
      (d : ℝ) ^ (η * qs / θ) :=
    Real.rpow_le_rpow hSθ_nn hSθ_ub hexp_num
  have hden_ge : cLow ^ (ν * qs * (1 - γ) / μ) ≤
      (∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ) ^ (ν * qs * (1 - γ) / μ) :=
    Real.rpow_le_rpow hcLow_pos.le hSμ_lb hexp_den
  have hjac_nn := MeasureTheory.sphericalJacobian_nonneg hd hω
  have hjac_le := MeasureTheory.sphericalJacobian_le_one hd hω
  have hval_nn : 0 ≤ sphericalWeightIntegrandGenLaplace d p ν η θ μ ω := by
    dsimp only [sphericalWeightIntegrandGenLaplace]
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg hSθ_nn _)
      (Real.rpow_nonneg (le_trans hcLow_pos.le hSμ_lb) _)) hjac_nn
  rw [Real.norm_of_nonneg hval_nn]
  dsimp only [sphericalWeightIntegrandGenLaplace, M]
  calc
    ((∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ θ) ^ (η * qs / θ) /
        (∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ) ^ (ν * qs * (1 - γ) / μ)) *
        MeasureTheory.sphericalJacobian d ω
        ≤ ((∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ θ) ^ (η * qs / θ) /
            (∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ) ^ (ν * qs * (1 - γ) / μ)) * 1 :=
          mul_le_mul_of_nonneg_left hjac_le
            (div_nonneg (Real.rpow_nonneg hSθ_nn _)
              (Real.rpow_nonneg (le_trans hcLow_pos.le hSμ_lb) _))
    _ = (∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ θ) ^ (η * qs / θ) /
          (∑ k : Fin d, |MeasureTheory.sphericalDir d ω k| ^ μ) ^ (ν * qs * (1 - γ) / μ) :=
          mul_one _
    _ ≤ (d : ℝ) ^ (η * qs / θ) / cLow ^ (ν * qs * (1 - γ) / μ) :=
          div_le_div₀ (Real.rpow_nonneg hd_pos.le _) hnum_le
            (Real.rpow_pos_of_pos hcLow_pos _) hden_ge

/-- Borel measurability of the generalized Laplace symbol $\psi_\theta^{\eta/2}$ for
$\theta > 0$ and $\eta \in \mathbb{R}$. -/
theorem measurable_genLaplaceSymbol (d : ℕ) {θ : ℝ} (hθ : 0 < θ) (η : ℝ) :
    Measurable (genLaplaceSymbol d θ η) := by
  have hpsi : Continuous (psiTheta d θ) := by
    have hterm : ∀ j : Fin d, Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦ |ξ j| ^ θ) := fun j ↦
      (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j)).rpow_const
        fun _ ↦ Or.inr hθ.le
    change Continuous fun ξ : EuclideanSpace ℝ (Fin d) ↦ (∑ j : Fin d, |ξ j| ^ θ) ^ (2 / θ)
    fun_prop
  have hgen : genLaplaceSymbol d θ η =
      fun ξ : EuclideanSpace ℝ (Fin d) ↦ (((psiTheta d θ ξ) ^ (η / 2) : ℝ) : ℂ) := rfl
  rw [hgen]
  exact Complex.measurable_ofReal.comp (hpsi.measurable.pow_const _)

/-- Vanishing of $\psi_\theta^{\eta/2}(t)$ implies $t = 0$ when $\theta > 0$. -/
theorem genLaplaceSymbol_eq_zero_imp {d : ℕ} {θ : ℝ} (hθ : 0 < θ) (η : ℝ)
    {t : EuclideanSpace ℝ (Fin d)} (ht : genLaplaceSymbol d θ η t = 0) :
    t = 0 := by
  have hht : (((psiTheta d θ t) ^ (η / 2) : ℝ) : ℂ) = 0 := ht
  have hη0 : η / 2 ≠ 0 := by
    intro h0
    rw [h0, Real.rpow_zero] at hht
    norm_num at hht
  have hreal : (psiTheta d θ t) ^ (η / 2) = 0 := Complex.ofReal_eq_zero.mp hht
  have hpsi0 : psiTheta d θ t = 0 := (Real.rpow_eq_zero (psiTheta_nonneg d θ t) hη0).mp hreal
  have h2θ : 2 / θ ≠ 0 := div_ne_zero two_ne_zero hθ.ne'
  have hpsi0' : (∑ j : Fin d, |t j| ^ θ) ^ (2 / θ) = 0 := hpsi0
  have hsum0 : ∑ j : Fin d, |t j| ^ θ = 0 :=
    (Real.rpow_eq_zero
      (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) h2θ).mp hpsi0'
  have hall : ∀ j ∈ (Finset.univ : Finset (Fin d)), |t j| ^ θ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _).mp hsum0
  ext j
  have hj0 : |t j| = 0 :=
    (Real.rpow_eq_zero (abs_nonneg _) hθ.ne').mp (hall j (Finset.mem_univ j))
  exact abs_eq_zero.mp hj0

/-- For $d \ge 2$, $\theta > 0$, and $\eta \in \mathbb{R}$, $\psi_\theta^{\eta/2}(t) \ne 0$
for Lebesgue almost all $t \in \mathbb{R}^d$. -/
theorem ae_genLaplaceSymbol_ne_zero {d : ℕ} (hd : 2 ≤ d) {θ : ℝ} (hθ : 0 < θ) (η : ℝ) :
    ∀ᵐ t : EuclideanSpace ℝ (Fin d) ∂volume, genLaplaceSymbol d θ η t ≠ 0 := by
  have : NeZero d := ⟨by omega⟩
  have hae_ne : ∀ᵐ t : EuclideanSpace ℝ (Fin d) ∂volume, t ≠ 0 :=
    ae_iff.mpr (by simp)
  filter_upwards [hae_ne] with t ht h0
  exact ht (genLaplaceSymbol_eq_zero_imp hθ η h0)

end IntegrabilityAndSymbol

/-! ### Domain Equivalence $X_p$ for Generalized Laplace Operators -/

section DomainEquivalence

private lemma unit_rpow_sum_lower_bound {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : 0 < μ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (if μ ≤ 2 then (1 : ℝ) else (d : ℝ) ^ (1 - μ / 2)) ≤ ∑ k : Fin d, |u k| ^ μ := by
  have hsq : ∑ k : Fin d, (u k) ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq u, hu, one_pow]
  have habs_le : ∀ k : Fin d, |u k| ≤ 1 := fun k ↦ by
    simpa [Real.norm_eq_abs, hu] using PiLp.norm_apply_le u k
  split_ifs with hμ2
  · calc
      (1 : ℝ) = ∑ k : Fin d, (u k) ^ 2 := hsq.symm
      _ = ∑ k : Fin d, |u k| ^ (2 : ℝ) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Real.rpow_two, sq_abs]
      _ ≤ ∑ k : Fin d, |u k| ^ μ := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            by_cases h0 : |u k| = 0
            · rw [h0, Real.zero_rpow two_ne_zero]
              exact Real.rpow_nonneg le_rfl _
            · exact Real.rpow_le_rpow_of_exponent_ge
                (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)) (habs_le k) hμ2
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
      (fun k ↦ (u k) ^ 2) (fun _ ↦ (1 : ℝ)) hpq
    have hlhs : ∑ k : Fin d, (u k) ^ 2 * 1 = 1 := by simpa using hsq
    have hsum1 : ∑ k : Fin d, |(u k) ^ 2| ^ p0 = ∑ k : Fin d, |u k| ^ μ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [abs_pow, ← Real.rpow_natCast |u k| 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat]
      congr 1; dsimp [p0]; ring
    have hsum2 : (∑ _k : Fin d, |(1 : ℝ)| ^ q0) ^ (1 / q0) = (d : ℝ) ^ (1 - 2 / μ) := by
      simp only [abs_one, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      congr 1; dsimp [q0]; field_simp [hμ.ne']
    rw [hlhs, hsum1, hsum2] at hholder
    set S : ℝ := ∑ k : Fin d, |u k| ^ μ
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hpow := Real.rpow_le_rpow zero_le_one hholder (by positivity : 0 ≤ μ / 2)
    rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg hS_nonneg _) (Real.rpow_nonneg hd_pos.le _),
      ← Real.rpow_mul hS_nonneg, ← Real.rpow_mul hd_pos.le] at hpow
    have hexp1 : 1 / p0 * (μ / 2) = 1 := by dsimp [p0]; field_simp [hμ.ne']
    have hexp2 : (1 - 2 / μ) * (μ / 2) = μ / 2 - 1 := by field_simp [hμ.ne']
    rw [hexp1, Real.rpow_one, hexp2] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hd_pos.le (1 - μ / 2))
    rw [mul_one, ← mul_assoc, mul_right_comm, ← Real.rpow_add hd_pos] at hmul
    have hexp3 : 1 - μ / 2 + (μ / 2 - 1) = 0 := by ring
    rw [hexp3, Real.rpow_zero, one_mul] at hmul
    exact hmul

/-- Lower bound $\psi_\mu^{\nu/2}(\xi) \ge c_{\mu,\nu} \|\xi\|^\nu$ for
$\xi \in \mathbb{R}^d$ ($d \ge 1$, $\mu > 0$, $\nu \ge 0$). -/
theorem genLaplaceSymbol_norm_ge_rpow {d : ℕ} (hd : 1 ≤ d) {μ ν : ℝ}
    (hμ : 0 < μ) (hν : 0 ≤ ν) (ξ : EuclideanSpace ℝ (Fin d)) :
    (if μ ≤ 2 then (1 : ℝ) else (d : ℝ) ^ (1 - μ / 2)) ^ (ν / μ) * ‖ξ‖ ^ ν ≤
      ‖genLaplaceSymbol d μ ν ξ‖ := by
  set cLow : ℝ := if μ ≤ 2 then 1 else (d : ℝ) ^ (1 - μ / 2)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hcLow_pos : 0 < cLow := by
    dsimp [cLow]; split_ifs
    · exact zero_lt_one
    · exact Real.rpow_pos_of_pos hd_pos _
  by_cases hξ0 : ξ = 0
  · subst hξ0
    by_cases hν0 : ν = 0
    · subst hν0; simp [norm_genLaplaceSymbol]
    · simp [Real.zero_rpow hν0, norm_nonneg]
  · set r : ℝ := ‖ξ‖
    have hr : 0 < r := norm_pos_iff.mpr hξ0
    set u : EuclideanSpace ℝ (Fin d) := r⁻¹ • ξ
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
    have hξ_eq : ξ = r • u := by dsimp only [u]; rw [smul_inv_smul₀ hr.ne']
    have hunit_low : cLow ≤ ∑ k : Fin d, |u k| ^ μ :=
      unit_rpow_sum_lower_bound (by omega) hμ hu
    have hsym_u : cLow ^ (ν / μ) ≤ ‖genLaplaceSymbol d μ ν u‖ := by
      rw [norm_genLaplaceSymbol]
      change cLow ^ (ν / μ) ≤ ((∑ k : Fin d, |u k| ^ μ) ^ (2 / μ)) ^ (ν / 2)
      rw [← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        show 2 / μ * (ν / 2) = ν / μ by field_simp [hμ.ne']]
      exact Real.rpow_le_rpow hcLow_pos.le hunit_low (div_nonneg hν hμ.le)
    have hhom : ‖genLaplaceSymbol d μ ν ξ‖ = r ^ ν * ‖genLaplaceSymbol d μ ν u‖ := by
      conv_lhs => rw [hξ_eq]
      exact psiTheta_rpow_homog hμ ν r hr u
    rw [hhom, mul_comm (cLow ^ (ν / μ))]
    exact mul_le_mul_of_nonneg_left hsym_u (Real.rpow_nonneg hr.le _)

/-- Any measurable symbol $\psi$ bounded on $B(0, 1)$ and dominated by
$M_2 \|\psi_\mu^{\nu/2}(\xi)\|$ outside $B(0, 1)$ satisfies $\psi \cdot Fx \in L^2(\mathbb{R}^d)$
whenever $Fx \in L^p(\mathbb{R}^d)$ ($2 \le p \le \infty$) and
$\psi_\mu^{\nu/2} Fx \in L^2(\mathbb{R}^d)$. -/
theorem memLp_mul_of_memLp_genLaplace_bound {d : ℕ} {p : ℝ≥0∞} (hp : 2 ≤ p)
    {μ ν : ℝ} {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ_meas : Measurable ψ)
    {M₁ M₂ : ℝ} (hM₁ : ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, ‖ψ ξ‖ ≤ M₁)
    (hM₂ : ∀ ξ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      ‖ψ ξ‖ ≤ M₂ * ‖genLaplaceSymbol d μ ν ξ‖)
    {fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {φfx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hφ : ∀ᵐ ξ, φfx ξ = genLaplaceSymbol d μ ν ξ * fx ξ) :
    MemLp (fun ξ ↦ ψ ξ * fx ξ) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  let s : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  have hs_meas : MeasurableSet s := measurableSet_ball
  have hs_ne_top : (volume : Measure (EuclideanSpace ℝ (Fin d))) s ≠ ∞ :=
    ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).measure_lt_top).ne
  let fxInd : EuclideanSpace ℝ (Fin d) → ℂ := s.indicator (fx : EuclideanSpace ℝ (Fin d) → ℂ)
  have hfxInd_p : MemLp fxInd p volume := (Lp.memLp fx).indicator hs_meas.nullMeasurableSet
  have hfxInd_2 : MemLp fxInd 2 volume :=
    hfxInd_p.mono_exponent_of_measure_support_ne_top
      (fun ξ hξ ↦ Set.indicator_of_notMem hξ _) hs_ne_top hp
  have hprod_meas : AEStronglyMeasurable (fun ξ ↦ ψ ξ * fx ξ) volume :=
    hψ_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable fx)
  have h_ball : MemLp (s.indicator fun ξ ↦ ψ ξ * fx ξ) 2 volume := by
    refine hfxInd_2.of_le_mul (c := max M₁ 0) (hprod_meas.indicator hs_meas) ?_
    filter_upwards with ξ
    by_cases hξ : ξ ∈ s
    · rw [Set.indicator_of_mem hξ, norm_mul]
      simpa [fxInd, Set.indicator_of_mem hξ] using
        mul_le_mul_of_nonneg_right ((hM₁ ξ hξ).trans (le_max_left M₁ 0)) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hξ, norm_zero]
      exact mul_nonneg (le_max_right M₁ 0) (norm_nonneg _)
  have h_compl : MemLp (sᶜ.indicator fun ξ ↦ ψ ξ * fx ξ) 2 volume := by
    refine (Lp.memLp φfx).of_le_mul (c := max M₂ 0) (hprod_meas.indicator hs_meas.compl) ?_
    filter_upwards [hφ] with ξ hφξ
    by_cases hξ : ξ ∈ sᶜ
    · rw [Set.indicator_of_mem hξ, norm_mul, hφξ, norm_mul, ← mul_assoc]
      have hnot : ξ ∉ s := hξ
      have hbound : ‖ψ ξ‖ ≤ max M₂ 0 * ‖genLaplaceSymbol d μ ν ξ‖ :=
        (hM₂ ξ hnot).trans
          (mul_le_mul_of_nonneg_right (le_max_left M₂ 0) (norm_nonneg _))
      exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
    · rw [Set.indicator_of_notMem hξ, norm_zero]
      exact mul_nonneg (le_max_right M₂ 0) (norm_nonneg _)
  have hsum : (fun ξ ↦ ψ ξ * fx ξ) =
      s.indicator (fun ξ ↦ ψ ξ * fx ξ) + sᶜ.indicator (fun ξ ↦ ψ ξ * fx ξ) :=
    (Set.indicator_self_add_compl s (fun ξ ↦ ψ ξ * fx ξ)).symm
  rw [hsum]
  exact h_ball.add h_compl

/-- Characterization of the admissible domain $X_p$ (`main.tex` lines 87–101) for generalized
Laplace operators with $d \ge 1$, $2 \le p \le \infty$, $0 \le \eta < \nu$, and $\theta, \mu > 0$:
the condition $\psi_\theta^{\eta/2} Fx \in L^2(\mathbb{R}^d)$ is automatic from $Fx \in L^p$
and $\psi_\mu^{\nu/2} Fx \in L^2(\mathbb{R}^d)$. -/
theorem admissiblePoint_genLaplace_iff {d : ℕ} (hd : 1 ≤ d) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 ≤ p) {ν η θ μ : ℝ} (hη : 0 ≤ η) (hν : η < ν) (hθ : 0 < θ) (hμ : 0 < μ)
    (x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    AdmissiblePoint (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) p x ↔
      ∃ (fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))))
        (φfx : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        HasFourierRepLp p x fx ∧ (∀ᵐ ξ, φfx ξ = genLaplaceSymbol d μ ν ξ * fx ξ) := by
  constructor
  · rintro ⟨fx, φfx, _, hfx, hφ, _⟩
    exact ⟨fx, φfx, hfx, hφ⟩
  · rintro ⟨fx, φfx, hfx, hφ⟩
    have hν_pos : 0 < ν := lt_of_le_of_lt hη hν
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    set cLow : ℝ := if μ ≤ 2 then 1 else (d : ℝ) ^ (1 - μ / 2)
    have hcLow_pos : 0 < cLow := by
      dsimp [cLow]; split_ifs
      · exact zero_lt_one
      · exact Real.rpow_pos_of_pos hd_pos _
    have hc_pow_pos : 0 < cLow ^ (ν / μ) := Real.rpow_pos_of_pos hcLow_pos _
    have hsym_unit : ∀ u : EuclideanSpace ℝ (Fin d), (∀ j, |u j| ≤ 1) →
        ‖genLaplaceSymbol d θ η u‖ ≤ (d : ℝ) ^ (η / θ) := by
      intro u hu
      have hsum : ∑ j : Fin d, |u j| ^ θ ≤ (d : ℝ) := by
        calc
          ∑ j : Fin d, |u j| ^ θ ≤ ∑ _j : Fin d, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ Real.rpow_le_one (abs_nonneg _) (hu j) hθ.le
          _ = (d : ℝ) := by simp
      rw [norm_genLaplaceSymbol, psiTheta_def, ← Real.rpow_mul
        (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      refine (Real.rpow_le_rpow
        (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hsum (mul_nonneg (div_nonneg zero_le_two hθ.le) (div_nonneg hη zero_le_two))).trans_eq ?_
      congr 1; field_simp [hθ.ne']
    have hM₁ : ∀ ξ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖genLaplaceSymbol d θ η ξ‖ ≤ (d : ℝ) ^ (η / θ) := by
      intro ξ hξ
      have hlt : ‖ξ‖ < 1 := by simpa [dist_zero_right] using Metric.mem_ball.mp hξ
      exact hsym_unit ξ fun j ↦ (PiLp.norm_apply_le ξ j).trans hlt.le
    have hM₂ : ∀ ξ ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖genLaplaceSymbol d θ η ξ‖ ≤ ((d : ℝ) ^ (η / θ) / cLow ^ (ν / μ)) *
          ‖genLaplaceSymbol d μ ν ξ‖ := by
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
      have hnum : ‖genLaplaceSymbol d θ η ξ‖ ≤ ‖ξ‖ ^ ν * (d : ℝ) ^ (η / θ) := by
        have hhom : ‖genLaplaceSymbol d θ η ξ‖ = ‖ξ‖ ^ η * ‖genLaplaceSymbol d θ η u‖ := by
          conv_lhs => rw [hξ_eq]
          exact psiTheta_rpow_homog hθ η ‖ξ‖ hr_pos u
        rw [hhom]
        exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hr hν.le)
          (hsym_unit u hu_coords) (norm_nonneg _) (Real.rpow_nonneg hr_pos.le _)
      have hden := genLaplaceSymbol_norm_ge_rpow hd hμ hν_pos.le ξ
      calc
        ‖genLaplaceSymbol d θ η ξ‖ ≤ ‖ξ‖ ^ ν * (d : ℝ) ^ (η / θ) := hnum
        _ = ((d : ℝ) ^ (η / θ) / cLow ^ (ν / μ)) * (cLow ^ (ν / μ) * ‖ξ‖ ^ ν) := by
              field_simp [hc_pow_pos.ne']
        _ ≤ ((d : ℝ) ^ (η / θ) / cLow ^ (ν / μ)) * ‖genLaplaceSymbol d μ ν ξ‖ :=
              mul_le_mul_of_nonneg_left hden
                (div_nonneg (Real.rpow_nonneg hd_pos.le _) hc_pow_pos.le)
    have hmem := memLp_mul_of_memLp_genLaplace_bound hp
      (measurable_genLaplaceSymbol d hθ η) hM₁ hM₂ hφ
    exact ⟨fx, φfx, hmem.toLp _, hfx, hφ, hmem.coeFn_toLp⟩

end DomainEquivalence

/-! ### Corollary 1: Generalized Laplace Operators ($2 < p \le \infty$) -/

section Corollary1

/-- Optimal recovery method for $\Lambda_\theta^{\eta/2}$ from a noisy Fourier
transform under the generalized Laplace constraint $\|\Lambda_\mu^{\nu/2} x\|_{L^2} \le 1$:
$\widehat{m}(y)(t) = F^{-1}\bigl((1 - \beta \psi_\mu^\nu(t) / \psi_\theta^\eta(t))_+
\psi_\theta^{\eta/2}(t) y(t)\bigr)$. -/
noncomputable def optimalMethodGenLaplace (d : ℕ) (p : ℝ≥0∞)
    (θ η μ ν β : ℝ) (y : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact if h : MemLp (fun t ↦
      ((max 0 (1 - β * (psiTheta d μ t) ^ ν / (psiTheta d θ t) ^ η) : ℝ) : ℂ) *
        genLaplaceSymbol d θ η t * y t) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))) then
    nonUnitaryFourierInvL2 d (h.toLp _)
  else 0

/-- Equivalence between `optimalMethodGenLaplace` and `optimalMethodHomog` applied to the
generalized Laplace symbols $\psi_\mu^{\nu/2}$ and $\psi_\theta^{\eta/2}$. -/
theorem optimalMethodGenLaplace_eq_optimalMethodHomog (d : ℕ) (p : ℝ≥0∞)
    (θ η μ ν β : ℝ) :
    optimalMethodGenLaplace d p θ η μ ν β =
      optimalMethodHomog d p (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) β := by
  funext y
  have hfn : (fun t ↦ ((max 0 (1 - β * (psiTheta d μ t) ^ ν / (psiTheta d θ t) ^ η) : ℝ) : ℂ) *
        genLaplaceSymbol d θ η t * y t) =
      fun t ↦ ((max 0 (1 - β * ‖genLaplaceSymbol d μ ν t‖ ^ 2 /
        ‖genLaplaceSymbol d θ η t‖ ^ 2) : ℝ) : ℂ) * genLaplaceSymbol d θ η t * y t := by
    ext t
    have hμ_sq : ‖genLaplaceSymbol d μ ν t‖ ^ 2 = (psiTheta d μ t) ^ ν := by
      rw [norm_genLaplaceSymbol, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (psiTheta_nonneg d μ t), Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
    have hθ_sq : ‖genLaplaceSymbol d θ η t‖ ^ 2 = (psiTheta d θ t) ^ η := by
      rw [norm_genLaplaceSymbol, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (psiTheta_nonneg d θ t), Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
    rw [hμ_sq, hθ_sq]
  classical
  by_cases hmem : MemLp (fun t ↦
      ((max 0 (1 - β * (psiTheta d μ t) ^ ν / (psiTheta d θ t) ^ η) : ℝ) : ℂ) *
        genLaplaceSymbol d θ η t * y t) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
  · have hmem' : MemLp (fun t ↦
        ((max 0 (1 - β * ‖genLaplaceSymbol d μ ν t‖ ^ 2 /
          ‖genLaplaceSymbol d θ η t‖ ^ 2) : ℝ) : ℂ) * genLaplaceSymbol d θ η t * y t) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := hfn ▸ hmem
    rw [optimalMethodHomog_eq_of_memLp hmem']
    simp only [optimalMethodGenLaplace, hmem, ↓reduceDIte]
    congr 1
    apply Lp.ext
    filter_upwards [hmem.coeFn_toLp, hmem'.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2]
    exact congrFun hfn t
  · have hmem' : ¬ MemLp (fun t ↦
        ((max 0 (1 - β * ‖genLaplaceSymbol d μ ν t‖ ^ 2 /
          ‖genLaplaceSymbol d θ η t‖ ^ 2) : ℝ) : ℂ) * genLaplaceSymbol d θ η t * y t) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by rwa [← hfn]
    rw [optimalMethodHomog_eq_zero_of_not_memLp hmem']
    simp only [optimalMethodGenLaplace, hmem, ↓reduceDIte]

/-- Unfolding `optimalMethodGenLaplace` when the truncated multiplier product lies in $L^2$. -/
theorem optimalMethodGenLaplace_eq_of_memLp {d : ℕ} {p : ℝ≥0∞}
    {θ η μ ν β : ℝ} {y : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (h : MemLp (fun t ↦
      ((max 0 (1 - β * (psiTheta d μ t) ^ ν / (psiTheta d θ t) ^ η) : ℝ) : ℂ) *
        genLaplaceSymbol d θ η t * y t) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    optimalMethodGenLaplace d p θ η μ ν β y = nonUnitaryFourierInvL2 d (h.toLp _) := by
  classical simp [optimalMethodGenLaplace, h]

/-- **Corollary 1**: For $d \ge 2$, $2 < p \le \infty$, $\nu > \eta \ge 0$,
$\theta, \mu > 0$, and $\delta > 0$, specializes Theorem 1 to $\Lambda = \Lambda_\theta^{\eta/2}$
and $D = \Lambda_\mu^{\nu/2}$ with spherical weight integral
`sphericalWeightIntegralGenLaplace`: gives the exact optimal recovery error, optimality of
`optimalMethodGenLaplace`, and the sharp Carlson/Kolmogorov-type inequality with optimal
constant. -/
theorem corollary_1_genLaplace_Lp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {ν η θ μ δ : ℝ} (hd : 2 ≤ d) (hp : 2 < p) (hη : 0 ≤ η) (hν : η < ν)
    (hθ : 0 < θ) (hμ : 0 < μ) (hδ : 0 < δ) :
    let I := sphericalWeightIntegralGenLaplace d p ν η θ μ
    let β := betaHomog d p ν η δ I
    optimalRecoveryError (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) p δ =
      ENNReal.ofReal (optimalErrorHomog d p ν η δ I) ∧
    methodError (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) p δ
        (optimalMethodGenLaplace d p θ η μ ν β) =
      optimalRecoveryError (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) p δ ∧
    (∀ x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
      AdmissiblePoint (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) p x →
      ∀ fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))),
        HasFourierRepLp p x fx →
        ‖opLambda (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) p x‖ ≤
          sharpConstHomog d p ν η I * ‖fx‖ ^ gammaHomog d p ν η *
            ‖opD (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) p x‖ ^
              (1 - gammaHomog d p ν η)) ∧
    (∀ C < sharpConstHomog d p ν η I,
      ¬ (∀ x : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ),
          AdmissiblePoint (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) p x →
          ∀ fx : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))),
            HasFourierRepLp p x fx →
            ‖opLambda (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) p x‖ ≤
              C * ‖fx‖ ^ gammaHomog d p ν η *
                ‖opD (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) p x‖ ^
                  (1 - gammaHomog d p ν η))) := by
  obtain ⟨hγ_pos, hγ_lt⟩ := gamma_bounds (p := p) (ν := ν) (η := η) hd hp hη hν
  have hγ_eq : gammaHomog d p ν η =
      (ν - η) / (ν + (d : ℝ) * (1 / 2 - if p = ⊤ then 0 else 1 / p.toReal)) := by
    simp [gammaHomog_def, invP_def]
  have hI_int_gen := integrableOn_sphericalWeightIntegrandGenLaplace hd hp hη hν hθ hμ
  have hI_int : IntegrableOn (sphericalWeightIntegrand d p ν η
      (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η)) (MeasureTheory.sphericalBox d) := by
    refine hI_int_gen.congr_fun (fun ω _ ↦ ?_) (measurableSet_sphericalBox d)
    rw [sphericalWeightIntegrand_def, sphericalWeightIntegrandGenLaplace_eq_general p hθ hμ ω]
    simp only [gammaHomog_def, qStarHomog_def, invP_def]
  have hI_eq : sphericalWeightIntegralGenLaplace d p ν η θ μ =
      sphericalWeightIntegral d p ν η (genLaplaceSymbol d μ ν) (genLaplaceSymbol d θ η) := by
    rw [sphericalWeightIntegral_def]
    refine setIntegral_congr_fun (measurableSet_sphericalBox d) fun ω _ ↦ ?_
    rw [sphericalWeightIntegrand_def, sphericalWeightIntegrandGenLaplace_eq_general p hθ hμ ω]
    simp only [gammaHomog_def, qStarHomog_def, invP_def]
  have hthm1 := theorem_1_optimalRecovery_homogeneous hd hp
    (psiTheta_rpow_homog hθ η) (psiTheta_rpow_homog hμ ν)
    (measurable_genLaplaceSymbol d hμ ν) (measurable_genLaplaceSymbol d hθ η)
    (ae_genLaplaceSymbol_ne_zero hd hθ η) (ae_genLaplaceSymbol_ne_zero hd hμ ν)
    (hγ_eq ▸ hγ_pos) (hγ_eq ▸ hγ_lt) hδ hI_int
  dsimp only at hthm1 ⊢
  rw [hI_eq, optimalMethodGenLaplace_eq_optimalMethodHomog]
  exact hthm1

end Corollary1

end Papers.arxiv_2404_03917
