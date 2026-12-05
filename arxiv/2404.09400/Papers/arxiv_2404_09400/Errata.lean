module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Peter Olamide Olanipekun,
"Fractional Integral Estimates of Hermite-Hadamard type in Global Nonpositive Curvature Spaces",
arXiv:2404.09400 (v1), https://arxiv.org/abs/2404.09400v1.
Original paper copyright (c) 2024 Peter Olamide Olanipekun, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original author is implied. See README.md. -/

public import PaperLib.Analysis.Convex.HConvex
public import PaperLib.Analysis.FractionalCalculus.Katugampola.Basic
public import PaperLib.Geometry.Metric.GeodesicConvex

/-!
# Section 3 Counterexamples for Olanipekun (`arXiv:2404.09400v1`)

Formal Lean 4 counterexamples on canonical carriers (`ℝ`, `Icc 0 1`, `AffineMap.lineMap`,
`TauCeti.IsCATZeroSpace`, `Metric.GeodesicallyHConvexOn`, `Real.HConvexOn`,
`MeasureTheory.Katugampola.katugampolaIntegral`,
`MeasureTheory.Katugampola.katugampolaIntegralRight`,
`MeasureTheory.riemannLiouvilleIntegralRight`, `MeasureTheory.MemLp`) satisfying every standing
and local hypothesis of `main.tex` (`arXiv:2404.09400v1`) for the
three statement discrepancies in Section 3 (lines 394–591):

1. **Discrepancy 1 (`\eqref{cb1}`, lines 394–401)**:
   - `cb1_counterexample_alpha_mul_q_le_one`: with `α = 1 / 3`, `ρ = 1`, `q = 2`, `a = 0`, `b = 1`,
     `f := fun _ ↦ 1`, `h := fun _ ↦ 1 / 2`, `γ := AffineMap.lineMap 0 1`, `K := Icc 0 1`, all
     literal hypotheses hold yet `(q - 1) / (α * q - 1) = -3 < 0` (making the fractional-power
     factor undefined as a positive-base real power) and the literal second inequality fails
     strictly (`1 / 2 < 1`).
   - `cb1_holder_integrand_divergent_witness`: for `α = 1 / 3`, `q = 2`, and
     `h := fun u ↦ if u ∈ Ioo 0 1 then u ^ (-(1 / 3 : ℝ)) else 1`, we have `∀ u, 0 < h u` and
     `MemLp h (ENNReal.ofReal 2) (volume.restrict (Icc 0 1))`, yet
     `¬ RiemannLiouvilleIntegrableRight (1 / 3) 1 h 0`.
   - `cb1_counterexample_literal_katugampola_h`: even with `1 < α * q` (`α = 1`, `q = 2`,
     `ρ = 10`, `h := fun t ↦ max (1 / 10) (11 / 10 - t)`), the literal second inequality of
     `\eqref{cb1}` using `katugampolaIntegral ρ α 0 h 1` fails strictly (`rhs < mid`).
   - `cb1_sharpness_nonneg_f`: with `f := fun _ ↦ -1`, `h := fun _ ↦ 1 / 2`, `α = 2`, `ρ = 1`,
     `q = 2`, all hypotheses except `∀ x ∈ K, 0 ≤ f x` hold (including geodesic `$h$`-convexity),
     yet `rhs < mid`, showing nonnegativity of `f` cannot be omitted.
2. **Discrepancy 2 (Remark 3.6 & `\eqref{cb2}`, lines 463–476)**:
   - `rmk36_counterexample_spurious_rho` and `cb2_counterexample_spurious_rho`: with `α = 1`,
     `ρ = 1 / 2`, `a = 0`, `b = 1`, `f := fun _ ↦ 1`, `h := fun _ ↦ 1 / 2`, the identity in
     Remark 3.6 fails (`1 / 2 ≠ 1`) and the literal second inequality of `\eqref{cb2}` fails
     strictly (`3 / 4 < 1`).
   - `cb2_counterexample_literal_katugampola_h`: even after removing the spurious `ρ` factor from
     `ρ J_{1-}^\alpha h(0)`, taking `α = 1`, `ρ = 10`, `h := fun t ↦ max (1 / 10) (11 / 10 - t)`
     with literal `katugampolaIntegral ρ α 0 h 1` makes the second inequality of `\eqref{cb2}`
     fail strictly (`261 / 275 < 6 / 5`).
3. **Discrepancy 3 (Corollary 3.9, lines 547–559)**:
   - `cor39_counterexample_product_defect`: on `M = ℝ` with `x₁ = 0, x₂ = 1, y₁ = 0, y₂ = 1`,
     `γ = σ = AffineMap.lineMap 0 1`, `α = 1`, `ρ = 1`, `a = 0`, `b = 1`, `h := fun _ ↦ 1`, the
     literal penultimate bound with `(dist y₁ y₂ * dist x₁ x₂) ^ 2` equals `-(1 / 3) < 0` while
     both the middle term and upper bound equal `0`.
   - `cor39_counterexample_missing_factor`: even after replacing the product by
     `(dist y₁ y₂ - dist x₁ x₂) ^ 2`, on `M = ℝ` with `x₁ = 0, x₂ = 1, y₁ = 0, y₂ = 0`,
     `γ = AffineMap.lineMap 0 1`, `σ = AffineMap.lineMap 0 0`, `α = 1`, `ρ = 1`, `a = 0`, `b = 1`,
     `h := fun t ↦ max (1 / 100) (t + 1 / 100)`, omitting the prefactor `α * ρ * h (1 / 2)`
     yields `2803 / 15000 < 17 / 50`.

## Main declarations

- `Papers.arxiv_2404_09400.cb1Mid`, `Papers.arxiv_2404_09400.cb1Mid_def`,
  `Papers.arxiv_2404_09400.cb1Rhs`, `Papers.arxiv_2404_09400.cb1Rhs_def`
- `Papers.arxiv_2404_09400.cb1_counterexample_alpha_mul_q_le_one`,
  `Papers.arxiv_2404_09400.cb1_holder_integrand_divergent_witness`,
  `Papers.arxiv_2404_09400.cb1_counterexample_literal_katugampola_h`,
  `Papers.arxiv_2404_09400.cb1_sharpness_nonneg_f`
- `Papers.arxiv_2404_09400.rmk36_counterexample_spurious_rho`,
  `Papers.arxiv_2404_09400.cb2_counterexample_spurious_rho`,
  `Papers.arxiv_2404_09400.cb2_counterexample_literal_katugampola_h`
- `Papers.arxiv_2404_09400.cor39Const`, `Papers.arxiv_2404_09400.cor39Const_def`,
  `Papers.arxiv_2404_09400.cor39Energy`, `Papers.arxiv_2404_09400.cor39Energy_def`,
  `Papers.arxiv_2404_09400.cor39Mid`, `Papers.arxiv_2404_09400.cor39Mid_def`,
  `Papers.arxiv_2404_09400.cor39Upper`, `Papers.arxiv_2404_09400.cor39Upper_def`
- `Papers.arxiv_2404_09400.cor39_counterexample_product_defect`,
  `Papers.arxiv_2404_09400.cor39_counterexample_missing_factor`

## Source correspondence

Corresponds to `main.tex`, Section 3 (lines 394–591):
- `\eqref{cb1}` (lines 394–401): `cb1_counterexample_alpha_mul_q_le_one`,
  `cb1_holder_integrand_divergent_witness`, `cb1_counterexample_literal_katugampola_h`,
  `cb1_sharpness_nonneg_f`.
- Remark 3.6 and `\eqref{cb2}` (lines 463–476): `rmk36_counterexample_spurious_rho`,
  `cb2_counterexample_spurious_rho`, `cb2_counterexample_literal_katugampola_h`.
- Corollary 3.9 (lines 547–559): `cor39Const`, `cor39Energy`, `cor39Mid`, `cor39Upper`,
  `cor39_counterexample_product_defect`, `cor39_counterexample_missing_factor`.

## Formalization Notes

Documents all three statement discrepancies in Section 3 of
`main.tex` via self-contained counterexamples.
-/

public section

namespace Papers.arxiv_2404_09400

open Filter MeasureTheory MeasureTheory.Katugampola Real Set
open scoped ENNReal

/-! ### Helper Expressions for the Section 3 Fractional Estimates -/

section Helpers

/-- Middle Katugampola integral expression in the fractional Hermite–Hadamard estimate along a
geodesic segment $\gamma$ on $[a^\rho, b^\rho]$. -/
@[expose] noncomputable def cb1Mid {M : Type*} (ρ α a b : ℝ) (f : M → ℝ) (h : ℝ → ℝ)
    (γ : ℝ → M) : ℝ :=
  (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
    (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
      katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a)

/-- Definitional unfolding of `Papers.arxiv_2404_09400.cb1Mid`. -/
theorem cb1Mid_def {M : Type*} (ρ α a b : ℝ) (f : M → ℝ) (h : ℝ → ℝ) (γ : ℝ → M) :
    cb1Mid ρ α a b f h γ =
      (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ f (γ (x ^ ρ))) b +
          katugampolaIntegralRight ρ α b (fun y ↦ f (γ (y ^ ρ))) a) :=
  rfl

/-- Upper-bound expression from the $L^q$-Hölder estimate with literal
${}^\rho I_{0+}^\alpha h(1)$ term. -/
@[expose] noncomputable def cb1Rhs {M : Type*} (ρ α q a b : ℝ) (f : M → ℝ) (h : ℝ → ℝ)
    (γ : ℝ → M) : ℝ :=
  h (1 / 2) * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) *
    (α * ((q - 1) / (α * q - 1)) ^ ((q - 1) / q) *
      (eLpNorm h (ENNReal.ofReal q) (volume.restrict (Icc (0 : ℝ) 1))).toReal +
      ρ ^ α * Real.Gamma (α + 1) * katugampolaIntegral ρ α 0 h 1)

/-- Definitional unfolding of `Papers.arxiv_2404_09400.cb1Rhs`. -/
theorem cb1Rhs_def {M : Type*} (ρ α q a b : ℝ) (f : M → ℝ) (h : ℝ → ℝ) (γ : ℝ → M) :
    cb1Rhs ρ α q a b f h γ =
      h (1 / 2) * (f (γ (a ^ ρ)) + f (γ (b ^ ρ))) *
        (α * ((q - 1) / (α * q - 1)) ^ ((q - 1) / q) *
          (eLpNorm h (ENNReal.ofReal q) (volume.restrict (Icc (0 : ℝ) 1))).toReal +
          ρ ^ α * Real.Gamma (α + 1) * katugampolaIntegral ρ α 0 h 1) :=
  rfl

/-- Coefficient $C(\alpha, \rho)$ appearing in the four-point squared-distance estimate for
parameters $\alpha, \rho > 0$ and $0 \le a, b \le 1$. -/
@[expose] noncomputable def cor39Const (α ρ a b : ℝ) : ℝ :=
  ((a ^ ρ * α + b ^ ρ) * (2 * (α + 2) - 4 * b ^ ρ) - 2 * a ^ (2 * ρ) * α * (α + 1)) /
    (α * ρ * (α + 1) * (α + 2))

/-- Definitional unfolding of `Papers.arxiv_2404_09400.cor39Const`. -/
theorem cor39Const_def (α ρ a b : ℝ) :
    cor39Const α ρ a b =
      ((a ^ ρ * α + b ^ ρ) * (2 * (α + 2) - 4 * b ^ ρ) - 2 * a ^ (2 * ρ) * α * (α + 1)) /
        (α * ρ * (α + 1) * (α + 2)) :=
  rfl

/-- Weight factor $\mathcal{E}(h)$ appearing in the four-point squared-distance estimate. -/
@[expose] noncomputable def cor39Energy (ρ α a b : ℝ) (h : ℝ → ℝ) : ℝ :=
  ρ ^ α * Real.Gamma (α + 1) * h (1 / 2) *
    (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
      katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ)) (fun u ↦ h (u ^ ρ))
        ((1 - b ^ ρ) ^ (1 / ρ)))

/-- Definitional unfolding of `Papers.arxiv_2404_09400.cor39Energy`. -/
theorem cor39Energy_def (ρ α a b : ℝ) (h : ℝ → ℝ) :
    cor39Energy ρ α a b h =
      ρ ^ α * Real.Gamma (α + 1) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ h (x ^ ρ)) b +
          katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ)) (fun u ↦ h (u ^ ρ))
            ((1 - b ^ ρ) ^ (1 / ρ))) :=
  rfl

/-- Middle Katugampola integral term of the four-point squared-distance estimate along two
geodesic segments $\gamma$ and $\sigma$. -/
@[expose] noncomputable def cor39Mid {M : Type*} [PseudoMetricSpace M] (ρ α a b : ℝ) (h : ℝ → ℝ)
    (γ σ : ℝ → M) : ℝ :=
  (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
    (katugampolaIntegral ρ α a (fun x ↦ dist (σ (x ^ ρ)) (γ (x ^ ρ)) ^ 2) b +
      katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ))
        (fun u ↦ dist (σ (u ^ ρ)) (γ (u ^ ρ)) ^ 2) ((1 - b ^ ρ) ^ (1 / ρ)))

/-- Definitional unfolding of `Papers.arxiv_2404_09400.cor39Mid`. -/
theorem cor39Mid_def {M : Type*} [PseudoMetricSpace M] (ρ α a b : ℝ) (h : ℝ → ℝ)
    (γ σ : ℝ → M) :
    cor39Mid ρ α a b h γ σ =
      (ρ ^ α * Real.Gamma (α + 1) / (b ^ ρ - a ^ ρ) ^ α) * h (1 / 2) *
        (katugampolaIntegral ρ α a (fun x ↦ dist (σ (x ^ ρ)) (γ (x ^ ρ)) ^ 2) b +
          katugampolaIntegralRight ρ α ((1 - a ^ ρ) ^ (1 / ρ))
            (fun u ↦ dist (σ (u ^ ρ)) (γ (u ^ ρ)) ^ 2) ((1 - b ^ ρ) ^ (1 / ρ))) :=
  rfl

/-- Endpoint upper-bound expression in the four-point squared-distance estimate. -/
@[expose] noncomputable def cor39Upper {M : Type*} [PseudoMetricSpace M] (ρ α a b : ℝ) (h : ℝ → ℝ)
    (x₁ x₂ y₁ y₂ : M) : ℝ :=
  (dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) / (b ^ ρ - a ^ ρ) ^ α * cor39Energy ρ α a b h

/-- Definitional unfolding of `Papers.arxiv_2404_09400.cor39Upper`. -/
theorem cor39Upper_def {M : Type*} [PseudoMetricSpace M] (ρ α a b : ℝ) (h : ℝ → ℝ)
    (x₁ x₂ y₁ y₂ : M) :
    cor39Upper ρ α a b h x₁ x₂ y₁ y₂ =
      (dist y₁ x₁ ^ 2 + dist y₂ x₂ ^ 2) / (b ^ ρ - a ^ ρ) ^ α * cor39Energy ρ α a b h :=
  rfl

end Helpers

/-! ### Private Proof Helpers for Common Hypothesis Verification and Integral Evaluation -/

private lemma mapsTo_lineMap_Icc_zero_one :
    MapsTo (AffineMap.lineMap (0 : ℝ) 1) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  intro t ht
  rw [AffineMap.lineMap_apply_ring']
  simpa using ht

private lemma katugampolaIntegral_one_eq_intervalIntegral (g : ℝ → ℝ) :
    katugampolaIntegral 1 1 0 g 1 = ∫ t in (0 : ℝ)..1, g t := by
  rw [katugampolaIntegral_one_eq_riemannLiouvilleIntegral, riemannLiouvilleIntegral_one,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]

private lemma katugampolaIntegralRight_one_eq_intervalIntegral (g : ℝ → ℝ) :
    katugampolaIntegralRight 1 1 1 g 0 = ∫ t in (0 : ℝ)..1, g t := by
  rw [katugampolaIntegralRight_one_eq_riemannLiouvilleIntegralRight,
    riemannLiouvilleIntegralRight_eq_left_comp_sub 1 0 1 g 0, zero_add, sub_zero,
    riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left g 1, sub_zero, sub_self]

private lemma gamma_two : Real.Gamma (1 + 1 : ℝ) = 1 := by
  rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]

private lemma katugampolaIntegral_ten_linear :
    katugampolaIntegral 10 1 0 (fun t : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - t)) 1 = 21 / 1100 := by
  rw [katugampolaIntegral_def]
  have hcongr :
      (∫ t in Ioo (0 : ℝ) 1,
        ((10 : ℝ) ^ (1 - 1 : ℝ) / Real.Gamma 1 * t ^ ((10 : ℝ) - 1) *
          ((1 : ℝ) ^ (10 : ℝ) - t ^ (10 : ℝ)) ^ (1 - 1 : ℝ)) •
            max (1 / 10 : ℝ) (11 / 10 - t)) =
      ∫ t in Ioo (0 : ℝ) 1, ((11 / 10 : ℝ) * t ^ 9 - t ^ 10) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hmax : max (1 / 10 : ℝ) (11 / 10 - t) = 11 / 10 - t :=
      max_eq_right (by linarith [ht.2])
    have hpow9 : t ^ ((10 : ℝ) - 1) = t ^ 9 := by
      rw [show (10 : ℝ) - 1 = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [sub_self, Real.rpow_zero, Real.rpow_zero, Real.Gamma_one, div_one, one_mul, mul_one,
      smul_eq_mul, hmax, hpow9]
    ring
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (f := fun t : ℝ ↦ (11 / 10 : ℝ) * t ^ 9)
      (g := fun t : ℝ ↦ t ^ 10) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  norm_num

private lemma riemannLiouvilleIntegralRight_one_linear :
    riemannLiouvilleIntegralRight 1 1 (fun t : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - t)) 0 = 3 / 5 := by
  rw [← katugampolaIntegralRight_one_eq_riemannLiouvilleIntegralRight,
    katugampolaIntegralRight_one_eq_intervalIntegral]
  have hcongr :
      (∫ t in (0 : ℝ)..1, max (1 / 10 : ℝ) (11 / 10 - t)) =
        ∫ t in (0 : ℝ)..1, (11 / 10 - t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact max_eq_right (by linarith [ht.2])
  rw [hcongr, intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (11 / 10 : ℝ))
    (g := fun t : ℝ ↦ t) (continuous_const.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, integral_id]
  norm_num

private lemma eLpNorm_const_Icc_zero_one (c : ℝ) :
    (eLpNorm (fun _ : ℝ ↦ c) (ENNReal.ofReal 2) (volume.restrict (Icc (0 : ℝ) 1))).toReal =
      |c| := by
  have hp0 : (ENNReal.ofReal (2 : ℝ)) ≠ 0 := by positivity
  have hμ : volume.restrict (Icc (0 : ℝ) 1) ≠ 0 := by
    intro h
    have h1 := congrArg (fun m : Measure ℝ ↦ m univ) h
    simp at h1
  rw [eLpNorm_const c hp0 hμ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one,
    Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg c)]

private lemma memLp_linear_Icc_zero_one :
    MemLp (fun t : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - t)) (ENNReal.ofReal 2)
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  let h : ℝ → ℝ := fun t ↦ max (1 / 10 : ℝ) (11 / 10 - t)
  have hcont : Continuous h := continuous_const.max (continuous_const.sub continuous_id)
  have htop : MemLp h ⊤ (volume.restrict (Icc (0 : ℝ) 1)) := by
    refine memLp_top_of_bound hcont.aestronglyMeasurable (11 / 10 : ℝ) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (le_trans (by norm_num) (le_max_left _ _))]
    exact max_le (by norm_num) (by linarith [ht.1])
  exact htop.mono_exponent le_top

private lemma eLpNorm_linear_Icc_zero_one :
    (eLpNorm (fun t : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - t)) (ENNReal.ofReal 2)
      (volume.restrict (Icc (0 : ℝ) 1))).toReal = (133 / 300 : ℝ) ^ (1 / 2 : ℝ) := by
  let h : ℝ → ℝ := fun t ↦ max (1 / 10 : ℝ) (11 / 10 - t)
  have hmem_Ioo : MemLp h (ENNReal.ofReal 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact memLp_linear_Icc_zero_one
  have hxcp : MemXcp ((ENNReal.ofReal (2 : ℝ)).toReal⁻¹) (ENNReal.ofReal 2) 0 1 h :=
    (memXcp_inv_iff_memLp le_rfl h).mpr hmem_Ioo
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
    ← xcpNorm_inv_eq_eLpNorm_toReal (p := ENNReal.ofReal 2) le_rfl h,
    xcpNorm_eq_integral_rpow_mul le_rfl zero_le_one (by norm_num) hxcp]
  have hp2 : (ENNReal.ofReal (2 : ℝ)).toReal = 2 := by norm_num
  have hcongr :
      (∫ t in Ioo (0 : ℝ) 1, t ^ ((2⁻¹ : ℝ) * 2 - 1) * ‖h t‖ ^ (2 : ℝ)) =
        ∫ t in (0 : ℝ)..1, ((121 / 100 : ℝ) - (11 / 5 : ℝ) * t + t ^ 2) := by
    have hset :
        (∫ t in Ioo (0 : ℝ) 1, t ^ ((2⁻¹ : ℝ) * 2 - 1) * ‖h t‖ ^ (2 : ℝ)) =
          ∫ t in Ioo (0 : ℝ) 1, ((121 / 100 : ℝ) - (11 / 5 : ℝ) * t + t ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hmax : h t = 11 / 10 - t := max_eq_right (by linarith [ht.2])
      have hnn : 0 ≤ h t := le_trans (by norm_num) (le_max_left _ _)
      rw [show ((2⁻¹ : ℝ) * 2 - 1 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul,
        Real.norm_of_nonneg hnn, Real.rpow_two, hmax]
      ring
    rw [hset, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hint :
      (∫ t in (0 : ℝ)..1, ((121 / 100 : ℝ) - (11 / 5 : ℝ) * t + t ^ 2)) = 133 / 300 := by
    rw [intervalIntegral.integral_add
      (f := fun t : ℝ ↦ (121 / 100 : ℝ) - (11 / 5 : ℝ) * t) (g := fun t : ℝ ↦ t ^ 2)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (121 / 100 : ℝ))
        (g := fun t : ℝ ↦ (11 / 5 : ℝ) * t) (continuous_const.intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      integral_pow]
    norm_num
  rw [hp2, hcongr, hint, one_div]

private lemma geodesicallyHConvexOn_const_half_unit (c : ℝ) :
    Metric.GeodesicallyHConvexOn (Icc (0 : ℝ) 1) (fun _ : ℝ ↦ (1 / 2 : ℝ))
      (fun _ : ℝ ↦ c) := by
  rw [Metric.geodesicallyHConvexOn_iff]
  intro _ _ _ _ _ _ _ _ _
  linarith

private lemma geodesicallyHConvexOn_linear_one :
    Metric.GeodesicallyHConvexOn (Icc (0 : ℝ) 1)
      (fun t : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - t)) (fun _ : ℝ ↦ (1 : ℝ)) := by
  rw [Metric.geodesicallyHConvexOn_iff]
  intro _ _ _ _ _ _ _ t ht
  have h1 : 11 / 10 - (1 - t) ≤ max (1 / 10 : ℝ) (11 / 10 - (1 - t)) := le_max_right _ _
  have h2 : 11 / 10 - t ≤ max (1 / 10 : ℝ) (11 / 10 - t) := le_max_right _ _
  linarith

private lemma hConvexOn_const_half_unit (c : ℝ) :
    HConvexOn (Icc (0 : ℝ) 1) (fun _ : ℝ ↦ (1 / 2 : ℝ))
      ((fun _ : ℝ ↦ c) ∘ AffineMap.lineMap (0 : ℝ) 1) := by
  rw [hConvexOn_iff]
  exact ⟨convex_Icc 0 1, fun _ _ _ _ _ _ ↦ by simp; linarith⟩

private lemma hConvexOn_linear_one :
    HConvexOn (Icc (0 : ℝ) 1) (fun t : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - t))
      ((fun _ : ℝ ↦ (1 : ℝ)) ∘ AffineMap.lineMap (0 : ℝ) 1) := by
  rw [hConvexOn_iff]
  refine ⟨convex_Icc 0 1, fun _ _ _ _ t _ ↦ ?_⟩
  have h1 : 11 / 10 - (1 - t) ≤ max (1 / 10 : ℝ) (11 / 10 - (1 - t)) := le_max_right _ _
  have h2 : 11 / 10 - t ≤ max (1 / 10 : ℝ) (11 / 10 - t) := le_max_right _ _
  simp only [Function.comp_apply]
  linarith

/-! ### Discrepancy 1: Theorem on $L^q$ Fractional Hermite–Hadamard Estimates -/

section Discrepancy1

/-- Counterexample for $\alpha q \le 1$ (`α = 1 / 3`, `ρ = 1`, `q = 2`, `a = 0`, `b = 1`,
`f := fun _ ↦ 1`, `h := fun _ ↦ 1 / 2`, `γ := AffineMap.lineMap 0 1`, `K := Icc 0 1`):
every standing and local hypothesis holds, yet `(q - 1) / (α * q - 1) = -3 < 0` and
`cb1Rhs ρ α q a b f h γ = 1 / 2 < 1 = cb1Mid ρ α a b f h γ`. -/
theorem cb1_counterexample_alpha_mul_q_le_one :
    (0 : ℝ) < 1 / 3 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
    TauCeti.IsCATZeroSpace ℝ ∧
    (∀ t : ℝ, (0 : ℝ) < (fun _ : ℝ ↦ (1 / 2 : ℝ)) t) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≤ (fun _ : ℝ ↦ (1 : ℝ)) x) ∧
    Metric.IsGeodesicallyConvex (Icc (0 : ℝ) 1) ∧
    TauCeti.IsGeodesicSegment (AffineMap.lineMap (0 : ℝ) 1) 0 1 ∧
    MapsTo (AffineMap.lineMap (0 : ℝ) 1) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∧
    Metric.GeodesicallyHConvexOn (Icc (0 : ℝ) 1)
      (fun _ : ℝ ↦ (1 / 2 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) ∧
    HConvexOn (Icc (0 : ℝ) 1) (fun _ : ℝ ↦ (1 / 2 : ℝ))
      ((fun _ : ℝ ↦ (1 : ℝ)) ∘ AffineMap.lineMap (0 : ℝ) 1) ∧
    MemLp (fun _ : ℝ ↦ (1 / 2 : ℝ)) (ENNReal.ofReal 2) (volume.restrict (Icc (0 : ℝ) 1)) ∧
    ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1) ∧
    ((2 : ℝ) - 1) / ((1 / 3 : ℝ) * 2 - 1) = -3 ∧
    ((2 : ℝ) - 1) / ((1 / 3 : ℝ) * 2 - 1) < 0 ∧
    cb1Mid 1 (1 / 3) 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 / 2 : ℝ))
      (AffineMap.lineMap (0 : ℝ) 1) = 1 ∧
    cb1Rhs 1 (1 / 3) 2 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 / 2 : ℝ))
      (AffineMap.lineMap (0 : ℝ) 1) = 1 / 2 ∧
    cb1Rhs 1 (1 / 3) 2 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 / 2 : ℝ))
      (AffineMap.lineMap (0 : ℝ) 1) <
      cb1Mid 1 (1 / 3) 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 / 2 : ℝ))
        (AffineMap.lineMap (0 : ℝ) 1) := by
  have hmemLp :
      MemLp (fun _ : ℝ ↦ (1 / 2 : ℝ)) (ENNReal.ofReal 2) (volume.restrict (Icc (0 : ℝ) 1)) :=
    memLp_const (1 / 2 : ℝ)
  have hG : 0 < Real.Gamma ((1 / 3 : ℝ) + 1) := Real.Gamma_pos_of_pos (by norm_num)
  have hkatL :
      katugampolaIntegral (1 : ℝ) (1 / 3 : ℝ) 0 (fun _ : ℝ ↦ (1 : ℝ)) 1 =
        (Real.Gamma ((1 / 3 : ℝ) + 1))⁻¹ := by
    rw [katugampolaIntegral_const one_pos (by norm_num) le_rfl zero_le_one (1 : ℝ)]
    simp
  have hkatR :
      katugampolaIntegralRight (1 : ℝ) (1 / 3 : ℝ) 1 (fun _ : ℝ ↦ (1 : ℝ)) 0 =
        (Real.Gamma ((1 / 3 : ℝ) + 1))⁻¹ := by
    rw [katugampolaIntegralRight_const one_pos (by norm_num) le_rfl zero_le_one (1 : ℝ)]
    simp
  have hkatH :
      katugampolaIntegral (1 : ℝ) (1 / 3 : ℝ) 0 (fun _ : ℝ ↦ (1 / 2 : ℝ)) 1 =
        (1 / 2 : ℝ) / Real.Gamma ((1 / 3 : ℝ) + 1) := by
    rw [katugampolaIntegral_const one_pos (by norm_num) le_rfl zero_le_one (1 / 2 : ℝ)]
    simp [div_eq_mul_inv, mul_comm]
  have hmid :
      cb1Mid 1 (1 / 3) 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 / 2 : ℝ))
        (AffineMap.lineMap (0 : ℝ) 1) = 1 := by
    rw [cb1Mid_def, hkatL, hkatR]
    simp only [Real.one_rpow, Real.zero_rpow (by norm_num : (1 : ℝ) ≠ 0), sub_zero, div_one,
      one_mul]
    field_simp [hG.ne']
    ring
  have hrpow_neg : (-3 : ℝ) ^ (((2 : ℝ) - 1) / (2 : ℝ)) = 0 := by
    rw [show (((2 : ℝ) - 1) / (2 : ℝ)) = 1 / 2 by norm_num,
      Real.rpow_def_of_neg (by norm_num : (-3 : ℝ) < 0),
      show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.cos_pi_div_two, mul_zero]
  have hrhs :
      cb1Rhs 1 (1 / 3) 2 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 / 2 : ℝ))
        (AffineMap.lineMap (0 : ℝ) 1) = 1 / 2 := by
    rw [cb1Rhs_def, eLpNorm_const_Icc_zero_one, hkatH,
      show ((2 : ℝ) - 1) / ((1 / 3 : ℝ) * 2 - 1) = -3 by norm_num, hrpow_neg]
    simp only [Real.one_rpow, one_mul, mul_zero, zero_mul, zero_add]
    field_simp [hG.ne']
    ring
  refine ⟨by norm_num, by norm_num, by norm_num, inferInstance, fun _ ↦ by norm_num,
    fun _ _ ↦ by norm_num, Metric.isGeodesicallyConvex_Icc_zero_one,
    TauCeti.isGeodesicSegment_lineMap 0 1, mapsTo_lineMap_Icc_zero_one,
    geodesicallyHConvexOn_const_half_unit 1, hConvexOn_const_half_unit 1, hmemLp,
    ⟨le_rfl, zero_lt_one, le_rfl⟩, by norm_num, by norm_num, hmid, hrhs, ?_⟩
  rw [hmid, hrhs]
  norm_num

/-- Divergent integrand witness for the Hölder step when $\alpha q \le 1$: for $\alpha = 1 / 3$,
$q = 2$, and $h(u) = u^{-1/3}$ on $(0, 1)$ ($1$ elsewhere), we have $0 < h(u)$ everywhere and
$h \in L^2([0, 1])$, yet $u \mapsto u^{\alpha - 1} h(u)$ is not integrable on $(0, 1)$. -/
theorem cb1_holder_integrand_divergent_witness :
    (∀ u : ℝ, 0 < (fun x : ℝ ↦ if x ∈ Ioo (0 : ℝ) 1 then x ^ (-(1 / 3 : ℝ)) else 1) u) ∧
    MemLp (fun x : ℝ ↦ if x ∈ Ioo (0 : ℝ) 1 then x ^ (-(1 / 3 : ℝ)) else 1)
      (ENNReal.ofReal 2) (volume.restrict (Icc (0 : ℝ) 1)) ∧
    ¬ RiemannLiouvilleIntegrableRight (1 / 3) 1
      (fun x : ℝ ↦ if x ∈ Ioo (0 : ℝ) 1 then x ^ (-(1 / 3 : ℝ)) else 1) 0 := by
  let h : ℝ → ℝ := fun x ↦ if x ∈ Ioo (0 : ℝ) 1 then x ^ (-(1 / 3 : ℝ)) else 1
  have hpos : ∀ u : ℝ, 0 < h u := fun u ↦ by
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp only [h, hu, ↓reduceIte]
      exact Real.rpow_pos_of_pos hu.1 _
    · simp only [h, hu, ↓reduceIte]
      norm_num
  have hmeas : AEStronglyMeasurable h (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-(1 / 3 : ℝ))) (Ioo (0 : ℝ) 1) :=
      continuousOn_id.rpow_const fun x hx ↦ Or.inl hx.1.ne'
    refine (hcont.aestronglyMeasurable measurableSet_Ioo).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    dsimp only [h]; split_ifs; rfl
  have hint_sq : IntegrableOn (fun t : ℝ ↦ (t ^ (2⁻¹ : ℝ) * ‖h t‖) ^ (2 : ℝ) / t) (Ioo 0 1) := by
    have hpow_int : IntegrableOn (fun t : ℝ ↦ t ^ (-(2 / 3 : ℝ))) (Ioo 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(2 / 3)))
    refine hpow_int.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have hht : h t = t ^ (-(1 / 3 : ℝ)) := by dsimp only [h]; split_ifs; rfl
    have hht_pos : 0 < h t := hpos t
    dsimp only
    symm
    rw [Real.norm_of_nonneg hht_pos.le, hht,
      Real.mul_rpow (Real.rpow_pos_of_pos ht.1 _).le (Real.rpow_pos_of_pos ht.1 _).le,
      ← Real.rpow_mul ht.1.le, ← Real.rpow_mul ht.1.le,
      show (2⁻¹ : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
      div_eq_mul_inv, mul_assoc, mul_left_comm, mul_inv_cancel₀ ht.1.ne', mul_one,
      show (-(1 / 3 : ℝ)) * 2 = -(2 / 3 : ℝ) by norm_num]
  have hmem : MemLp h (ENNReal.ofReal 2) (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
      ← memXcp_inv_iff_memLp (p := ENNReal.ofReal 2) le_rfl h,
      memXcp_iff_integrableOn_rpow le_rfl (by norm_num)]
    refine ⟨hmeas, ?_⟩
    simpa [show (ENNReal.ofReal (2 : ℝ)).toReal = 2 by norm_num] using hint_sq
  have hnot : ¬ RiemannLiouvilleIntegrableRight (1 / 3) 1 h 0 := by
    intro hr
    rw [riemannLiouvilleIntegrableRight_iff] at hr
    have hG : 0 < Real.Gamma (1 / 3 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    have hcongr : IntegrableOn (fun t : ℝ ↦ (Real.Gamma (1 / 3 : ℝ))⁻¹ * t⁻¹) (Ioo 0 1) := by
      refine hr.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
      have hht : h t = t ^ (-(1 / 3 : ℝ)) := by dsimp only [h]; split_ifs; rfl
      dsimp only
      rw [sub_zero, smul_eq_mul, hht, div_mul_eq_mul_div,
        ← Real.rpow_add ht.1, show (1 / 3 : ℝ) - 1 + -(1 / 3 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one, div_eq_mul_inv, mul_comm]
    have hinv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioo 0 1) :=
      (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hG.ne')) _).mp hcongr
    have hI : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hinv
    rw [intervalIntegrable_inv_iff] at hI
    rcases hI with h0 | h1
    · linarith
    · exact h1 (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
  exact ⟨hpos, hmem, hnot⟩

/-- Counterexample with `1 < α * q` (`α = 1`, `q = 2`, `ρ = 10`, `a = 0`, `b = 1`,
`f := fun _ ↦ 1`, `h := fun t ↦ max (1 / 10) (11 / 10 - t)`): all hypotheses including
`1 < α * q` hold, yet using the literal `katugampolaIntegral ρ α 0 h 1` makes the upper bound
strictly smaller than the middle term (`cb1Rhs < cb1Mid`). -/
theorem cb1_counterexample_literal_katugampola_h :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 10 ∧ (1 : ℝ) < 2 ∧ (1 : ℝ) < (1 : ℝ) * 2 ∧
    TauCeti.IsCATZeroSpace ℝ ∧
    (∀ t : ℝ, (0 : ℝ) < (fun s : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - s)) t) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≤ (fun _ : ℝ ↦ (1 : ℝ)) x) ∧
    Metric.IsGeodesicallyConvex (Icc (0 : ℝ) 1) ∧
    TauCeti.IsGeodesicSegment (AffineMap.lineMap (0 : ℝ) 1) 0 1 ∧
    MapsTo (AffineMap.lineMap (0 : ℝ) 1) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∧
    Metric.GeodesicallyHConvexOn (Icc (0 : ℝ) 1)
      (fun s : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - s)) (fun _ : ℝ ↦ (1 : ℝ)) ∧
    HConvexOn (Icc (0 : ℝ) 1) (fun s : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - s))
      ((fun _ : ℝ ↦ (1 : ℝ)) ∘ AffineMap.lineMap (0 : ℝ) 1) ∧
    MemLp (fun s : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - s)) (ENNReal.ofReal 2)
      (volume.restrict (Icc (0 : ℝ) 1)) ∧
    ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1) ∧
    cb1Mid 10 1 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (fun s : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - s))
      (AffineMap.lineMap (0 : ℝ) 1) = 6 / 5 ∧
    cb1Rhs 10 1 2 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (fun s : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - s))
      (AffineMap.lineMap (0 : ℝ) 1) <
      cb1Mid 10 1 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (fun s : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - s))
        (AffineMap.lineMap (0 : ℝ) 1) := by
  let h : ℝ → ℝ := fun s ↦ max (1 / 10 : ℝ) (11 / 10 - s)
  have hmid :
      cb1Mid 10 1 0 1 (fun _ : ℝ ↦ (1 : ℝ)) h (AffineMap.lineMap (0 : ℝ) 1) = 6 / 5 := by
    rw [cb1Mid_def,
      katugampolaIntegral_const (by norm_num) one_pos le_rfl zero_le_one (1 : ℝ),
      katugampolaIntegralRight_const (by norm_num) one_pos le_rfl zero_le_one (1 : ℝ)]
    have hhalf : h (1 / 2) = 3 / 5 := by
      dsimp only [h]
      rw [max_eq_right (by norm_num)]
      norm_num
    rw [hhalf]
    norm_num [gamma_two]
  have hnorm_lt :
      (eLpNorm h (ENNReal.ofReal 2) (volume.restrict (Icc (0 : ℝ) 1))).toReal < 2 / 3 := by
    rw [eLpNorm_linear_Icc_zero_one]
    have h23 : (2 / 3 : ℝ) = (4 / 9 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (4 / 9 : ℝ) = (2 / 3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h23]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hrhs_lt :
      cb1Rhs 10 1 2 0 1 (fun _ : ℝ ↦ (1 : ℝ)) h (AffineMap.lineMap (0 : ℝ) 1) < 6 / 5 := by
    rw [cb1Rhs_def, katugampolaIntegral_ten_linear]
    have hhalf : h (1 / 2) = 3 / 5 := by
      dsimp only [h]
      rw [max_eq_right (by norm_num)]
      norm_num
    rw [hhalf, show ((2 : ℝ) - 1) / ((1 : ℝ) * 2 - 1) = 1 by norm_num, Real.one_rpow,
      Real.rpow_one, gamma_two]
    linarith
  refine ⟨one_pos, by norm_num, by norm_num, by norm_num, inferInstance,
    fun t ↦ lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun _ _ ↦ zero_le_one,
    Metric.isGeodesicallyConvex_Icc_zero_one, TauCeti.isGeodesicSegment_lineMap 0 1,
    mapsTo_lineMap_Icc_zero_one, geodesicallyHConvexOn_linear_one, hConvexOn_linear_one,
    memLp_linear_Icc_zero_one, ⟨le_rfl, zero_lt_one, le_rfl⟩, hmid, ?_⟩
  rwa [hmid]

/-- Sharpness of the nonnegativity assumption on `f`: taking `f := fun _ ↦ -1`,
`h := fun _ ↦ 1 / 2`, `α = 2`, `ρ = 1`, `q = 2`, `a = 0`, `b = 1` satisfies every other
hypothesis (including geodesic `$h$`-convexity on `[0, 1]`), yet `cb1Rhs < cb1Mid`. (Here
`h := fun _ ↦ 1 / 2` ensures `-1 ≤ (1 / 2) * (-1) + (1 / 2) * (-1)` holds.) -/
theorem cb1_sharpness_nonneg_f :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (1 : ℝ) < (2 : ℝ) * 2 ∧
    TauCeti.IsCATZeroSpace ℝ ∧
    (∀ t : ℝ, (0 : ℝ) < (fun _ : ℝ ↦ (1 / 2 : ℝ)) t) ∧
    Metric.IsGeodesicallyConvex (Icc (0 : ℝ) 1) ∧
    TauCeti.IsGeodesicSegment (AffineMap.lineMap (0 : ℝ) 1) 0 1 ∧
    MapsTo (AffineMap.lineMap (0 : ℝ) 1) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∧
    Metric.GeodesicallyHConvexOn (Icc (0 : ℝ) 1)
      (fun _ : ℝ ↦ (1 / 2 : ℝ)) (fun _ : ℝ ↦ (-1 : ℝ)) ∧
    HConvexOn (Icc (0 : ℝ) 1) (fun _ : ℝ ↦ (1 / 2 : ℝ))
      ((fun _ : ℝ ↦ (-1 : ℝ)) ∘ AffineMap.lineMap (0 : ℝ) 1) ∧
    MemLp (fun _ : ℝ ↦ (1 / 2 : ℝ)) (ENNReal.ofReal 2) (volume.restrict (Icc (0 : ℝ) 1)) ∧
    ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1) ∧
    (∃ x ∈ Icc (0 : ℝ) 1, (fun _ : ℝ ↦ (-1 : ℝ)) x < 0) ∧
    cb1Mid 1 2 0 1 (fun _ : ℝ ↦ (-1 : ℝ)) (fun _ : ℝ ↦ (1 / 2 : ℝ))
      (AffineMap.lineMap (0 : ℝ) 1) = -1 ∧
    cb1Rhs 1 2 2 0 1 (fun _ : ℝ ↦ (-1 : ℝ)) (fun _ : ℝ ↦ (1 / 2 : ℝ))
      (AffineMap.lineMap (0 : ℝ) 1) <
      cb1Mid 1 2 0 1 (fun _ : ℝ ↦ (-1 : ℝ)) (fun _ : ℝ ↦ (1 / 2 : ℝ))
        (AffineMap.lineMap (0 : ℝ) 1) := by
  have hG3 : (0 : ℝ) < Real.Gamma (2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  have hkatL :
      katugampolaIntegral (1 : ℝ) 2 0 (fun _ : ℝ ↦ (-1 : ℝ)) 1 = -(Real.Gamma (2 + 1))⁻¹ := by
    rw [katugampolaIntegral_const one_pos (by norm_num) le_rfl zero_le_one (-1 : ℝ)]
    simp
  have hkatR :
      katugampolaIntegralRight (1 : ℝ) 2 1 (fun _ : ℝ ↦ (-1 : ℝ)) 0 = -(Real.Gamma (2 + 1))⁻¹ := by
    rw [katugampolaIntegralRight_const one_pos (by norm_num) le_rfl zero_le_one (-1 : ℝ)]
    simp
  have hkatH :
      katugampolaIntegral (1 : ℝ) 2 0 (fun _ : ℝ ↦ (1 / 2 : ℝ)) 1 =
        (1 / 2 : ℝ) / Real.Gamma (2 + 1) := by
    rw [katugampolaIntegral_const one_pos (by norm_num) le_rfl zero_le_one (1 / 2 : ℝ)]
    simp [div_eq_mul_inv, mul_comm]
  have hmid :
      cb1Mid 1 2 0 1 (fun _ : ℝ ↦ (-1 : ℝ)) (fun _ : ℝ ↦ (1 / 2 : ℝ))
        (AffineMap.lineMap (0 : ℝ) 1) = -1 := by
    rw [cb1Mid_def, hkatL, hkatR]
    simp only [Real.one_rpow, Real.zero_rpow (by norm_num : (1 : ℝ) ≠ 0), sub_zero, div_one,
      one_mul]
    field_simp [hG3.ne']
    ring
  have hrhs_lt :
      cb1Rhs 1 2 2 0 1 (fun _ : ℝ ↦ (-1 : ℝ)) (fun _ : ℝ ↦ (1 / 2 : ℝ))
        (AffineMap.lineMap (0 : ℝ) 1) < -1 := by
    rw [cb1Rhs_def, eLpNorm_const_Icc_zero_one, hkatH]
    have hpow_gt : (1 / 2 : ℝ) < (1 / 3 : ℝ) ^ (1 / 2 : ℝ) := by
      have h12 : (1 / 2 : ℝ) = (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      conv_lhs => rw [h12]
      exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    have hrhs_eq :
        (1 / 2 : ℝ) * (-1 + -1) *
          (2 * (((2 : ℝ) - 1) / (2 * 2 - 1)) ^ (((2 : ℝ) - 1) / 2) * |(1 / 2 : ℝ)| +
            1 ^ (2 : ℝ) * Real.Gamma (2 + 1) * ((1 / 2 : ℝ) / Real.Gamma (2 + 1))) =
          -((1 / 3 : ℝ) ^ (1 / 2 : ℝ) + 1 / 2) := by
      rw [show (((2 : ℝ) - 1) / (2 * 2 - 1)) = 1 / 3 by norm_num,
        show (((2 : ℝ) - 1) / (2 : ℝ)) = 1 / 2 by norm_num,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Real.one_rpow, one_mul]
      field_simp [hG3.ne']
      ring
    rw [hrhs_eq]
    linarith
  refine ⟨by norm_num, one_pos, by norm_num, by norm_num, inferInstance, fun _ ↦ by norm_num,
    Metric.isGeodesicallyConvex_Icc_zero_one, TauCeti.isGeodesicSegment_lineMap 0 1,
    mapsTo_lineMap_Icc_zero_one, geodesicallyHConvexOn_const_half_unit (-1),
    hConvexOn_const_half_unit (-1), memLp_const (1 / 2 : ℝ), ⟨le_rfl, zero_lt_one, le_rfl⟩,
    ⟨0, left_mem_Icc.mpr zero_le_one, by norm_num⟩, hmid, ?_⟩
  rwa [hmid]

end Discrepancy1

/-! ### Discrepancy 2: Spurious $\rho$ Factor and Literal $h$ in the Refined Bound -/

section Discrepancy2

/-- Counterexample refuting the identity $\Gamma(\alpha) J_{1-}^\alpha h(0) =
\rho^{-1} \int_0^1 u^{\alpha - 1} h(u)\,\mathrm{d}u$ at `α = 1`, `ρ = 1 / 2`,
`h := fun _ ↦ 1 / 2` (`1 / 2 ≠ 1`). -/
theorem rmk36_counterexample_spurious_rho :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧
    (∀ t : ℝ, (0 : ℝ) < (fun _ : ℝ ↦ (1 / 2 : ℝ)) t) ∧
    Real.Gamma 1 * riemannLiouvilleIntegralRight 1 1 (fun _ : ℝ ↦ (1 / 2 : ℝ)) 0 = 1 / 2 ∧
    (1 / 2 : ℝ)⁻¹ * ∫ u in (0 : ℝ)..1, u ^ ((1 : ℝ) - 1) * (fun _ : ℝ ↦ (1 / 2 : ℝ)) u = 1 ∧
    Real.Gamma 1 * riemannLiouvilleIntegralRight 1 1 (fun _ : ℝ ↦ (1 / 2 : ℝ)) 0 ≠
      (1 / 2 : ℝ)⁻¹ * ∫ u in (0 : ℝ)..1, u ^ ((1 : ℝ) - 1) * (fun _ : ℝ ↦ (1 / 2 : ℝ)) u := by
  have hlhs :
      Real.Gamma 1 * riemannLiouvilleIntegralRight 1 1 (fun _ : ℝ ↦ (1 / 2 : ℝ)) 0 = 1 / 2 := by
    rw [Real.Gamma_one, one_mul, ← katugampolaIntegralRight_one_eq_riemannLiouvilleIntegralRight,
      katugampolaIntegralRight_const one_pos one_pos le_rfl zero_le_one (1 / 2 : ℝ)]
    simp [gamma_two]
  have hrhs :
      (1 / 2 : ℝ)⁻¹ * ∫ u in (0 : ℝ)..1, u ^ ((1 : ℝ) - 1) * (fun _ : ℝ ↦ (1 / 2 : ℝ)) u = 1 := by
    simp [intervalIntegral.integral_const]
  refine ⟨one_pos, by norm_num, fun _ ↦ by norm_num, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Counterexample showing that keeping the spurious factor `ρ` in front of
`riemannLiouvilleIntegralRight α 1 h 0` makes the upper bound strictly smaller than `cb1Mid`
(`3 / 4 < 1`) at `α = 1`, `ρ = 1 / 2`, `a = 0`, `b = 1`, `f := fun _ ↦ 1`,
`h := fun _ ↦ 1 / 2`, even when the second term composes `h` with `u ↦ u ^ ρ`. -/
theorem cb2_counterexample_spurious_rho :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧
    TauCeti.IsCATZeroSpace ℝ ∧
    (∀ t : ℝ, (0 : ℝ) < (fun _ : ℝ ↦ (1 / 2 : ℝ)) t) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≤ (fun _ : ℝ ↦ (1 : ℝ)) x) ∧
    Metric.IsGeodesicallyConvex (Icc (0 : ℝ) 1) ∧
    TauCeti.IsGeodesicSegment (AffineMap.lineMap (0 : ℝ) 1) 0 1 ∧
    MapsTo (AffineMap.lineMap (0 : ℝ) 1) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∧
    Metric.GeodesicallyHConvexOn (Icc (0 : ℝ) 1)
      (fun _ : ℝ ↦ (1 / 2 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) ∧
    HConvexOn (Icc (0 : ℝ) 1) (fun _ : ℝ ↦ (1 / 2 : ℝ))
      ((fun _ : ℝ ↦ (1 : ℝ)) ∘ AffineMap.lineMap (0 : ℝ) 1) ∧
    ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1) ∧
    cb1Mid (1 / 2) 1 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 / 2 : ℝ))
      (AffineMap.lineMap (0 : ℝ) 1) = 1 ∧
    ((1 / 2 : ℝ) *
      ((fun _ : ℝ ↦ (1 : ℝ)) (AffineMap.lineMap (0 : ℝ) 1 ((0 : ℝ) ^ (1 / 2 : ℝ))) +
        (fun _ : ℝ ↦ (1 : ℝ)) (AffineMap.lineMap (0 : ℝ) 1 ((1 : ℝ) ^ (1 / 2 : ℝ)))) *
      Real.Gamma ((1 : ℝ) + 1) *
      ((1 / 2 : ℝ) * riemannLiouvilleIntegralRight 1 1 (fun _ : ℝ ↦ (1 / 2 : ℝ)) 0 +
        (1 / 2 : ℝ) ^ (1 : ℝ) *
          katugampolaIntegral (1 / 2) 1 0 (fun u ↦ (fun _ : ℝ ↦ (1 / 2 : ℝ)) (u ^ (1 / 2 : ℝ)))
            1) = 3 / 4) ∧
    (1 / 2 : ℝ) *
      ((fun _ : ℝ ↦ (1 : ℝ)) (AffineMap.lineMap (0 : ℝ) 1 ((0 : ℝ) ^ (1 / 2 : ℝ))) +
        (fun _ : ℝ ↦ (1 : ℝ)) (AffineMap.lineMap (0 : ℝ) 1 ((1 : ℝ) ^ (1 / 2 : ℝ)))) *
      Real.Gamma ((1 : ℝ) + 1) *
      ((1 / 2 : ℝ) * riemannLiouvilleIntegralRight 1 1 (fun _ : ℝ ↦ (1 / 2 : ℝ)) 0 +
        (1 / 2 : ℝ) ^ (1 : ℝ) *
          katugampolaIntegral (1 / 2) 1 0 (fun u ↦ (fun _ : ℝ ↦ (1 / 2 : ℝ)) (u ^ (1 / 2 : ℝ)))
            1) <
      cb1Mid (1 / 2) 1 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 / 2 : ℝ))
        (AffineMap.lineMap (0 : ℝ) 1) := by
  have hmid :
      cb1Mid (1 / 2) 1 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 / 2 : ℝ))
        (AffineMap.lineMap (0 : ℝ) 1) = 1 := by
    rw [cb1Mid_def,
      katugampolaIntegral_const (by norm_num) one_pos le_rfl zero_le_one (1 : ℝ),
      katugampolaIntegralRight_const (by norm_num) one_pos le_rfl zero_le_one (1 : ℝ)]
    norm_num [gamma_two]
  have hrl : riemannLiouvilleIntegralRight 1 1 (fun _ : ℝ ↦ (1 / 2 : ℝ)) 0 = 1 / 2 := by
    rw [← katugampolaIntegralRight_one_eq_riemannLiouvilleIntegralRight,
      katugampolaIntegralRight_const one_pos one_pos le_rfl zero_le_one (1 / 2 : ℝ)]
    simp [gamma_two]
  have hkat :
      katugampolaIntegral (1 / 2) 1 0 (fun _ : ℝ ↦ (1 / 2 : ℝ)) 1 = 1 := by
    rw [katugampolaIntegral_const (by norm_num) one_pos le_rfl zero_le_one (1 / 2 : ℝ)]
    norm_num [gamma_two]
  have hrhs :
      (1 / 2 : ℝ) *
        ((fun _ : ℝ ↦ (1 : ℝ)) (AffineMap.lineMap (0 : ℝ) 1 ((0 : ℝ) ^ (1 / 2 : ℝ))) +
          (fun _ : ℝ ↦ (1 : ℝ)) (AffineMap.lineMap (0 : ℝ) 1 ((1 : ℝ) ^ (1 / 2 : ℝ)))) *
        Real.Gamma ((1 : ℝ) + 1) *
        ((1 / 2 : ℝ) * riemannLiouvilleIntegralRight 1 1 (fun _ : ℝ ↦ (1 / 2 : ℝ)) 0 +
          (1 / 2 : ℝ) ^ (1 : ℝ) *
            katugampolaIntegral (1 / 2) 1 0
              (fun u ↦ (fun _ : ℝ ↦ (1 / 2 : ℝ)) (u ^ (1 / 2 : ℝ))) 1) = 3 / 4 := by
    rw [hrl, show (fun u : ℝ ↦ (fun _ : ℝ ↦ (1 / 2 : ℝ)) (u ^ (1 / 2 : ℝ))) =
        fun _ : ℝ ↦ (1 / 2 : ℝ) from rfl, hkat]
    norm_num [gamma_two]
  refine ⟨one_pos, by norm_num, inferInstance, fun _ ↦ by norm_num, fun _ _ ↦ zero_le_one,
    Metric.isGeodesicallyConvex_Icc_zero_one, TauCeti.isGeodesicSegment_lineMap 0 1,
    mapsTo_lineMap_Icc_zero_one, geodesicallyHConvexOn_const_half_unit 1,
    hConvexOn_const_half_unit 1, ⟨le_rfl, zero_lt_one, le_rfl⟩, hmid, hrhs, ?_⟩
  rw [hmid, hrhs]
  norm_num

/-- Counterexample showing that even after removing the spurious factor `ρ` from
`ρ * riemannLiouvilleIntegralRight α 1 h 0`, using the literal `katugampolaIntegral ρ α 0 h 1`
still makes the upper bound strictly smaller than `cb1Mid` (`261 / 275 < 6 / 5`) for `α = 1`,
`ρ = 10`, `a = 0`, `b = 1`, `f := fun _ ↦ 1`, `h := fun t ↦ max (1 / 10) (11 / 10 - t)`. -/
theorem cb2_counterexample_literal_katugampola_h :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 10 ∧
    TauCeti.IsCATZeroSpace ℝ ∧
    (∀ t : ℝ, (0 : ℝ) < (fun s : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - s)) t) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≤ (fun _ : ℝ ↦ (1 : ℝ)) x) ∧
    Metric.IsGeodesicallyConvex (Icc (0 : ℝ) 1) ∧
    TauCeti.IsGeodesicSegment (AffineMap.lineMap (0 : ℝ) 1) 0 1 ∧
    MapsTo (AffineMap.lineMap (0 : ℝ) 1) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) ∧
    Metric.GeodesicallyHConvexOn (Icc (0 : ℝ) 1)
      (fun s : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - s)) (fun _ : ℝ ↦ (1 : ℝ)) ∧
    HConvexOn (Icc (0 : ℝ) 1) (fun s : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - s))
      ((fun _ : ℝ ↦ (1 : ℝ)) ∘ AffineMap.lineMap (0 : ℝ) 1) ∧
    ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1) ∧
    cb1Mid 10 1 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (fun s : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - s))
      (AffineMap.lineMap (0 : ℝ) 1) = 6 / 5 ∧
    ((fun s : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - s)) (1 / 2) *
      ((fun _ : ℝ ↦ (1 : ℝ)) (AffineMap.lineMap (0 : ℝ) 1 ((0 : ℝ) ^ (10 : ℝ))) +
        (fun _ : ℝ ↦ (1 : ℝ)) (AffineMap.lineMap (0 : ℝ) 1 ((1 : ℝ) ^ (10 : ℝ)))) *
      Real.Gamma ((1 : ℝ) + 1) *
      (riemannLiouvilleIntegralRight 1 1 (fun s : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - s)) 0 +
        (10 : ℝ) ^ (1 : ℝ) *
          katugampolaIntegral 10 1 0 (fun s : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - s)) 1) =
      261 / 275) ∧
    (fun s : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - s)) (1 / 2) *
      ((fun _ : ℝ ↦ (1 : ℝ)) (AffineMap.lineMap (0 : ℝ) 1 ((0 : ℝ) ^ (10 : ℝ))) +
        (fun _ : ℝ ↦ (1 : ℝ)) (AffineMap.lineMap (0 : ℝ) 1 ((1 : ℝ) ^ (10 : ℝ)))) *
      Real.Gamma ((1 : ℝ) + 1) *
      (riemannLiouvilleIntegralRight 1 1 (fun s : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - s)) 0 +
        (10 : ℝ) ^ (1 : ℝ) *
          katugampolaIntegral 10 1 0 (fun s : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - s)) 1) <
      cb1Mid 10 1 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (fun s : ℝ ↦ max (1 / 10 : ℝ) (11 / 10 - s))
        (AffineMap.lineMap (0 : ℝ) 1) := by
  let h : ℝ → ℝ := fun s ↦ max (1 / 10 : ℝ) (11 / 10 - s)
  have hhalf : h (1 / 2) = 3 / 5 := by
    dsimp only [h]
    rw [max_eq_right (by norm_num)]
    norm_num
  have hmid :
      cb1Mid 10 1 0 1 (fun _ : ℝ ↦ (1 : ℝ)) h (AffineMap.lineMap (0 : ℝ) 1) = 6 / 5 := by
    rw [cb1Mid_def,
      katugampolaIntegral_const (by norm_num) one_pos le_rfl zero_le_one (1 : ℝ),
      katugampolaIntegralRight_const (by norm_num) one_pos le_rfl zero_le_one (1 : ℝ), hhalf]
    norm_num [gamma_two]
  have hrhs :
      h (1 / 2) *
        ((fun _ : ℝ ↦ (1 : ℝ)) (AffineMap.lineMap (0 : ℝ) 1 ((0 : ℝ) ^ (10 : ℝ))) +
          (fun _ : ℝ ↦ (1 : ℝ)) (AffineMap.lineMap (0 : ℝ) 1 ((1 : ℝ) ^ (10 : ℝ)))) *
        Real.Gamma ((1 : ℝ) + 1) *
        (riemannLiouvilleIntegralRight 1 1 h 0 +
          (10 : ℝ) ^ (1 : ℝ) * katugampolaIntegral 10 1 0 h 1) = 261 / 275 := by
    rw [hhalf, riemannLiouvilleIntegralRight_one_linear, katugampolaIntegral_ten_linear]
    norm_num [gamma_two]
  refine ⟨one_pos, by norm_num, inferInstance,
    fun t ↦ lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun _ _ ↦ zero_le_one, Metric.isGeodesicallyConvex_Icc_zero_one,
    TauCeti.isGeodesicSegment_lineMap 0 1, mapsTo_lineMap_Icc_zero_one,
    geodesicallyHConvexOn_linear_one, hConvexOn_linear_one, ⟨le_rfl, zero_lt_one, le_rfl⟩,
    hmid, hrhs, ?_⟩
  rw [hmid, hrhs]
  norm_num

end Discrepancy2

/-! ### Discrepancy 3: Product Defect and Missing Prefactor in Four-Point Estimate -/

section Discrepancy3

/-- Counterexample for the product defect `[dist y₁ y₂ * dist x₁ x₂] ^ 2`: on `M = ℝ` with
`x₁ = 0`, `x₂ = 1`, `y₁ = 0`, `y₂ = 1`, `γ = σ = AffineMap.lineMap 0 1`, `α = 1`, `ρ = 1`,
`a = 0`, `b = 1`, `h := fun _ ↦ 1`, every standing assumption holds and `α * ρ * h (1 / 2) = 1`,
yet the penultimate bound equals `-(1 / 3) < 0` while both `cor39Mid` and `cor39Upper` equal `0`. -/
theorem cor39_counterexample_product_defect :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
    TauCeti.IsCATZeroSpace ℝ ∧
    TauCeti.IsGeodesicSegment (AffineMap.lineMap (0 : ℝ) 1) 0 1 ∧
    (∀ t : ℝ, (0 : ℝ) < (fun _ : ℝ ↦ (1 : ℝ)) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t ≤ (fun _ : ℝ ↦ (1 : ℝ)) t) ∧
    HConvexOn (Icc (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ))
      (fun t : ℝ ↦ dist (AffineMap.lineMap (0 : ℝ) 1 t) (AffineMap.lineMap (0 : ℝ) 1 t) ^ 2) ∧
    ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1) ∧
    (1 : ℝ) * 1 * (fun _ : ℝ ↦ (1 : ℝ)) (1 / 2) = 1 ∧
    0 ≤ cor39Const 1 1 0 1 ∧
    dist (AffineMap.lineMap (0 : ℝ) 1 (1 / 2 : ℝ))
      (AffineMap.lineMap (0 : ℝ) 1 (1 / 2 : ℝ)) ^ 2 = 0 ∧
    cor39Mid 1 1 0 1 (fun _ : ℝ ↦ (1 : ℝ))
      (AffineMap.lineMap (0 : ℝ) 1) (AffineMap.lineMap (0 : ℝ) 1) = 0 ∧
    cor39Upper 1 1 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (0 : ℝ) 1 0 1 = 0 ∧
    cor39Upper 1 1 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (0 : ℝ) 1 0 1 -
      cor39Const 1 1 0 1 * (dist (0 : ℝ) 1 * dist (0 : ℝ) 1) ^ 2 = -(1 / 3) ∧
    cor39Upper 1 1 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (0 : ℝ) 1 0 1 -
      cor39Const 1 1 0 1 * (dist (0 : ℝ) 1 * dist (0 : ℝ) 1) ^ 2 <
      cor39Mid 1 1 0 1 (fun _ : ℝ ↦ (1 : ℝ))
        (AffineMap.lineMap (0 : ℝ) 1) (AffineMap.lineMap (0 : ℝ) 1) ∧
    cor39Upper 1 1 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (0 : ℝ) 1 0 1 -
      cor39Const 1 1 0 1 * (dist (0 : ℝ) 1 * dist (0 : ℝ) 1) ^ 2 <
      dist (AffineMap.lineMap (0 : ℝ) 1 (1 / 2 : ℝ))
        (AffineMap.lineMap (0 : ℝ) 1 (1 / 2 : ℝ)) ^ 2 := by
  have hC : cor39Const 1 1 0 1 = 1 / 3 := by
    rw [cor39Const_def]
    norm_num
  have hconv :
      HConvexOn (Icc (0 : ℝ) 1) (fun _ : ℝ ↦ (1 : ℝ))
        (fun t : ℝ ↦
          dist (AffineMap.lineMap (0 : ℝ) 1 t) (AffineMap.lineMap (0 : ℝ) 1 t) ^ 2) := by
    rw [hConvexOn_iff]
    exact ⟨convex_Icc 0 1, fun _ _ _ _ _ _ ↦ by simp⟩
  have hmid :
      cor39Mid 1 1 0 1 (fun _ : ℝ ↦ (1 : ℝ))
        (AffineMap.lineMap (0 : ℝ) 1) (AffineMap.lineMap (0 : ℝ) 1) = 0 := by
    rw [cor39Mid_def]
    have hzero : (fun x : ℝ ↦ dist (AffineMap.lineMap (0 : ℝ) 1 (x ^ (1 : ℝ)))
        (AffineMap.lineMap (0 : ℝ) 1 (x ^ (1 : ℝ))) ^ 2) = 0 := by
      funext x
      simp
    rw [hzero, katugampolaIntegral_zero, katugampolaIntegralRight_zero]
    ring
  have hupp : cor39Upper 1 1 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (0 : ℝ) 1 0 1 = 0 := by
    rw [cor39Upper_def]
    simp
  have hpen :
      cor39Upper 1 1 0 1 (fun _ : ℝ ↦ (1 : ℝ)) (0 : ℝ) 1 0 1 -
        cor39Const 1 1 0 1 * (dist (0 : ℝ) 1 * dist (0 : ℝ) 1) ^ 2 = -(1 / 3) := by
    rw [hupp, hC]
    simp [Real.dist_eq]
  refine ⟨one_pos, one_pos, inferInstance, TauCeti.isGeodesicSegment_lineMap 0 1,
    fun _ ↦ one_pos, fun _ ht ↦ ht.2, hconv, ⟨le_rfl, zero_lt_one, le_rfl⟩, by norm_num,
    by rw [hC]; norm_num, by simp, hmid, hupp, hpen, ?_, ?_⟩
  · rw [hpen, hmid]; norm_num
  · rw [hpen]; simp

/-- Counterexample for the missing `α * ρ * h (1 / 2)` prefactor on `cor39Const`: even after
replacing `(dist y₁ y₂ * dist x₁ x₂) ^ 2` by `(dist y₁ y₂ - dist x₁ x₂) ^ 2`, on `M = ℝ` with
`x₁ = 0`, `x₂ = 1`, `y₁ = 0`, `y₂ = 0`, `γ = AffineMap.lineMap 0 1`, `σ = AffineMap.lineMap 0 0`,
`α = 1`, `ρ = 1`, `a = 0`, `b = 1`, `h := fun t ↦ max (1 / 100) (t + 1 / 100)`, the unscaled
penultimate bound equals `2803 / 15000` while `cor39Mid` equals `17 / 50`
(`2803 / 15000 < 17 / 50`). -/
theorem cor39_counterexample_missing_factor :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧
    TauCeti.IsCATZeroSpace ℝ ∧
    TauCeti.IsGeodesicSegment (AffineMap.lineMap (0 : ℝ) 1) 0 1 ∧
    TauCeti.IsGeodesicSegment (AffineMap.lineMap (0 : ℝ) 0) 0 0 ∧
    (∀ t : ℝ, (0 : ℝ) < (fun s : ℝ ↦ max (1 / 100 : ℝ) (s + 1 / 100)) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, t ≤ (fun s : ℝ ↦ max (1 / 100 : ℝ) (s + 1 / 100)) t) ∧
    HConvexOn (Icc (0 : ℝ) 1) (fun s : ℝ ↦ max (1 / 100 : ℝ) (s + 1 / 100))
      (fun t : ℝ ↦ dist (AffineMap.lineMap (0 : ℝ) 0 t) (AffineMap.lineMap (0 : ℝ) 1 t) ^ 2) ∧
    ((0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1) ∧
    0 ≤ cor39Const 1 1 0 1 ∧
    cor39Mid 1 1 0 1 (fun s : ℝ ↦ max (1 / 100 : ℝ) (s + 1 / 100))
      (AffineMap.lineMap (0 : ℝ) 1) (AffineMap.lineMap (0 : ℝ) 0) = 17 / 50 ∧
    cor39Upper 1 1 0 1 (fun s : ℝ ↦ max (1 / 100 : ℝ) (s + 1 / 100)) (0 : ℝ) 1 0 0 -
      cor39Const 1 1 0 1 * (dist (0 : ℝ) 0 - dist (0 : ℝ) 1) ^ 2 = 2803 / 15000 ∧
    cor39Upper 1 1 0 1 (fun s : ℝ ↦ max (1 / 100 : ℝ) (s + 1 / 100)) (0 : ℝ) 1 0 0 -
      cor39Const 1 1 0 1 * (dist (0 : ℝ) 0 - dist (0 : ℝ) 1) ^ 2 <
      cor39Mid 1 1 0 1 (fun s : ℝ ↦ max (1 / 100 : ℝ) (s + 1 / 100))
        (AffineMap.lineMap (0 : ℝ) 1) (AffineMap.lineMap (0 : ℝ) 0) := by
  let h : ℝ → ℝ := fun s ↦ max (1 / 100 : ℝ) (s + 1 / 100)
  let γ : ℝ → ℝ := AffineMap.lineMap (0 : ℝ) 1
  let σ : ℝ → ℝ := AffineMap.lineMap (0 : ℝ) 0
  have hC : cor39Const 1 1 0 1 = 1 / 3 := by
    rw [cor39Const_def]
    norm_num
  have hhalf : h (1 / 2) = 51 / 100 := by
    dsimp only [h]
    rw [max_eq_right (by norm_num)]
    norm_num
  have hσ_eq : ∀ u : ℝ, σ u = 0 := fun u ↦ by
    simp [σ]
  have hγ_eq : ∀ u : ℝ, γ u = u := fun u ↦ by
    simp [γ, AffineMap.lineMap_apply_ring']
  have hconv :
      HConvexOn (Icc (0 : ℝ) 1) h (fun t : ℝ ↦ dist (σ t) (γ t) ^ 2) := by
    have hsq_conv : HConvexOn (Icc (0 : ℝ) 1) h (fun t : ℝ ↦ t ^ 2) :=
      (hConvexOn_univ_id_sq.subset (subset_univ _) (convex_Icc 0 1)).mono_h
        (fun x _ ↦ sq_nonneg x) (fun t _ ↦ le_trans (by dsimp; linarith) (le_max_right _ _))
    refine hsq_conv.congr fun t _ ↦ ?_
    rw [hσ_eq, hγ_eq, Real.dist_eq, zero_sub, abs_neg, sq_abs]
  have hdist_sq_Ioo :
      ∀ x ∈ Ioo (0 : ℝ) 1, dist (σ (x ^ (1 : ℝ))) (γ (x ^ (1 : ℝ))) ^ 2 = x ^ 2 := by
    intro x _
    rw [hσ_eq, hγ_eq, Real.rpow_one, Real.dist_eq, zero_sub, abs_neg, sq_abs]
  have hint_sqL :
      katugampolaIntegral 1 1 0 (fun x ↦ dist (σ (x ^ (1 : ℝ))) (γ (x ^ (1 : ℝ))) ^ 2) 1 =
        1 / 3 := by
    rw [katugampolaIntegral_congr hdist_sq_Ioo, katugampolaIntegral_one_eq_intervalIntegral,
      integral_pow]
    norm_num
  have hint_sqR :
      katugampolaIntegralRight 1 1 ((1 - (0 : ℝ) ^ (1 : ℝ)) ^ (1 / (1 : ℝ)))
        (fun u ↦ dist (σ (u ^ (1 : ℝ))) (γ (u ^ (1 : ℝ))) ^ 2)
        ((1 - (1 : ℝ) ^ (1 : ℝ)) ^ (1 / (1 : ℝ))) = 1 / 3 := by
    have hc : ((1 - (0 : ℝ) ^ (1 : ℝ)) ^ (1 / (1 : ℝ))) = 1 := by norm_num
    have hs : ((1 - (1 : ℝ) ^ (1 : ℝ)) ^ (1 / (1 : ℝ))) = 0 := by norm_num
    rw [hc, hs, katugampolaIntegralRight_congr hdist_sq_Ioo,
      katugampolaIntegralRight_one_eq_intervalIntegral, integral_pow]
    norm_num
  have hmid : cor39Mid 1 1 0 1 h γ σ = 17 / 50 := by
    rw [cor39Mid_def, hint_sqL, hint_sqR, hhalf]
    norm_num [gamma_two]
  have hh_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1, h (x ^ (1 : ℝ)) = x + 1 / 100 := by
    intro x hx
    dsimp only [h]
    rw [Real.rpow_one]
    exact max_eq_right (by linarith [hx.1])
  have hint_hL : katugampolaIntegral 1 1 0 (fun x ↦ h (x ^ (1 : ℝ))) 1 = 51 / 100 := by
    rw [katugampolaIntegral_congr hh_Ioo, katugampolaIntegral_one_eq_intervalIntegral,
      intervalIntegral.integral_add (f := fun t : ℝ ↦ t) (g := fun _ : ℝ ↦ (1 / 100 : ℝ))
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (continuous_const.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const]
    norm_num
  have hint_hR :
      katugampolaIntegralRight 1 1 ((1 - (0 : ℝ) ^ (1 : ℝ)) ^ (1 / (1 : ℝ)))
        (fun u ↦ h (u ^ (1 : ℝ))) ((1 - (1 : ℝ) ^ (1 : ℝ)) ^ (1 / (1 : ℝ))) = 51 / 100 := by
    have hc : ((1 - (0 : ℝ) ^ (1 : ℝ)) ^ (1 / (1 : ℝ))) = 1 := by norm_num
    have hs : ((1 - (1 : ℝ) ^ (1 : ℝ)) ^ (1 / (1 : ℝ))) = 0 := by norm_num
    rw [hc, hs, katugampolaIntegralRight_congr hh_Ioo,
      katugampolaIntegralRight_one_eq_intervalIntegral,
      intervalIntegral.integral_add (f := fun t : ℝ ↦ t) (g := fun _ : ℝ ↦ (1 / 100 : ℝ))
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (continuous_const.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const]
    norm_num
  have hE : cor39Energy 1 1 0 1 h = 2601 / 5000 := by
    rw [cor39Energy_def, hint_hL, hint_hR, hhalf]
    norm_num [gamma_two]
  have hpen :
      cor39Upper 1 1 0 1 h (0 : ℝ) 1 0 0 -
        cor39Const 1 1 0 1 * (dist (0 : ℝ) 0 - dist (0 : ℝ) 1) ^ 2 = 2803 / 15000 := by
    rw [cor39Upper_def, hE, hC]
    simp [Real.dist_eq]
    norm_num
  refine ⟨one_pos, one_pos, inferInstance, TauCeti.isGeodesicSegment_lineMap 0 1,
    TauCeti.isGeodesicSegment_lineMap 0 0,
    fun t ↦ lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun t _ ↦ le_trans (by linarith) (le_max_right _ _), hconv, ⟨le_rfl, zero_lt_one, le_rfl⟩,
    by rw [hC]; norm_num, hmid, hpen, ?_⟩
  rw [hmid, hpen]
  norm_num

end Discrepancy3

end Papers.arxiv_2404_09400
