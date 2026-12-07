module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Melentijević, "Best constants in
   reverse Riesz-type inequalities for analytic and co-analytic projections", arXiv:2408.02453,
   https://arxiv.org/abs/2408.02453, DOI: https://doi.org/10.1016/j.jmaa.2025.129336. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHuntCorollaries

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Analytic and Co-Analytic Projections and Reverse Riesz Constants on `AddCircle T`

This module develops the functional-analytic setting for reverse Riesz-type inequalities on the
periodic circle `AddCircle T` (`[Fact (0 < T)]`, normalized Haar measure `haarAddCircle`):

1. **Fourier uniqueness and boundary Hardy subspace `H^p(𝕋)`**:
   uniqueness of `Lp ℂ q haarAddCircle` elements (`1 ≤ q < ∞`) from their Fourier coefficients
   (`eq_of_forall_fourierCoeff_eq`) and the boundary Hardy submodule
   `circleHardySubspace` of `L^p` functions with vanishing negative Fourier modes.
2. **Analytic Riesz projection `P_+` and co-analytic projection `P_- = I - P_+`**:
   `circleRieszProj` and `circleCoanalyticProj` on
   `Lp ℂ (ENNReal.ofReal p) haarAddCircle`, bundled `ℂ`-linear maps
   `circleRieszProjLinearMap` and `circleCoanalyticProjLinearMap`, Fourier
   multiplier formulas, idempotence, boundedness, and `eLpNorm` approximation by truncated Fourier
   partial sums.
3. **Combined `(p, s)` projection norm, sharp constant `B_{p,s}`, and the `0 < s ≤ 1` case**:
   the `L^p` norm `rieszProjPairNorm` of `(|P_+ f|^s + |P_- f|^s)^{1/s}`, integral
   power identities, the admissible-constant set `reverseRieszConstSet` and optimal
   constant `bestReverseRieszConst`, and the sharp evaluation `B_{p,s} = 1` for
   `1 < p < ∞` and `s ∈ (0, 1]`.

## Main declarations

* **Fourier uniqueness and boundary Hardy space**:
  `eq_of_forall_fourierCoeff_eq`, `circleHardySubspace`,
  `circleHardySubspace_def`, `mem_circleHardySubspace_iff`.
* **Riesz and co-analytic projections**:
  `circleRieszProj`, `circleCoanalyticProj`, `circleRieszProj_def`,
  `circleCoanalyticProj_def`, `circleRieszProj_add_circleCoanalyticProj`,
  `circleRieszProj_zero`, `circleCoanalyticProj_zero`,
  `circleRieszProj_add`, `circleRieszProj_sub`,
  `circleRieszProj_neg`, `circleRieszProj_smul`,
  `circleCoanalyticProj_add`, `circleCoanalyticProj_sub`,
  `circleCoanalyticProj_neg`, `circleCoanalyticProj_smul`,
  `circleRieszProjLinearMap`, `circleRieszProjLinearMap_def`,
  `circleRieszProjLinearMap_apply`, `circleCoanalyticProjLinearMap`,
  `circleCoanalyticProjLinearMap_def`, `circleCoanalyticProjLinearMap_apply`,
  `fourierCoeff_circleRieszProj`, `fourierCoeff_circleCoanalyticProj`,
  `circleRieszProj_mem_circleHardySubspace`, `circleRieszProj_eq_self_iff`,
  `circleRieszProj_idem`, `circleCoanalyticProj_idem`,
  `circleRieszProj_circleCoanalyticProj`,
  `circleCoanalyticProj_circleRieszProj`, `exists_norm_circleRieszProj_le`,
  `exists_norm_circleCoanalyticProj_le`,
  `tendsto_eLpNorm_circleRieszProjSum_sub`,
  `tendsto_eLpNorm_coanalyticPartialSum_sub`.
* **Combined `(p, s)` projection norm, best constant `B_{p,s}`, and `s ∈ (0, 1]` sharpness**:
  `rieszProjPairNorm`, `rieszProjPairNorm_def`,
  `rieszProjPairNorm_nonneg`, `memLp_rieszProjPair`,
  `integrable_rieszProjPair_rpow`, `rieszProjPairNorm_rpow_eq_integral`,
  `rieszProjPairNorm_zero`, `rieszProjPairNorm_smul`,
  `rieszProjPairNorm_eq_norm_of_mem_circleHardySubspace`,
  `norm_Lp_rpow_eq_integral`, `reverseRieszConstSet`,
  `reverseRieszConstSet_def`, `mem_reverseRieszConstSet_iff`,
  `bestReverseRieszConst`, `bestReverseRieszConst_def`,
  `bddBelow_reverseRieszConstSet`,
  `max_one_two_rpow_mem_reverseRieszConstSet`,
  `reverseRieszConstSet_nonempty`, `bestReverseRieszConst_nonneg`,
  `bestReverseRieszConst_mem`, `norm_le_bestReverseRieszConst_mul`,
  `bestReverseRieszConst_le_iff`, `div_le_bestReverseRieszConst`,
  `one_le_bestReverseRieszConst`, `norm_le_rieszProjPairNorm_of_mem_Ioc`,
  `bestReverseRieszConst_eq_one`.

## Source correspondence

* `main.tex` (`arXiv:2408.02453v3`):
  * Section 1, lines 51–54: boundary Hardy subspace $H^p(\mathbb{T}) \subseteq L^p(\mathbb{T})$ —
    `circleHardySubspace`, `mem_circleHardySubspace_iff`.
  * Section 1, lines 55–59 and 91: Riesz projection $P_+$ and co-analytic projection
    $P_- = I - P_+$ — `circleRieszProj`, `circleCoanalyticProj`,
    `fourierCoeff_circleRieszProj`, `fourierCoeff_circleCoanalyticProj`,
    `exists_norm_circleRieszProj_le`.
  * Abstract (lines 36–39) and Section 1 (lines 102–105): combined projection norm
    $\|(|P_+ f|^s + |P_- f|^s)^{1/s}\|_{L^p(\mathbb{T})}$ and sharp reverse Riesz constant
    $B_{p,s}$ — `rieszProjPairNorm`, `reverseRieszConstSet`,
    `bestReverseRieszConst`, `reverseRieszConstSet_nonempty`,
    `bestReverseRieszConst_mem`.
  * Section 1, Theorem 1.1(3) (lines 114–116) and Section 2, case 4) (lines 204–207): reverse
    Riesz inequality with sharp constant $B_{p,s} = 1$ for $0 < s \le 1$ and $1 < p < \infty$ —
    `norm_le_rieszProjPairNorm_of_mem_Ioc`, `bestReverseRieszConst_eq_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_02453

open AddCircle Filter MeasureTheory Metric Set
open scoped ComplexConjugate ENNReal NNReal Topology

/-! ### 1. Fourier-Coefficient Uniqueness and Boundary Hardy Subspace `H^p(𝕋)` -/

section HardySubspace

variable {T : ℝ} [Fact (0 < T)]

private lemma fourierCoeff_lp_sub_apply {q : ℝ≥0∞} (hq : 1 ≤ q)
    (f g : Lp ℂ q (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (f - g) k = fourierCoeff f k - fourierCoeff g k := by
  rw [congr_fun (fourierCoeff_congr_ae (Lp.coeFn_sub f g)) k,
    show ⇑f - ⇑g = ⇑f + (-1 : ℂ) • ⇑g by ext; simp [sub_eq_add_neg],
    congr_fun (fourierCoeff.add ((Lp.memLp f).integrable hq)
      (((Lp.memLp g).integrable hq).smul (-1 : ℂ))) k,
    Pi.add_apply, fourierCoeff.const_smul, smul_eq_mul]
  ring

/-- **Fourier-coefficient uniqueness in `Lp ℂ q haarAddCircle`** (`1 ≤ q < ∞`): two `L^q`
functions on `AddCircle T` with identical Fourier coefficients coincide in `Lp`. -/
theorem eq_of_forall_fourierCoeff_eq {q : ℝ≥0∞} (hq : 1 ≤ q) (hq_top : q ≠ ∞)
    {f g : Lp ℂ q (haarAddCircle (T := T))}
    (h : ∀ k : ℤ, fourierCoeff f k = fourierCoeff g k) : f = g := by
  let _ : Fact (1 ≤ q) := ⟨hq⟩
  have hfc (k : ℤ) : fourierCoeff (f - g) k = 0 := by
    rw [fourierCoeff_lp_sub_apply hq f g k, h k, sub_self]
  have hces (M : ℕ) : circleCesaroMeanLp q M (f - g) = 0 := by
    apply Lp.ext
    filter_upwards [coeFn_circleCesaroMeanLp q M (f - g),
      Lp.coeFn_zero ℂ q (haarAddCircle (T := T))] with x hx h0
    rw [hx, h0, Pi.zero_apply, circleCesaroMean_eq_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hfc k, smul_zero, smul_zero]
  exact sub_eq_zero.mp <| tendsto_nhds_unique (tendsto_circleCesaroMeanLp q hq_top (f - g))
    (by simpa only [hces] using tendsto_const_nhds)

/-- The **boundary Hardy subspace** `H^p(AddCircle T)` (`1 ≤ p`), realized as the `ℂ`-submodule of
`Lp ℂ (ENNReal.ofReal p) haarAddCircle` consisting of functions whose negative Fourier
coefficients vanish. -/
def circleHardySubspace {p : ℝ} (hp : 1 ≤ p) :
    Submodule ℂ (Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) where
  carrier := {φ | ∀ n : ℤ, n < 0 → fourierCoeff φ n = 0}
  zero_mem' n _ := by
    rw [congr_fun (fourierCoeff_congr_ae (Lp.coeFn_zero ℂ _ (haarAddCircle (T := T)))) n]
    simp [fourierCoeff]
  add_mem' {φ ψ} hφ hψ n hn := by
    have hq : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
    rw [congr_fun (fourierCoeff_congr_ae (Lp.coeFn_add φ ψ)) n,
      congr_fun (fourierCoeff.add ((Lp.memLp φ).integrable hq) ((Lp.memLp ψ).integrable hq)) n,
      Pi.add_apply, hφ n hn, hψ n hn, add_zero]
  smul_mem' c {φ} hφ n hn := by
    rw [congr_fun (fourierCoeff_congr_ae (Lp.coeFn_smul c φ)) n,
      fourierCoeff.const_smul, smul_eq_mul, hφ n hn, mul_zero]

/-- Underlying carrier characterization of `circleHardySubspace`. -/
theorem circleHardySubspace_def {p : ℝ} (hp : 1 ≤ p) :
    (circleHardySubspace (T := T) hp :
      Set (Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)))) =
      {φ : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)) |
        ∀ n : ℤ, n < 0 → fourierCoeff φ n = 0} := by rfl

@[simp, grind =]
theorem mem_circleHardySubspace_iff {p : ℝ} {hp : 1 ≤ p}
    {φ : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))} :
    φ ∈ circleHardySubspace hp ↔ ∀ n : ℤ, n < 0 → fourierCoeff φ n = 0 := Iff.rfl

end HardySubspace

/-! ### 2. Analytic Riesz Projection `P_+` and Co-Analytic Projection `P_-` -/

section Projections

variable {T : ℝ} [Fact (0 < T)]

/-- The **analytic Riesz projection** `P_+` on `Lp ℂ (ENNReal.ofReal p) haarAddCircle`, acting as
the bounded M. Riesz Fourier multiplier `k ↦ 1_{k ≥ 0}` for `1 < p` and defaulting to `0` for
`p ≤ 1`. -/
def circleRieszProj {p : ℝ}
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)) :=
  if hp : 1 < p then
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    (Classical.choose (carleson_hunt_exists_circleRieszProj_Lp (T := T)
      (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top)) f
  else 0

/-- Definitional formula for `circleRieszProj`. -/
theorem circleRieszProj_def {p : ℝ}
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleRieszProj f =
      if hp : 1 < p then
        let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
        (Classical.choose (carleson_hunt_exists_circleRieszProj_Lp (T := T)
          (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top)) f
      else 0 := by rfl

/-- The **co-analytic projection** `P_- = I - P_+` on `Lp ℂ (ENNReal.ofReal p) haarAddCircle`. -/
def circleCoanalyticProj {p : ℝ}
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)) :=
  f - circleRieszProj f

/-- Definitional formula `circleCoanalyticProj f = f - circleRieszProj f`. -/
theorem circleCoanalyticProj_def {p : ℝ}
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleCoanalyticProj f = f - circleRieszProj f := by rfl

private def circleRieszProjCLM {p : ℝ} (hp : 1 < p) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)) :=
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  Classical.choose (carleson_hunt_exists_circleRieszProj_Lp (T := T)
    (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top)

private lemma circleRieszProj_eq_clm {p : ℝ} (hp : 1 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleRieszProj f = circleRieszProjCLM hp f := by
  rw [circleRieszProj_def]
  simp only [hp, ↓reduceDIte]
  rfl

@[simp, grind =]
theorem circleRieszProj_add_circleCoanalyticProj {p : ℝ}
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleRieszProj f + circleCoanalyticProj f = f :=
  add_sub_cancel _ _

@[simp]
theorem circleRieszProj_zero {p : ℝ} :
    circleRieszProj (0 : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) = 0 := by
  rw [circleRieszProj_def]
  split_ifs with hp
  · let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
    exact ContinuousLinearMap.map_zero _
  · rfl

@[simp]
theorem circleCoanalyticProj_zero {p : ℝ} :
    circleCoanalyticProj (0 : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) = 0 := by
  rw [circleCoanalyticProj_def, circleRieszProj_zero, sub_self]

/-- Additivity of `circleRieszProj` for `1 < p`. -/
theorem circleRieszProj_add {p : ℝ} (hp : 1 < p)
    (f g : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleRieszProj (f + g) = circleRieszProj f + circleRieszProj g := by
  simp only [circleRieszProj_eq_clm hp, map_add]

/-- Subtractivity of `circleRieszProj` for `1 < p`. -/
theorem circleRieszProj_sub {p : ℝ} (hp : 1 < p)
    (f g : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleRieszProj (f - g) = circleRieszProj f - circleRieszProj g := by
  simp only [circleRieszProj_eq_clm hp, map_sub]

/-- Negation invariance of `circleRieszProj` for `1 < p`. -/
theorem circleRieszProj_neg {p : ℝ} (hp : 1 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleRieszProj (-f) = -circleRieszProj f := by
  simp only [circleRieszProj_eq_clm hp, map_neg]

/-- Complex-homogeneity of `circleRieszProj` for `1 < p`. -/
theorem circleRieszProj_smul {p : ℝ} (hp : 1 < p) (c : ℂ)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleRieszProj (c • f) = c • circleRieszProj f := by
  simp only [circleRieszProj_eq_clm hp, map_smul]

/-- Additivity of `circleCoanalyticProj` for `1 < p`. -/
theorem circleCoanalyticProj_add {p : ℝ} (hp : 1 < p)
    (f g : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleCoanalyticProj (f + g) = circleCoanalyticProj f + circleCoanalyticProj g := by
  rw [circleCoanalyticProj_def, circleCoanalyticProj_def, circleCoanalyticProj_def,
    circleRieszProj_add hp]
  abel

/-- Subtractivity of `circleCoanalyticProj` for `1 < p`. -/
theorem circleCoanalyticProj_sub {p : ℝ} (hp : 1 < p)
    (f g : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleCoanalyticProj (f - g) = circleCoanalyticProj f - circleCoanalyticProj g := by
  rw [circleCoanalyticProj_def, circleCoanalyticProj_def, circleCoanalyticProj_def,
    circleRieszProj_sub hp]
  abel

/-- Negation invariance of `circleCoanalyticProj` for `1 < p`. -/
theorem circleCoanalyticProj_neg {p : ℝ} (hp : 1 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleCoanalyticProj (-f) = -circleCoanalyticProj f := by
  rw [circleCoanalyticProj_def, circleCoanalyticProj_def, circleRieszProj_neg hp]
  abel

/-- Complex-homogeneity of `circleCoanalyticProj` for `1 < p`. -/
theorem circleCoanalyticProj_smul {p : ℝ} (hp : 1 < p) (c : ℂ)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleCoanalyticProj (c • f) = c • circleCoanalyticProj f := by
  rw [circleCoanalyticProj_def, circleCoanalyticProj_def, circleRieszProj_smul hp, smul_sub]

/-- Bundled `ℂ`-linear map for `circleRieszProj` (`1 < p`). -/
def circleRieszProjLinearMap {p : ℝ} (hp : 1 < p) :
    Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)) →ₗ[ℂ]
      Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)) where
  toFun := circleRieszProj
  map_add' := circleRieszProj_add hp
  map_smul' := circleRieszProj_smul hp

/-- Definitional characterization of `circleRieszProjLinearMap`. -/
theorem circleRieszProjLinearMap_def {p : ℝ} (hp : 1 < p) :
    ⇑(circleRieszProjLinearMap (T := T) hp) = circleRieszProj := by rfl

@[simp, grind =]
theorem circleRieszProjLinearMap_apply {p : ℝ} (hp : 1 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleRieszProjLinearMap hp f = circleRieszProj f := by rfl

/-- Bundled `ℂ`-linear map for `circleCoanalyticProj` (`1 < p`). -/
def circleCoanalyticProjLinearMap {p : ℝ} (hp : 1 < p) :
    Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)) →ₗ[ℂ]
      Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)) where
  toFun := circleCoanalyticProj
  map_add' := circleCoanalyticProj_add hp
  map_smul' := circleCoanalyticProj_smul hp

/-- Definitional characterization of `circleCoanalyticProjLinearMap`. -/
theorem circleCoanalyticProjLinearMap_def {p : ℝ} (hp : 1 < p) :
    ⇑(circleCoanalyticProjLinearMap (T := T) hp) = circleCoanalyticProj := by rfl

@[simp, grind =]
theorem circleCoanalyticProjLinearMap_apply {p : ℝ} (hp : 1 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleCoanalyticProjLinearMap hp f = circleCoanalyticProj f := by rfl

/-- Exact Fourier coefficients of the analytic Riesz projection `circleRieszProj f` (`1 < p`). -/
theorem fourierCoeff_circleRieszProj {p : ℝ} (hp : 1 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (circleRieszProj f) k = if 0 ≤ k then fourierCoeff f k else 0 := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  rw [circleRieszProj_eq_clm hp]
  exact (Classical.choose_spec (carleson_hunt_exists_circleRieszProj_Lp (T := T)
    (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top)).2.2.2 f k

/-- Exact Fourier coefficients of the co-analytic projection `circleCoanalyticProj f` (`1 < p`). -/
theorem fourierCoeff_circleCoanalyticProj {p : ℝ} (hp : 1 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (circleCoanalyticProj f) k = if k < 0 then fourierCoeff f k else 0 := by
  rw [circleCoanalyticProj_def,
    fourierCoeff_lp_sub_apply (ENNReal.one_le_ofReal.mpr hp.le) f (circleRieszProj f) k,
    fourierCoeff_circleRieszProj hp f k]
  by_cases hk : k < 0
  · simp [hk, not_le.mpr hk]
  · simp [hk, not_lt.mp hk]

/-- For `1 < p`, `circleRieszProj f` belongs to the boundary Hardy subspace
`circleHardySubspace hp.le`. -/
theorem circleRieszProj_mem_circleHardySubspace {p : ℝ} (hp : 1 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleRieszProj f ∈ circleHardySubspace hp.le := by
  rw [mem_circleHardySubspace_iff]
  intro n hn
  rw [fourierCoeff_circleRieszProj hp f n]
  simp [not_le.mpr hn]

/-- For `1 < p`, `circleRieszProj f = f` if and only if `f` lies in `circleHardySubspace hp.le`. -/
theorem circleRieszProj_eq_self_iff {p : ℝ} (hp : 1 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleRieszProj f = f ↔ f ∈ circleHardySubspace hp.le := by
  refine ⟨fun h ↦ h ▸ circleRieszProj_mem_circleHardySubspace hp f, fun hf ↦ ?_⟩
  apply eq_of_forall_fourierCoeff_eq (ENNReal.one_le_ofReal.mpr hp.le) ENNReal.ofReal_ne_top
  intro k
  rw [fourierCoeff_circleRieszProj hp f k]
  split_ifs with hk
  · rfl
  · exact (hf k (not_le.mp hk)).symm

/-- Idempotence `P_+ (P_+ f) = P_+ f` of `circleRieszProj` for `1 < p`. -/
theorem circleRieszProj_idem {p : ℝ} (hp : 1 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleRieszProj (circleRieszProj f) = circleRieszProj f :=
  (circleRieszProj_eq_self_iff hp _).mpr (circleRieszProj_mem_circleHardySubspace hp f)

/-- Orthogonality `P_+ (P_- f) = 0` of `circleRieszProj` and `circleCoanalyticProj` (`1 < p`). -/
theorem circleRieszProj_circleCoanalyticProj {p : ℝ} (hp : 1 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleRieszProj (circleCoanalyticProj f) = 0 := by
  rw [circleCoanalyticProj_def, circleRieszProj_sub hp, circleRieszProj_idem hp, sub_self]

/-- Orthogonality `P_- (P_+ f) = 0` of `circleCoanalyticProj` and `circleRieszProj` (`1 < p`). -/
theorem circleCoanalyticProj_circleRieszProj {p : ℝ} (hp : 1 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleCoanalyticProj (circleRieszProj f) = 0 := by
  rw [circleCoanalyticProj_def, circleRieszProj_idem hp, sub_self]

/-- Idempotence `P_- (P_- f) = P_- f` of `circleCoanalyticProj` for `1 < p`. -/
theorem circleCoanalyticProj_idem {p : ℝ} (hp : 1 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    circleCoanalyticProj (circleCoanalyticProj f) = circleCoanalyticProj f := by
  rw [circleCoanalyticProj_def (circleCoanalyticProj f), circleRieszProj_circleCoanalyticProj hp,
    sub_zero]

/-- **M. Riesz `L^p` boundedness of `circleRieszProj`** (`1 < p < ∞`). -/
theorem exists_norm_circleRieszProj_le {p : ℝ} (hp : 1 < p) :
    ∃ C ≥ 0, ∀ f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)),
      ‖circleRieszProj f‖ ≤ C * ‖f‖ := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  refine ⟨‖circleRieszProjCLM (T := T) hp‖, norm_nonneg _, fun f ↦ ?_⟩
  rw [circleRieszProj_eq_clm hp]
  exact (circleRieszProjCLM hp).le_opNorm f

/-- **M. Riesz `L^p` boundedness of `circleCoanalyticProj`** (`1 < p < ∞`). -/
theorem exists_norm_circleCoanalyticProj_le {p : ℝ} (hp : 1 < p) :
    ∃ C ≥ 0, ∀ f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)),
      ‖circleCoanalyticProj f‖ ≤ C * ‖f‖ := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  obtain ⟨C, hC0, hC⟩ := exists_norm_circleRieszProj_le (T := T) hp
  refine ⟨1 + C, by linarith, fun f ↦ ?_⟩
  rw [circleCoanalyticProj_def, add_mul, one_mul]
  exact (norm_sub_le f (circleRieszProj f)).trans (add_le_add le_rfl (hC f))

/-- **`L^p` norm convergence of truncated Riesz partial sums `circleRieszProjSum N f` to
`circleRieszProj f`** (`1 < p < ∞`). -/
theorem tendsto_eLpNorm_circleRieszProjSum_sub {p : ℝ} (hp : 1 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    Tendsto (fun N ↦ eLpNorm (fun x ↦ circleRieszProjSum N f x - circleRieszProj f x)
      (ENNReal.ofReal p) haarAddCircle) atTop (𝓝 0) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  have htend : Tendsto (fun N ↦ circleRieszProjSumLp (ENNReal.ofReal p) N f)
      atTop (𝓝 (circleRieszProj f)) := by
    rw [circleRieszProj_eq_clm hp]
    exact (Classical.choose_spec (carleson_hunt_exists_circleRieszProj_Lp (T := T)
      (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top)).1 f
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at htend
  refine htend.congr fun N ↦ eLpNorm_congr_ae ?_
  filter_upwards [coeFn_circleRieszProjSumLp (ENNReal.ofReal p) N f] with x hx
  simp [hx]

/-- **`L^p` norm convergence of co-analytic Fourier partial sums
`circlePartialSum N f - circleRieszProjSum N f` to `circleCoanalyticProj f`** (`1 < p < ∞`). -/
theorem tendsto_eLpNorm_coanalyticPartialSum_sub {p : ℝ} (hp : 1 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    Tendsto (fun N ↦ eLpNorm
      (fun x ↦ (circlePartialSum N f x - circleRieszProjSum N f x) - circleCoanalyticProj f x)
      (ENNReal.ofReal p) haarAddCircle) atTop (𝓝 0) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  have hS := carleson_hunt_tendsto_eLpNorm_circlePartialSum (ENNReal.one_lt_ofReal.mpr hp)
    ENNReal.ofReal_ne_top (Lp.memLp f)
  have hR := tendsto_eLpNorm_circleRieszProjSum_sub hp f
  have hsum : Tendsto (fun N ↦
      eLpNorm (fun x ↦ circlePartialSum N f x - f x) (ENNReal.ofReal p) haarAddCircle +
      eLpNorm (fun x ↦ circleRieszProjSum N f x - circleRieszProj f x)
        (ENNReal.ofReal p) haarAddCircle) atTop (𝓝 0) := by
    simpa using hS.add hR
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun N ↦ ?_
  have hcongr :
      eLpNorm (fun x ↦ (circlePartialSum N f x - circleRieszProjSum N f x) -
        circleCoanalyticProj f x) (ENNReal.ofReal p) haarAddCircle =
      eLpNorm ((fun x ↦ circlePartialSum N f x - f x) -
        fun x ↦ circleRieszProjSum N f x - circleRieszProj f x)
        (ENNReal.ofReal p) haarAddCircle := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub f (circleRieszProj f)] with x hx
    rw [circleCoanalyticProj_def, hx, Pi.sub_apply, Pi.sub_apply]
    ring
  rw [hcongr]
  exact eLpNorm_sub_le hp1

end Projections

/-! ### 3. Combined `(p, s)` Projection Norm and Integral Identities -/

section PairNorm

variable {T : ℝ} [Fact (0 < T)]

/-- The combined `(p, s)` analytic/co-analytic projection norm
`‖(|P_+ f|^s + |P_- f|^s)^{1/s}‖_{L^p(AddCircle T)}` on `Lp ℂ (ENNReal.ofReal p) haarAddCircle`. -/
def rieszProjPairNorm (p s : ℝ)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) : ℝ :=
  (eLpNorm (fun x ↦ (‖circleRieszProj f x‖ ^ s + ‖circleCoanalyticProj f x‖ ^ s) ^ (1 / s))
    (ENNReal.ofReal p) (haarAddCircle (T := T))).toReal

/-- Definitional formula for `rieszProjPairNorm`. -/
theorem rieszProjPairNorm_def (p s : ℝ)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    rieszProjPairNorm p s f =
      (eLpNorm (fun x ↦ (‖circleRieszProj f x‖ ^ s + ‖circleCoanalyticProj f x‖ ^ s) ^ (1 / s))
        (ENNReal.ofReal p) (haarAddCircle (T := T))).toReal := by rfl

/-- Nonnegativity of `rieszProjPairNorm`. -/
theorem rieszProjPairNorm_nonneg (p s : ℝ)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    0 ≤ rieszProjPairNorm p s f :=
  ENNReal.toReal_nonneg

/-- For `1 < p` and `0 < s`, the pointwise combined projection amplitude
`x ↦ (‖P_+ f x‖^s + ‖P_- f x‖^s)^{1/s}` belongs to `MemLp · (ENNReal.ofReal p) haarAddCircle`. -/
theorem memLp_rieszProjPair {p s : ℝ} (hp : 1 < p) (hs : 0 < s)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    MemLp (fun x ↦ (‖circleRieszProj f x‖ ^ s + ‖circleCoanalyticProj f x‖ ^ s) ^ (1 / s))
      (ENNReal.ofReal p) (haarAddCircle (T := T)) := by
  have hu : MemLp (fun x ↦ ‖circleRieszProj f x‖) (ENNReal.ofReal p) haarAddCircle := by
    rw [circleRieszProj_eq_clm hp]
    exact (Lp.memLp _).norm
  have hv : MemLp (fun x ↦ ‖circleCoanalyticProj f x‖) (ENNReal.ofReal p) haarAddCircle :=
    (Lp.memLp (circleCoanalyticProj f)).norm
  have hdom :
      MemLp (fun x ↦ (2 : ℝ) ^ (1 / s) * (‖circleRieszProj f x‖ + ‖circleCoanalyticProj f x‖))
        (ENNReal.ofReal p) haarAddCircle :=
    (hu.add hv).const_mul ((2 : ℝ) ^ (1 / s))
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (‖circleRieszProj f x‖ ^ s + ‖circleCoanalyticProj f x‖ ^ s) ^ (1 / s))
      haarAddCircle :=
    (((hu.aestronglyMeasurable.aemeasurable.pow_const s).add
      (hv.aestronglyMeasurable.aemeasurable.pow_const s)).pow_const (1 / s)).aestronglyMeasurable
  refine MemLp.mono' hdom hmeas (Eventually.of_forall fun x ↦ ?_)
  have ha : 0 ≤ ‖circleRieszProj f x‖ := norm_nonneg _
  have hb : 0 ≤ ‖circleCoanalyticProj f x‖ := norm_nonneg _
  have hab : 0 ≤ ‖circleRieszProj f x‖ + ‖circleCoanalyticProj f x‖ := add_nonneg ha hb
  rw [Real.norm_of_nonneg (by positivity)]
  have hsum_le : ‖circleRieszProj f x‖ ^ s + ‖circleCoanalyticProj f x‖ ^ s ≤
      2 * (‖circleRieszProj f x‖ + ‖circleCoanalyticProj f x‖) ^ s := by
    have h1 : ‖circleRieszProj f x‖ ^ s ≤
        (‖circleRieszProj f x‖ + ‖circleCoanalyticProj f x‖) ^ s :=
      Real.rpow_le_rpow ha (le_add_of_nonneg_right hb) hs.le
    have h2 : ‖circleCoanalyticProj f x‖ ^ s ≤
        (‖circleRieszProj f x‖ + ‖circleCoanalyticProj f x‖) ^ s :=
      Real.rpow_le_rpow hb (le_add_of_nonneg_left ha) hs.le
    linarith
  calc
    (‖circleRieszProj f x‖ ^ s + ‖circleCoanalyticProj f x‖ ^ s) ^ (1 / s)
        ≤ (2 * (‖circleRieszProj f x‖ + ‖circleCoanalyticProj f x‖) ^ s) ^ (1 / s) :=
          Real.rpow_le_rpow (by positivity) hsum_le (by positivity)
    _ = (2 : ℝ) ^ (1 / s) *
          ((‖circleRieszProj f x‖ + ‖circleCoanalyticProj f x‖) ^ s) ^ (1 / s) :=
          Real.mul_rpow zero_le_two (by positivity)
    _ = (2 : ℝ) ^ (1 / s) * (‖circleRieszProj f x‖ + ‖circleCoanalyticProj f x‖) := by
          rw [← Real.rpow_mul hab, mul_one_div_cancel hs.ne', Real.rpow_one]

/-- Haar integrability of `x ↦ (‖P_+ f x‖^s + ‖P_- f x‖^s)^{p/s}` for `1 < p` and `0 < s`. -/
theorem integrable_rieszProjPair_rpow {p s : ℝ} (hp : 1 < p) (hs : 0 < s)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    Integrable (fun x ↦ (‖circleRieszProj f x‖ ^ s + ‖circleCoanalyticProj f x‖ ^ s) ^ (p / s))
      (haarAddCircle (T := T)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hint := (memLp_rieszProjPair hp hs f).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp_pos.le] at hint
  refine hint.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_mul (by positivity), one_div_mul_eq_div]

/-- Integral representation `(rieszProjPairNorm p s f)^p = ∫ (‖P_+ f‖^s + ‖P_- f‖^s)^{p/s}` for
`1 < p` and `0 < s`. -/
theorem rieszProjPairNorm_rpow_eq_integral {p s : ℝ} (hp : 1 < p) (hs : 0 < s)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    rieszProjPairNorm p s f ^ p =
      ∫ x, (‖circleRieszProj f x‖ ^ s + ‖circleCoanalyticProj f x‖ ^ s) ^ (p / s)
        ∂haarAddCircle := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hmem := memLp_rieszProjPair hp hs f
  rw [rieszProjPairNorm_def, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top hmem.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp_pos.le,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity),
    inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_mul (by positivity), one_div_mul_eq_div]

@[simp]
theorem rieszProjPairNorm_zero {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    rieszProjPairNorm p s (0 : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) = 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hps_pos : 0 < p / s := div_pos hp_pos hs
  have hrpow := rieszProjPairNorm_rpow_eq_integral (T := T) hp hs 0
  have hint0 :
      ∫ x, (‖circleRieszProj (0 : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) x‖ ^ s +
        ‖circleCoanalyticProj (0 : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) x‖ ^ s) ^
          (p / s) ∂haarAddCircle = 0 := by
    rw [circleRieszProj_zero, circleCoanalyticProj_zero]
    refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [Lp.coeFn_zero ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))] with x hx
    rw [hx, Pi.zero_apply, norm_zero, Real.zero_rpow hs.ne', add_zero, Real.zero_rpow hps_pos.ne']
  rw [hint0] at hrpow
  exact (Real.rpow_eq_zero (rieszProjPairNorm_nonneg p s 0) hp_pos.ne').mp hrpow

/-- Norm-homogeneity `rieszProjPairNorm p s (c • f) = ‖c‖ * rieszProjPairNorm p s f` for `1 < p`
and `0 < s`. -/
theorem rieszProjPairNorm_smul {p s : ℝ} (hp : 1 < p) (hs : 0 < s) (c : ℂ)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    rieszProjPairNorm p s (c • f) = ‖c‖ * rieszProjPairNorm p s f := by
  rw [rieszProjPairNorm_def, rieszProjPairNorm_def, circleRieszProj_smul hp,
    circleCoanalyticProj_smul hp]
  have hcongr :
      eLpNorm (fun x ↦ (‖(c • circleRieszProj f) x‖ ^ s +
        ‖(c • circleCoanalyticProj f) x‖ ^ s) ^ (1 / s)) (ENNReal.ofReal p) haarAddCircle =
      eLpNorm (‖c‖ •
        fun x ↦ (‖circleRieszProj f x‖ ^ s + ‖circleCoanalyticProj f x‖ ^ s) ^ (1 / s))
        (ENNReal.ofReal p) haarAddCircle := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c (circleRieszProj f),
      Lp.coeFn_smul c (circleCoanalyticProj f)] with x hR hC
    rw [hR, hC, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      norm_mul, norm_mul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _),
      Real.mul_rpow (norm_nonneg c) (norm_nonneg _), ← mul_add,
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (norm_nonneg c), mul_one_div_cancel hs.ne', Real.rpow_one]
  rw [hcongr, toReal_eLpNorm, toReal_eLpNorm, lpNorm_const_smul,
    Real.nnNorm_of_nonneg (norm_nonneg c), NNReal.coe_mk]

/-- On the boundary Hardy subspace `circleHardySubspace hp.le`, `rieszProjPairNorm p s f` agrees
with `‖f‖` (`1 < p`, `0 < s`). -/
theorem rieszProjPairNorm_eq_norm_of_mem_circleHardySubspace {p s : ℝ} (hp : 1 < p) (hs : 0 < s)
    {f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))} (hf : f ∈ circleHardySubspace hp.le) :
    rieszProjPairNorm p s f = ‖f‖ := by
  have hP : circleRieszProj f = f := (circleRieszProj_eq_self_iff hp f).mpr hf
  have hQ : circleCoanalyticProj f = 0 := by rw [circleCoanalyticProj_def, hP, sub_self]
  rw [rieszProjPairNorm_def, hP, hQ, Lp.norm_def]
  congr 1
  refine (eLpNorm_congr_ae ?_).trans (eLpNorm_norm f (Lp.aestronglyMeasurable f))
  filter_upwards [Lp.coeFn_zero ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))] with x h0
  rw [h0, Pi.zero_apply, norm_zero, Real.zero_rpow hs.ne', add_zero,
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hs.ne', Real.rpow_one]

/-- Integral representation `‖f‖^p = ∫ ‖f x‖^p ∂haarAddCircle` on
`Lp ℂ (ENNReal.ofReal p) haarAddCircle` for `0 < p`. -/
theorem norm_Lp_rpow_eq_integral {p : ℝ} (hp : 0 < p)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    ‖f‖ ^ p = ∫ x, ‖f x‖ ^ p ∂haarAddCircle := by
  rw [Lp.norm_def, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable f),
    ENNReal.toReal_ofReal hp.le,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

end PairNorm

/-! ### 4. Best Reverse Riesz Constant `B_{p,s}` and Sharpness for `0 < s ≤ 1` -/

section BestConstDefs

/-- The set of nonnegative admissible constants `B ≥ 0` satisfying the reverse Riesz inequality
`‖f‖ ≤ B * rieszProjPairNorm p s f` for all `f ∈ Lp ℂ (ENNReal.ofReal p) haarAddCircle`. -/
def reverseRieszConstSet (T p s : ℝ) [Fact (0 < T)] : Set ℝ :=
  {B : ℝ | 0 ≤ B ∧ ∀ f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)),
    ‖f‖ ≤ B * rieszProjPairNorm p s f}

/-- Definitional characterization of `reverseRieszConstSet`. -/
theorem reverseRieszConstSet_def (T p s : ℝ) [Fact (0 < T)] :
    reverseRieszConstSet T p s =
      {B : ℝ | 0 ≤ B ∧ ∀ f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)),
        ‖f‖ ≤ B * rieszProjPairNorm p s f} := by rfl

@[simp, grind =]
theorem mem_reverseRieszConstSet_iff {T p s B : ℝ} [Fact (0 < T)] :
    B ∈ reverseRieszConstSet T p s ↔
      0 ≤ B ∧ ∀ f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)),
        ‖f‖ ≤ B * rieszProjPairNorm p s f := Iff.rfl

/-- The **best reverse Riesz constant** `B_{p,s} = sInf (reverseRieszConstSet T p s)` on
`AddCircle T`. -/
def bestReverseRieszConst (T p s : ℝ) [Fact (0 < T)] : ℝ :=
  sInf (reverseRieszConstSet T p s)

/-- Definitional characterization of `bestReverseRieszConst`. -/
theorem bestReverseRieszConst_def (T p s : ℝ) [Fact (0 < T)] :
    bestReverseRieszConst T p s = sInf (reverseRieszConstSet T p s) := by rfl

end BestConstDefs

section BestConstTheory

variable {T : ℝ} [Fact (0 < T)]

/-- Lower boundedness of `reverseRieszConstSet` by `0`. -/
theorem bddBelow_reverseRieszConstSet {p s : ℝ} :
    BddBelow (reverseRieszConstSet T p s) :=
  ⟨0, fun _ hB ↦ hB.1⟩

/-- Unconditional nonnegativity `0 ≤ bestReverseRieszConst T p s`. -/
theorem bestReverseRieszConst_nonneg {p s : ℝ} :
    0 ≤ bestReverseRieszConst T p s :=
  Real.sInf_nonneg fun _ hB ↦ hB.1

private lemma norm_le_mul_rieszProjPairNorm_of_bound {p s C : ℝ} (hp : 1 < p) (hs : 0 < s)
    (hC : 0 ≤ C) (hbound : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b ≤ C * (a ^ s + b ^ s) ^ (1 / s))
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    ‖f‖ ≤ C * rieszProjPairNorm p s f := by
  have hmem := memLp_rieszProjPair hp hs f
  have hae : ⇑f =ᵐ[haarAddCircle] ⇑(circleRieszProj f) + ⇑(circleCoanalyticProj f) := by
    conv_lhs => rw [← circleRieszProj_add_circleCoanalyticProj f]
    exact Lp.coeFn_add (circleRieszProj f) (circleCoanalyticProj f)
  rw [Lp.norm_def, eLpNorm_congr_ae hae, toReal_eLpNorm, rieszProjPairNorm_def, toReal_eLpNorm]
  refine (lpNorm_mono_real (hmem.const_smul C) fun x ↦ ?_).trans_eq ?_
  · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (norm_add_le _ _).trans (hbound _ _ (norm_nonneg _) (norm_nonneg _))
  · rw [lpNorm_const_smul, Real.nnNorm_of_nonneg hC, NNReal.coe_mk]

/-- **Reverse Riesz inequality for `0 < s ≤ 1` and `1 < p < ∞`**:
`‖f‖ ≤ rieszProjPairNorm p s f` for every `f ∈ Lp ℂ (ENNReal.ofReal p) haarAddCircle`. -/
theorem norm_le_rieszProjPairNorm_of_mem_Ioc {p s : ℝ} (hp : 1 < p)
    (hs : s ∈ Set.Ioc (0 : ℝ) 1)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    ‖f‖ ≤ rieszProjPairNorm p s f := by
  simpa only [one_mul] using norm_le_mul_rieszProjPairNorm_of_bound hp hs.1 zero_le_one
    (fun a b ha hb ↦ by
      have h := Real.rpow_add_rpow_le ha hb hs.1 hs.2
      simpa only [one_mul, div_one, Real.rpow_one] using h) f

/-- Explicit universal upper bound `max 1 (2 ^ (1 - 1 / s)) ∈ reverseRieszConstSet T p s` for
`1 < p` and `0 < s`. -/
theorem max_one_two_rpow_mem_reverseRieszConstSet {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    max 1 ((2 : ℝ) ^ (1 - 1 / s)) ∈ reverseRieszConstSet T p s := by
  refine ⟨le_trans zero_le_one (le_max_left _ _), fun f ↦ ?_⟩
  refine norm_le_mul_rieszProjPairNorm_of_bound hp hs (le_trans zero_le_one (le_max_left _ _))
    (fun a b ha hb ↦ ?_) f
  rcases le_or_gt s 1 with hs1 | hs1
  · have h := Real.rpow_add_rpow_le ha hb hs hs1
    rw [div_one, Real.rpow_one, Real.rpow_one, Real.rpow_one] at h
    exact h.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · lift a to ℝ≥0 using ha
    lift b to ℝ≥0 using hb
    have hnn : ((a + b : ℝ) ^ s) ≤ (2 : ℝ) ^ (s - 1) * ((a : ℝ) ^ s + (b : ℝ) ^ s) := by
      exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hs1.le
    have hrpow := Real.rpow_le_rpow (by positivity) hnn (one_div_nonneg.mpr hs.le)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hs.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
      show (s - 1) * (1 / s) = 1 - 1 / s by field_simp [hs.ne']] at hrpow
    exact hrpow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Nonemptiness of `reverseRieszConstSet` for `1 < p` and `0 < s`. -/
theorem reverseRieszConstSet_nonempty {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    (reverseRieszConstSet T p s).Nonempty :=
  ⟨max 1 ((2 : ℝ) ^ (1 - 1 / s)), max_one_two_rpow_mem_reverseRieszConstSet hp hs⟩

/-- Attainment of the infimum: `bestReverseRieszConst T p s ∈ reverseRieszConstSet T p s` for
`1 < p` and `0 < s`. -/
theorem bestReverseRieszConst_mem {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    bestReverseRieszConst T p s ∈ reverseRieszConstSet T p s := by
  refine ⟨bestReverseRieszConst_nonneg, fun f ↦ ?_⟩
  set R := rieszProjPairNorm p s f
  have hR0 : 0 ≤ R := rieszProjPairNorm_nonneg p s f
  rcases eq_or_lt_of_le hR0 with hReq | hRpos
  · obtain ⟨B₀, -, hB₀⟩ := reverseRieszConstSet_nonempty (T := T) hp hs
    have hf0 : ‖f‖ ≤ B₀ * R := hB₀ f
    rw [← hReq, mul_zero] at hf0 ⊢
    exact hf0
  · rw [bestReverseRieszConst_def, ← div_le_iff₀ hRpos]
    exact le_csInf (reverseRieszConstSet_nonempty hp hs) fun B hB ↦ (div_le_iff₀ hRpos).mpr (hB.2 f)

/-- Fundamental sharp reverse Riesz inequality with constant `bestReverseRieszConst T p s`
(`1 < p`, `0 < s`). -/
theorem norm_le_bestReverseRieszConst_mul {p s : ℝ} (hp : 1 < p) (hs : 0 < s)
    (f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))) :
    ‖f‖ ≤ bestReverseRieszConst T p s * rieszProjPairNorm p s f :=
  (bestReverseRieszConst_mem hp hs).2 f

/-- Universal property of `bestReverseRieszConst`: for `1 < p`, `0 < s`, and `0 ≤ B`,
`bestReverseRieszConst T p s ≤ B` iff `‖f‖ ≤ B * rieszProjPairNorm p s f` for all `f`. -/
theorem bestReverseRieszConst_le_iff {p s : ℝ} (hp : 1 < p) (hs : 0 < s) {B : ℝ} (hB : 0 ≤ B) :
    bestReverseRieszConst T p s ≤ B ↔
      ∀ f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)),
        ‖f‖ ≤ B * rieszProjPairNorm p s f := by
  refine ⟨fun hle f ↦ (norm_le_bestReverseRieszConst_mul hp hs f).trans
    (mul_le_mul_of_nonneg_right hle (rieszProjPairNorm_nonneg p s f)),
    fun hf ↦ csInf_le bddBelow_reverseRieszConstSet ⟨hB, hf⟩⟩

/-- Lower-bound witness criterion: if `rieszProjPairNorm p s f ≠ 0`, then
`‖f‖ / rieszProjPairNorm p s f ≤ bestReverseRieszConst T p s` (`1 < p`, `0 < s`). -/
theorem div_le_bestReverseRieszConst {p s : ℝ} (hp : 1 < p) (hs : 0 < s)
    {f : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T))}
    (hf : rieszProjPairNorm p s f ≠ 0) :
    ‖f‖ / rieszProjPairNorm p s f ≤ bestReverseRieszConst T p s := by
  have hpos : 0 < rieszProjPairNorm p s f :=
    lt_of_le_of_ne (rieszProjPairNorm_nonneg p s f) hf.symm
  exact (div_le_iff₀ hpos).mpr (norm_le_bestReverseRieszConst_mul hp hs f)

/-- Universal lower bound `1 ≤ bestReverseRieszConst T p s` for all `1 < p` and `0 < s`, witnessed
by the constant Fourier mode `e_0 ∈ H^p(AddCircle T)`. -/
theorem one_le_bestReverseRieszConst {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    1 ≤ bestReverseRieszConst T p s := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  let e₀ : Lp ℂ (ENNReal.ofReal p) (haarAddCircle (T := T)) := fourierLp (ENNReal.ofReal p) 0
  have he₀_mem : e₀ ∈ circleHardySubspace hp.le := by
    rw [mem_circleHardySubspace_iff]
    intro n hn
    rw [congr_fun (fourierCoeff_congr_ae (coeFn_fourierLp (ENNReal.ofReal p) 0)) n,
      fourierCoeff_fourier, Pi.single_eq_of_ne hn.ne]
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [Lp.norm_def, eLpNorm_congr_ae (coeFn_fourierLp (ENNReal.ofReal p) 0),
      show (fourier (T := T) 0 : AddCircle T → ℂ) = fun _ ↦ (1 : ℂ) by ext; simp,
      eLpNorm_const _ (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne'
        (IsProbabilityMeasure.ne_zero _),
      measure_univ, ENNReal.one_rpow, mul_one, eNorm_one, ENNReal.toReal_one]
  have he₀_pair : rieszProjPairNorm p s e₀ = 1 := by
    rw [rieszProjPairNorm_eq_norm_of_mem_circleHardySubspace hp hs he₀_mem, he₀_norm]
  have hle := norm_le_bestReverseRieszConst_mul hp hs e₀
  rwa [he₀_norm, he₀_pair, mul_one] at hle

/-- **Sharp evaluation `bestReverseRieszConst T p s = 1`** for `1 < p < ∞` and `s ∈ (0, 1]`. -/
theorem bestReverseRieszConst_eq_one {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Ioc (0 : ℝ) 1) :
    bestReverseRieszConst T p s = 1 := by
  refine le_antisymm ?_ (one_le_bestReverseRieszConst hp hs.1)
  rw [bestReverseRieszConst_le_iff hp hs.1 zero_le_one]
  intro f
  simpa only [one_mul] using norm_le_rieszProjPairNorm_of_mem_Ioc hp hs f

end BestConstTheory

end Papers.arxiv_2408_02453
