module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonhard Grosse, Sara Saeidian, Parastoo
   Sadeghi, Tobias J. Oechtering, Mikael Skoglund, "Quantifying Privacy via Information
   Density", arXiv:2402.12967 (v1), https://arxiv.org/abs/2402.12967v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2402_12967.PrivacyMetrics

/-!
# Information Density Bounds and Privacy Metric Relations

This module formalizes the asymmetric information-density bounds, implied privacy-metric
relationships, binary uniform equivalence, and non-uniform finite witnesses from Grosse,
Saeidian, Sadeghi, Oechtering, and Skoglund, *"Quantifying Privacy via Information Density"*
(`arXiv:2402.12967v1`):

1. **Asymmetric information-density bounds**: an upper bound $\max_x i(x; y) \le \varepsilon_u$ in
   the high-privacy regime implies $-\varepsilon_l(\varepsilon_u) \le \min_x i(x; y)$
   (`minInfoDensity_ge_neg_epsL_of_maxInfoDensity_le_of_exp_lt`,
   `minInfoDensity_ge_neg_epsL_of_maxInfoDensity_le`), and conversely any lower bound
   $-\varepsilon_l \le \min_x i(x; y)$ with $\varepsilon_l \ge 0$ implies
   $\max_x i(x; y) \le \varepsilon_u(\varepsilon_l)$
   (`maxInfoDensity_le_epsU_of_minInfoDensity_ge`).
2. **Privacy metric implications from PML**: in the high-privacy regime
   $\varepsilon < \log(1 / (1 - p_{\min}))$, $\varepsilon$-PML implies
   $(\varepsilon_l(\varepsilon), \varepsilon)$-ALIP (`isALIP_of_isPML`),
   $\varepsilon_l(\varepsilon)$-LIP (`isLIP_of_isPML`), and
   $(\varepsilon_l(\varepsilon) + \varepsilon)$-LDP (`isLDP_of_isPML`), together with an
   extended-real boundary version `minInfoDensity_ge_neg_epsLExt_of_isPML` valid up to
   $\varepsilon \le \log(1 / (1 - p_{\min}))$.
3. **Binary uniform equivalence and non-uniform witness**: full four-way equivalence
   `binaryUniform_privacy_tfae` on `Fin 2`, binary randomized response `binaryRandomizedResponse`,
   a boundary separation witness at $\varepsilon = \ln 2$, and a non-uniform `Fin 3` instantiation
   attaining the high-privacy ALIP bound.

## Main declarations

- `Papers.arxiv_2402_12967.minInfoDensity_ge_neg_epsL_of_maxInfoDensity_le_of_exp_lt`,
  `Papers.arxiv_2402_12967.minInfoDensity_ge_neg_epsL_of_maxInfoDensity_le`: lower bound on
  minimum information density from an upper bound on maximum information density.
- `Papers.arxiv_2402_12967.maxInfoDensity_le_epsU_of_minInfoDensity_ge`: upper bound on maximum
  information density from a lower bound on minimum information density.
- `Papers.arxiv_2402_12967.isALIP_of_isPML`,
  `Papers.arxiv_2402_12967.minInfoDensity_ge_neg_epsLExt_of_isPML`,
  `Papers.arxiv_2402_12967.isLIP_of_isPML`, `Papers.arxiv_2402_12967.isLDP_of_isPML`: ALIP,
  extended-real, LIP, and LDP guarantees implied by $\varepsilon$-PML.
- `Papers.arxiv_2402_12967.binaryUniformPrior`,
  `Papers.arxiv_2402_12967.binaryUniform_privacy_tfae`,
  `Papers.arxiv_2402_12967.binaryRandomizedResponse`,
  `Papers.arxiv_2402_12967.fin3NonuniformPrior`: binary uniform four-way equivalence and
  non-uniform `Fin 3` witness.

## Source correspondence

From `sections/bounds.tex` and
`sections/newrelations.tex` (`arXiv:2402.12967v1`):

- `sections/bounds.tex`, `prop:liftasym`:
  `minInfoDensity_ge_neg_epsL_of_maxInfoDensity_le_of_exp_lt`,
  `minInfoDensity_ge_neg_epsL_of_maxInfoDensity_le`.
- `sections/bounds.tex`, `prop:liftasym2`: `maxInfoDensity_le_epsU_of_minInfoDensity_ge`.
- `sections/newrelations.tex`, `corr:PML->ALIP`: `isALIP_of_isPML_of_exp_lt`, `isALIP_of_isPML`,
  and extended-real boundary version `minInfoDensity_ge_neg_epsLExt_of_isPML`.
- `sections/newrelations.tex`, `corr:PML->LIP`: `isLIP_of_isPML_of_exp_lt`, `isLIP_of_isPML`.
- `sections/newrelations.tex`, `corr:PML->LDP`: `isLDP_of_isPML_of_exp_lt`, `isLDP_of_isPML`.
- `sections/newrelations.tex`, `ex:binaryuniform`: `binaryUniformPrior`,
  `binaryUniform_privacy_tfae`, `binaryRandomizedResponse`, and non-uniform `Fin 3` witness.

## Formalization notes

- In `sections/newrelations.tex` (`arXiv:2402.12967v1`), Corollary 1
  (`corr:PML->ALIP`) states that $\epsilon$-PML implies $(\epsilon_l(\epsilon), \epsilon)$-ALIP
  for all $\epsilon \leq \log \frac{1}{1 - p_{\min}}$, whereas at the boundary
  $\epsilon = \log \frac{1}{1 - p_{\min}}$ the denominator $1 - e^\epsilon(1 - p_{\min})$ vanishes
  and $\epsilon_l(\epsilon) = +\infty$ (as noted in the remark immediately following Corollary 1 in
  the source text, and illustrated by the identity channel under a uniform binary prior at
  $\epsilon = \ln 2$, which satisfies $\ln 2$-PML while failing $(\epsilon_l, \ln 2)$-ALIP for
  every finite $\epsilon_l \in \mathbb{R}$). Accordingly, `isALIP_of_isPML` requires the strict
  inequality $\epsilon < \log \frac{1}{1 - p_{\min}}$ for finite $\epsilon_l \in \mathbb{R}$, while
  `minInfoDensity_ge_neg_epsLExt_of_isPML` formalizes the full closed range
  $\epsilon \leq \log \frac{1}{1 - p_{\min}}$ using extended-real `epsLExt`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open ProbabilityTheory InformationTheory

namespace Papers.arxiv_2402_12967

section InformationDensityBounds

variable {X Y : Type*}

private lemma minInfoDensity_ge_neg_epsL_aux [Fintype X] [Nonempty X]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {y : Y} {ε_u : ℝ}
    (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    (hPY : ∀ x y, 0 ≤ P_YgX x y) (hy : 0 < marginalY P_X P_YgX y)
    (hden : Real.exp ε_u * (1 - pMin P_X) < 1)
    (hmax : maxInfoDensity P_X P_YgX y ≤ (ε_u : EReal)) :
    -(epsL (pMin P_X) ε_u : EReal) ≤ minInfoDensity P_X P_YgX y := by
  classical
  have hε0 : 0 ≤ ε_u :=
    EReal.coe_le_coe_iff.mp ((maxInfoDensity_nonneg hPX hPY hy).trans hmax)
  have hexp1 : 1 ≤ Real.exp ε_u := Real.one_le_exp hε0
  have hp_pos : 0 < pMin P_X := pMin_pos_of_forall_pos hsupp
  have harg_pos := epsL_arg_pos hp_pos hden
  have hpost_upp : ∀ x : X, posterior P_X P_YgX y x ≤ Real.exp ε_u * P_X x := fun x ↦
    (infoDensity_le_coe_iff (hsupp x) (hPY x y) hy).mp
      ((maxInfoDensity_le_iff P_X P_YgX y (ε_u : EReal)).mp hmax x)
  rw [le_minInfoDensity_iff]
  intro x
  have hx_pos : 0 < P_X x := hsupp x
  have hpost_sum :
      posterior P_X P_YgX y x + ∑ x' ∈ Finset.univ.erase x, posterior P_X P_YgX y x' = 1 :=
    (Finset.add_sum_erase Finset.univ (posterior P_X P_YgX y) (Finset.mem_univ x)).trans
      (isProbDist_posterior hPX.nonneg hPY hy).sum_eq_one
  have hprior_sum : P_X x + ∑ x' ∈ Finset.univ.erase x, P_X x' = 1 :=
    (Finset.add_sum_erase Finset.univ P_X (Finset.mem_univ x)).trans hPX.sum_eq_one
  have herase_le :
      ∑ x' ∈ Finset.univ.erase x, posterior P_X P_YgX y x' ≤ Real.exp ε_u * (1 - P_X x) := by
    calc ∑ x' ∈ Finset.univ.erase x, posterior P_X P_YgX y x'
        ≤ ∑ x' ∈ Finset.univ.erase x, Real.exp ε_u * P_X x' :=
          Finset.sum_le_sum fun x' _ ↦ hpost_upp x'
      _ = Real.exp ε_u * ∑ x' ∈ Finset.univ.erase x, P_X x' :=
          (Finset.mul_sum (Finset.univ.erase x) P_X (Real.exp ε_u)).symm
      _ = Real.exp ε_u * (1 - P_X x) := by rw [eq_sub_of_add_eq' hprior_sum]
  have hpost_low : 1 - Real.exp ε_u * (1 - P_X x) ≤ posterior P_X P_YgX y x := by linarith
  have hinv_le : (P_X x)⁻¹ ≤ (pMin P_X)⁻¹ := inv_anti₀ hp_pos (pMin_le P_X x)
  have hdiv_le : (Real.exp ε_u - 1) / P_X x ≤ (Real.exp ε_u - 1) / pMin P_X := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_le (sub_nonneg.mpr hexp1)
  have hid_x :
      (1 - Real.exp ε_u * (1 - P_X x)) / P_X x =
        Real.exp ε_u - (Real.exp ε_u - 1) / P_X x := by
    field_simp [hx_pos.ne']
    ring
  have hid_min :
      (1 - Real.exp ε_u * (1 - pMin P_X)) / pMin P_X =
        Real.exp ε_u - (Real.exp ε_u - 1) / pMin P_X := by
    field_simp [hp_pos.ne']
    ring
  have hratio_post :
      (1 - Real.exp ε_u * (1 - pMin P_X)) / pMin P_X ≤ posterior P_X P_YgX y x / P_X x := by
    calc (1 - Real.exp ε_u * (1 - pMin P_X)) / pMin P_X
        ≤ (1 - Real.exp ε_u * (1 - P_X x)) / P_X x := by
          rw [hid_x, hid_min]
          linarith
      _ ≤ posterior P_X P_YgX y x / P_X x := div_le_div_of_nonneg_right hpost_low hx_pos.le
  have hexp_neg :
      Real.exp (-epsL (pMin P_X) ε_u) = (1 - Real.exp ε_u * (1 - pMin P_X)) / pMin P_X := by
    rw [epsL_def, Real.exp_neg, Real.exp_log harg_pos, inv_div]
  rw [← EReal.coe_neg, coe_le_infoDensity_iff hx_pos (hPY x y) hy]
  exact (le_div_iff₀ hx_pos).mp (hexp_neg ▸ hratio_post)

/-- Lower bound on minimum information density from an upper bound on maximum information density
under $e^{\varepsilon_u}(1 - p_{\min}(P_X)) < 1$ on any finite nonempty alphabet $X$. -/
theorem minInfoDensity_ge_neg_epsL_of_maxInfoDensity_le_of_exp_lt
    [Fintype X] [Nonempty X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {y : Y} {ε_u : ℝ}
    (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    (hPY : IsDiscreteMarkovKernel P_YgX) (hy : 0 < marginalY P_X P_YgX y)
    (hden : Real.exp ε_u * (1 - pMin P_X) < 1)
    (hmax : maxInfoDensity P_X P_YgX y ≤ (ε_u : EReal)) :
    -(epsL (pMin P_X) ε_u : EReal) ≤ minInfoDensity P_X P_YgX y :=
  minInfoDensity_ge_neg_epsL_aux hPX hsupp hPY.nonneg hy hden hmax

/-- Lower bound on minimum information density from an upper bound on maximum information density
in the high-privacy regime $\varepsilon_u < \log(1 / (1 - p_{\min}(P_X)))$ on a finite nontrivial
alphabet $X$. -/
theorem minInfoDensity_ge_neg_epsL_of_maxInfoDensity_le
    [Fintype X] [Nontrivial X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {y : Y} {ε_u : ℝ}
    (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    (hPY : IsDiscreteMarkovKernel P_YgX) (hy : 0 < marginalY P_X P_YgX y)
    (hε : ε_u < Real.log (1 / (1 - pMin P_X)))
    (hmax : maxInfoDensity P_X P_YgX y ≤ (ε_u : EReal)) :
    -(epsL (pMin P_X) ε_u : EReal) ≤ minInfoDensity P_X P_YgX y :=
  minInfoDensity_ge_neg_epsL_of_maxInfoDensity_le_of_exp_lt hPX hsupp hPY hy
    ((exp_mul_one_sub_lt_one_iff (sub_pos.mp (one_sub_pMin_pos hPX))).mpr hε) hmax

/-- Upper bound on maximum information density from a lower bound on minimum information density
for any $\varepsilon_l \ge 0$ on a finite nonempty alphabet $X$. -/
theorem maxInfoDensity_le_epsU_of_minInfoDensity_ge
    [Fintype X] [Nonempty X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {y : Y} {ε_l : ℝ}
    (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    (hPY : IsDiscreteMarkovKernel P_YgX) (hy : 0 < marginalY P_X P_YgX y)
    (hε : 0 ≤ ε_l)
    (hmin : -(ε_l : EReal) ≤ minInfoDensity P_X P_YgX y) :
    maxInfoDensity P_X P_YgX y ≤ (epsU (pMin P_X) ε_l : EReal) := by
  classical
  have hexp1 : Real.exp (-ε_l) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hε)
  have hp_pos : 0 < pMin P_X := pMin_pos_of_forall_pos hsupp
  obtain ⟨x₀, hx₀⟩ := exists_eq_pMin P_X
  have harg_pos := epsU_arg_pos hp_pos (hx₀ ▸ hPX.le_one x₀) hε
  have hpost_low : ∀ x : X, Real.exp (-ε_l) * P_X x ≤ posterior P_X P_YgX y x := fun x ↦ by
    have hcoe : ((-ε_l : ℝ) : EReal) ≤ infoDensity P_X P_YgX x y :=
      EReal.coe_neg ε_l ▸ (le_minInfoDensity_iff P_X P_YgX y (-(ε_l : EReal))).mp hmin x
    exact (coe_le_infoDensity_iff (hsupp x) (hPY.nonneg x y) hy).mp hcoe
  rw [maxInfoDensity_le_iff]
  intro x
  have hx_pos : 0 < P_X x := hsupp x
  have hpost_sum :
      posterior P_X P_YgX y x + ∑ x' ∈ Finset.univ.erase x, posterior P_X P_YgX y x' = 1 :=
    (Finset.add_sum_erase Finset.univ (posterior P_X P_YgX y) (Finset.mem_univ x)).trans
      (isProbDist_posterior hPX.nonneg hPY.nonneg hy).sum_eq_one
  have hprior_sum : P_X x + ∑ x' ∈ Finset.univ.erase x, P_X x' = 1 :=
    (Finset.add_sum_erase Finset.univ P_X (Finset.mem_univ x)).trans hPX.sum_eq_one
  have herase_ge :
      Real.exp (-ε_l) * (1 - P_X x) ≤ ∑ x' ∈ Finset.univ.erase x, posterior P_X P_YgX y x' := by
    calc Real.exp (-ε_l) * (1 - P_X x)
        = Real.exp (-ε_l) * ∑ x' ∈ Finset.univ.erase x, P_X x' := by
          rw [eq_sub_of_add_eq' hprior_sum]
      _ = ∑ x' ∈ Finset.univ.erase x, Real.exp (-ε_l) * P_X x' :=
          Finset.mul_sum (Finset.univ.erase x) P_X (Real.exp (-ε_l))
      _ ≤ ∑ x' ∈ Finset.univ.erase x, posterior P_X P_YgX y x' :=
          Finset.sum_le_sum fun x' _ ↦ hpost_low x'
  have hpost_upp : posterior P_X P_YgX y x ≤ 1 - Real.exp (-ε_l) * (1 - P_X x) := by linarith
  have hinv_le : (P_X x)⁻¹ ≤ (pMin P_X)⁻¹ := inv_anti₀ hp_pos (pMin_le P_X x)
  have hdiv_le : (1 - Real.exp (-ε_l)) / P_X x ≤ (1 - Real.exp (-ε_l)) / pMin P_X := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_le (sub_nonneg.mpr hexp1)
  have hid_x :
      (1 - Real.exp (-ε_l) * (1 - P_X x)) / P_X x =
        (1 - Real.exp (-ε_l)) / P_X x + Real.exp (-ε_l) := by
    field_simp [hx_pos.ne']
    ring
  have hid_min :
      (1 - Real.exp (-ε_l) * (1 - pMin P_X)) / pMin P_X =
        (1 - Real.exp (-ε_l)) / pMin P_X + Real.exp (-ε_l) := by
    field_simp [hp_pos.ne']
    ring
  have hratio_post :
      posterior P_X P_YgX y x / P_X x ≤ (1 - Real.exp (-ε_l) * (1 - pMin P_X)) / pMin P_X := by
    calc posterior P_X P_YgX y x / P_X x
        ≤ (1 - Real.exp (-ε_l) * (1 - P_X x)) / P_X x :=
          div_le_div_of_nonneg_right hpost_upp hx_pos.le
      _ ≤ (1 - Real.exp (-ε_l) * (1 - pMin P_X)) / pMin P_X := by
          rw [hid_x, hid_min]
          linarith
  have hexp_eq :
      Real.exp (epsU (pMin P_X) ε_l) = (1 - Real.exp (-ε_l) * (1 - pMin P_X)) / pMin P_X := by
    rw [epsU_def, Real.exp_log harg_pos]
  exact (infoDensity_le_coe_iff hx_pos (hPY.nonneg x y) hy).mpr
    ((div_le_iff₀ hx_pos).mp (hexp_eq ▸ hratio_post))

end InformationDensityBounds

section PrivacyMetricRelations

variable {X Y : Type*}

/-- Under full prior support and $e^\varepsilon(1 - p_{\min}(P_X)) < 1$, $\varepsilon$-PML
implies $(\varepsilon_l(p_{\min}(P_X), \varepsilon), \varepsilon)$-ALIP on any finite nonempty
alphabet $X$. -/
theorem isALIP_of_isPML_of_exp_lt
    [Fintype X] [Nonempty X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {ε : ℝ}
    (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    (hPY : IsDiscreteMarkovKernel P_YgX)
    (hden : Real.exp ε * (1 - pMin P_X) < 1)
    (hPML : IsPML P_X P_YgX hPX ε) :
    IsALIP P_X P_YgX (epsL (pMin P_X) ε) ε := by
  rw [isALIP_iff]
  intro y hy
  have hmax : maxInfoDensity P_X P_YgX y ≤ (ε : EReal) :=
    (isALIP_upper_iff_isPML hPX hsupp ε).mpr hPML y hy
  exact ⟨minInfoDensity_ge_neg_epsL_of_maxInfoDensity_le_of_exp_lt hPX hsupp hPY hy hden hmax, hmax⟩

/-- Under full prior support on a finite nontrivial alphabet $X$, $\varepsilon$-PML with
$\varepsilon < \log(1 / (1 - p_{\min}(P_X)))$ implies
$(\varepsilon_l(p_{\min}(P_X), \varepsilon), \varepsilon)$-ALIP. -/
theorem isALIP_of_isPML
    [Fintype X] [Nontrivial X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {ε : ℝ}
    (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    (hPY : IsDiscreteMarkovKernel P_YgX)
    (hε : ε < Real.log (1 / (1 - pMin P_X)))
    (hPML : IsPML P_X P_YgX hPX ε) :
    IsALIP P_X P_YgX (epsL (pMin P_X) ε) ε := by
  have hp1 : pMin P_X < 1 := sub_pos.mp (one_sub_pMin_pos hPX)
  exact isALIP_of_isPML_of_exp_lt hPX hsupp hPY ((exp_mul_one_sub_lt_one_iff hp1).mpr hε) hPML

/-- Extended-real boundary version of the PML-to-ALIP lower bound: for
$\varepsilon \le \log(1 / (1 - p_{\min}(P_X)))$, $\varepsilon$-PML implies
$-\mathrm{epsLExt}(p_{\min}(P_X), \varepsilon) \le \min_x i(x; y)$ for all $y$ with
$P_Y(y) > 0$. -/
theorem minInfoDensity_ge_neg_epsLExt_of_isPML
    [Fintype X] [Nontrivial X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {ε : ℝ}
    (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    (hPY : IsDiscreteMarkovKernel P_YgX)
    (hε : ε ≤ Real.log (1 / (1 - pMin P_X)))
    (hPML : IsPML P_X P_YgX hPX ε) :
    ∀ y : Y, 0 < marginalY P_X P_YgX y →
      -epsLExt (pMin P_X) ε ≤ minInfoDensity P_X P_YgX y := by
  intro y hy
  have hp0 : 0 < pMin P_X := pMin_pos_of_forall_pos hsupp
  have hp1 : pMin P_X < 1 := sub_pos.mp (one_sub_pMin_pos hPX)
  rcases lt_or_eq_of_le hε with hlt | rfl
  · have hden : Real.exp ε * (1 - pMin P_X) < 1 :=
      (exp_mul_one_sub_lt_one_iff hp1).mpr hlt
    rw [epsLExt_eq_coe hp0 hden]
    exact (isALIP_iff.mp (isALIP_of_isPML_of_exp_lt hPX hsupp hPY hden hPML) y hy).1
  · rw [epsLExt_eq_top_of_eq_log hp0 hp1 rfl]
    simp

/-- Under full prior support and $e^\varepsilon(1 - p_{\min}(P_X)) < 1$, $\varepsilon$-PML
implies $\varepsilon_l(p_{\min}(P_X), \varepsilon)$-LIP on any finite nonempty alphabet $X$. -/
theorem isLIP_of_isPML_of_exp_lt
    [Fintype X] [Nonempty X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {ε : ℝ}
    (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    (hPY : IsDiscreteMarkovKernel P_YgX)
    (hden : Real.exp ε * (1 - pMin P_X) < 1)
    (hPML : IsPML P_X P_YgX hPX ε) :
    IsLIP P_X P_YgX (epsL (pMin P_X) ε) := by
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    have huniv : (Finset.univ : Finset X) = {x₀} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ x₀, fun x _ ↦ Subsingleton.elim x x₀⟩
    have hx₀_eq : P_X x₀ = 1 := by
      have hsum := hPX.sum_eq_one
      rwa [huniv, Finset.sum_singleton] at hsum
    have hpmin_eq : pMin P_X = 1 := by
      apply le_antisymm ((pMin_le P_X x₀).trans_eq hx₀_eq)
      rw [le_pMin_iff]
      intro x
      rw [Subsingleton.elim x x₀, hx₀_eq]
    have hepsL0 : epsL (pMin P_X) ε = 0 := by
      rw [epsL_def, hpmin_eq]
      simp
    rw [hepsL0, isLIP_iff]
    intro y hy x
    obtain rfl : x₀ = x := Subsingleton.elim x₀ x
    have hmarg : marginalY P_X P_YgX y = P_YgX x₀ y := by
      rw [marginalY_apply, huniv, Finset.sum_singleton, hx₀_eq, one_mul]
    have hpost : posterior P_X P_YgX y x₀ = 1 := by
      rw [posterior_apply, hx₀_eq, one_mul, hmarg]
      exact div_self (hmarg ▸ hy.ne')
    have hid : infoDensity P_X P_YgX x₀ y = 0 := by
      rw [infoDensity_def, hpost, hx₀_eq, ENNReal.ofReal_one, div_one, ENNReal.log_one]
    simp [hid]
  · have hALIP := isALIP_of_isPML_of_exp_lt hPX hsupp hPY hden hPML
    have hle : ε ≤ epsL (pMin P_X) ε :=
      epsL_le_self (pMin_pos_of_forall_pos hsupp) (pMin_le_half hPX) (IsPML.nonneg hPY hPML) hden
    exact (max_eq_left hle) ▸ hALIP.isLIP_max

/-- Under full prior support on a finite nontrivial alphabet $X$, $\varepsilon$-PML with
$\varepsilon < \log(1 / (1 - p_{\min}(P_X)))$ implies
$\varepsilon_l(p_{\min}(P_X), \varepsilon)$-LIP. -/
theorem isLIP_of_isPML
    [Fintype X] [Nontrivial X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {ε : ℝ}
    (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    (hPY : IsDiscreteMarkovKernel P_YgX)
    (hε : ε < Real.log (1 / (1 - pMin P_X)))
    (hPML : IsPML P_X P_YgX hPX ε) :
    IsLIP P_X P_YgX (epsL (pMin P_X) ε) :=
  isLIP_of_isPML_of_exp_lt hPX hsupp hPY
    ((exp_mul_one_sub_lt_one_iff (sub_pos.mp (one_sub_pMin_pos hPX))).mpr hε) hPML

/-- Under full prior support and $e^\varepsilon(1 - p_{\min}(P_X)) < 1$, $\varepsilon$-PML
implies $(\varepsilon_l(p_{\min}(P_X), \varepsilon) + \varepsilon)$-LDP on any finite nonempty
alphabet $X$. -/
theorem isLDP_of_isPML_of_exp_lt
    [Fintype X] [Nonempty X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {ε : ℝ}
    (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    (hPY : IsDiscreteMarkovKernel P_YgX)
    (hden : Real.exp ε * (1 - pMin P_X) < 1)
    (hPML : IsPML P_X P_YgX hPX ε) :
    IsLDP P_YgX (epsL (pMin P_X) ε + ε) :=
  (isALIP_of_isPML_of_exp_lt hPX hsupp hPY hden hPML).isLDP hsupp hPY.nonneg

/-- Under full prior support on a finite nontrivial alphabet $X$, $\varepsilon$-PML with
$\varepsilon < \log(1 / (1 - p_{\min}(P_X)))$ implies
$(\varepsilon_l(p_{\min}(P_X), \varepsilon) + \varepsilon)$-LDP. -/
theorem isLDP_of_isPML
    [Fintype X] [Nontrivial X] [Fintype Y]
    {P_X : X → ℝ} {P_YgX : X → Y → ℝ} {ε : ℝ}
    (hPX : IsProbDist P_X) (hsupp : ∀ x : X, 0 < P_X x)
    (hPY : IsDiscreteMarkovKernel P_YgX)
    (hε : ε < Real.log (1 / (1 - pMin P_X)))
    (hPML : IsPML P_X P_YgX hPX ε) :
    IsLDP P_YgX (epsL (pMin P_X) ε + ε) :=
  (isALIP_of_isPML hPX hsupp hPY hε hPML).isLDP hsupp hPY.nonneg

end PrivacyMetricRelations

section BinaryUniformAndNonuniformWitness

/-- Uniform binary prior $P_X(x) = 1 / 2$ on `Fin 2`. -/
def binaryUniformPrior : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Definitional unfolding of `binaryUniformPrior`. -/
lemma binaryUniformPrior_def : binaryUniformPrior = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := rfl

/-- Pointwise evaluation of `binaryUniformPrior`. -/
@[simp, grind =]
lemma binaryUniformPrior_apply (x : Fin 2) : binaryUniformPrior x = 1 / 2 := rfl

/-- `binaryUniformPrior` is a probability distribution on `Fin 2`. -/
lemma isProbDist_binaryUniformPrior : IsProbDist binaryUniformPrior := by
  rw [isProbDist_iff, Fin.sum_univ_two]
  refine ⟨fun _ ↦ by norm_num, by norm_num⟩

/-- `binaryUniformPrior` has strictly positive mass on every element of `Fin 2`. -/
lemma binaryUniformPrior_pos (x : Fin 2) : 0 < binaryUniformPrior x := by
  rw [binaryUniformPrior_apply]
  norm_num

/-- Minimum prior mass of `binaryUniformPrior` is $1 / 2$. -/
@[simp]
lemma pMin_binaryUniformPrior : pMin binaryUniformPrior = 1 / 2 := by
  apply le_antisymm
  · exact (pMin_le binaryUniformPrior 0).trans_eq (binaryUniformPrior_apply 0)
  · rw [le_pMin_iff]
    intro x
    rw [binaryUniformPrior_apply]

/-- Four-way privacy equivalence for uniform binary priors: for $0 \le \varepsilon < \ln 2$ and
any discrete Markov kernel $P_{Y|X} : \mathrm{Fin}\,2 \to Y \to \mathbb{R}$,
$\varepsilon$-PML, $\varepsilon_l(1/2, \varepsilon)$-LIP,
$(\varepsilon_l(1/2, \varepsilon), \varepsilon)$-ALIP, and
$(\varepsilon_l(1/2, \varepsilon) + \varepsilon)$-LDP are equivalent. -/
theorem binaryUniform_privacy_tfae {Y : Type*} [Fintype Y]
    (P_YgX : Fin 2 → Y → ℝ) (hPY : IsDiscreteMarkovKernel P_YgX)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε < Real.log 2) :
    List.TFAE
      [IsPML binaryUniformPrior P_YgX isProbDist_binaryUniformPrior ε,
       IsLIP binaryUniformPrior P_YgX (epsL (1 / 2) ε),
       IsALIP binaryUniformPrior P_YgX (epsL (1 / 2) ε) ε,
       IsLDP P_YgX (epsL (1 / 2) ε + ε)] := by
  have hlog : Real.log (1 / (1 - pMin binaryUniformPrior)) = Real.log 2 := by
    rw [pMin_binaryUniformPrior]
    norm_num
  have hε_lt : ε < Real.log (1 / (1 - pMin binaryUniformPrior)) := hlog ▸ hε2
  have hexp_lt : Real.exp ε < 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mp hε2
  have hden : Real.exp ε * (1 - (1 / 2 : ℝ)) < 1 := by linarith
  have hεl_nonneg : 0 ≤ epsL (1 / 2) ε :=
    epsL_nonneg hε0 (by norm_num) (by norm_num) hden
  have hPML_to_ALIP :
      IsPML binaryUniformPrior P_YgX isProbDist_binaryUniformPrior ε →
        IsALIP binaryUniformPrior P_YgX (epsL (1 / 2) ε) ε := fun hPML ↦ by
    simpa [pMin_binaryUniformPrior] using
      isALIP_of_isPML isProbDist_binaryUniformPrior binaryUniformPrior_pos hPY hε_lt hPML
  have hALIP_to_LIP :
      IsALIP binaryUniformPrior P_YgX (epsL (1 / 2) ε) ε →
        IsLIP binaryUniformPrior P_YgX (epsL (1 / 2) ε) := fun hALIP ↦ by
    have hle : ε ≤ epsL (1 / 2) ε := epsL_le_self (by norm_num) le_rfl hε0 hden
    exact (max_eq_left hle) ▸ hALIP.isLIP_max
  have hLIP_to_PML :
      IsLIP binaryUniformPrior P_YgX (epsL (1 / 2) ε) →
        IsPML binaryUniformPrior P_YgX isProbDist_binaryUniformPrior ε := by
    intro hLIP
    rw [← isALIP_upper_iff_isPML isProbDist_binaryUniformPrior binaryUniformPrior_pos]
    intro y hy
    have hmin : -(epsL (1 / 2) ε : EReal) ≤ minInfoDensity binaryUniformPrior P_YgX y :=
      (le_minInfoDensity_iff binaryUniformPrior P_YgX y _).mpr fun x ↦
        ((isLIP_iff.mp hLIP) y hy x).1
    have hupp := maxInfoDensity_le_epsU_of_minInfoDensity_ge isProbDist_binaryUniformPrior
      binaryUniformPrior_pos hPY hy hεl_nonneg hmin
    rwa [pMin_binaryUniformPrior, epsU_epsL_eq hε2] at hupp
  have hALIP_to_LDP :
      IsALIP binaryUniformPrior P_YgX (epsL (1 / 2) ε) ε →
        IsLDP P_YgX (epsL (1 / 2) ε + ε) := fun hALIP ↦
    hALIP.isLDP binaryUniformPrior_pos hPY.nonneg
  have hLDP_to_PML :
      IsLDP P_YgX (epsL (1 / 2) ε + ε) →
        IsPML binaryUniformPrior P_YgX isProbDist_binaryUniformPrior ε := by
    intro hLDP
    rw [isPML_iff_mul hPY.nonneg]
    intro y hy x
    let x' : Fin 2 := 1 - x
    have hsum2 : ∀ f : Fin 2 → ℝ, ∑ z : Fin 2, f z = f x + f x' := fun f ↦ by
      fin_cases x
      · simp [x', Fin.sum_univ_two]
      · simp [x', Fin.sum_univ_two, add_comm]
    have hmarg :
        marginalY binaryUniformPrior P_YgX y = (1 / 2 : ℝ) * (P_YgX x y + P_YgX x' y) := by
      rw [marginalY_apply, hsum2]
      simp [binaryUniformPrior_apply, mul_add]
    have hsum_pos : 0 < P_YgX x y + P_YgX x' y := by
      rw [hmarg] at hy
      linarith
    have hpost :
        posterior binaryUniformPrior P_YgX y x = P_YgX x y / (P_YgX x y + P_YgX x' y) := by
      rw [posterior_apply, hmarg, binaryUniformPrior_apply]
      field_simp
    have hpt : P_YgX x y ≤ Real.exp (epsL (1 / 2) ε + ε) * P_YgX x' y :=
      (isLDP_iff_pointwise P_YgX _).mp hLDP x x' y
    have hden2 : 0 < 2 - Real.exp ε := by linarith
    have harg_epsL := epsL_arg_pos (by norm_num) hden
    have hexp_sum : Real.exp (epsL (1 / 2) ε + ε) = Real.exp ε / (2 - Real.exp ε) := by
      have hne : 1 - Real.exp ε * (1 - (1 / 2 : ℝ)) ≠ 0 := by linarith
      rw [Real.exp_add, epsL_def, Real.exp_log harg_epsL, div_mul_eq_mul_div,
        div_eq_div_iff hne hden2.ne']
      ring
    have hcross : 2 * P_YgX x y ≤ Real.exp ε * (P_YgX x y + P_YgX x' y) := by
      rw [hexp_sum, div_mul_eq_mul_div, le_div_iff₀ hden2] at hpt
      linarith
    rw [hpost, binaryUniformPrior_apply, div_le_iff₀ hsum_pos]
    linarith
  refine List.tfae_of_forall
    (b := IsPML binaryUniformPrior P_YgX isProbDist_binaryUniformPrior ε) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro P (rfl | rfl | rfl | rfl)
  · exact Iff.rfl
  · exact ⟨hLIP_to_PML, fun h ↦ hALIP_to_LIP (hPML_to_ALIP h)⟩
  · exact ⟨fun h ↦ hLIP_to_PML (hALIP_to_LIP h), hPML_to_ALIP⟩
  · exact ⟨hLDP_to_PML, fun h ↦ hALIP_to_LDP (hPML_to_ALIP h)⟩

/-- Binary randomized response mechanism on `Fin 2` with privacy parameter $\varepsilon$. -/
def binaryRandomizedResponse (ε : ℝ) (x y : Fin 2) : ℝ :=
  if x = y then Real.exp ε / (Real.exp ε + 1) else 1 / (Real.exp ε + 1)

/-- Definitional unfolding of `binaryRandomizedResponse`. -/
lemma binaryRandomizedResponse_def (ε : ℝ) :
    binaryRandomizedResponse ε =
      fun x y : Fin 2 ↦ if x = y then Real.exp ε / (Real.exp ε + 1) else 1 / (Real.exp ε + 1) :=
  rfl

/-- Pointwise evaluation of `binaryRandomizedResponse`. -/
@[simp, grind =]
lemma binaryRandomizedResponse_apply (ε : ℝ) (x y : Fin 2) :
    binaryRandomizedResponse ε x y =
      if x = y then Real.exp ε / (Real.exp ε + 1) else 1 / (Real.exp ε + 1) := rfl

/-- `binaryRandomizedResponse ε` is a discrete Markov kernel on `Fin 2` for every
$\varepsilon \in \mathbb{R}$. -/
lemma isDiscreteMarkovKernel_binaryRandomizedResponse (ε : ℝ) :
    IsDiscreteMarkovKernel (binaryRandomizedResponse ε) := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  have hpos : 0 < Real.exp ε + 1 := by positivity
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [binaryRandomizedResponse_apply]
    split_ifs
    · positivity
    · positivity
  · fin_cases x
    · simp [binaryRandomizedResponse_apply, Fin.sum_univ_two]
      field_simp [hpos.ne']
    · simp [binaryRandomizedResponse_apply, Fin.sum_univ_two]
      field_simp [hpos.ne']
      rw [add_comm]

/-- `binaryRandomizedResponse ε` satisfies $\varepsilon$-LDP for every $\varepsilon \ge 0$. -/
lemma isLDP_binaryRandomizedResponse {ε : ℝ} (hε : 0 ≤ ε) :
    IsLDP (binaryRandomizedResponse ε) ε := by
  rw [isLDP_iff_pointwise]
  have hexp1 : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hpos : 0 < Real.exp ε + 1 := by positivity
  intro x x' y
  rw [binaryRandomizedResponse_apply, binaryRandomizedResponse_apply]
  split_ifs
  · exact le_mul_of_one_le_left (by positivity) hexp1
  · rw [mul_one_div]
  · rw [← mul_div_assoc, div_le_div_iff_of_pos_right hpos]
    nlinarith
  · exact le_mul_of_one_le_left (by positivity) hexp1

/-- Boundary separation witness on `Fin 2`: under `binaryUniformPrior`, `idKernel` satisfies
$\ln 2$-PML (at $\varepsilon = \log(1 / (1 - p_{\min}))$), yet fails $(\varepsilon_l, \ln 2)$-ALIP
for every finite $\varepsilon_l \in \mathbb{R}$. -/
lemma isPML_binaryUniformPrior_idKernel_log_two :
    IsPML binaryUniformPrior (idKernel : Fin 2 → Fin 2 → ℝ)
      isProbDist_binaryUniformPrior (Real.log 2) := by
  rw [isPML_iff_mul (isDiscreteMarkovKernel_idKernel (Y := Fin 2)).nonneg]
  intro y _ x
  rw [Real.exp_log (by norm_num)]
  fin_cases y
  · fin_cases x
    · simp [posterior_apply, marginalY_apply, idKernel_apply, Fin.sum_univ_two]
    · simp [posterior_apply, marginalY_apply, idKernel_apply, Fin.sum_univ_two]
  · fin_cases x
    · simp [posterior_apply, marginalY_apply, idKernel_apply, Fin.sum_univ_two]
    · simp [posterior_apply, marginalY_apply, idKernel_apply, Fin.sum_univ_two]

/-- Negative boundary witness on `Fin 2`: under `binaryUniformPrior`, `idKernel` fails
$(\varepsilon_l, \ln 2)$-ALIP for every finite $\varepsilon_l \in \mathbb{R}$. -/
lemma not_isALIP_binaryUniformPrior_idKernel (ε_l : ℝ) :
    ¬ IsALIP binaryUniformPrior (idKernel : Fin 2 → Fin 2 → ℝ) ε_l (Real.log 2) := by
  intro hALIP
  have hy : 0 < marginalY binaryUniformPrior (idKernel : Fin 2 → Fin 2 → ℝ) 0 := by
    simp [marginalY_apply, idKernel_apply, Fin.sum_univ_two]
  have hbot : infoDensity binaryUniformPrior (idKernel : Fin 2 → Fin 2 → ℝ) 1 0 = ⊥ :=
    infoDensity_eq_bot_of_zero _ _ 1 0 (idKernel_of_ne (by decide))
  have hle := (le_minInfoDensity_iff binaryUniformPrior
    (idKernel : Fin 2 → Fin 2 → ℝ) 0 _).mp (hALIP 0 hy).1 1
  rw [hbot] at hle
  simp at hle

/-- Non-uniform `Fin 3` prior $P_X = (1/6, 1/3, 1/2)$ with $p_{\min}(P_X) = 1 / 6$. -/
def fin3NonuniformPrior : Fin 3 → ℝ :=
  fun i ↦ if i = 0 then 1 / 6 else if i = 1 then 1 / 3 else 1 / 2

/-- `fin3NonuniformPrior` is a probability distribution on `Fin 3`. -/
lemma isProbDist_fin3NonuniformPrior : IsProbDist fin3NonuniformPrior := by
  rw [isProbDist_iff, Fin.sum_univ_three]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · simp [fin3NonuniformPrior]
    · simp [fin3NonuniformPrior]
    · simp [fin3NonuniformPrior]
  · simp [fin3NonuniformPrior]
    norm_num

/-- `fin3NonuniformPrior` has strictly positive mass on every element of `Fin 3`. -/
lemma fin3NonuniformPrior_pos (i : Fin 3) : 0 < fin3NonuniformPrior i := by
  fin_cases i
  · simp [fin3NonuniformPrior]
  · simp [fin3NonuniformPrior]
  · simp [fin3NonuniformPrior]

/-- Minimum prior mass of `fin3NonuniformPrior` is $1 / 6$. -/
lemma pMin_fin3NonuniformPrior : pMin fin3NonuniformPrior = 1 / 6 := by
  apply le_antisymm
  · exact (pMin_le fin3NonuniformPrior 0).trans_eq (by simp [fin3NonuniformPrior])
  · rw [le_pMin_iff]
    intro i
    fin_cases i
    · dsimp [fin3NonuniformPrior]
      norm_num
    · dsimp [fin3NonuniformPrior]
      norm_num
    · dsimp [fin3NonuniformPrior]
      norm_num

end BinaryUniformAndNonuniformWitness

end Papers.arxiv_2402_12967
