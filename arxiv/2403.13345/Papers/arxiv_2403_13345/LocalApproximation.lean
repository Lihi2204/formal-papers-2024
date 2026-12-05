module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil M. Athanasakos, Nicholas
   Kalouptsidis, Hariprasad Manjunath, "Local Approximation of Secrecy Capacity",
   arXiv:2403.13345 (v1), https://arxiv.org/abs/2403.13345v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13345.DivergenceMatrix
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Local KL Taylor Asymptotics and Mutual Information Linearization

Positivity radii, perturbed PMFs, second-order KL Taylor expansions in additive and spherical
coordinates, and local mutual-information linearizations across discrete wiretap channels for
`arXiv:2403.13345v1` (*Local Approximation of Secrecy Capacity*).

## Main declarations

- `positivityRadius`, `perturbedPMF`, `perturbedPMF_mem_epsilonRegion`,
  `channelOutputPMF_perturbedPMF_eq`.
- `pmfKLDiv_eq_neg_sum_log_one_add`, `pmfKLDiv_perturbed_isLittleO`,
  `pmfKLDiv_perturbed_left_isLittleO`, `pmfKLDiv_perturbed_symm_isLittleO`,
  `pmfKLDiv_perturbed_spherical_isLittleO`, `pmfKLDiv_additivePerturbation_isLittleO`.
- `pearsonChiSq_channelOutputPMF_le`, `lemma1_localApprox_wiretap`, `sphericalPerturbedChannel`,
  `channelMutualInfoNat_sphericalPerturbedChannel_isLittleO`,
  `channelMutualInfoNat_channelComp_sphericalPerturbedChannel_isLittleO`.

## Source correspondence

In `manath_LIC.tex` (`arXiv:2403.13345v1`, Section II & Appendix A):
- , : `positivityRadius`, `perturbedPMF`,
  `isStrictlyPositivePMF_perturbedPMF`, `channelOutputPMF_perturbedPMF_eq`.
- , , ,
  : `pmfKLDiv_eq_neg_sum_log_one_add`, `pmfKLDiv_perturbed_isLittleO`,
  `pmfKLDiv_perturbed_left_isLittleO`, `pmfKLDiv_perturbed_symm_isLittleO`,
  `pmfKLDiv_perturbed_spherical_isLittleO`.
- , , , ,
  , , , ,
  , : `lemma1_localApprox_wiretap`,
  `toReal_channelOutputPMF_perturbedPMF`, `sphericalPerturbedChannel`,
  `channelMutualInfoNat_sphericalPerturbedChannel_isLittleO`,
  `channelMutualInfoNat_channelComp_sphericalPerturbedChannel_isLittleO`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section
open scoped BigOperators Matrix Topology
open Asymptotics Filter InformationTheory
namespace Papers.arxiv_2403_13345

section PerturbedPMF
variable {U X : Type*}

/-- Positivity radius of `J : X → ℝ` around `pX : PMF X`: `min_{J(x) < 0} pX(x)/(-J(x))`. -/
def positivityRadius [Fintype X] (pX : PMF X) (J : X → ℝ) : ℝ :=
  if h : (Finset.univ.filter fun x : X ↦ J x < 0).Nonempty then
    (Finset.univ.filter fun x : X ↦ J x < 0).inf' h (fun x ↦ (pX x).toReal / (-J x)) else 1
/-- Definitional unfolding of `positivityRadius`. -/
lemma positivityRadius_def [Fintype X] (pX : PMF X) (J : X → ℝ) : positivityRadius pX J =
    if h : (Finset.univ.filter fun x : X ↦ J x < 0).Nonempty then
      (Finset.univ.filter fun x : X ↦ J x < 0).inf' h (fun x ↦ (pX x).toReal / (-J x))
    else 1 := by rfl
/-- `positivityRadius pX J` is strictly positive whenever `IsStrictlyPositivePMF pX`. -/
theorem positivityRadius_pos [Fintype X] {pX : PMF X} (hpX : IsStrictlyPositivePMF pX)
    (J : X → ℝ) : 0 < positivityRadius pX J := by
  rw [positivityRadius_def]; split_ifs with h
  · exact (Finset.lt_inf'_iff _).mpr fun x hx ↦
      div_pos (hpX.toReal_pos x) (neg_pos.mpr (Finset.mem_filter.mp hx).2)
  · norm_num
private lemma positivityRadius_le_div_neg [Fintype X] (pX : PMF X) {J : X → ℝ} {x : X}
    (hx : J x < 0) : positivityRadius pX J ≤ (pX x).toReal / (-J x) := by
  have hm : x ∈ Finset.univ.filter (fun y : X ↦ J y < 0) := by simp [hx]
  rw [positivityRadius_def, dite_eq_left ⟨x, hm⟩]; exact Finset.inf'_le _ hm
/-- `(pX x).toReal + ε * J x > 0` when `0 ≤ ε < positivityRadius pX J`. -/
theorem add_mul_pos_of_lt_positivityRadius [Fintype X] {pX : PMF X} (hpX : IsStrictlyPositivePMF pX)
    {J : X → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < positivityRadius pX J) (x : X) :
    0 < (pX x).toReal + ε * J x := by
  rcases lt_or_ge (J x) 0 with hx | hx
  · linarith [(lt_div_iff₀ (neg_pos.mpr hx)).mp (hε.trans_le (positivityRadius_le_div_neg pX hx))]
  · exact add_pos_of_pos_of_nonneg (hpX.toReal_pos x) (mul_nonneg hε0 hx)
/-- `(pX x).toReal + ε * J x ≥ 0` when `0 ≤ ε ≤ positivityRadius pX J`. -/
theorem add_mul_nonneg_of_le_positivityRadius [Fintype X] {pX : PMF X}
    (hpX : IsStrictlyPositivePMF pX) {J : X → ℝ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ positivityRadius pX J) (x : X) : 0 ≤ (pX x).toReal + ε * J x := by
  rcases lt_or_ge (J x) 0 with hx | hx
  · linarith [(le_div_iff₀ (neg_pos.mpr hx)).mp (hε.trans (positivityRadius_le_div_neg pX hx))]
  · exact add_nonneg (hpX.toReal_pos x).le (mul_nonneg hε0 hx)
/-- Existence of a uniform positivity radius `r > 0` for a finite family `J : U → X → ℝ`. -/
theorem exists_pos_forall_add_mul_pos [Finite U] [Finite X] {pX : PMF X}
    (hpX : IsStrictlyPositivePMF pX) (J : U → X → ℝ) :
    ∃ r > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) r, ∀ (u : U) (x : X), 0 < (pX x).toReal + ε * J u x := by
  have _ : Fintype U := Fintype.ofFinite U; have _ : Fintype X := Fintype.ofFinite X
  by_cases hU : (Finset.univ : Finset U).Nonempty
  · exact ⟨Finset.univ.inf' hU (fun u ↦ positivityRadius pX (J u)),
      (Finset.lt_inf'_iff _).mpr (fun u _ ↦ positivityRadius_pos hpX (J u)), fun ε hε u x ↦
      add_mul_pos_of_lt_positivityRadius hpX hε.1.le
        (hε.2.trans_le (Finset.inf'_le _ (Finset.mem_univ u))) x⟩
  · exact ⟨1, zero_lt_one, fun _ _ u _ ↦ False.elim (hU ⟨u, Finset.mem_univ u⟩)⟩
/-- Perturbed PMF $Q_X^{(\varepsilon)} = P_X + \varepsilon J$ for zero-sum `J`, nonnegative. -/
def perturbedPMF [Fintype X] (pX : PMF X) (J : X → ℝ) (ε : ℝ) (hsum : ∑ x : X, J x = 0)
    (hnn : ∀ x : X, 0 ≤ (pX x).toReal + ε * J x) : PMF X :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal ((pX x).toReal + ε * J x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnn x), Finset.sum_add_distrib,
      pX.sum_toReal_eq_one, ← Finset.mul_sum, hsum, mul_zero, add_zero, ENNReal.ofReal_one])
/-- Definitional unfolding of `perturbedPMF`. -/
lemma perturbedPMF_def [Fintype X] (pX : PMF X) (J : X → ℝ) (ε : ℝ) (hsum : ∑ x : X, J x = 0)
    (hnn : ∀ x : X, 0 ≤ (pX x).toReal + ε * J x) : perturbedPMF pX J ε hsum hnn =
    PMF.ofFintype (fun x ↦ ENNReal.ofReal ((pX x).toReal + ε * J x)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnn x), Finset.sum_add_distrib,
        pX.sum_toReal_eq_one, ← Finset.mul_sum, hsum, mul_zero, add_zero, ENNReal.ofReal_one]) := by
  rfl
/-- Real-valued pointwise mass evaluation of `perturbedPMF`. -/
@[simp, grind =] theorem toReal_perturbedPMF_apply [Fintype X] (pX : PMF X) (J : X → ℝ) (ε : ℝ)
    (hsum : ∑ x : X, J x = 0) (hnn : ∀ x : X, 0 ≤ (pX x).toReal + ε * J x) (x : X) :
    (perturbedPMF pX J ε hsum hnn x).toReal = (pX x).toReal + ε * J x := by
  rw [perturbedPMF_def, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hnn x)]
/-- `perturbedPMF` is strictly positive when every perturbed coordinate is strictly positive. -/
theorem isStrictlyPositivePMF_perturbedPMF [Fintype X] {pX : PMF X} {J : X → ℝ} {ε : ℝ}
    {hsum : ∑ x : X, J x = 0} {hnn : ∀ x : X, 0 ≤ (pX x).toReal + ε * J x}
    (hpos : ∀ x : X, 0 < (pX x).toReal + ε * J x) :
    IsStrictlyPositivePMF (perturbedPMF pX J ε hsum hnn) :=
  isStrictlyPositivePMF_iff_toReal_pos.mpr fun x ↦ by simpa [toReal_perturbedPMF_apply] using hpos x
/-- Pearson $\chi^2$-divergence of `perturbedPMF pX J ε` from `pX`. -/
theorem pearsonChiSq_perturbedPMF [Fintype X] {pX : PMF X} (J : X → ℝ) (ε : ℝ)
    (hsum : ∑ x : X, J x = 0) (hnn : ∀ x : X, 0 ≤ (pX x).toReal + ε * J x) :
    pearsonChiSq (perturbedPMF pX J ε hsum hnn) pX = ε ^ 2 * weightedPerturbationNormSq pX J := by
  rw [pearsonChiSq_def, weightedPerturbationNormSq_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [toReal_perturbedPMF_apply, add_sub_cancel_left]; ring
/-- Spherical coordinate form of `pearsonChiSq_perturbedPMF`. -/
theorem pearsonChiSq_perturbedPMF_eq_norm_sq [Fintype X] {pX : PMF X}
    (hpX : IsStrictlyPositivePMF pX) (J : X → ℝ) (ε : ℝ) (hsum : ∑ x : X, J x = 0)
    (hnn : ∀ x : X, 0 ≤ (pX x).toReal + ε * J x) :
    pearsonChiSq (perturbedPMF pX J ε hsum hnn) pX = ε ^ 2 * ‖sphericalPerturbation pX J‖ ^ 2 := by
  rw [pearsonChiSq_perturbedPMF, norm_sq_sphericalPerturbation hpX]
/-- `perturbedPMF pX J ε` lies in `epsilonRegion pX ε` when `‖sphericalPerturbation pX J‖ ≤ 1`. -/
theorem perturbedPMF_mem_epsilonRegion [Fintype X] {pX : PMF X} (hpX : IsStrictlyPositivePMF pX)
    {J : X → ℝ} {ε : ℝ} (hsum : ∑ x : X, J x = 0) (hnn : ∀ x : X, 0 ≤ (pX x).toReal + ε * J x)
    (hnorm : ‖sphericalPerturbation pX J‖ ≤ 1) :
    perturbedPMF pX J ε hsum hnn ∈ epsilonRegion pX ε := by
  rw [mem_epsilonRegion_iff, pearsonChiSq_perturbedPMF_eq_norm_sq hpX, mul_comm (ε ^ 2)]
  exact mul_le_of_le_one_left (sq_nonneg ε)
    (by nlinarith [norm_nonneg (sphericalPerturbation pX J)])
/-- `perturbedPMF` with `additivePerturbation pX L` lies in `epsilonRegion pX ε` when `‖L‖ ≤ 1`. -/
theorem perturbedPMF_additivePerturbation_mem_epsilonRegion [Fintype X] {pX : PMF X}
    (hpX : IsStrictlyPositivePMF pX) {L : EuclideanSpace ℝ X} {ε : ℝ}
    (hsum : ∑ x : X, additivePerturbation pX L x = 0)
    (hnn : ∀ x : X, 0 ≤ (pX x).toReal + ε * additivePerturbation pX L x) (hnorm : ‖L‖ ≤ 1) :
    perturbedPMF pX (additivePerturbation pX L) ε hsum hnn ∈ epsilonRegion pX ε :=
  perturbedPMF_mem_epsilonRegion hpX hsum hnn
    (by simpa [sphericalPerturbation_additivePerturbation hpX] using hnorm)
/-- Marginal preservation for a valid perturbation family `J : U → X → ℝ`. -/
theorem channelOutputPMF_perturbedPMF_eq [Fintype U] [Fintype X] (pU : PMF U) (pX : PMF X)
    {J : U → X → ℝ} (hval : IsValidPerturbationFamily pU J) {ε : ℝ}
    (hnn : ∀ (u : U) (x : X), 0 ≤ (pX x).toReal + ε * J u x) : channelOutputPMF pU (fun u ↦
      perturbedPMF pX (J u) ε ((isValidPerturbationFamily_iff.mp hval).1 u) (hnn u)) = pX := by
  rw [isValidPerturbationFamily_iff] at hval; ext x
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ x) (pX.apply_ne_top x),
    toReal_channelOutputPMF_apply]
  simp_rw [toReal_perturbedPMF_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    pU.sum_toReal_eq_one, one_mul, mul_left_comm _ ε, ← Finset.mul_sum, hval.2 x, mul_zero]; simp
end PerturbedPMF

section KLTaylor
variable {X : Type*}
private lemma isLittleO_of_abs_le_const_mul_pow_three {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), |f ε| ≤ K * ε ^ 3) :
    f =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [hf, Ioo_mem_nhdsGT (div_pos hc (by positivity : 0 < K + 1))] with ε hbd hε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hε.1 2)]
  have hKε : K * ε ≤ c := (mul_le_mul_of_nonneg_right (by linarith) hε.1.le).trans
    ((mul_le_mul_of_nonneg_left hε.2.le (by positivity)).trans_eq
      (mul_div_cancel₀ c (by positivity)))
  exact hbd.trans (by nlinarith [pow_nonneg hε.1.le 2])
private lemma abs_kl_taylor_bound [Fintype X] {p q : PMF X} (hp : IsStrictlyPositivePMF p)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ x : X, r ≤ (1 / 2) * √(p x).toReal)
    (hchi : pearsonChiSq q p ≤ r ^ 2) :
    |pmfKLDiv p q - (1 / 2) * pearsonChiSq q p| ≤
        (2 * ∑ x : X, (p x).toReal / (√(p x).toReal) ^ 3) * r ^ 3 ∧
      |pmfKLDiv q p - (1 / 2) * pearsonChiSq q p| ≤
        (4 * ∑ x : X, (p x).toReal / (√(p x).toReal) ^ 3) * r ^ 3 := by
  let t : X → ℝ := fun x ↦ ((q x).toReal - (p x).toReal) / (p x).toReal
  have ht_le : ∀ x : X, |t x| ≤ r / √(p x).toReal := fun x ↦ by
    have hpx := hp.toReal_pos x
    have hterm : ((q x).toReal - (p x).toReal) ^ 2 / (p x).toReal ≤ r ^ 2 :=
      (Finset.single_le_sum (f := fun y ↦ ((q y).toReal - (p y).toReal) ^ 2 / (p y).toReal)
        (fun y _ ↦ div_nonneg (sq_nonneg _) (hp.toReal_pos y).le) (Finset.mem_univ x)).trans
        (by rwa [← pearsonChiSq_def])
    have hsq : (|t x| * √(p x).toReal) ^ 2 ≤ r ^ 2 := by
      rw [mul_pow, sq_abs, div_pow, Real.sq_sqrt hpx.le]
      rwa [show ((q x).toReal - (p x).toReal) ^ 2 / (p x).toReal ^ 2 * (p x).toReal =
        ((q x).toReal - (p x).toReal) ^ 2 / (p x).toReal by field_simp [hpx.ne']]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hpx)).mpr (abs_le_of_sq_le_sq' hsq hr0).2
  have ht_half : ∀ x : X, |t x| ≤ 1 / 2 := fun x ↦
    (ht_le x).trans ((div_le_iff₀ (Real.sqrt_pos.mpr (hp.toReal_pos x))).mpr (hr x))
  have hlog_bd : ∀ x : X, |Real.log (1 + t x) - (t x - t x ^ 2 / 2)| ≤ 2 * |t x| ^ 3 := fun x ↦ by
    have hbd := Real.abs_log_sub_add_sum_range_le (x := -t x)
      (by rw [abs_neg]; linarith [ht_half x]) 2
    have hs : (∑ i ∈ Finset.range 2, (-t x) ^ (i + 1) / ((i : ℝ) + 1)) + Real.log (1 - (-t x)) =
        Real.log (1 + t x) - (t x - t x ^ 2 / 2) := by simp [Finset.sum_range_succ]; ring
    rw [hs, abs_neg] at hbd
    linarith [div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg (t x)) 3)
      (by norm_num : (0 : ℝ) < 1 / 2) (show (1 / 2 : ℝ) ≤ 1 - |t x| by linarith [ht_half x])]
  have hst : ∑ x : X, (p x).toReal * t x = 0 := by
    simp_rw [show ∀ x : X, (p x).toReal * t x = (q x).toReal - (p x).toReal from
      fun x ↦ mul_div_cancel₀ _ (hp.toReal_pos x).ne', Finset.sum_sub_distrib,
      q.sum_toReal_eq_one, p.sum_toReal_eq_one, sub_self]
  have hssq : ∑ x : X, (p x).toReal * (t x ^ 2 / 2) = (1 / 2) * pearsonChiSq q p := by
    rw [pearsonChiSq_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by dsimp [t]; field_simp [(hp.toReal_pos x).ne']
  have hq_eq : ∀ x : X, (q x).toReal = (p x).toReal * (1 + t x) := fun x ↦ by
    dsimp [t]; field_simp [(hp.toReal_pos x).ne']; ring
  have hsum_bd : ∀ {g : X → ℝ} {C : ℝ}, 0 ≤ C → (∀ x : X, |g x| ≤ C * |t x| ^ 3) →
      |∑ x : X, (p x).toReal * g x| ≤ (C * ∑ x : X, (p x).toReal / (√(p x).toReal) ^ 3) * r ^ 3 :=
    fun {g C} hC hg ↦ by
      calc |∑ x : X, (p x).toReal * g x| ≤ ∑ x : X, (p x).toReal * |g x| :=
            (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun x _ ↦ by
              rw [abs_mul, abs_of_pos (hp.toReal_pos x)])
        _ ≤ ∑ x : X, (p x).toReal * (C * (r / √(p x).toReal) ^ 3) := Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left ((hg x).trans (by gcongr; exact ht_le x)) (hp.toReal_pos x).le
        _ = (C * ∑ x : X, (p x).toReal / (√(p x).toReal) ^ 3) * r ^ 3 := by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ ↦ by rw [div_pow]; ring
  refine ⟨?_, ?_⟩
  · have hlog : pmfKLDiv p q = -∑ x : X, (p x).toReal * Real.log (1 + t x) := by
      rw [pmfKLDiv_eq_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hq_eq x, div_mul_cancel_left₀ (hp.toReal_pos x).ne', Real.log_inv]; ring
    rw [show pmfKLDiv p q - (1 / 2) * pearsonChiSq q p = -∑ x : X, (p x).toReal *
        (Real.log (1 + t x) - (t x - t x ^ 2 / 2)) by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [hlog, hst, hssq]; ring, abs_neg]
    exact hsum_bd (by norm_num) hlog_bd
  · have hlog : pmfKLDiv q p = ∑ x : X, (p x).toReal * ((1 + t x) * Real.log (1 + t x)) := by
      rw [pmfKLDiv_eq_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hq_eq x, mul_div_cancel_left₀ _ (hp.toReal_pos x).ne', mul_assoc]
    rw [show pmfKLDiv q p - (1 / 2) * pearsonChiSq q p = ∑ x : X, (p x).toReal *
        ((1 + t x) * Real.log (1 + t x) - (t x + t x ^ 2 / 2)) by
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hlog, hst, hssq, zero_add]]
    refine hsum_bd (by norm_num) fun x ↦ ?_
    have h1t : |1 + t x| ≤ 3 / 2 := by
      linarith [(abs_add_le 1 (t x)).trans_eq (by rw [abs_one]), ht_half x]
    calc |(1 + t x) * Real.log (1 + t x) - (t x + t x ^ 2 / 2)|
        = |(1 + t x) * (Real.log (1 + t x) - (t x - t x ^ 2 / 2)) - t x ^ 3 / 2| := by ring_nf
      _ ≤ |1 + t x| * |Real.log (1 + t x) - (t x - t x ^ 2 / 2)| + |t x| ^ 3 / 2 :=
          (abs_sub _ _).trans_eq (by rw [abs_mul, abs_div, abs_pow]; norm_num)
      _ ≤ (3 / 2) * (2 * |t x| ^ 3) + |t x| ^ 3 / 2 := by gcongr; exact hlog_bd x
      _ ≤ 4 * |t x| ^ 3 := by linarith [pow_nonneg (abs_nonneg (t x)) 3]
private lemma eventually_mul_le_half_sqrt [Finite X] {p : PMF X} (hp : IsStrictlyPositivePMF p)
    {C : ℝ} (hC : 0 ≤ C) : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x : X, C * ε ≤ (1 / 2) * √(p x).toReal := by
  have _ : Fintype X := Fintype.ofFinite X; obtain ⟨x₀, _⟩ := p.support_nonempty
  let m := Finset.univ.inf' ⟨x₀, Finset.mem_univ x₀⟩ (fun x : X ↦ √(p x).toReal)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff _).mpr fun x _ ↦ Real.sqrt_pos.mpr (hp.toReal_pos x)
  filter_upwards [Ioo_mem_nhdsGT (div_pos hm_pos (by positivity : 0 < 2 * (C + 1)))] with ε hε x
  have hmx : m ≤ √(p x).toReal := Finset.inf'_le _ (Finset.mem_univ x)
  linarith [mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) hε.1.le,
    (mul_le_mul_of_nonneg_left hε.2.le (by positivity : 0 ≤ C + 1)).trans_eq
      (by field_simp [(by positivity : C + 1 ≠ 0)] : (C + 1) * (m / (2 * (C + 1))) = m / 2)]
/-- Exact logarithmic sum identity for `pmfKLDiv p q` along `q(x) = p(x) + ε J(x)`. -/
theorem pmfKLDiv_eq_neg_sum_log_one_add [Fintype X] {p q : PMF X} (hp : IsStrictlyPositivePMF p)
    (hq : IsStrictlyPositivePMF q) {J : X → ℝ} {ε : ℝ}
    (hlin : ∀ x : X, (q x).toReal = (p x).toReal + ε * J x) :
    pmfKLDiv p q = -∑ x : X, (p x).toReal * Real.log (1 + ε * J x / (p x).toReal) := by
  rw [pmfKLDiv_eq_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpx := (hp.toReal_pos x).ne'; have hqx := (hq.toReal_pos x).ne'
  rw [show 1 + ε * J x / (p x).toReal = (q x).toReal / (p x).toReal by rw [hlin x]; field_simp,
    Real.log_div hqx hpx, Real.log_div hpx hqx]; ring
private lemma pmfKLDiv_linear_isLittleO_of_bound [Fintype X] {pX : PMF X}
    (hpX : IsStrictlyPositivePMF pX) (J : X → ℝ) (qX : ℝ → PMF X)
    (hqX : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x : X, (qX ε x).toReal = (pX x).toReal + ε * J x)
    (F : PMF X → ℝ) (c0 : ℝ) (hc0 : 0 ≤ c0)
    (hF : ∀ (q : PMF X) (r : ℝ), 0 ≤ r → (∀ x : X, r ≤ (1 / 2) * √(pX x).toReal) →
      pearsonChiSq q pX ≤ r ^ 2 → |F q - (1 / 2) * pearsonChiSq q pX| ≤
        (c0 * ∑ x : X, (pX x).toReal / (√(pX x).toReal) ^ 3) * r ^ 3) :
    (fun ε ↦ F (qX ε) - (1 / 2) * ε ^ 2 * weightedPerturbationNormSq pX J) =o[𝓝[>]
      (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  let C := ‖sphericalPerturbation pX J‖; let S := ∑ x : X, (pX x).toReal / (√(pX x).toReal) ^ 3
  have hC : 0 ≤ C := norm_nonneg _; have hS : 0 ≤ S := Finset.sum_nonneg fun x _ ↦ by positivity
  refine isLittleO_of_abs_le_const_mul_pow_three (by positivity : 0 ≤ c0 * S * C ^ 3) ?_
  filter_upwards [hqX, eventually_mul_le_half_sqrt hpX hC,
    (eventually_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε)] with ε hlin hr hε
  have hchi : pearsonChiSq (qX ε) pX = ε ^ 2 * weightedPerturbationNormSq pX J := by
    rw [pearsonChiSq_def, weightedPerturbationNormSq_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hlin x, add_sub_cancel_left]; ring
  have hle : pearsonChiSq (qX ε) pX ≤ (C * ε) ^ 2 := by
    rw [hchi, ← norm_sq_sphericalPerturbation hpX]; dsimp [C]; ring_nf; exact le_rfl
  have hkl := hF (qX ε) (C * ε) (mul_nonneg hC hε.le) hr hle
  rw [hchi, ← mul_assoc] at hkl; exact hkl.trans_eq (by dsimp [S]; ring)
/-- Second-order Taylor expansion of forward KL divergence `pmfKLDiv pX (qX ε)` along `qX ε`. -/
theorem pmfKLDiv_perturbed_isLittleO [Fintype X] {pX : PMF X} (hpX : IsStrictlyPositivePMF pX)
    (J : X → ℝ) (qX : ℝ → PMF X)
    (hqX : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x : X, (qX ε x).toReal = (pX x).toReal + ε * J x) :
    (fun ε ↦ pmfKLDiv pX (qX ε) - (1 / 2) * ε ^ 2 * weightedPerturbationNormSq pX J) =o[𝓝[>]
      (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
  pmfKLDiv_linear_isLittleO_of_bound hpX J qX hqX (fun q ↦ pmfKLDiv pX q) 2 (by norm_num)
    fun _ _ hr0 hr hchi ↦ (abs_kl_taylor_bound hpX hr0 hr hchi).1
/-- Second-order Taylor expansion of reverse KL divergence `pmfKLDiv (qX ε) pX` along `qX ε`. -/
theorem pmfKLDiv_perturbed_left_isLittleO [Fintype X] {pX : PMF X} (hpX : IsStrictlyPositivePMF pX)
    (J : X → ℝ) (qX : ℝ → PMF X)
    (hqX : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x : X, (qX ε x).toReal = (pX x).toReal + ε * J x) :
    (fun ε ↦ pmfKLDiv (qX ε) pX - (1 / 2) * ε ^ 2 * weightedPerturbationNormSq pX J) =o[𝓝[>]
      (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
  pmfKLDiv_linear_isLittleO_of_bound hpX J qX hqX (fun q ↦ pmfKLDiv q pX) 4 (by norm_num)
    fun _ _ hr0 hr hchi ↦ (abs_kl_taylor_bound hpX hr0 hr hchi).2
/-- Local second-order symmetry: `pmfKLDiv pX (qX ε) - pmfKLDiv (qX ε) pX =o[𝓝[>] 0] ε ^ 2`. -/
theorem pmfKLDiv_perturbed_symm_isLittleO [Fintype X] {pX : PMF X} (hpX : IsStrictlyPositivePMF pX)
    (J : X → ℝ) (qX : ℝ → PMF X)
    (hqX : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x : X, (qX ε x).toReal = (pX x).toReal + ε * J x) :
    (fun ε ↦ pmfKLDiv pX (qX ε) - pmfKLDiv (qX ε) pX) =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  simpa [sub_sub_sub_cancel_right] using
    (pmfKLDiv_perturbed_isLittleO hpX J qX hqX).sub (pmfKLDiv_perturbed_left_isLittleO hpX J qX hqX)
/-- Second-order Taylor expansion of forward KL divergence in spherical coordinates. -/
theorem pmfKLDiv_perturbed_spherical_isLittleO [Fintype X] {pX : PMF X}
    (hpX : IsStrictlyPositivePMF pX) (J : X → ℝ) (qX : ℝ → PMF X)
    (hqX : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x : X, (qX ε x).toReal = (pX x).toReal + ε * J x) :
    (fun ε ↦ pmfKLDiv pX (qX ε) - (1 / 2) * ε ^ 2 * ‖sphericalPerturbation pX J‖ ^ 2) =o[𝓝[>]
      (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  simpa [norm_sq_sphericalPerturbation hpX] using pmfKLDiv_perturbed_isLittleO hpX J qX hqX
/-- Second-order Taylor expansion of forward KL divergence for `additivePerturbation pX L`. -/
theorem pmfKLDiv_additivePerturbation_isLittleO [Fintype X] {pX : PMF X}
    (hpX : IsStrictlyPositivePMF pX) (L : EuclideanSpace ℝ X) (qX : ℝ → PMF X)
    (hqX : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ x : X, (qX ε x).toReal = (pX x).toReal + ε * additivePerturbation pX L x) :
    (fun ε ↦ pmfKLDiv pX (qX ε) - (1 / 2) * ε ^ 2 * ‖L‖ ^ 2) =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  simpa [sphericalPerturbation_additivePerturbation hpX] using
    pmfKLDiv_perturbed_spherical_isLittleO hpX (additivePerturbation pX L) qX hqX
end KLTaylor

section MutualInfoApproximation
variable {U X Y Z : Type*}
/-- Output-perturbation identity in spherical coordinates via `divergenceTransferMatrix pX W`. -/
theorem sphericalPerturbation_channelOutputPMF_sub [Fintype X] {pX : PMF X}
    (hpX : IsStrictlyPositivePMF pX) (W : DiscreteChannel X Y)
    (hpY : IsStrictlyPositivePMF (channelOutputPMF pX W)) (q : PMF X) (c : ℝ) :
    sphericalPerturbation (channelOutputPMF pX W)
        (fun y ↦ ((channelOutputPMF q W y).toReal - (channelOutputPMF pX W y).toReal) / c) =
      WithLp.toLp 2 (divergenceTransferMatrix pX W *ᵥ
        (sphericalPerturbation pX (fun x ↦ ((q x).toReal - (pX x).toReal) / c)).ofLp) := by
  ext y; rw [sphericalPerturbation_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  have hterm : ∀ x : X, divergenceTransferMatrix pX W y x *
      (sphericalPerturbation pX (fun x' ↦ ((q x').toReal - (pX x').toReal) / c)).ofLp x =
      (((q x).toReal - (pX x).toReal) * (W x y).toReal) /
        (c * √(channelOutputPMF pX W y).toReal) := fun x ↦ by
    rw [divergenceTransferMatrix_apply, PiLp.toLp_apply, sphericalPerturbation_apply]
    have hx := (Real.sqrt_pos.mpr (hpX.toReal_pos x)).ne'
    have hy := (Real.sqrt_pos.mpr (hpY.toReal_pos y)).ne'
    rcases eq_or_ne c 0 with rfl | hc <;> [simp; field_simp [hx, hy, hc]]
  simp_rw [hterm, ← Finset.sum_div, toReal_channelOutputPMF_apply, ← Finset.sum_sub_distrib,
    ← sub_mul, div_div]
/-- Output perturbation formula `(W(pX + ε [√pX] L))(y) = pY(y) + ε ∑ x, W(y | x) √(pX x) L(x)`. -/
theorem toReal_channelOutputPMF_perturbedPMF [Fintype X] (pX : PMF X) (L : EuclideanSpace ℝ X)
    (W : DiscreteChannel X Y) (ε : ℝ) (hsum : ∑ x : X, additivePerturbation pX L x = 0)
    (hnn : ∀ x : X, 0 ≤ (pX x).toReal + ε * additivePerturbation pX L x) (y : Y) :
    (channelOutputPMF (perturbedPMF pX (additivePerturbation pX L) ε hsum hnn) W y).toReal =
      (channelOutputPMF pX W y).toReal + ε * ∑ x : X, (W x y).toReal * √(pX x).toReal * L x := by
  simp_rw [toReal_channelOutputPMF_apply, toReal_perturbedPMF_apply, additivePerturbation_apply,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Data-processing contraction of Pearson $\chi^2$-divergence through a discrete channel `W`. -/
theorem pearsonChiSq_channelOutputPMF_le [Fintype X] [Fintype Y] {pX : PMF X}
    (hpX : IsStrictlyPositivePMF pX) (W : DiscreteChannel X Y)
    (hpY : IsStrictlyPositivePMF (channelOutputPMF pX W)) (q : PMF X) :
    pearsonChiSq (channelOutputPMF q W) (channelOutputPMF pX W) ≤ pearsonChiSq q pX := by
  rw [pearsonChiSq_eq_norm_sq_sphericalPerturbation hpY,
    pearsonChiSq_eq_norm_sq_sphericalPerturbation hpX]
  have h1 := sphericalPerturbation_channelOutputPMF_sub hpX W hpY q 1; simp only [div_one] at h1
  rw [h1, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]; exact sum_sq_divergenceTransferMatrix_mulVec_le pX W _
/-- Channel pushforward preserves $\varepsilon$-regions when input/output marginals are positive. -/
theorem channelOutputPMF_mem_epsilonRegion [Fintype X] [Fintype Y] {pX : PMF X}
    (hpX : IsStrictlyPositivePMF pX) (W : DiscreteChannel X Y)
    (hpY : IsStrictlyPositivePMF (channelOutputPMF pX W)) {q : PMF X} {ε : ℝ}
    (hq : q ∈ epsilonRegion pX ε) :
    channelOutputPMF q W ∈ epsilonRegion (channelOutputPMF pX W) ε :=
  mem_epsilonRegion_iff.mpr
    ((pearsonChiSq_channelOutputPMF_le hpX W hpY q).trans (mem_epsilonRegion_iff.mp hq))
private lemma channelMutualInfoNat_epsilonRegion_scaled_isLittleO [Fintype U] [Fintype X]
    (pU : PMF U) {pX : PMF X} (hpX : IsStrictlyPositivePMF pX) (W_UX : ℝ → DiscreteChannel U X)
    {C : ℝ} (hC : 0 ≤ C) (hmarg : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), channelOutputPMF pU (W_UX ε) = pX)
    (hreg : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ u : U, W_UX ε u ∈ epsilonRegion pX (C * ε)) :
    (fun ε ↦ channelMutualInfoNat pU (W_UX ε) - (ε ^ 2 / 2) * ∑ u : U, (pU u).toReal *
      ‖sphericalPerturbation pX (fun x ↦ ((W_UX ε u x).toReal - (pX x).toReal) / ε)‖ ^ 2)
      =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  let S := ∑ x : X, (pX x).toReal / (√(pX x).toReal) ^ 3
  have hS : 0 ≤ S := Finset.sum_nonneg fun x _ ↦ by positivity
  refine isLittleO_of_abs_le_const_mul_pow_three (by positivity : 0 ≤ 4 * S * C ^ 3) ?_
  filter_upwards [hmarg, hreg, eventually_mul_le_half_sqrt hpX hC,
    (eventually_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), (0 : ℝ) < ε)] with ε hm hε_reg hr hε
  have hquad : ∀ u : U, (ε ^ 2 / 2) * ‖sphericalPerturbation pX
        (fun x ↦ ((W_UX ε u x).toReal - (pX x).toReal) / ε)‖ ^ 2 =
      (1 / 2) * pearsonChiSq (W_UX ε u) pX := fun u ↦ by
    rw [norm_sq_sphericalPerturbation hpX, weightedPerturbationNormSq_def, pearsonChiSq_def,
      Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by field_simp [hε.ne']
  rw [show channelMutualInfoNat pU (W_UX ε) - (ε ^ 2 / 2) * ∑ u : U, (pU u).toReal *
        ‖sphericalPerturbation pX (fun x ↦ ((W_UX ε u x).toReal - (pX x).toReal) / ε)‖ ^ 2 =
      ∑ u : U, (pU u).toReal * (pmfKLDiv (W_UX ε u) pX - (1 / 2) * pearsonChiSq (W_UX ε u) pX) by
    rw [channelMutualInfoNat_eq_sum_pmfKLDiv, hm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [← hquad u]; ring]
  calc |∑ u : U, (pU u).toReal * (pmfKLDiv (W_UX ε u) pX - (1 / 2) * pearsonChiSq (W_UX ε u) pX)|
      ≤ ∑ u : U, |(pU u).toReal * (pmfKLDiv (W_UX ε u) pX - (1 / 2) * pearsonChiSq (W_UX ε u) pX)|
        := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u : U, (pU u).toReal * (4 * S * (C * ε) ^ 3) := Finset.sum_le_sum fun u _ ↦ by
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (abs_kl_taylor_bound hpX (mul_nonneg hC hε.le) hr
          (mem_epsilonRegion_iff.mp (hε_reg u))).2 ENNReal.toReal_nonneg
    _ = 4 * S * C ^ 3 * ε ^ 3 := by rw [← Finset.sum_mul, pU.sum_toReal_eq_one, one_mul]; ring
/-- Second-order mutual-information asymptotic expansion for `W_UX ε` in `epsilonRegion pX ε`. -/
theorem channelMutualInfoNat_epsilonRegion_isLittleO [Fintype U] [Fintype X] (pU : PMF U)
    {pX : PMF X} (hpX : IsStrictlyPositivePMF pX) (W_UX : ℝ → DiscreteChannel U X)
    (hmarg : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), channelOutputPMF pU (W_UX ε) = pX)
    (hreg : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ u : U, W_UX ε u ∈ epsilonRegion pX ε) :
    (fun ε ↦ channelMutualInfoNat pU (W_UX ε) - (ε ^ 2 / 2) * ∑ u : U, (pU u).toReal *
      ‖sphericalPerturbation pX (fun x ↦ ((W_UX ε u x).toReal - (pX x).toReal) / ε)‖ ^ 2)
      =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
  channelMutualInfoNat_epsilonRegion_scaled_isLittleO pU hpX W_UX zero_le_one hmarg
    (by simpa only [one_mul] using hreg)
private lemma channelMutualInfoNat_channelComp_scaled_isLittleO [Fintype U] [Fintype X] [Fintype Y]
    (pU : PMF U) {pX : PMF X} (hpX : IsStrictlyPositivePMF pX) (W : DiscreteChannel X Y)
    (hpY : IsStrictlyPositivePMF (channelOutputPMF pX W)) (W_UX : ℝ → DiscreteChannel U X)
    {C : ℝ} (hC : 0 ≤ C) (hmarg : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), channelOutputPMF pU (W_UX ε) = pX)
    (hreg : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ u : U, W_UX ε u ∈ epsilonRegion pX (C * ε)) :
    (fun ε ↦ channelMutualInfoNat pU (channelComp (W_UX ε) W) - (1 / 2) * ε ^ 2 *
      ∑ u : U, (pU u).toReal * (∑ y : Y, (divergenceTransferMatrix pX W *ᵥ
        (sphericalPerturbation pX (fun x ↦ ((W_UX ε u x).toReal - (pX x).toReal) / ε)).ofLp) y
        ^ 2)) =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  have hbase := channelMutualInfoNat_epsilonRegion_scaled_isLittleO pU hpY
    (fun ε ↦ channelComp (W_UX ε) W) hC
    (hmarg.mono fun ε hε ↦ by rw [channelOutputPMF_channelComp, hε]) (hreg.mono fun ε hε u ↦ by
      rw [channelComp_apply, ← channelOutputPMF_def]
      exact channelOutputPMF_mem_epsilonRegion hpX W hpY (hε u))
  refine hbase.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  have hnorm : ∀ u : U, ‖sphericalPerturbation (channelOutputPMF pX W) (fun y ↦
        ((channelComp (W_UX ε) W u y).toReal - (channelOutputPMF pX W y).toReal) / ε)‖ ^ 2 =
      ∑ y : Y, (divergenceTransferMatrix pX W *ᵥ (sphericalPerturbation pX
          (fun x ↦ ((W_UX ε u x).toReal - (pX x).toReal) / ε)).ofLp) y ^ 2 := fun u ↦ by
    simp_rw [channelComp_apply, ← channelOutputPMF_def,
      sphericalPerturbation_channelOutputPMF_sub hpX W hpY (W_UX ε u) ε, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  simp only [hnorm]; ring
/-- Second-order mutual-information asymptotic expansion for `channelComp (W_UX ε) W`. -/
theorem channelMutualInfoNat_channelComp_epsilonRegion_isLittleO [Fintype U] [Fintype X] [Fintype Y]
    (pU : PMF U) {pX : PMF X} (hpX : IsStrictlyPositivePMF pX) (W : DiscreteChannel X Y)
    (hpY : IsStrictlyPositivePMF (channelOutputPMF pX W)) (W_UX : ℝ → DiscreteChannel U X)
    (hmarg : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), channelOutputPMF pU (W_UX ε) = pX)
    (hreg : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ u : U, W_UX ε u ∈ epsilonRegion pX ε) :
    (fun ε ↦ channelMutualInfoNat pU (channelComp (W_UX ε) W) - (1 / 2) * ε ^ 2 *
      ∑ u : U, (pU u).toReal * (∑ y : Y, (divergenceTransferMatrix pX W *ᵥ
        (sphericalPerturbation pX (fun x ↦ ((W_UX ε u x).toReal - (pX x).toReal) / ε)).ofLp) y
        ^ 2)) =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) :=
  channelMutualInfoNat_channelComp_scaled_isLittleO pU hpX W hpY W_UX zero_le_one hmarg
    (by simpa only [one_mul] using hreg)
/-- Local mutual-information expansions across encoder, `Wm`, and `We` on $\varepsilon$-regions. -/
theorem lemma1_localApprox_wiretap [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]
    (pU : PMF U) {pX : PMF X} (hpX : IsStrictlyPositivePMF pX) (Wm : DiscreteChannel X Y)
    (hpY : IsStrictlyPositivePMF (channelOutputPMF pX Wm)) (We : DiscreteChannel X Z)
    (hpZ : IsStrictlyPositivePMF (channelOutputPMF pX We)) (W_UX : ℝ → DiscreteChannel U X)
    (hmarg : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), channelOutputPMF pU (W_UX ε) = pX)
    (hreg : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ u : U, W_UX ε u ∈ epsilonRegion pX ε) :
    ((fun ε ↦ channelMutualInfoNat pU (W_UX ε) - (ε ^ 2 / 2) * ∑ u : U, (pU u).toReal *
      ‖sphericalPerturbation pX (fun x ↦ ((W_UX ε u x).toReal - (pX x).toReal) / ε)‖ ^ 2)
      =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) ∧
    ((fun ε ↦ channelMutualInfoNat pU (channelComp (W_UX ε) Wm) - (1 / 2) * ε ^ 2 *
      ∑ u : U, (pU u).toReal * (∑ y : Y, (divergenceTransferMatrix pX Wm *ᵥ
        (sphericalPerturbation pX (fun x ↦ ((W_UX ε u x).toReal - (pX x).toReal) / ε)).ofLp) y
        ^ 2)) =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) ∧
    ((fun ε ↦ channelMutualInfoNat pU (channelComp (W_UX ε) We) - (1 / 2) * ε ^ 2 *
      ∑ u : U, (pU u).toReal * (∑ z : Z, (divergenceTransferMatrix pX We *ᵥ
        (sphericalPerturbation pX (fun x ↦ ((W_UX ε u x).toReal - (pX x).toReal) / ε)).ofLp) z
        ^ 2)) =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2)) :=
  ⟨channelMutualInfoNat_epsilonRegion_isLittleO pU hpX W_UX hmarg hreg,
   channelMutualInfoNat_channelComp_epsilonRegion_isLittleO pU hpX Wm hpY W_UX hmarg hreg,
   channelMutualInfoNat_channelComp_epsilonRegion_isLittleO pU hpX We hpZ W_UX hmarg hreg⟩
/-- Conditional channel family $P_{X|U=u}^{(\varepsilon)} = P_X + \varepsilon [\sqrt{P_X}] L_u$
(defaulting to `pX` outside the positivity domain). -/
def sphericalPerturbedChannel [Fintype U] [Fintype X] (pU : PMF U) (pX : PMF X)
    (L : U → EuclideanSpace ℝ X) (hL : IsValidSphericalFamily pU pX L) (ε : ℝ) :
    DiscreteChannel U X := fun u ↦
  if hnn : ∀ x : X, 0 ≤ (pX x).toReal + ε * additivePerturbation pX (L u) x then
    perturbedPMF pX (additivePerturbation pX (L u)) ε
      ((sum_additivePerturbation_eq_inner pX (L u)).trans ((isValidSphericalFamily_iff.mp hL).1 u))
      hnn else pX
/-- Definitional unfolding of `sphericalPerturbedChannel`. -/
lemma sphericalPerturbedChannel_def [Fintype U] [Fintype X] (pU : PMF U) (pX : PMF X)
    (L : U → EuclideanSpace ℝ X) (hL : IsValidSphericalFamily pU pX L) (ε : ℝ) (u : U) :
    sphericalPerturbedChannel pU pX L hL ε u =
      if hnn : ∀ x : X, 0 ≤ (pX x).toReal + ε * additivePerturbation pX (L u) x then
        perturbedPMF pX (additivePerturbation pX (L u)) ε
          ((sum_additivePerturbation_eq_inner pX (L u)).trans
            ((isValidSphericalFamily_iff.mp hL).1 u)) hnn else pX := by rfl
/-- Real-valued pointwise evaluation of `sphericalPerturbedChannel` on the nonnegativity domain. -/
theorem toReal_sphericalPerturbedChannel_apply [Fintype U] [Fintype X] (pU : PMF U) (pX : PMF X)
    (L : U → EuclideanSpace ℝ X) (hL : IsValidSphericalFamily pU pX L) {ε : ℝ}
    (hnn : ∀ (u : U) (x : X), 0 ≤ (pX x).toReal + ε * additivePerturbation pX (L u) x)
    (u : U) (x : X) : (sphericalPerturbedChannel pU pX L hL ε u x).toReal =
      (pX x).toReal + ε * √(pX x).toReal * L u x := by
  rw [sphericalPerturbedChannel_def, dite_eq_left (hnn u), toReal_perturbedPMF_apply,
    additivePerturbation_apply]; ring
/-- `sphericalPerturbedChannel` preserves the input marginal `pX` on the nonnegativity domain. -/
theorem channelOutputPMF_sphericalPerturbedChannel [Fintype U] [Fintype X] (pU : PMF U) (pX : PMF X)
    (hpX : IsStrictlyPositivePMF pX) (L : U → EuclideanSpace ℝ X)
    (hL : IsValidSphericalFamily pU pX L) {ε : ℝ}
    (hnn : ∀ (u : U) (x : X), 0 ≤ (pX x).toReal + ε * additivePerturbation pX (L u) x) :
    channelOutputPMF pU (sphericalPerturbedChannel pU pX L hL ε) = pX := by
  have hJ := (isValidPerturbationFamily_additivePerturbation_iff hpX pU L).mpr hL
  have hfun : sphericalPerturbedChannel pU pX L hL ε = fun u ↦ perturbedPMF pX
      (additivePerturbation pX (L u)) ε ((isValidPerturbationFamily_iff.mp hJ).1 u) (hnn u) := by
    funext u; rw [sphericalPerturbedChannel_def, dite_eq_left (hnn u)]
  rw [hfun]; exact channelOutputPMF_perturbedPMF_eq pU pX hJ hnn
/-- When `∀ u, ‖L u‖ ≤ 1`, `sphericalPerturbedChannel ... ε u ∈ epsilonRegion pX ε`. -/
theorem sphericalPerturbedChannel_mem_epsilonRegion [Fintype U] [Fintype X] (pU : PMF U)
    (pX : PMF X) (hpX : IsStrictlyPositivePMF pX) (L : U → EuclideanSpace ℝ X)
    (hL : IsValidSphericalFamily pU pX L) {ε : ℝ}
    (hnn : ∀ (u : U) (x : X), 0 ≤ (pX x).toReal + ε * additivePerturbation pX (L u) x)
    (hnorm : ∀ u : U, ‖L u‖ ≤ 1) (u : U) :
    sphericalPerturbedChannel pU pX L hL ε u ∈ epsilonRegion pX ε := by
  rw [sphericalPerturbedChannel_def, dite_eq_left (hnn u)]
  exact perturbedPMF_additivePerturbation_mem_epsilonRegion hpX _ (hnn u) (hnorm u)
private lemma eventually_sphericalPerturbedChannel_good [Fintype U] [Fintype X] (pU : PMF U)
    (pX : PMF X) (hpX : IsStrictlyPositivePMF pX) (L : U → EuclideanSpace ℝ X)
    (hL : IsValidSphericalFamily pU pX L) : ∃ C ≥ 0, (∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      channelOutputPMF pU (sphericalPerturbedChannel pU pX L hL ε) = pX ∧
      (∀ u : U, sphericalPerturbedChannel pU pX L hL ε u ∈ epsilonRegion pX (C * ε)) ∧
      (∀ u : U, sphericalPerturbation pX (fun x ↦
        ((sphericalPerturbedChannel pU pX L hL ε u x).toReal - (pX x).toReal) / ε) = L u)) := by
  obtain ⟨u₀, _⟩ := pU.support_nonempty; let C := Finset.univ.sup' ⟨u₀, Finset.mem_univ u₀⟩ (‖L ·‖)
  have hCu : ∀ u : U, ‖L u‖ ≤ C := fun u ↦ Finset.le_sup' (‖L ·‖) (Finset.mem_univ u)
  obtain ⟨r, hr_pos, hr⟩ :=
    exists_pos_forall_add_mul_pos hpX (fun u ↦ additivePerturbation pX (L u))
  refine ⟨C, (norm_nonneg _).trans (hCu u₀), ?_⟩; filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε
  have hnn : ∀ u x, 0 ≤ (pX x).toReal + ε * additivePerturbation pX (L u) x :=
    fun u x ↦ (hr ε hε u x).le
  refine ⟨channelOutputPMF_sphericalPerturbedChannel pU pX hpX L hL hnn, fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [mem_epsilonRegion_iff, sphericalPerturbedChannel_def, dite_eq_left (hnn u),
      pearsonChiSq_perturbedPMF_eq_norm_sq hpX, sphericalPerturbation_additivePerturbation hpX,
      mul_pow, mul_comm (C ^ 2)]
    exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg (L u), hCu u]) (hCu u))
      (sq_nonneg ε)
  · ext x; rw [sphericalPerturbation_apply, toReal_sphericalPerturbedChannel_apply pU pX L hL hnn]
    field_simp [hε.1.ne', (Real.sqrt_pos.mpr (hpX.toReal_pos x)).ne']; ring
/-- Second-order mutual-information expansion for `sphericalPerturbedChannel`. -/
theorem channelMutualInfoNat_sphericalPerturbedChannel_isLittleO [Fintype U] [Fintype X]
    (pU : PMF U) {pX : PMF X} (hpX : IsStrictlyPositivePMF pX) (L : U → EuclideanSpace ℝ X)
    (hL : IsValidSphericalFamily pU pX L) :
    (fun ε ↦ channelMutualInfoNat pU (sphericalPerturbedChannel pU pX L hL ε) -
      ε ^ 2 * ((1 / 2) * ∑ u : U, (pU u).toReal * ‖L u‖ ^ 2)) =o[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  obtain ⟨C, hC0, hgood⟩ := eventually_sphericalPerturbedChannel_good pU pX hpX L hL
  refine (channelMutualInfoNat_epsilonRegion_scaled_isLittleO pU hpX _ hC0
    (hgood.mono fun _ h ↦ h.1) (hgood.mono fun _ h ↦ h.2.1)).congr'
    (hgood.mono fun ε h ↦ ?_) EventuallyEq.rfl
  simp_rw [h.2.2]; ring
/-- Second-order mutual-information expansion for composed `sphericalPerturbedChannel`. -/
theorem channelMutualInfoNat_channelComp_sphericalPerturbedChannel_isLittleO [Fintype U]
    [Fintype X] [Fintype Y] (pU : PMF U) {pX : PMF X} (hpX : IsStrictlyPositivePMF pX)
    (W : DiscreteChannel X Y) (hpY : IsStrictlyPositivePMF (channelOutputPMF pX W))
    (L : U → EuclideanSpace ℝ X) (hL : IsValidSphericalFamily pU pX L) :
    (fun ε ↦ channelMutualInfoNat pU (channelComp (sphericalPerturbedChannel pU pX L hL ε) W) -
      ε ^ 2 * ((1 / 2) * linearizedSecrecyObjective pX W pU L)) =o[𝓝[>]
        (0 : ℝ)] (fun ε ↦ ε ^ 2) := by
  obtain ⟨C, hC0, hgood⟩ := eventually_sphericalPerturbedChannel_good pU pX hpX L hL
  refine (channelMutualInfoNat_channelComp_scaled_isLittleO pU hpX W hpY _ hC0
    (hgood.mono fun _ h ↦ h.1) (hgood.mono fun _ h ↦ h.2.1)).congr'
    (hgood.mono fun ε h ↦ ?_) EventuallyEq.rfl
  simp_rw [h.2.2, ← linearizedSecrecyObjective_def]; ring
end MutualInfoApproximation
end Papers.arxiv_2403_13345
end
