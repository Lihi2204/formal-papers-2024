module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Béguinot and Olivier Rioul,
   "What can Information Guess? Guessing Advantage vs. Rényi Entropy for Small Leakages",
   arXiv:2401.17057 (v1), https://arxiv.org/abs/2401.17057. Original paper copyright (c) 2024
   Julien Béguinot and Olivier Rioul, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2401_17057.Defs

/-!
# Escort Distributions and the Generalized Gibbs Inequality for Rényi Entropies

This module formalizes Section III-C, Lemma 1 (`main.tex` lines 391–410, eqs. (12)–(14)) of
Julien Béguinot and Olivier Rioul, *"What can Information Guess? Guessing Advantage vs. Rényi
Entropy for Small Leakages"* (`arXiv:2401.17057v1`):
- Escort distribution `escortPMF hα q` (`q_α(i) = q(i)^α / ‖q‖_α^α`) at `α > 0`, mass/power
  identities (`prob_escortPMF`, `prob_escortPMF_rpow_inv`, `prob_escortPMF_rpow_inv_holderConj`),
  `support_escortPMF`, and `escortPMF_injective`.
- Generalized Gibbs inequalities for Rényi `α`-norms (`renyiGibbs_norm_ge_of_one_lt`,
  `renyiGibbs_norm_eq_iff_of_one_lt`, `renyiGibbs_norm_le_of_lt_one_of_support`,
  `renyiGibbs_norm_eq_iff_of_lt_one_of_support`, `renyiGibbs_norm_le_of_lt_one`,
  `renyiGibbs_norm_eq_iff_of_lt_one`).
- Generalized Gibbs inequalities for Rényi entropies under sharp support `p.support ⊆ q.support`,
  nonempty overlap `(p.support ∩ q.support).Nonempty` (`1 < α`), and full support
  `∀ i, 0 < prob q i` (`renyiEntropy_le_escort_gibbs`, `renyiEntropy_eq_escort_gibbs_iff`,
  `renyiEntropy_le_gibbs_direct`, and their `_of_support` / `_of_one_lt` variants).
- Case-1 erratum (`eq:GibbsKalpha`, line 409): `erratumPMF`,
  `not_renyiGibbs_norm_ge_of_lt_one_counterexample`,
  `not_renyiGibbs_norm_le_of_one_lt_counterexample`, and standing-hypothesis witness
  `nonvacuity_renyiGibbs`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `escortPMF`, `prob_escortPMF`, `prob_escortPMF_rpow_inv`, `prob_escortPMF_rpow_inv_holderConj`,
  `escortPMF_injective`, `support_escortPMF`
- `renyiGibbs_norm_ge_of_one_lt`, `renyiGibbs_norm_eq_iff_of_one_lt`,
  `renyiGibbs_norm_le_of_lt_one_of_support`, `renyiGibbs_norm_eq_iff_of_lt_one_of_support`,
  `renyiGibbs_norm_le_of_lt_one`, `renyiGibbs_norm_eq_iff_of_lt_one`
- `renyiEntropy_le_escort_gibbs_of_support`, `renyiEntropy_eq_escort_gibbs_iff_of_support`,
  `renyiEntropy_le_gibbs_direct_of_support`, `renyiEntropy_le_escort_gibbs_of_one_lt`,
  `renyiEntropy_eq_escort_gibbs_iff_of_one_lt`, `renyiEntropy_le_gibbs_direct_of_one_lt`,
  `renyiEntropy_le_escort_gibbs`, `renyiEntropy_eq_escort_gibbs_iff`, `renyiEntropy_le_gibbs_direct`
- `erratumPMF`, `not_renyiGibbs_norm_ge_of_lt_one_counterexample`,
  `not_renyiGibbs_norm_le_of_one_lt_counterexample`, `nonvacuity_renyiGibbs`

## Source correspondence

- Section III-C, Lemma 1, eqs. (12)–(14) (`main.tex` lines 391–410): `escortPMF`,
  `renyiGibbs_norm_ge_of_one_lt`, `renyiGibbs_norm_eq_iff_of_one_lt`,
  `renyiGibbs_norm_le_of_lt_one_of_support`, `renyiGibbs_norm_eq_iff_of_lt_one_of_support`,
  `renyiGibbs_norm_le_of_lt_one`, `renyiGibbs_norm_eq_iff_of_lt_one`,
  `renyiEntropy_le_escort_gibbs_of_support`, `renyiEntropy_eq_escort_gibbs_iff_of_support`,
  `renyiEntropy_le_gibbs_direct_of_support`, `renyiEntropy_le_escort_gibbs`,
  `renyiEntropy_eq_escort_gibbs_iff`, `renyiEntropy_le_gibbs_direct`.

## Formalization Notes

- Display `(14)` (`\label{eq:GibbsKalpha}`, `main.tex` lines 406–409) states $K_\alpha(X) \lessgtr
  \mathbb{E}_X q_\alpha^{1/\alpha'}(X)$ with prose saying $\lessgtr$ denotes $\ge$ for
  $0 < \alpha < 1$ and $\le$ for $\alpha > 1$. Since $H_\alpha(X) = -\alpha' \log K_\alpha(X)$ has
  $-\alpha' > 0$ ($0 < \alpha < 1$) and $-\alpha' < 0$ ($\alpha > 1$), the true directions are
  $\le$ ($0 < \alpha < 1$) and $\ge$ ($\alpha > 1$), matching Footnote 1 (line 433); refuted on
  $M = 2$ by `erratumPMF` and `PMF.uniformFintype (Fin 2)` in
  `not_renyiGibbs_norm_ge_of_lt_one_counterexample` and
  `not_renyiGibbs_norm_le_of_one_lt_counterexample`.
-/
public section
noncomputable section
namespace Papers.arxiv_2401_17057
open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

/-! ### Escort Distribution -/
section EscortDistribution
variable {M : ℕ}

/-- The escort distribution `q_α` of `q : PMF (Fin M)` at order `α > 0`, defined by
`q_α(i) = q(i)^α / ‖q‖_α^α`. -/
def escortPMF {α : ℝ} (hα : 0 < α) (q : PMF (Fin M)) : PMF (Fin M) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (prob q i ^ α / renyiNorm α q ^ α)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ div_nonneg (Real.rpow_nonneg (prob_nonneg q i) α)
      (Real.rpow_nonneg (renyiNorm_nonneg α q) α), ← Finset.sum_div, ← renyiNorm_rpow hα q,
      div_self (Real.rpow_pos_of_pos (renyiNorm_pos α q) α).ne', ENNReal.ofReal_one])
/-- Definitional unfolding of `escortPMF`. -/
lemma escortPMF_def {α : ℝ} (hα : 0 < α) (q : PMF (Fin M)) :
    escortPMF hα q =
      PMF.ofFintype (fun i ↦ ENNReal.ofReal (prob q i ^ α / renyiNorm α q ^ α)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
            div_nonneg (Real.rpow_nonneg (prob_nonneg q i) α)
              (Real.rpow_nonneg (renyiNorm_nonneg α q) α),
          ← Finset.sum_div, ← renyiNorm_rpow hα q,
          div_self (Real.rpow_pos_of_pos (renyiNorm_pos α q) α).ne', ENNReal.ofReal_one]) := by
  rw [escortPMF]
/-- Pointwise `ℝ≥0∞` evaluation of `escortPMF hα q`. -/
@[simp, grind =]
lemma escortPMF_apply {α : ℝ} (hα : 0 < α) (q : PMF (Fin M)) (i : Fin M) :
    escortPMF hα q i = ENNReal.ofReal (prob q i ^ α / renyiNorm α q ^ α) := by
  rw [escortPMF_def, PMF.ofFintype_apply]
/-- The real probability mass of `escortPMF hα q` at `i` is `prob q i ^ α / renyiNorm α q ^ α`. -/
@[grind =]
theorem prob_escortPMF {α : ℝ} (hα : 0 < α) (q : PMF (Fin M)) (i : Fin M) :
    prob (escortPMF hα q) i = prob q i ^ α / renyiNorm α q ^ α := by
  rw [prob_def, escortPMF_apply]
  exact ENNReal.toReal_ofReal <|
    div_nonneg (Real.rpow_nonneg (prob_nonneg q i) α) (Real.rpow_nonneg (renyiNorm_nonneg α q) α)
/-- Raising `prob (escortPMF hα q) i` to `1 / α` recovers `prob q i / renyiNorm α q`. -/
theorem prob_escortPMF_rpow_inv {α : ℝ} (hα : 0 < α) (q : PMF (Fin M)) (i : Fin M) :
    prob (escortPMF hα q) i ^ (1 / α) = prob q i / renyiNorm α q := by
  rw [prob_escortPMF, Real.div_rpow (Real.rpow_nonneg (prob_nonneg q i) α)
    (Real.rpow_nonneg (renyiNorm_nonneg α q) α), ← Real.rpow_mul (prob_nonneg q i),
    ← Real.rpow_mul (renyiNorm_nonneg α q), mul_one_div_cancel hα.ne', Real.rpow_one, Real.rpow_one]
/-- Raising `prob (escortPMF hα q) i` to `1 / holderConj α` yields
`prob q i ^ (α - 1) / renyiNorm α q ^ (α - 1)`. -/
theorem prob_escortPMF_rpow_inv_holderConj {α : ℝ} (hα : 0 < α) (q : PMF (Fin M)) (i : Fin M) :
    prob (escortPMF hα q) i ^ (1 / holderConj α) =
      prob q i ^ (α - 1) / renyiNorm α q ^ (α - 1) := by
  have hexp : α * (1 / holderConj α) = α - 1 := by
    rw [holderConj_def, one_div_div, mul_div_cancel₀ _ hα.ne']
  rw [prob_escortPMF, Real.div_rpow (Real.rpow_nonneg (prob_nonneg q i) α)
    (Real.rpow_nonneg (renyiNorm_nonneg α q) α), ← Real.rpow_mul (prob_nonneg q i),
    ← Real.rpow_mul (renyiNorm_nonneg α q), hexp]
/-- For `α > 0`, the escort map `q ↦ escortPMF hα q` on `PMF (Fin M)` is injective. -/
theorem escortPMF_injective {α : ℝ} (hα : 0 < α) :
    Function.Injective (escortPMF (M := M) hα) := by
  intro p q hpq
  have hpoint : ∀ i : Fin M, prob p i / renyiNorm α p = prob q i / renyiNorm α q := fun i ↦ by
    have hi : prob (escortPMF hα p) i ^ (1 / α) = prob (escortPMF hα q) i ^ (1 / α) := by rw [hpq]
    rwa [prob_escortPMF_rpow_inv hα p i, prob_escortPMF_rpow_inv hα q i] at hi
  have hsum : (renyiNorm α p)⁻¹ = (renyiNorm α q)⁻¹ := by
    calc (renyiNorm α p)⁻¹ = (∑ i : Fin M, prob p i) / renyiNorm α p := by rw [sum_prob, one_div]
      _ = ∑ i : Fin M, prob p i / renyiNorm α p := Finset.sum_div _ _ _
      _ = ∑ i : Fin M, prob q i / renyiNorm α q := Finset.sum_congr rfl fun i _ ↦ hpoint i
      _ = (∑ i : Fin M, prob q i) / renyiNorm α q := (Finset.sum_div _ _ _).symm
      _ = (renyiNorm α q)⁻¹ := by rw [sum_prob, one_div]
  have hnorm : renyiNorm α p = renyiNorm α q := inv_injective hsum
  exact prob_eq_of_ext fun i ↦ (div_left_inj₀ (renyiNorm_pos α q).ne').mp (hnorm ▸ hpoint i)
/-- For `α > 0`, the escort distribution `escortPMF hα q` has the exact same support as `q`. -/
@[simp]
theorem support_escortPMF {α : ℝ} (hα : 0 < α) (q : PMF (Fin M)) :
    (escortPMF hα q).support = q.support := by
  ext i
  rw [mem_support_iff_prob_pos, mem_support_iff_prob_pos, prob_escortPMF,
    div_pos_iff_of_pos_right (Real.rpow_pos_of_pos (renyiNorm_pos α q) α)]
  exact ⟨fun h ↦ by
      by_contra! hle
      have h0 : prob q i = 0 := le_antisymm hle (prob_nonneg q i)
      rw [h0, Real.zero_rpow hα.ne'] at h; exact lt_irrefl 0 h,
    fun h ↦ Real.rpow_pos_of_pos h α⟩

end EscortDistribution

/-! ### Generalized Gibbs Inequality for Rényi Norms -/
section RenyiGibbsNorm
variable {M : ℕ}

private lemma sum_prob_mul_escortPMF_rpow_inv_holderConj {α : ℝ} (hα : 0 < α) (p q : PMF (Fin M)) :
    ∑ i : Fin M, prob p i * prob (escortPMF hα q) i ^ (1 / holderConj α) =
      (∑ i : Fin M, prob p i * prob q i ^ (α - 1)) / renyiNorm α q ^ (α - 1) := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [prob_escortPMF_rpow_inv_holderConj, mul_div_assoc]
private lemma renyiGibbs_norm_eq_self {α : ℝ} (hα : 0 < α) (q : PMF (Fin M)) :
    (∑ i : Fin M, prob q i * prob q i ^ (α - 1)) / renyiNorm α q ^ (α - 1) = renyiNorm α q := by
  have hterm : ∀ i : Fin M, prob q i * prob q i ^ (α - 1) = prob q i ^ α := fun i ↦ by
    by_cases h0 : prob q i = 0
    · rw [h0, zero_mul, Real.zero_rpow hα.ne']
    · have hadd := Real.rpow_add (lt_of_le_of_ne (prob_nonneg q i) (Ne.symm h0)) 1 (α - 1)
      rw [Real.rpow_one] at hadd; rw [← hadd]; ring_nf
  simp_rw [hterm, ← renyiNorm_rpow hα q]
  rw [← Real.rpow_sub (renyiNorm_pos α q)]; ring_nf; exact Real.rpow_one _
private lemma escort_geom_eq_div {α : ℝ} (hα : 0 < α) (p q : PMF (Fin M)) (i : Fin M) :
    prob (escortPMF hα p) i ^ α⁻¹ * prob (escortPMF hα q) i ^ (holderConj α)⁻¹ =
      (prob p i * prob q i ^ (α - 1)) / (renyiNorm α p * renyiNorm α q ^ (α - 1)) := by
  have h1 := prob_escortPMF_rpow_inv hα p i; have h2 := prob_escortPMF_rpow_inv_holderConj hα q i
  simp only [one_div] at h1 h2; rw [h1, h2, div_mul_div_comm]
private lemma sub_alpha_geom_eq_escort_of_pos {α : ℝ} (hα0 : 0 < α) (p q : PMF (Fin M))
    {i : Fin M} (hqi : 0 < prob q i) :
    ((prob p i * prob q i ^ (α - 1)) / (renyiNorm α p * renyiNorm α q ^ (α - 1))) ^ α *
        prob (escortPMF hα0 q) i ^ (1 - α) =
      prob (escortPMF hα0 p) i := by
  have hnorm_p := renyiNorm_pos α p; have hnorm_q := renyiNorm_pos α q
  rw [prob_escortPMF hα0 q i, prob_escortPMF hα0 p i,
    Real.div_rpow (mul_nonneg (prob_nonneg p i) (Real.rpow_nonneg hqi.le _))
      (mul_nonneg hnorm_p.le (Real.rpow_nonneg hnorm_q.le _)),
    Real.div_rpow (Real.rpow_nonneg hqi.le α) (Real.rpow_nonneg hnorm_q.le α),
    Real.mul_rpow (prob_nonneg p i) (Real.rpow_nonneg hqi.le _),
    Real.mul_rpow hnorm_p.le (Real.rpow_nonneg hnorm_q.le _),
    ← Real.rpow_mul hqi.le, ← Real.rpow_mul hqi.le,
    ← Real.rpow_mul hnorm_q.le, ← Real.rpow_mul hnorm_q.le,
    div_mul_div_comm, mul_assoc (prob p i ^ α), mul_assoc (renyiNorm α p ^ α),
    ← Real.rpow_add hqi, ← Real.rpow_add hnorm_q]
  have hexp : (α - 1) * α + α * (1 - α) = 0 := by ring
  simp only [hexp, Real.rpow_zero, mul_one]

/-- **Generalized Gibbs inequality for Rényi norms (`1 < α`)**: for `α > 1` and any
`p q : PMF (Fin M)`,
`(∑ i, prob p i * prob q i ^ (α - 1)) / renyiNorm α q ^ (α - 1) ≤ renyiNorm α p`. -/
theorem renyiGibbs_norm_ge_of_one_lt {α : ℝ} (hα : 1 < α) (p q : PMF (Fin M)) :
    (∑ i : Fin M, prob p i * prob q i ^ (α - 1)) / renyiNorm α q ^ (α - 1) ≤ renyiNorm α p := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hw1 : 0 < α⁻¹ := inv_pos.mpr hα0
  have hw2 : 0 < (holderConj α)⁻¹ := inv_pos.mpr (holderConj_pos_of_one_lt hα)
  have hw : α⁻¹ + (holderConj α)⁻¹ = 1 := inv_add_inv_holderConj hα0.ne' hα.ne'
  have hle (i : Fin M) :
      (prob p i * prob q i ^ (α - 1)) / (renyiNorm α p * renyiNorm α q ^ (α - 1)) ≤
        α⁻¹ * prob (escortPMF hα0 p) i + (holderConj α)⁻¹ * prob (escortPMF hα0 q) i := by
    rw [← escort_geom_eq_div hα0 p q i]
    exact Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le
      (prob_nonneg _ i) (prob_nonneg _ i) hw
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hle i
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_prob, sum_prob, mul_one, mul_one, hw] at hsum
  have hdenom : 0 < renyiNorm α p * renyiNorm α q ^ (α - 1) :=
    mul_pos (renyiNorm_pos α p) (Real.rpow_pos_of_pos (renyiNorm_pos α q) _)
  rw [div_le_one hdenom] at hsum; rwa [div_le_iff₀ (Real.rpow_pos_of_pos (renyiNorm_pos α q) _)]

/-- For `1 < α`, equality holds in `renyiGibbs_norm_ge_of_one_lt` if and only if `p = q`. -/
theorem renyiGibbs_norm_eq_iff_of_one_lt {α : ℝ} (hα : 1 < α) (p q : PMF (Fin M)) :
    (∑ i : Fin M, prob p i * prob q i ^ (α - 1)) / renyiNorm α q ^ (α - 1) = renyiNorm α p ↔
      p = q := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ renyiGibbs_norm_eq_self (zero_lt_one.trans hα) q⟩
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hw1 : 0 < α⁻¹ := inv_pos.mpr hα0
  have hw2 : 0 < (holderConj α)⁻¹ := inv_pos.mpr (holderConj_pos_of_one_lt hα)
  have hw : α⁻¹ + (holderConj α)⁻¹ = 1 := inv_add_inv_holderConj hα0.ne' hα.ne'
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      prob (escortPMF hα0 p) i ^ α⁻¹ * prob (escortPMF hα0 q) i ^ (holderConj α)⁻¹ ≤
        α⁻¹ * prob (escortPMF hα0 p) i + (holderConj α)⁻¹ * prob (escortPMF hα0 q) i :=
    fun i _ ↦ Real.geom_mean_le_arith_mean2_weighted hw1.le hw2.le
      (prob_nonneg _ i) (prob_nonneg _ i) hw
  have hsumeq :
      ∑ i : Fin M, prob (escortPMF hα0 p) i ^ α⁻¹ * prob (escortPMF hα0 q) i ^ (holderConj α)⁻¹ =
        ∑ i : Fin M,
          (α⁻¹ * prob (escortPMF hα0 p) i + (holderConj α)⁻¹ * prob (escortPMF hα0 q) i) := by
    simp_rw [escort_geom_eq_div hα0 p q, ← Finset.sum_div]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_prob, sum_prob,
      mul_one, mul_one, hw, mul_comm (renyiNorm α p), ← div_div, heq,
      div_self (renyiNorm_pos α p).ne']
  have hpt := (Finset.sum_eq_sum_iff_of_le hle).mp hsumeq
  refine escortPMF_injective hα0 (prob_eq_of_ext fun i ↦ ?_)
  exact (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hw1 hw2
    (prob_nonneg _ i) (prob_nonneg _ i) hw).mp (hpt i (Finset.mem_univ i))

private lemma sub_alpha_pointwise_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (p q : PMF (Fin M)) (hpq : p.support ⊆ q.support) (i : Fin M) :
    prob (escortPMF hα0 p) i ≤
      α * ((prob p i * prob q i ^ (α - 1)) / (renyiNorm α p * renyiNorm α q ^ (α - 1))) +
        (1 - α) * prob (escortPMF hα0 q) i := by
  have hw2 : 0 < 1 - α := sub_pos.mpr hα1; have hw : α + (1 - α) = 1 := add_sub_cancel α 1
  have hA : 0 ≤ (prob p i * prob q i ^ (α - 1)) / (renyiNorm α p * renyiNorm α q ^ (α - 1)) :=
    div_nonneg (mul_nonneg (prob_nonneg p i) (Real.rpow_nonneg (prob_nonneg q i) _))
      (mul_nonneg (renyiNorm_nonneg α p) (Real.rpow_nonneg (renyiNorm_nonneg α q) _))
  by_cases hip : i ∈ p.support
  · have hqi : 0 < prob q i := (mem_support_iff_prob_pos q i).mp (hpq hip)
    rw [← sub_alpha_geom_eq_escort_of_pos hα0 p q hqi]
    exact Real.geom_mean_le_arith_mean2_weighted hα0.le hw2.le hA (prob_nonneg _ i) hw
  · have hpi0 : prob p i = 0 :=
      le_antisymm (not_lt.mp ((mem_support_iff_prob_pos p i).not.mp hip)) (prob_nonneg p i)
    rw [prob_escortPMF, hpi0, Real.zero_rpow hα0.ne', zero_div, zero_mul, zero_div, mul_zero,
      zero_add]
    exact mul_nonneg hw2.le (prob_nonneg _ i)

/-- **Generalized Gibbs inequality for Rényi norms (`0 < α < 1`, sharp support)**: for
`0 < α < 1` and `p q : PMF (Fin M)` with `p.support ⊆ q.support`,
`renyiNorm α p ≤ (∑ i, prob p i * prob q i ^ (α - 1)) / renyiNorm α q ^ (α - 1)`. -/
theorem renyiGibbs_norm_le_of_lt_one_of_support {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (p q : PMF (Fin M)) (hpq : p.support ⊆ q.support) :
    renyiNorm α p ≤ (∑ i : Fin M, prob p i * prob q i ^ (α - 1)) / renyiNorm α q ^ (α - 1) := by
  have hw : α + (1 - α) = 1 := add_sub_cancel α 1
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    sub_alpha_pointwise_le hα0 hα1 p q hpq i
  rw [sum_prob, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_prob,
    mul_one] at hsum
  have hsumA : 1 ≤ ∑ i : Fin M,
      (prob p i * prob q i ^ (α - 1)) / (renyiNorm α p * renyiNorm α q ^ (α - 1)) :=
    le_of_mul_le_mul_left (by linarith) hα0
  rw [← Finset.sum_div, mul_comm (renyiNorm α p), ← div_div,
    one_le_div (renyiNorm_pos α p)] at hsumA
  exact hsumA

/-- For `0 < α < 1` and `p.support ⊆ q.support`, equality holds in
`renyiGibbs_norm_le_of_lt_one_of_support` if and only if `p = q`. -/
theorem renyiGibbs_norm_eq_iff_of_lt_one_of_support {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (p q : PMF (Fin M)) (hpq : p.support ⊆ q.support) :
    (∑ i : Fin M, prob p i * prob q i ^ (α - 1)) / renyiNorm α q ^ (α - 1) = renyiNorm α p ↔
      p = q := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ renyiGibbs_norm_eq_self hα0 q⟩
  have hw2 : 0 < 1 - α := sub_pos.mpr hα1; have hw : α + (1 - α) = 1 := add_sub_cancel α 1
  let A : Fin M → ℝ := fun i ↦
    (prob p i * prob q i ^ (α - 1)) / (renyiNorm α p * renyiNorm α q ^ (α - 1))
  have hA : ∀ i, 0 ≤ A i := fun i ↦
    div_nonneg (mul_nonneg (prob_nonneg p i) (Real.rpow_nonneg (prob_nonneg q i) _))
      (mul_nonneg (renyiNorm_nonneg α p) (Real.rpow_nonneg (renyiNorm_nonneg α q) _))
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      prob (escortPMF hα0 p) i ≤ α * A i + (1 - α) * prob (escortPMF hα0 q) i :=
    fun i _ ↦ sub_alpha_pointwise_le hα0 hα1 p q hpq i
  have hsumA : ∑ i : Fin M, A i = 1 := by
    change ∑ i : Fin M,
      (prob p i * prob q i ^ (α - 1)) / (renyiNorm α p * renyiNorm α q ^ (α - 1)) = 1
    rw [← Finset.sum_div, mul_comm (renyiNorm α p), ← div_div, heq,
      div_self (renyiNorm_pos α p).ne']
  have hsumeq :
      ∑ i : Fin M, prob (escortPMF hα0 p) i =
        ∑ i : Fin M, (α * A i + (1 - α) * prob (escortPMF hα0 q) i) := by
    rw [sum_prob, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsumA, sum_prob, mul_one, mul_one, hw]
  have hpt := (Finset.sum_eq_sum_iff_of_le hle).mp hsumeq
  refine escortPMF_injective hα0 (prob_eq_of_ext fun i ↦ ?_)
  have hpti := hpt i (Finset.mem_univ i)
  by_cases hip : i ∈ p.support
  · have hqi : 0 < prob q i := (mem_support_iff_prob_pos q i).mp (hpq hip)
    have hgeom : A i ^ α * prob (escortPMF hα0 q) i ^ (1 - α) = prob (escortPMF hα0 p) i :=
      sub_alpha_geom_eq_escort_of_pos hα0 p q hqi
    have hAi : A i = prob (escortPMF hα0 q) i :=
      (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hα0 hw2
        (hA i) (prob_nonneg _ i) hw).mp (hgeom.trans hpti)
    rw [← hgeom, hAi, ← Real.rpow_add (by
      rw [prob_escortPMF]
      exact div_pos (Real.rpow_pos_of_pos hqi α) (Real.rpow_pos_of_pos (renyiNorm_pos α q) α)),
      hw, Real.rpow_one]
  · have hpi0 : prob p i = 0 :=
      le_antisymm (not_lt.mp ((mem_support_iff_prob_pos p i).not.mp hip)) (prob_nonneg p i)
    have hAi0 : A i = 0 := by dsimp [A]; rw [hpi0, zero_mul, zero_div]
    have hescp0 : prob (escortPMF hα0 p) i = 0 := by
      rw [prob_escortPMF, hpi0, Real.zero_rpow hα0.ne', zero_div]
    rw [hescp0, hAi0, mul_zero, zero_add] at hpti
    rw [hescp0]
    exact ((mul_eq_zero.mp hpti.symm).resolve_left hw2.ne').symm

/-- **Generalized Gibbs inequality for Rényi norms (`0 < α < 1`, full support)**: for
`0 < α < 1` and `p q : PMF (Fin M)` with `∀ i, 0 < prob q i`,
`renyiNorm α p ≤ (∑ i, prob p i * prob q i ^ (α - 1)) / renyiNorm α q ^ (α - 1)`. -/
theorem renyiGibbs_norm_le_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (p q : PMF (Fin M))
    (hq : ∀ i, 0 < prob q i) :
    renyiNorm α p ≤ (∑ i : Fin M, prob p i * prob q i ^ (α - 1)) / renyiNorm α q ^ (α - 1) :=
  renyiGibbs_norm_le_of_lt_one_of_support hα0 hα1 p q fun i _ ↦
    (mem_support_iff_prob_pos q i).mpr (hq i)
/-- For `0 < α < 1` and strictly positive `q`, equality holds in `renyiGibbs_norm_le_of_lt_one`
if and only if `p = q`. -/
theorem renyiGibbs_norm_eq_iff_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (p q : PMF (Fin M)) (hq : ∀ i, 0 < prob q i) :
    (∑ i : Fin M, prob p i * prob q i ^ (α - 1)) / renyiNorm α q ^ (α - 1) = renyiNorm α p ↔
      p = q :=
  renyiGibbs_norm_eq_iff_of_lt_one_of_support hα0 hα1 p q fun i _ ↦
    (mem_support_iff_prob_pos q i).mpr (hq i)

end RenyiGibbsNorm

/-! ### Generalized Gibbs Inequality for Rényi Entropies -/
section RenyiGibbsEntropy
variable {M : ℕ}

private lemma sum_prob_mul_rpow_pos_of_overlap (α : ℝ) (p q : PMF (Fin M))
    (hne : (p.support ∩ q.support).Nonempty) :
    0 < ∑ i : Fin M, prob p i * prob q i ^ (α - 1) := by
  obtain ⟨i₀, hi₀⟩ := hne
  rw [Set.mem_inter_iff, mem_support_iff_prob_pos, mem_support_iff_prob_pos] at hi₀
  exact Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (prob_nonneg p i) (Real.rpow_nonneg (prob_nonneg q i) _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀.1 (Real.rpow_pos_of_pos hi₀.2 _)⟩
private lemma sum_prob_mul_rpow_pos_of_support (α : ℝ) (p q : PMF (Fin M))
    (hpq : p.support ⊆ q.support) :
    0 < ∑ i : Fin M, prob p i * prob q i ^ (α - 1) := by
  obtain ⟨i₀, hi₀⟩ := exists_prob_pos p
  have hip : i₀ ∈ p.support := (mem_support_iff_prob_pos p i₀).mpr hi₀
  exact sum_prob_mul_rpow_pos_of_overlap α p q ⟨i₀, ⟨hip, hpq hip⟩⟩
private lemma renyiEntropy_gibbs_direct_of_escort {α : ℝ} (hα : 0 < α) (h1 : α ≠ 1)
    (p q : PMF (Fin M)) (hpos : 0 < ∑ i : Fin M, prob p i * prob q i ^ (α - 1)) :
    -holderConj α *
        Real.log (∑ i : Fin M, prob p i * prob (escortPMF hα q) i ^ (1 / holderConj α)) =
      (1 - α) * renyiEntropy α q -
        holderConj α * Real.log (∑ i : Fin M, prob p i * prob q i ^ (α - 1)) := by
  rw [sum_prob_mul_escortPMF_rpow_inv_holderConj, renyiEntropy_of_ne_one h1,
    Real.log_div hpos.ne' (Real.rpow_pos_of_pos (renyiNorm_pos α q) _).ne',
    Real.log_rpow (renyiNorm_pos α q)]
  have hsub : α - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [holderConj_def]; field_simp; ring

/-- **Generalized Gibbs inequality for Rényi entropies (sharp support)**: for `α > 0`, `α ≠ 1`,
and `p.support ⊆ q.support`,
`renyiEntropy α p ≤ -holderConj α * Real.log (∑ i, prob p i * prob (escortPMF hα q) i ^
(1 / holderConj α))`. -/
theorem renyiEntropy_le_escort_gibbs_of_support {α : ℝ} (hα : 0 < α) (h1 : α ≠ 1)
    (p q : PMF (Fin M)) (hpq : p.support ⊆ q.support) :
    renyiEntropy α p ≤
      -holderConj α *
        Real.log (∑ i : Fin M, prob p i * prob (escortPMF hα q) i ^ (1 / holderConj α)) := by
  rw [renyiEntropy_of_ne_one h1, sum_prob_mul_escortPMF_rpow_inv_holderConj]
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (renyiNorm_pos α p)
        (renyiGibbs_norm_le_of_lt_one_of_support hα hlt p q hpq))
      (neg_pos.mpr (holderConj_neg_of_lt_one hα hlt)).le
  · have hpos : 0 < (∑ i : Fin M, prob p i * prob q i ^ (α - 1)) / renyiNorm α q ^ (α - 1) :=
      div_pos (sum_prob_mul_rpow_pos_of_support α p q hpq)
        (Real.rpow_pos_of_pos (renyiNorm_pos α q) (α - 1))
    exact mul_le_mul_of_nonpos_left
      (Real.log_le_log hpos (renyiGibbs_norm_ge_of_one_lt hgt p q))
      (neg_lt_zero.mpr (holderConj_pos_of_one_lt hgt)).le
/-- Equality holds in `renyiEntropy_le_escort_gibbs_of_support` if and only if `p = q`. -/
theorem renyiEntropy_eq_escort_gibbs_iff_of_support {α : ℝ} (hα : 0 < α) (h1 : α ≠ 1)
    (p q : PMF (Fin M)) (hpq : p.support ⊆ q.support) :
    renyiEntropy α p =
      -holderConj α *
        Real.log (∑ i : Fin M, prob p i * prob (escortPMF hα q) i ^ (1 / holderConj α)) ↔
      p = q := by
  have hconj : -holderConj α ≠ 0 := by
    rw [holderConj_def]; exact neg_ne_zero.mpr (div_ne_zero hα.ne' (sub_ne_zero.mpr h1))
  have hpos : 0 < ∑ i : Fin M, prob p i * prob (escortPMF hα q) i ^ (1 / holderConj α) := by
    rw [sum_prob_mul_escortPMF_rpow_inv_holderConj]
    exact div_pos (sum_prob_mul_rpow_pos_of_support α p q hpq)
      (Real.rpow_pos_of_pos (renyiNorm_pos α q) _)
  rw [renyiEntropy_of_ne_one h1, mul_right_inj' hconj,
    Real.log_injOn_pos.eq_iff (renyiNorm_pos α p) hpos,
    sum_prob_mul_escortPMF_rpow_inv_holderConj, eq_comm]
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact renyiGibbs_norm_eq_iff_of_lt_one_of_support hα hlt p q hpq
  · exact renyiGibbs_norm_eq_iff_of_one_lt hgt p q
/-- Direct form of the generalized Gibbs inequality for Rényi entropies under
`p.support ⊆ q.support`: `H_α(p) ≤ (1 - α) H_α(q) - α' log (∑ i, p(i) q(i)^(α - 1))`. -/
theorem renyiEntropy_le_gibbs_direct_of_support {α : ℝ} (hα : 0 < α) (h1 : α ≠ 1)
    (p q : PMF (Fin M)) (hpq : p.support ⊆ q.support) :
    renyiEntropy α p ≤
      (1 - α) * renyiEntropy α q -
        holderConj α * Real.log (∑ i : Fin M, prob p i * prob q i ^ (α - 1)) :=
  (renyiEntropy_le_escort_gibbs_of_support hα h1 p q hpq).trans_eq
    (renyiEntropy_gibbs_direct_of_escort hα h1 p q (sum_prob_mul_rpow_pos_of_support α p q hpq))

/-- **Generalized Gibbs inequality for Rényi entropies (`1 < α`, nonempty overlap)**: for `1 < α`
and `(p.support ∩ q.support).Nonempty`,
`renyiEntropy α p ≤ -holderConj α * Real.log (∑ i, prob p i * prob (escortPMF _ q) i ^
(1 / holderConj α))`. -/
theorem renyiEntropy_le_escort_gibbs_of_one_lt {α : ℝ} (hα : 1 < α) (p q : PMF (Fin M))
    (hne : (p.support ∩ q.support).Nonempty) :
    renyiEntropy α p ≤
      -holderConj α *
        Real.log (∑ i : Fin M,
          prob p i * prob (escortPMF (zero_lt_one.trans hα) q) i ^ (1 / holderConj α)) := by
  have hpos : 0 < (∑ i : Fin M, prob p i * prob q i ^ (α - 1)) / renyiNorm α q ^ (α - 1) :=
    div_pos (sum_prob_mul_rpow_pos_of_overlap α p q hne)
      (Real.rpow_pos_of_pos (renyiNorm_pos α q) (α - 1))
  rw [renyiEntropy_of_ne_one hα.ne', sum_prob_mul_escortPMF_rpow_inv_holderConj]
  exact mul_le_mul_of_nonpos_left
    (Real.log_le_log hpos (renyiGibbs_norm_ge_of_one_lt hα p q))
    (neg_lt_zero.mpr (holderConj_pos_of_one_lt hα)).le
/-- Equality holds in `renyiEntropy_le_escort_gibbs_of_one_lt` if and only if `p = q`. -/
theorem renyiEntropy_eq_escort_gibbs_iff_of_one_lt {α : ℝ} (hα : 1 < α) (p q : PMF (Fin M))
    (hne : (p.support ∩ q.support).Nonempty) :
    renyiEntropy α p =
      -holderConj α *
        Real.log (∑ i : Fin M,
          prob p i * prob (escortPMF (zero_lt_one.trans hα) q) i ^ (1 / holderConj α)) ↔
      p = q := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hconj : -holderConj α ≠ 0 := by
    rw [holderConj_def]; exact neg_ne_zero.mpr (div_ne_zero hα0.ne' (sub_ne_zero.mpr hα.ne'))
  have hpos : 0 < ∑ i : Fin M, prob p i * prob (escortPMF hα0 q) i ^ (1 / holderConj α) := by
    rw [sum_prob_mul_escortPMF_rpow_inv_holderConj]
    exact div_pos (sum_prob_mul_rpow_pos_of_overlap α p q hne)
      (Real.rpow_pos_of_pos (renyiNorm_pos α q) _)
  rw [renyiEntropy_of_ne_one hα.ne', mul_right_inj' hconj,
    Real.log_injOn_pos.eq_iff (renyiNorm_pos α p) hpos,
    sum_prob_mul_escortPMF_rpow_inv_holderConj, eq_comm]
  exact renyiGibbs_norm_eq_iff_of_one_lt hα p q
/-- Direct form of the generalized Gibbs inequality for Rényi entropies (`1 < α`, nonempty overlap):
`H_α(p) ≤ (1 - α) H_α(q) - α' log (∑ i, p(i) q(i)^(α - 1))`. -/
theorem renyiEntropy_le_gibbs_direct_of_one_lt {α : ℝ} (hα : 1 < α) (p q : PMF (Fin M))
    (hne : (p.support ∩ q.support).Nonempty) :
    renyiEntropy α p ≤
      (1 - α) * renyiEntropy α q -
        holderConj α * Real.log (∑ i : Fin M, prob p i * prob q i ^ (α - 1)) :=
  (renyiEntropy_le_escort_gibbs_of_one_lt hα p q hne).trans_eq
    (renyiEntropy_gibbs_direct_of_escort (zero_lt_one.trans hα) hα.ne' p q
      (sum_prob_mul_rpow_pos_of_overlap α p q hne))

/-- **Generalized Gibbs inequality for Rényi entropies (full support)**: for `α > 0`, `α ≠ 1`,
and strictly positive `q : PMF (Fin M)`,
`renyiEntropy α p ≤ -holderConj α * Real.log (∑ i, prob p i * prob (escortPMF hα q) i ^
(1 / holderConj α))`. -/
theorem renyiEntropy_le_escort_gibbs {α : ℝ} (hα : 0 < α) (h1 : α ≠ 1) (p q : PMF (Fin M))
    (hq : ∀ i, 0 < prob q i) :
    renyiEntropy α p ≤
      -holderConj α *
        Real.log (∑ i : Fin M, prob p i * prob (escortPMF hα q) i ^ (1 / holderConj α)) :=
  renyiEntropy_le_escort_gibbs_of_support hα h1 p q fun i _ ↦
    (mem_support_iff_prob_pos q i).mpr (hq i)
/-- Equality holds in `renyiEntropy_le_escort_gibbs` if and only if `p = q`. -/
theorem renyiEntropy_eq_escort_gibbs_iff {α : ℝ} (hα : 0 < α) (h1 : α ≠ 1) (p q : PMF (Fin M))
    (hq : ∀ i, 0 < prob q i) :
    renyiEntropy α p =
      -holderConj α *
        Real.log (∑ i : Fin M, prob p i * prob (escortPMF hα q) i ^ (1 / holderConj α)) ↔
      p = q :=
  renyiEntropy_eq_escort_gibbs_iff_of_support hα h1 p q fun i _ ↦
    (mem_support_iff_prob_pos q i).mpr (hq i)
/-- Direct form of the generalized Gibbs inequality for Rényi entropies in terms of `q(x)`:
`H_α(p) ≤ (1 - α) H_α(q) - α' log (∑ i, p(i) q(i)^(α - 1))`. -/
theorem renyiEntropy_le_gibbs_direct {α : ℝ} (hα : 0 < α) (h1 : α ≠ 1) (p q : PMF (Fin M))
    (hq : ∀ i, 0 < prob q i) :
    renyiEntropy α p ≤
      (1 - α) * renyiEntropy α q -
        holderConj α * Real.log (∑ i : Fin M, prob p i * prob q i ^ (α - 1)) :=
  renyiEntropy_le_gibbs_direct_of_support hα h1 p q fun i _ ↦
    (mem_support_iff_prob_pos q i).mpr (hq i)

end RenyiGibbsEntropy

/-! ### Case-1 Erratum Counterexamples and Standing-Hypothesis Non-Vacuity Witness -/

section ErratumAndNonvacuity

/-- The nonincreasing strictly positive binary probability distribution `p_0 = (3/4, 1/4)` on
`Fin 2`. -/
def erratumPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (if i = 0 then (3 / 4 : ℝ) else 1 / 4)) (by
    rw [Fin.sum_univ_two]; simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num)
/-- Definitional unfolding of `erratumPMF`. -/
lemma erratumPMF_def :
    erratumPMF =
      PMF.ofFintype (fun i ↦ ENNReal.ofReal (if i = 0 then (3 / 4 : ℝ) else 1 / 4)) (by
        rw [Fin.sum_univ_two]; simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff]
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num) := by
  rw [erratumPMF]
/-- Pointwise `ℝ≥0∞` evaluation of `erratumPMF`. -/
@[simp, grind =]
lemma erratumPMF_apply (i : Fin 2) :
    erratumPMF i = ENNReal.ofReal (if i = 0 then (3 / 4 : ℝ) else 1 / 4) := by
  rw [erratumPMF_def, PMF.ofFintype_apply]
/-- Real probability mass of `erratumPMF` at `i : Fin 2`. -/
@[grind =]
theorem prob_erratumPMF (i : Fin 2) :
    prob erratumPMF i = if i = 0 then (3 / 4 : ℝ) else 1 / 4 := by
  rw [prob_def, erratumPMF_apply]
  exact ENNReal.toReal_ofReal (by split_ifs <;> norm_num)
private lemma erratumPMF_ne_uniformFintype : erratumPMF ≠ PMF.uniformFintype (Fin 2) := by
  intro h; have h0 : prob erratumPMF 0 = prob (PMF.uniformFintype (Fin 2)) 0 := by rw [h]
  rw [prob_erratumPMF, prob_uniformFintype] at h0; norm_num at h0

/-- **Erratum counterexample for `0 < α < 1`**: at `α = 1/2`, the nonincreasing strictly positive
binary PMFs `p_0 = (3/4, 1/4)` and `q_0 = (1/2, 1/2)` satisfy `renyiNorm (1/2) p_0 <
(∑ i, prob p_0 i * prob q_0 i ^ (1/2 - 1)) / renyiNorm (1/2) q_0 ^ (1/2 - 1)`, refuting the `≥`
direction for `0 < α < 1`. -/
theorem not_renyiGibbs_norm_ge_of_lt_one_counterexample :
    renyiNorm (1 / 2 : ℝ) erratumPMF <
      (∑ i : Fin 2, prob erratumPMF i * prob (PMF.uniformFintype (Fin 2)) i ^ ((1 / 2 : ℝ) - 1)) /
        renyiNorm (1 / 2 : ℝ) (PMF.uniformFintype (Fin 2)) ^ ((1 / 2 : ℝ) - 1) := by
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hq : ∀ i : Fin 2, 0 < prob (PMF.uniformFintype (Fin 2)) i := fun i ↦ by
    rw [prob_uniformFintype]; norm_num
  refine lt_of_le_of_ne (renyiGibbs_norm_le_of_lt_one hα0 hα1 erratumPMF _ hq) fun heq ↦
    erratumPMF_ne_uniformFintype
      ((renyiGibbs_norm_eq_iff_of_lt_one hα0 hα1 erratumPMF _ hq).mp heq.symm)

/-- **Erratum counterexample for `1 < α`**: at `α = 2`, the nonincreasing strictly positive
binary PMFs `p_0 = (3/4, 1/4)` and `q_0 = (1/2, 1/2)` satisfy
`(∑ i, prob p_0 i * prob q_0 i ^ (2 - 1)) / renyiNorm 2 q_0 ^ (2 - 1) < renyiNorm 2 p_0`,
refuting the `≤` direction for `α > 1`. -/
theorem not_renyiGibbs_norm_le_of_one_lt_counterexample :
    (∑ i : Fin 2, prob erratumPMF i * prob (PMF.uniformFintype (Fin 2)) i ^ ((2 : ℝ) - 1)) /
      renyiNorm 2 (PMF.uniformFintype (Fin 2)) ^ ((2 : ℝ) - 1) < renyiNorm 2 erratumPMF := by
  have hα : (1 : ℝ) < 2 := by norm_num
  refine lt_of_le_of_ne (renyiGibbs_norm_ge_of_one_lt hα erratumPMF _) fun heq ↦
    erratumPMF_ne_uniformFintype ((renyiGibbs_norm_eq_iff_of_one_lt hα erratumPMF _).mp heq)

/-- **Non-vacuity witness** verifying that `(M = 2, erratumPMF, PMF.uniformFintype (Fin 2))`
jointly satisfies all standing and local hypotheses of the generalized Gibbs inequality:
both distributions are nonincreasing on `Fin 2`, have strictly positive masses (hence full and
nested supports), and are distinct. -/
theorem nonvacuity_renyiGibbs :
    IsNonincreasingPMF erratumPMF ∧
      IsNonincreasingPMF (PMF.uniformFintype (Fin 2)) ∧
      (∀ i : Fin 2, 0 < prob erratumPMF i) ∧
      (∀ i : Fin 2, 0 < prob (PMF.uniformFintype (Fin 2)) i) ∧
      erratumPMF.support ⊆ (PMF.uniformFintype (Fin 2)).support ∧
      erratumPMF ≠ PMF.uniformFintype (Fin 2) := by
  have hp_pos : ∀ i : Fin 2, 0 < prob erratumPMF i := fun i ↦ by
    fin_cases i
    · rw [prob_erratumPMF]; norm_num
    · rw [prob_erratumPMF]; norm_num
  have hq_pos : ∀ i : Fin 2, 0 < prob (PMF.uniformFintype (Fin 2)) i := fun i ↦ by
    rw [prob_uniformFintype]; norm_num
  refine ⟨?_, ?_, hp_pos, hq_pos, ?_, erratumPMF_ne_uniformFintype⟩
  · rw [isNonincreasingPMF_iff]; intro i j hij
    fin_cases i <;> fin_cases j
    · simp
    · rw [prob_erratumPMF, prob_erratumPMF]; norm_num
    · exact absurd hij (by decide)
    · simp
  · rw [isNonincreasingPMF_iff]; intro i j _; simp
  · intro i _; exact (mem_support_iff_prob_pos _ i).mpr (hq_pos i)
end ErratumAndNonvacuity
end Papers.arxiv_2401_17057
