module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege C. Kaya, Abolfazl Hashemi, "Localized
   Distributional Robustness in Submodular Multi-Task Subset Selection", arXiv:2404.03759 (v1),
   https://arxiv.org/abs/2404.03759v1, DOI: https://doi.org/10.1109/TSP.2024.3492165. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03759.Defs
public import Papers.arxiv_2404_03759.KLDuality
public import Papers.arxiv_2404_03759.KLAsymptotics
public import Papers.arxiv_2404_03759.KLHardSoftConcavity

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong Duality, Unique KKT Multiplier, and Simplex Interpolation Bounds

Formalization of hard- vs. soft-constrained strong KL duality, continuity and boundary limits of
`λ ↦ D_KL(P*(λ) ‖ Q)`, unique KKT multiplier existence (`\eqref{eq:therelation}`), global strong
duality `hardKlInnerInf = sSup hardKlDualObj`, and simplex interpolation inequalities from
Section 1 (`\eqref{robust-first}`–`\eqref{robust-weighted-avg}`, Figure 1 `\label{fig:simplex}`)
and Section 4 (`L571–613`) of *Localized Distributional Robustness in Submodular Multi-Task Subset
Selection* (`arXiv:2404.03759v1`).

## Main declarations

* **Strong duality & KKT correspondence**: `hardKlInnerInf_eq_of_finKlDiv_eq`,
  `isGreatest_hardKlDualObj_of_finKlDiv_eq`, `continuousOn_finKlDiv_gibbsDist`,
  `tendsto_finKlDiv_gibbsDist_atTop`, `tendsto_finKlDiv_gibbsDist_nhdsGT_zero`,
  `finKlDiv_gibbsDist_lt_neg_log_qMinMass`, `existsUnique_lam_finKlDiv_eq`,
  `hardKlInnerInf_eq_sSup_hardKlDualObj`.
* **Simplex interpolation bounds (`\eqref{robust-first}`–`\eqref{robust-weighted-avg}`, Fig. 1)**:
  `isProbDist_uniformDist`, `sum_uniformDist_mul`, `isLeast_simplex_expect_eq_inf'`,
  `inf'_le_hardKlInnerInf_le_ref_expect`, `inf'_le_robustObj_le_ref_expect`.

## Source correspondence

* `main.tex` (`arXiv:2404.03759v1`):
  Section 1 (`\eqref{robust-first}`–`\eqref{robust-weighted-avg}`, Figure 1 `\label{fig:simplex}`)
  and Section 4 (`\eqref{eq:trueLagrange}`–`\eqref{eq:therelation}`, `L571–613`).

## Formalization Notes

* `λ ↦ D_KL(P*(λ) ‖ Q)` maps `(0, ∞)` strictly decreasingly onto `(0, -log Q_min)` when `f · S` is
  non-constant on `{i | 0 < Q i}`, so for `R ≥ -log Q_min` (or constant `f · S` on `supp Q` with
  `R > 0`) there is no finite `λ* > 0` solving `\eqref{eq:therelation}` and the dual supremum is
  attained in the limit `λ → 0⁺`.
-/

public section

namespace Papers.arxiv_2404_03759

open Filter ProbabilityTheory Set
open scoped BigOperators Topology

/-! ### Strong duality, unique KKT multiplier, and simplex bounds -/

section StrongDualityAndSimplex

variable {ι E : Type*}

/-- **Strong duality at a KKT stationarity point**: if `0 < lam₀` satisfies
`finKlDiv (gibbsDist f Q lam₀ S) Q = R` (equivalently `hardKlDualDeriv f Q R S lam₀ = 0`), then
`gibbsDist f Q lam₀ S` is feasible for `finKlAmbiguitySet Q R`, attains `hardKlInnerInf f Q R S`,
and matches `hardKlDualObj f Q R S lam₀`. -/
theorem hardKlInnerInf_eq_of_finKlDiv_eq [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) {R lam₀ : ℝ} (hlam₀ : 0 < lam₀) (S : Finset E)
    (hkl : finKlDiv (gibbsDist f Q lam₀ S) Q = R) :
    gibbsDist f Q lam₀ S ∈ finKlAmbiguitySet Q R ∧
      IsLeast ((fun P : ι → ℝ ↦ ∑ i : ι, P i * f i S) '' finKlAmbiguitySet Q R)
        (∑ i : ι, gibbsDist f Q lam₀ S i * f i S) ∧
      hardKlInnerInf f Q R S = hardKlDualObj f Q R S lam₀ ∧
      hardKlDualObj f Q R S lam₀ = ∑ i : ι, gibbsDist f Q lam₀ S i * f i S := by
  set P₀ := gibbsDist f Q lam₀ S
  have hmem : P₀ ∈ finKlAmbiguitySet Q R :=
    mem_finKlAmbiguitySet_iff.mpr
      ⟨isProbDist_gibbsDist f hQ lam₀ S, fun i ↦ gibbsDist_absolutelyContinuous f Q lam₀ S, hkl.le⟩
  have hdual_eq : hardKlDualObj f Q R S lam₀ = ∑ i : ι, P₀ i * f i S := by
    rw [hardKlDualObj_apply, ← klInnerObj_gibbsDist f hQ hlam₀.ne' S, klInnerObj_apply, hkl]
    ring
  have hleast : IsLeast ((fun P : ι → ℝ ↦ ∑ i : ι, P i * f i S) '' finKlAmbiguitySet Q R)
      (∑ i : ι, P₀ i * f i S) := by
    refine ⟨⟨P₀, hmem, rfl⟩, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    rw [← hdual_eq]
    exact hardKlDualObj_le_sum_mul hQ hP hlam₀ S
  have hinf_eq : hardKlInnerInf f Q R S = ∑ i : ι, P₀ i * f i S := by
    rw [hardKlInnerInf_def]
    exact hleast.csInf_eq
  exact ⟨hmem, hleast, hinf_eq.trans hdual_eq.symm, hdual_eq⟩

/-- **Dual maximization attainment**: when `0 < lam₀` solves
`finKlDiv (gibbsDist f Q lam₀ S) Q = R`, `lam₀` maximizes `hardKlDualObj f Q R S` over
`Set.Ioi 0` with maximum `hardKlInnerInf f Q R S`. -/
theorem isGreatest_hardKlDualObj_of_finKlDiv_eq [Fintype ι] (f : ι → Finset E → ℝ)
    {Q : ι → ℝ} (hQ : IsProbDist Q) {R lam₀ : ℝ} (hlam₀ : 0 < lam₀) (S : Finset E)
    (hkl : finKlDiv (gibbsDist f Q lam₀ S) Q = R) :
    IsGreatest (hardKlDualObj f Q R S '' Set.Ioi 0) (hardKlInnerInf f Q R S) := by
  have hstrong := hardKlInnerInf_eq_of_finKlDiv_eq f hQ hlam₀ S hkl
  have hR_nn : 0 ≤ R := hkl ▸ finKlDiv_nonneg (isProbDist_gibbsDist f hQ lam₀ S) hQ
    fun i ↦ gibbsDist_absolutelyContinuous f Q lam₀ S
  refine ⟨⟨lam₀, hlam₀, hstrong.2.2.1.symm⟩, ?_⟩
  rintro _ ⟨lam, hlam, rfl⟩
  exact hardKlDualObj_le_hardKlInnerInf f hQ hR_nn hlam S

/-- `λ ↦ finKlDiv (gibbsDist f Q lam S) Q` is continuous on `(0, ∞)`. -/
theorem continuousOn_finKlDiv_gibbsDist [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (S : Finset E) :
    ContinuousOn (fun lam : ℝ ↦ finKlDiv (gibbsDist f Q lam S) Q) (Set.Ioi 0) := by
  intro lam hlam
  have hcont_P : ∀ i : ι, ContinuousAt (fun l : ℝ ↦ gibbsDist f Q l S i) lam := fun i ↦ by
    have hnum : ContinuousAt (fun l : ℝ ↦ Q i * Real.exp (-f i S / l)) lam :=
      continuousAt_const.mul (continuousAt_const.div continuousAt_id hlam.ne').rexp
    have hden : ContinuousAt (fun l : ℝ ↦ ∑ j : ι, Q j * Real.exp (-f j S / l)) lam :=
      tendsto_finsetSum Finset.univ fun j _ ↦
        continuousAt_const.mul (continuousAt_const.div continuousAt_id hlam.ne').rexp
    exact (hnum.div hden (gibbsPartition_pos f hQ lam S).ne').congr
      (Eventually.of_forall fun l ↦ by simp [gibbsDist_apply])
  have hcont_sum : ContinuousAt (fun l : ℝ ↦ finKlDiv (gibbsDist f Q l S) Q) lam := by
    simp_rw [finKlDiv_apply]
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    by_cases hQi : 0 < Q i
    · have hP_ne : ∀ l : ℝ, gibbsDist f Q l S i ≠ 0 := fun l ↦
        ((gibbsDist_pos_iff f hQ l S i).mpr hQi).ne'
      have hterm := (hcont_P i).mul (((hcont_P i).div_const (Q i)).log
        (div_ne_zero (hP_ne lam) hQi.ne'))
      exact hterm.congr (Eventually.of_forall fun l ↦ (ite_eq_right (hP_ne l)).symm)
    · have hQi0 : Q i = 0 := le_antisymm (not_lt.mp hQi) (hQ.nonneg i)
      refine (continuousAt_const (y := (0 : ℝ))).congr (Eventually.of_forall fun l ↦ ?_)
      simp [hQi0]
  exact hcont_sum.continuousWithinAt

/-- As `λ → ∞`, `finKlDiv (gibbsDist f Q lam S) Q` converges to `0`. -/
theorem tendsto_finKlDiv_gibbsDist_atTop [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (S : Finset E) :
    Tendsto (fun lam : ℝ ↦ finKlDiv (gibbsDist f Q lam S) Q) atTop (𝓝 0) := by
  simp_rw [finKlDiv_apply]
  have h0 : (0 : ℝ) = ∑ _i : ι, (0 : ℝ) := by simp
  conv_rhs => rw [h0]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
  by_cases hQi : 0 < Q i
  · have hP_ne : ∀ lam : ℝ, gibbsDist f Q lam S i ≠ 0 := fun lam ↦
      ((gibbsDist_pos_iff f hQ lam S i).mpr hQi).ne'
    have hP_lim := tendsto_gibbsDist_atTop f hQ S i
    have hdiv : Tendsto (fun lam : ℝ ↦ gibbsDist f Q lam S i / Q i) atTop (𝓝 1) := by
      simpa [div_self hQi.ne'] using hP_lim.div_const (Q i)
    have hlog : Tendsto (fun lam : ℝ ↦ Real.log (gibbsDist f Q lam S i / Q i)) atTop (𝓝 0) := by
      rw [← Real.log_one]
      exact (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
    have hmul : Tendsto (fun lam : ℝ ↦ gibbsDist f Q lam S i *
        Real.log (gibbsDist f Q lam S i / Q i)) atTop (𝓝 0) := by
      simpa using hP_lim.mul hlog
    exact hmul.congr fun lam ↦ (ite_eq_right (hP_ne lam)).symm
  · have hQi0 : Q i = 0 := le_antisymm (not_lt.mp hQi) (hQ.nonneg i)
    refine tendsto_const_nhds.congr fun lam ↦ ?_
    simp [hQi0]

private lemma qMinMass_pos [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ} (hQ : IsProbDist Q)
    (S : Finset E) :
    0 < ∑ j : ι,
      {k : ι | f k S = sInf ((fun j : ι ↦ f j S) '' {j : ι | 0 < Q j})}.indicator Q j := by
  obtain ⟨i₀, hi₀_pos, hi₀_eq⟩ := exists_min_on_support f hQ S
  set m : ℝ := sInf ((fun j : ι ↦ f j S) '' {j : ι | 0 < Q j})
  have hle : Q i₀ ≤ ∑ j : ι, {k : ι | f k S = m}.indicator Q j := by
    have hs := Finset.single_le_sum (f := {k : ι | f k S = m}.indicator Q)
      (fun j _ ↦ Set.indicator_nonneg (fun k _ ↦ hQ.nonneg k) j) (Finset.mem_univ i₀)
    rwa [Set.indicator_of_mem (show i₀ ∈ {k : ι | f k S = m} from hi₀_eq)] at hs
  exact hi₀_pos.trans_le hle

/-- As `λ → 0⁺`, `finKlDiv (gibbsDist f Q lam S) Q` converges to `-log Q_min`, where `Q_min` is
the `Q`-mass of the minimizers of `f · S` on the support `{i | 0 < Q i}`. -/
theorem tendsto_finKlDiv_gibbsDist_nhdsGT_zero [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (S : Finset E) :
    let m : ℝ := sInf ((fun j : ι ↦ f j S) '' {j : ι | 0 < Q j})
    let qMinMass : ℝ := ∑ j : ι, {k : ι | f k S = m}.indicator Q j
    Tendsto (fun lam : ℝ ↦ finKlDiv (gibbsDist f Q lam S) Q) (𝓝[>] 0)
      (𝓝 (-Real.log qMinMass)) := by
  intro m qMinMass
  obtain ⟨i₀, hi₀_pos, hi₀_eq⟩ := exists_min_on_support f hQ S
  have hqMin_pos : 0 < qMinMass := qMinMass_pos f hQ S
  let Zm : ℝ → ℝ := fun lam ↦ ∑ j : ι, Q j * Real.exp (-(f j S - m) / lam)
  have hZ_eq : ∀ lam : ℝ,
      (∑ k : ι, Q k * Real.exp (-f k S / lam)) = Real.exp (-m / lam) * Zm lam := fun lam ↦ by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hZm_lim : Tendsto Zm (𝓝[>] 0) (𝓝 qMinMass) := by
    simp_rw [Zm, qMinMass]
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    by_cases hQj : 0 < Q j
    · by_cases hfj : f j S = m
      · simp [hfj]
      · have hgt : m < f j S :=
          lt_of_le_of_ne (le_of_mem_support_sInf f Q S hQj) (Ne.symm hfj)
        have hexp : Tendsto (fun lam : ℝ ↦ Q j * Real.exp (-(f j S - m) / lam))
            (𝓝[>] 0) (𝓝 0) := by
          simpa using (tendsto_const_nhds.mul (tendsto_exp_neg_div_nhdsGT_zero (sub_pos.mpr hgt)))
        simpa [Set.indicator_of_notMem (show j ∉ {k : ι | f k S = m} from hfj)] using hexp
    · have hQj0 : Q j = 0 := le_antisymm (not_lt.mp hQj) (hQ.nonneg j)
      simp [Set.indicator_apply, hQj0]
  have hsum_terms :
      Tendsto (fun lam : ℝ ↦ ∑ j : ι, gibbsDist f Q lam S j * (f j S - m) / lam)
        (𝓝[>] 0) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _j : ι, (0 : ℝ) := by simp
    conv_rhs => rw [h0]
    refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
    by_cases hQj : 0 < Q j
    · by_cases hfj : f j S = m
      · simp [hfj]
      · have hgap : 0 < f j S - m :=
          sub_pos.mpr (lt_of_le_of_ne (le_of_mem_support_sInf f Q S hQj) (Ne.symm hfj))
        have hbound :
            Tendsto (fun lam : ℝ ↦ (Q j / Q i₀) *
                (((f j S - m) / lam) * Real.exp (-(f j S - m) / lam)))
              (𝓝[>] 0) (𝓝 0) := by
          simpa using tendsto_const_nhds.mul (tendsto_div_mul_exp_neg_nhdsGT_zero hgap)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
        · filter_upwards [self_mem_nhdsWithin] with lam hlam
          exact div_nonneg (mul_nonneg (gibbsDist_nonneg f hQ lam S j) hgap.le) hlam.le
        · filter_upwards [self_mem_nhdsWithin] with lam hlam
          have hm_eq : m = f i₀ S := hi₀_eq.symm
          have hden_ge : Q i₀ * Real.exp (-m / lam) ≤ ∑ k : ι, Q k * Real.exp (-f k S / lam) := by
            rw [hm_eq]
            exact Finset.single_le_sum (f := fun k ↦ Q k * Real.exp (-f k S / lam))
              (fun k _ ↦ mul_nonneg (hQ.nonneg k) (Real.exp_pos _).le) (Finset.mem_univ i₀)
          have hden_pos : 0 < Q i₀ * Real.exp (-m / lam) := mul_pos hi₀_pos (Real.exp_pos _)
          rw [gibbsDist_apply, mul_div_assoc]
          have hP_le := div_le_div_of_nonneg_left
            (mul_nonneg (hQ.nonneg j) (Real.exp_pos (-f j S / lam)).le) hden_pos hden_ge
          have hstep := mul_le_mul_of_nonneg_right hP_le (div_nonneg hgap.le hlam.le)
          refine hstep.trans_eq ?_
          rw [mul_div_mul_comm, ← Real.exp_sub,
            show -f j S / lam - -m / lam = -(f j S - m) / lam by ring]
          ring
    · have hQj0 : Q j = 0 := le_antisymm (not_lt.mp hQj) (hQ.nonneg j)
      refine tendsto_const_nhds.congr fun lam ↦ ?_
      rw [gibbsDist_absolutelyContinuous f Q lam S hQj0, zero_mul, zero_div]
  have hid : ∀ lam : ℝ,
      finKlDiv (gibbsDist f Q lam S) Q =
        -(∑ j : ι, gibbsDist f Q lam S j * (f j S - m) / lam) - Real.log (Zm lam) := by
    intro lam
    have hZm_pos : 0 < Zm lam := by
      have hZ_pos : 0 < ∑ k : ι, Q k * Real.exp (-f k S / lam) := gibbsPartition_pos f hQ lam S
      rw [hZ_eq] at hZ_pos
      exact (mul_pos_iff.mp hZ_pos).resolve_right (fun ⟨h1, _⟩ ↦ (Real.exp_pos _).not_gt h1) |>.2
    rw [finKlDiv_apply]
    have hlog_Z : Real.log (Zm lam) = ∑ j : ι, gibbsDist f Q lam S j * Real.log (Zm lam) := by
      rw [← Finset.sum_mul, sum_gibbsDist f hQ lam S, one_mul]
    rw [hlog_Z, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hPj0
    · rw [hPj0]
      ring
    · have hQj_pos : 0 < Q j :=
        lt_of_le_of_ne (hQ.nonneg j) (Ne.symm fun h ↦
          hPj0 ((gibbsDist_eq_zero_iff f hQ lam S j).mpr h))
      have hdiv : gibbsDist f Q lam S j / Q j = Real.exp (-(f j S - m) / lam) / Zm lam := by
        rw [gibbsDist_div_ref f Q lam S hQj_pos.ne', hZ_eq,
          show -f j S / lam = -m / lam + -(f j S - m) / lam by ring, Real.exp_add,
          mul_div_mul_left _ _ (Real.exp_ne_zero _)]
      rw [hdiv, Real.log_div (Real.exp_ne_zero _) hZm_pos.ne', Real.log_exp]
      ring
  have hlog_Zm : Tendsto (fun lam : ℝ ↦ -Real.log (Zm lam)) (𝓝[>] 0) (𝓝 (-Real.log qMinMass)) :=
    ((Real.continuousAt_log hqMin_pos.ne').tendsto.comp hZm_lim).neg
  have hlim := hsum_terms.neg.add hlog_Zm
  simp only [neg_zero, zero_add] at hlim
  exact hlim.congr fun lam ↦ (by rw [hid lam, sub_eq_add_neg])

/-- Strict upper bound on the KL radius of `gibbsDist`: when `f · S` is non-constant on
`{i | 0 < Q i}`, for every `lam > 0` we have `finKlDiv (gibbsDist f Q lam S) Q < -log Q_min`. -/
theorem finKlDiv_gibbsDist_lt_neg_log_qMinMass [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (S : Finset E)
    (hnc : ∃ i j : ι, 0 < Q i ∧ 0 < Q j ∧ f i S ≠ f j S) {lam : ℝ} (hlam : 0 < lam) :
    let m : ℝ := sInf ((fun j : ι ↦ f j S) '' {j : ι | 0 < Q j})
    let qMinMass : ℝ := ∑ j : ι, {k : ι | f k S = m}.indicator Q j
    finKlDiv (gibbsDist f Q lam S) Q < -Real.log qMinMass := by
  intro m qMinMass
  have hstrict := strictAntiOn_finKlDiv_gibbsDist f hQ S hnc
  have hlim := tendsto_finKlDiv_gibbsDist_nhdsGT_zero f hQ S
  dsimp only at hlim
  set L : ℝ := finKlDiv (gibbsDist f Q (lam / 2) S) Q
  have hlt : finKlDiv (gibbsDist f Q lam S) Q < L :=
    hstrict (div_pos hlam zero_lt_two) hlam (half_lt_self hlam)
  have hle : L ≤ -Real.log qMinMass := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hlam)] with l hl
    exact (hstrict hl.1 (div_pos hlam zero_lt_two) hl.2).le
  exact hlt.trans_le hle

/-- **Existence and uniqueness of the dual optimal multiplier `λ* > 0`**: whenever `f · S` is
non-constant on `{i | 0 < Q i}` and `0 < R < -Real.log qMinMass`, there is a unique `lam > 0`
solving `finKlDiv (gibbsDist f Q lam S) Q = R` (equivalently `hardKlDualDeriv f Q R S lam = 0`).
-/
theorem existsUnique_lam_finKlDiv_eq [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (S : Finset E)
    (hnc : ∃ i j : ι, 0 < Q i ∧ 0 < Q j ∧ f i S ≠ f j S) {R : ℝ} (hR0 : 0 < R)
    (hR_lt : R <
      -Real.log (∑ i : ι,
        {k : ι | f k S = sInf ((fun j : ι ↦ f j S) '' {j : ι | 0 < Q j})}.indicator Q i)) :
    ∃! lam : ℝ, 0 < lam ∧ finKlDiv (gibbsDist f Q lam S) Q = R := by
  have hlim0 := tendsto_finKlDiv_gibbsDist_nhdsGT_zero f hQ S
  have hlim_top := tendsto_finKlDiv_gibbsDist_atTop f hQ S
  obtain ⟨a, ha_gt, ha_pos⟩ := ((hlim0.eventually (Ioi_mem_nhds hR_lt)).and
    self_mem_nhdsWithin).exists
  obtain ⟨b, hb_lt, hb_gt⟩ := ((hlim_top.eventually (Iio_mem_nhds hR0)).and
    (Filter.eventually_gt_atTop a)).exists
  have hcont : ContinuousOn (fun lam : ℝ ↦ finKlDiv (gibbsDist f Q lam S) Q) (Icc a b) :=
    (continuousOn_finKlDiv_gibbsDist f hQ S).mono fun _ hx ↦ ha_pos.trans_le hx.1
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc' hb_gt.le hcont ⟨hb_lt.le, ha_gt.le⟩
  refine ⟨lam, ⟨ha_pos.trans_le hlam_mem.1, hlam_eq⟩, ?_⟩
  rintro lam' ⟨hlam'_pos, hlam'_eq⟩
  exact (strictAntiOn_finKlDiv_gibbsDist f hQ S hnc).injOn hlam'_pos
    (ha_pos.trans_le hlam_mem.1) (hlam'_eq.trans hlam_eq.symm)

private lemma supportMin_le_sSup_hardKlDualObj [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) (R : ℝ) (S : Finset E)
    (hbd : BddAbove (hardKlDualObj f Q R S '' Set.Ioi 0)) :
    sInf ((fun j : ι ↦ f j S) '' {j : ι | 0 < Q j}) ≤
      sSup (hardKlDualObj f Q R S '' Set.Ioi 0) := by
  set m : ℝ := sInf ((fun j : ι ↦ f j S) '' {j : ι | 0 < Q j})
  have hlim : Tendsto (hardKlDualObj f Q R S) (𝓝[>] 0) (𝓝 m) := by
    have h1 := tendsto_robustObj_nhdsGT_zero f hQ S
    have hid : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id.tendsto
    have h2 : Tendsto (fun lam : ℝ ↦ lam * R) (𝓝[>] 0) (𝓝 0) := by
      simpa using hid.mul_const R
    simpa [sub_zero] using (h1.sub h2).congr fun lam ↦ (hardKlDualObj_apply f Q R S lam).symm
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨lam, hlam_lt, hlam_pos⟩ :=
    ((hlim.eventually (Ioo_mem_nhds (by linarith : m - ε < m) (by linarith : m < m + ε))).and
      self_mem_nhdsWithin).exists
  have hsup_ge := le_csSup hbd ⟨lam, hlam_pos, rfl⟩
  linarith [hlam_lt.1]

/-- **Global strong duality**: for every `0 ≤ R` and probability distribution `Q`,
`hardKlInnerInf f Q R S = sSup (hardKlDualObj f Q R S '' Set.Ioi 0)`. -/
theorem hardKlInnerInf_eq_sSup_hardKlDualObj [Fintype ι] (f : ι → Finset E → ℝ) {Q : ι → ℝ}
    (hQ : IsProbDist Q) {R : ℝ} (hR : 0 ≤ R) (S : Finset E) :
    hardKlInnerInf f Q R S = sSup (hardKlDualObj f Q R S '' Set.Ioi 0) := by
  have himg_ne : (hardKlDualObj f Q R S '' Set.Ioi 0).Nonempty :=
    ⟨hardKlDualObj f Q R S 1, 1, zero_lt_one, rfl⟩
  have hRmax_bd : BddAbove (hardKlDualObj f Q R S '' Set.Ioi 0) :=
    ⟨hardKlInnerInf f Q R S, by
      rintro _ ⟨lam, hlam, rfl⟩
      exact hardKlDualObj_le_hardKlInnerInf f hQ hR hlam S⟩
  refine le_antisymm ?_ (csSup_le himg_ne ?_)
  · set m : ℝ := sInf ((fun j : ι ↦ f j S) '' {j : ι | 0 < Q j})
    set qMinMass : ℝ := ∑ j : ι, {k : ι | f k S = m}.indicator Q j
    by_cases hconst : ∀ i j : ι, 0 < Q i → 0 < Q j → f i S = f j S
    · obtain ⟨i₀, hi₀_pos, hi₀_eq⟩ := exists_min_on_support f hQ S
      have heq_m : ∀ P ∈ finKlAmbiguitySet Q R, ∑ i : ι, P i * f i S = m := fun P hP ↦ by
        obtain ⟨hP_prob, hPQ, _⟩ := mem_finKlAmbiguitySet_iff.mp hP
        have hterm : ∀ i : ι, P i * f i S = P i * m := fun i ↦ by
          by_cases hQi : 0 < Q i
          · dsimp only [m]
            rw [← hi₀_eq, hconst i i₀ hQi hi₀_pos]
          · have hQi0 : Q i = 0 := le_antisymm (not_lt.mp hQi) (hQ.nonneg i)
            simp [hPQ i hQi0]
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul, hP_prob.sum_eq_one, one_mul]
      have hinf_eq_m : hardKlInnerInf f Q R S = m := by
        rw [hardKlInnerInf_def]
        exact IsLeast.csInf_eq ⟨⟨Q, self_mem_finKlAmbiguitySet hQ hR,
          heq_m Q (self_mem_finKlAmbiguitySet hQ hR)⟩, fun _ ⟨P, hP, heq⟩ ↦ heq ▸ (heq_m P hP).ge⟩
      rw [hinf_eq_m]
      exact supportMin_le_sSup_hardKlDualObj f hQ R S hRmax_bd
    · push Not at hconst
      rcases hR.eq_or_lt with rfl | hR_pos
      · have hinf_eq : hardKlInnerInf f Q 0 S = ∑ i : ι, Q i * f i S := by
          rw [hardKlInnerInf_def]
          refine IsLeast.csInf_eq ⟨⟨Q, self_mem_finKlAmbiguitySet hQ le_rfl, rfl⟩, ?_⟩
          rintro _ ⟨P, hP, rfl⟩
          obtain ⟨hP_prob, hPQ, hkl0⟩ := mem_finKlAmbiguitySet_iff.mp hP
          have hkl_eq0 : finKlDiv P Q = 0 := le_antisymm hkl0 (finKlDiv_nonneg hP_prob hQ hPQ)
          rw [(finKlDiv_eq_zero_iff hP_prob hQ hPQ).mp hkl_eq0]
        rw [hinf_eq]
        have hlim := tendsto_robustObj_atTop f hQ S
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨lam, hlam_lt, hlam_pos⟩ :=
          ((hlim.eventually (Ioo_mem_nhds (by linarith : ∑ i, Q i * f i S - ε < ∑ i, Q i * f i S)
            (by linarith : ∑ i, Q i * f i S < ∑ i, Q i * f i S + ε))).and
            (Filter.eventually_gt_atTop (0 : ℝ))).exists
        have hsup_ge := le_csSup hRmax_bd ⟨lam, hlam_pos, rfl⟩
        simp only [hardKlDualObj_apply, mul_zero, sub_zero] at hsup_ge
        linarith [hlam_lt.1]
      · by_cases hR_lt : R < -Real.log qMinMass
        · obtain ⟨lam₀, ⟨hlam₀, hkl₀⟩, _⟩ :=
            existsUnique_lam_finKlDiv_eq f hQ S hconst hR_pos hR_lt
          exact le_csSup hRmax_bd (isGreatest_hardKlDualObj_of_finKlDiv_eq f hQ hlam₀ S hkl₀).1
        · have hge : -Real.log qMinMass ≤ R := not_lt.mp hR_lt
          have hqMin_pos : 0 < qMinMass := qMinMass_pos f hQ S
          let Pmin : ι → ℝ := fun i ↦ {k : ι | f k S = m}.indicator Q i / qMinMass
          have hPmin_prob : IsProbDist Pmin := by
            refine isProbDist_iff.mpr ⟨fun i ↦ div_nonneg
              (Set.indicator_nonneg (fun k _ ↦ hQ.nonneg k) i) hqMin_pos.le, ?_⟩
            simp only [Pmin, ← Finset.sum_div]
            exact div_self hqMin_pos.ne'
          have hPmin_ac : ∀ i : ι, Q i = 0 → Pmin i = 0 := fun i hQi0 ↦ by
            by_cases hfi : f i S = m
            · simp [Pmin, Set.indicator_of_mem (show i ∈ {k : ι | f k S = m} from hfi), hQi0]
            · simp [Pmin, Set.indicator_of_notMem (show i ∉ {k : ι | f k S = m} from hfi)]
          have hPmin_kl : finKlDiv Pmin Q = -Real.log qMinMass := by
            rw [finKlDiv_apply]
            have hterm : ∀ i : ι,
                (if Pmin i = 0 then 0 else Pmin i * Real.log (Pmin i / Q i)) =
                  Pmin i * (-Real.log qMinMass) := fun i ↦ by
              split_ifs with hPi0
              · simp [hPi0]
              · have hfi : f i S = m := by
                  by_contra hne
                  exact hPi0 (by
                    simp [Pmin, Set.indicator_of_notMem (show i ∉ {k : ι | f k S = m} from hne)])
                have hQi_pos : 0 < Q i := lt_of_le_of_ne (hQ.nonneg i)
                  (Ne.symm fun h ↦ hPi0 (hPmin_ac i h))
                have hPmin_eq : Pmin i = Q i / qMinMass := by
                  simp [Pmin, Set.indicator_of_mem (show i ∈ {k : ι | f k S = m} from hfi)]
                rw [hPmin_eq, div_div_cancel_left₀ hQi_pos.ne', Real.log_inv]
            rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul,
              hPmin_prob.sum_eq_one, one_mul]
          have hPmin_mem : Pmin ∈ finKlAmbiguitySet Q R :=
            mem_finKlAmbiguitySet_iff.mpr ⟨hPmin_prob, hPmin_ac, hPmin_kl.le.trans hge⟩
          have hPmin_obj : ∑ i : ι, Pmin i * f i S = m := by
            have hterm : ∀ i : ι, Pmin i * f i S = Pmin i * m := fun i ↦ by
              by_cases hfi : f i S = m
              · rw [hfi]
              · simp [Pmin, Set.indicator_of_notMem (show i ∉ {k : ι | f k S = m} from hfi)]
            rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul,
              hPmin_prob.sum_eq_one, one_mul]
          have hinf_eq_m : hardKlInnerInf f Q R S = m := by
            rw [hardKlInnerInf_def]
            refine IsLeast.csInf_eq ⟨⟨Pmin, hPmin_mem, hPmin_obj⟩, ?_⟩
            rintro _ ⟨P, hP, rfl⟩
            obtain ⟨hP_prob, hPQ, _⟩ := mem_finKlAmbiguitySet_iff.mp hP
            have hterm : ∀ i : ι, P i * m ≤ P i * f i S := fun i ↦ by
              by_cases hQi : 0 < Q i
              · exact mul_le_mul_of_nonneg_left (le_of_mem_support_sInf f Q S hQi)
                  (hP_prob.nonneg i)
              · have hQi0 : Q i = 0 := le_antisymm (not_lt.mp hQi) (hQ.nonneg i)
                simp [hPQ i hQi0]
            calc m = ∑ i : ι, P i * m := by rw [← Finset.sum_mul, hP_prob.sum_eq_one, one_mul]
              _ ≤ ∑ i : ι, P i * f i S := Finset.sum_le_sum fun i _ ↦ hterm i
          rw [hinf_eq_m]
          exact supportMin_le_sSup_hardKlDualObj f hQ R S hRmax_bd
  · rintro _ ⟨lam, hlam, rfl⟩
    exact hardKlDualObj_le_hardKlInnerInf f hQ hR hlam S

private lemma inf'_le_sum_mul_of_isProbDist [Fintype ι] [Nonempty ι] (f : ι → Finset E → ℝ)
    {P : ι → ℝ} (hP : IsProbDist P) (S : Finset E) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i S) ≤ ∑ i : ι, P i * f i S := by
  calc Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i S)
      = ∑ i : ι, P i * Finset.univ.inf' Finset.univ_nonempty (fun j ↦ f j S) := by
        rw [← Finset.sum_mul, hP.sum_eq_one, one_mul]
    _ ≤ ∑ i : ι, P i * f i S := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) (hP.nonneg i)

/-- Uniform probability distribution `P_avg` on a nonempty finite task set `ι`
(`\eqref{robust-avg}`, Figure 1). -/
theorem isProbDist_uniformDist [Fintype ι] [Nonempty ι] :
    IsProbDist (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) := by
  refine isProbDist_iff.mpr ⟨fun _ ↦ by positivity, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Expected objective at `P_avg` equals the arithmetic mean `(Fintype.card ι)⁻¹ * ∑ i, f i S`
(`\eqref{robust-avg}`). -/
theorem sum_uniformDist_mul [Fintype ι] (f : ι → Finset E → ℝ) (S : Finset E) :
    ∑ i : ι, (Fintype.card ι : ℝ)⁻¹ * f i S = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i S :=
  (Finset.mul_sum _ _ _).symm

/-- Worst-case simplex vertex `P_worst` attains the minimum task value over all `IsProbDist P`
(`\eqref{robust-first}`, Figure 1). -/
theorem isLeast_simplex_expect_eq_inf' [Fintype ι] [Nonempty ι]
    (f : ι → Finset E → ℝ) (S : Finset E) :
    IsLeast ((fun P : ι → ℝ ↦ ∑ i : ι, P i * f i S) '' {P : ι → ℝ | IsProbDist P})
      (Finset.univ.inf' Finset.univ_nonempty fun i ↦ f i S) := by
  classical
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun i ↦ f i S
  let P₀ : ι → ℝ := fun i ↦ if i = i₀ then 1 else 0
  have hP₀ : IsProbDist P₀ := isProbDist_iff.mpr
    ⟨fun i ↦ by dsimp [P₀]; split_ifs <;> norm_num, by simp [P₀]⟩
  refine ⟨⟨P₀, hP₀, by simp [P₀, hi₀]⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  exact inf'_le_sum_mul_of_isProbDist f hP S

/-- **Simplex localization inequalities (`\eqref{robust-first}`, `\eqref{robust-weighted-avg}`,
`\eqref{novel-robust}`, Figure 1)**: for `0 ≤ R`, `hardKlInnerInf f Q R S` is sandwiched between
the global worst-case value `min_i f_i(S)` and the reference expectation `∑ i, Q i * f i S`. -/
theorem inf'_le_hardKlInnerInf_le_ref_expect [Fintype ι] [Nonempty ι] (f : ι → Finset E → ℝ)
    {Q : ι → ℝ} (hQ : IsProbDist Q) {R : ℝ} (hR : 0 ≤ R) (S : Finset E) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i S) ≤ hardKlInnerInf f Q R S ∧
      hardKlInnerInf f Q R S ≤ ∑ i : ι, Q i * f i S := by
  rw [hardKlInnerInf_def]
  refine ⟨le_csInf ⟨∑ i, Q i * f i S, Q, self_mem_finKlAmbiguitySet hQ hR, rfl⟩ ?_,
    csInf_le ⟨Finset.univ.inf' Finset.univ_nonempty fun i ↦ f i S, ?_⟩
      ⟨Q, self_mem_finKlAmbiguitySet hQ hR, rfl⟩⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact inf'_le_sum_mul_of_isProbDist f (mem_finKlAmbiguitySet_iff.mp hP).1 S
  · rintro _ ⟨P, hP, rfl⟩
    exact inf'_le_sum_mul_of_isProbDist f (mem_finKlAmbiguitySet_iff.mp hP).1 S

/-- **Soft-regularized simplex sandwich (`\eqref{robust-first}`, `\eqref{robust-weighted-avg}`,
`\eqref{novel-final}`, Figure 1)**: for `0 < lam`, `robustObj f Q lam S` lies between the global
worst-case value `min_i f_i(S)` and the reference expectation `∑ i, Q i * f i S`. -/
theorem inf'_le_robustObj_le_ref_expect [Fintype ι] [Nonempty ι] (f : ι → Finset E → ℝ)
    {Q : ι → ℝ} (hQ : IsProbDist Q) {lam : ℝ} (hlam : 0 < lam) (S : Finset E) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i S) ≤ robustObj f Q lam S ∧
      robustObj f Q lam S ≤ ∑ i : ι, Q i * f i S := by
  have hmin : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i S) ≤
      sInf ((fun i : ι ↦ f i S) '' {i : ι | 0 < Q i}) := by
    obtain ⟨i₀, _, hi₀_eq⟩ := exists_min_on_support f hQ S
    rw [← hi₀_eq]
    exact Finset.inf'_le (fun i ↦ f i S) (Finset.mem_univ i₀)
  have hmax : robustObj f Q lam S ≤ ∑ i : ι, Q i * f i S := by
    have h := robustObj_le_klInnerObj (f := f) hQ hQ (fun _ hQi0 ↦ hQi0) hlam S
    rw [klInnerObj_apply, finKlDiv_self, mul_zero, add_zero] at h
    exact h
  exact ⟨hmin.trans (supportMin_le_robustObj f hQ hlam S), hmax⟩

end StrongDualityAndSimplex

end Papers.arxiv_2404_03759
