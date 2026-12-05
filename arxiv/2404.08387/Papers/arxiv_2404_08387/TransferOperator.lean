
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira W. Herbst, Jesper Møller, Anne Marie
   Svane, "The asymptotic distribution of the scaled remainder for pseudo golden ratio
   expansions of a continuous random variable", arXiv:2404.08387,
   https://arxiv.org/abs/2404.08387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08387.WordCounting
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Density

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Invariant Density, Transfer Operator, and Uniform Convergence on Lipschitz PDFs

This module formalizes the invariant density $f_\beta$ of `(1.4)`, Lemma 5.1 (`\eqref{fbeta}`),
the Perron–Frobenius transfer operator $T$ and iterated densities $f_m = T^m f$ of `(2.3)`
(`\eqref{fm}`), the total variation identity `(5.8)` (`\eqref{Tys}`), and the $L^1$ contraction
`(5.9)` (`\eqref{L1est}`).

## Main declarations

* `Papers.arxiv_2404_08387.invariantDensity`: the invariant PDF $f_\beta$ of `(1.4)`.
* `Papers.arxiv_2404_08387.invariantMeasure`: the invariant probability measure $P_\beta$.
* `Papers.arxiv_2404_08387.invariantDensity_eq_cumulSum`: Lemma 5.1 (`\eqref{fbeta}`).
* `Papers.arxiv_2404_08387.transferOp` and `Papers.arxiv_2404_08387.iteratedDensity`: the
  transfer operator $T$ and $m$-th iterate $f_m = T^m f$ of `(2.3)` (`\eqref{fm}`).
* `Papers.arxiv_2404_08387.tvDistance`: the total variation distance $d_{TV}(P_1, P_2)$.
* `Papers.arxiv_2404_08387.tvDistance_eq_half_integral_abs`: equation `(5.8)` (`\eqref{Tys}`).
* `Papers.arxiv_2404_08387.integral_abs_iteratedDensity_sub_le`: equation `(5.9)`
  (`\eqref{L1est}`).
-/

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2404_08387

private lemma integrableOn_finset_sum_Ico {ι : Type*} (s : Finset ι)
    {S : Set ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) S volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_Ico {ι : Type*} (s : Finset ι)
    {S : Set ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) :
    ∫ x in S, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in S, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_Ico s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrableOn_finset_biUnion_Ico {ι : Type*} (s : Finset ι)
    {T : ι → Set ℝ} {f : ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn f (T i) volume) :
    IntegrableOn f (⋃ i ∈ s, T i) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf
    rw [Finset.set_biUnion_insert]
    exact hf.1.union (ih hf.2)

private lemma integral_finset_biUnion_Ico {ι : Type*} (s : Finset ι)
    {T : ι → Set ℝ} {f : ℝ → ℝ}
    (hT_meas : ∀ i ∈ s, MeasurableSet (T i))
    (hT_disj : Set.PairwiseDisjoint (↑s) T)
    (hf : ∀ i ∈ s, IntegrableOn f (T i) volume) :
    ∫ x in ⋃ i ∈ s, T i, f x = ∑ i ∈ s, ∫ x in T i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hT_meas hf
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj_a : Disjoint (T a) (⋃ i ∈ s, T i) := by
      rw [Set.disjoint_iUnion_right]
      intro i
      rw [Set.disjoint_iUnion_right]
      intro hi
      exact hT_disj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun h ↦ ha (h ▸ hi))
    have hmeas_rest : MeasurableSet (⋃ i ∈ s, T i) :=
      Finset.measurableSet_biUnion s hT_meas.2
    rw [setIntegral_union hdisj_a hmeas_rest hf.1
      (integrableOn_finset_biUnion_Ico s hf.2),
      ih hT_meas.2 (hT_disj.subset (Finset.subset_insert a s)) hf.2]

/-- The cumulative sum $\sum_{i=1}^j \beta^{-i}$ of inverse powers of $\beta$. -/
noncomputable def invBetaCumulSum (n j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, (pseudoGoldenMean n)⁻¹ ^ (i + 1)

@[simp]
lemma invBetaCumulSum_zero (n : ℕ) : invBetaCumulSum n 0 = 0 := by
  simp [invBetaCumulSum]

lemma invBetaCumulSum_n {n : ℕ} (hn : 2 ≤ n) : invBetaCumulSum n n = 1 :=
  sum_inv_pseudoGoldenMean_pow hn

lemma invBetaCumulSum_strictMono {n : ℕ} (hn : 2 ≤ n) : StrictMono (invBetaCumulSum n) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [invBetaCumulSum, invBetaCumulSum, Finset.sum_range_succ]
  have hpos : 0 < (pseudoGoldenMean n)⁻¹ ^ (j + 1) :=
    pow_pos (inv_pos.mpr (pseudoGoldenMean_pos hn)) _
  linarith

lemma invBetaCumulSum_nonneg {n : ℕ} (hn : 2 ≤ n) (j : ℕ) : 0 ≤ invBetaCumulSum n j := by
  rw [← invBetaCumulSum_zero n]
  exact (invBetaCumulSum_strictMono hn).monotone (Nat.zero_le j)

lemma invBetaCumulSum_le_one {n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj : j ≤ n) :
    invBetaCumulSum n j ≤ 1 := by
  rw [← invBetaCumulSum_n hn]
  exact (invBetaCumulSum_strictMono hn).monotone hj

lemma cylinderScale_eq_invBetaCumulSum {n m : ℕ} (J : AdmissibleWord n m) :
    cylinderScale J = invBetaCumulSum n (n - trailingOnes J) := rfl

lemma existsUnique_mem_Ico_invBetaCumulSum {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Ico 0 1) :
    ∃! j : ℕ, j < n ∧ x ∈ Set.Ico (invBetaCumulSum n j) (invBetaCumulSum n (j + 1)) := by
  let S := Finset.filter (fun j ↦ invBetaCumulSum n j ≤ x) (Finset.range n)
  have h0 : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by simpa using hx.1⟩
  let j := S.max' ⟨0, h0⟩
  have hj_mem : j ∈ S := Finset.max'_mem S ⟨0, h0⟩
  rw [Finset.mem_filter, Finset.mem_range] at hj_mem
  have hj_lt_succ : x < invBetaCumulSum n (j + 1) := by
    by_cases hjn : j + 1 = n
    · rw [hjn, invBetaCumulSum_n hn]
      exact hx.2
    · by_contra hle
      push Not at hle
      have hmem' : j + 1 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hle⟩
      have hmax := Finset.le_max' S (j + 1) hmem'
      omega
  refine ⟨j, ⟨hj_mem.1, hj_mem.2, hj_lt_succ⟩, ?_⟩
  rintro k ⟨hk_lt, hk_mem⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono := (invBetaCumulSum_strictMono hn).monotone (Nat.succ_le_of_lt hlt)
    linarith [hk_mem.2, hj_mem.2]
  · have hmono := (invBetaCumulSum_strictMono hn).monotone (Nat.succ_le_of_lt hgt)
    linarith [hk_mem.1, hj_lt_succ]

/-- The $j$-th step summand $F_{j+1}(x)$ in `(1.4)` (`\eqref{fbeta1}`). -/
noncomputable def invariantStepPiece (n j : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Ico (invBetaCumulSum n j) (invBetaCumulSum n (j + 1)) then
    pseudoGoldenMean n ^ (j + 1) -
      ∑ k ∈ Finset.range j, pseudoGoldenMean n ^ (k + 1)
  else 0

/-- The invariant probability density function $f_\beta$ of `(1.4)` (`\eqref{fbeta1}`). -/
noncomputable def invariantDensity (n : ℕ) (x : ℝ) : ℝ :=
  (∑ j ∈ Finset.range n, invariantStepPiece n j x) * (normConstD n)⁻¹

/-- Lemma 5.1 (`\label{fbeta}`, `\eqref{fbeta}`): for $x \in [0, 1)$,
$f_\beta(x) = \sum_{s=0}^{n-1} \mathbf{1}_{[0, \beta^{-1} + \cdots + \beta^{-(n-s)})}(x)
\beta^{-s} D(\beta)^{-1}$. -/
theorem invariantDensity_eq_cumulSum {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    invariantDensity n x =
      ∑ s ∈ Finset.range n,
        (if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s)) then
          (pseudoGoldenMean n)⁻¹ ^ s * (normConstD n)⁻¹
        else 0) := by
  obtain ⟨j, ⟨hj_lt, hx_j⟩, hj_uniq⟩ := existsUnique_mem_Ico_invBetaCumulSum hn hx
  have hβ_ne := pseudoGoldenMean_ne_zero hn
  have hlhs :
      ∑ i ∈ Finset.range n, invariantStepPiece n i x =
        ∑ s ∈ Finset.range (n - j), (pseudoGoldenMean n)⁻¹ ^ s := by
    rw [Finset.sum_eq_single j]
    · dsimp [invariantStepPiece]
      simp only [hx_j, ↓reduceIte]
      have hfactor :
          pseudoGoldenMean n ^ (j + 1) -
            ∑ k ∈ Finset.range j, pseudoGoldenMean n ^ (k + 1) =
          pseudoGoldenMean n *
            (pseudoGoldenMean n ^ j - ∑ k ∈ Finset.range j, pseudoGoldenMean n ^ k) := by
        rw [mul_sub, ← pow_succ', Finset.mul_sum]
        refine sub_right_inj.mpr (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [pow_succ']
      rw [hfactor]
      have hid := pseudoGoldenMean_leftEigenvec_identity hn (j := j + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hid
      rw [hid, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hβ_ne, one_mul]
    · intro i hi hne
      rw [Finset.mem_range] at hi
      dsimp [invariantStepPiece]
      have hnot : x ∉ Set.Ico (invBetaCumulSum n i) (invBetaCumulSum n (i + 1)) :=
        fun hxi ↦ hne (hj_uniq i ⟨hi, hxi⟩)
      rw [ite_eq_right hnot]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hj_lt) hnot
  have hrhs :
      ∑ s ∈ Finset.range n,
        (if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s)) then
          (pseudoGoldenMean n)⁻¹ ^ s * (normConstD n)⁻¹
        else 0) =
      (∑ s ∈ Finset.range (n - j), (pseudoGoldenMean n)⁻¹ ^ s) * (normConstD n)⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_mul]
    have hfilt :
        Finset.filter (fun s ↦ x ∈ Set.Ico 0 (invBetaCumulSum n (n - s))) (Finset.range n) =
        Finset.range (n - j) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_range, Set.mem_Ico]
      constructor
      · rintro ⟨_, _, hlt_s⟩
        by_contra hge
        have hle : n - s ≤ j := by omega
        have hmono := (invBetaCumulSum_strictMono hn).monotone hle
        linarith [hx_j.1]
      · intro hs
        refine ⟨by omega, hx.1, ?_⟩
        have hle : j + 1 ≤ n - s := by omega
        have hmono := (invBetaCumulSum_strictMono hn).monotone hle
        linarith [hx_j.2]
    rw [hfilt]
  rw [invariantDensity, hlhs, hrhs]

lemma invariantDensity_eq_zero_of_not_mem {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∉ Set.Ico 0 1) :
    invariantDensity n x = 0 := by
  rw [invariantDensity]
  have hsum0 : ∑ j ∈ Finset.range n, invariantStepPiece n j x = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    dsimp [invariantStepPiece]
    have hnot : x ∉ Set.Ico (invBetaCumulSum n j) (invBetaCumulSum n (j + 1)) := by
      intro hxj
      apply hx
      exact ⟨le_trans (invBetaCumulSum_nonneg hn j) hxj.1,
        lt_of_lt_of_le hxj.2 (invBetaCumulSum_le_one hn (by omega))⟩
    rw [ite_eq_right hnot]
  rw [hsum0, zero_mul]

lemma invariantDensity_nonneg {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    0 ≤ invariantDensity n x := by
  by_cases hx : x ∈ Set.Ico 0 1
  · rw [invariantDensity_eq_cumulSum hn hx]
    refine Finset.sum_nonneg fun s _ ↦ ?_
    split_ifs
    · exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (pseudoGoldenMean_pos hn).le) _)
        (inv_nonneg.mpr (normConstD_pos hn).le)
    · exact le_rfl
  · rw [invariantDensity_eq_zero_of_not_mem hn hx]

lemma measurable_invariantDensity (n : ℕ) : Measurable (invariantDensity n) := by
  unfold invariantDensity invariantStepPiece
  refine Measurable.mul_const ?_ _
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  exact measurable_const.ite measurableSet_Ico measurable_const

lemma integrableOn_invariantDensity {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (invariantDensity n) (Set.Ico 0 1) volume := by
  refine Integrable.mono' (g := fun _ ↦ (n : ℝ) * (normConstD n)⁻¹)
    (integrableOn_const (hs := measure_Ico_lt_top.ne))
    (measurable_invariantDensity n).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ico]
  refine Filter.Eventually.of_forall fun x hx ↦ ?_
  rw [Real.norm_of_nonneg (invariantDensity_nonneg hn x), invariantDensity_eq_cumulSum hn hx]
  have hle : ∑ s ∈ Finset.range n,
      (if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s)) then
        (pseudoGoldenMean n)⁻¹ ^ s * (normConstD n)⁻¹
      else 0) ≤
      ∑ _s ∈ Finset.range n, (normConstD n)⁻¹ := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    split_ifs
    · have hpow_le : (pseudoGoldenMean n)⁻¹ ^ s ≤ 1 :=
        pow_le_one₀ (inv_nonneg.mpr (pseudoGoldenMean_pos hn).le)
          (inv_le_one_of_one_le₀ (pseudoGoldenMean_gt_one hn).le)
      have hmul := mul_le_mul_of_nonneg_right hpow_le (inv_nonneg.mpr (normConstD_pos hn).le)
      rwa [one_mul] at hmul
    · exact inv_nonneg.mpr (normConstD_pos hn).le
  simpa [Finset.sum_const, nsmul_eq_mul] using hle

lemma integral_invariantDensity {n : ℕ} (hn : 2 ≤ n) :
    ∫ x in Set.Ico 0 1, invariantDensity n x = 1 := by
  have hcongr : Set.EqOn (invariantDensity n)
      (fun x ↦ ∑ s ∈ Finset.range n,
        (Set.Ico 0 (invBetaCumulSum n (n - s))).indicator
          (fun _ ↦ (pseudoGoldenMean n)⁻¹ ^ s * (normConstD n)⁻¹) x)
      (Set.Ico 0 1) := by
    intro x hx
    rw [invariantDensity_eq_cumulSum hn hx]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [Set.indicator]
  rw [setIntegral_congr_fun measurableSet_Ico hcongr]
  rw [integral_finset_sum_Ico _ fun s _ ↦
    (integrableOn_const (hs := measure_Ico_lt_top.ne)).indicator measurableSet_Ico]
  have hterm : ∀ s ∈ Finset.range n,
      (∫ x in Set.Ico 0 1,
        (Set.Ico 0 (invBetaCumulSum n (n - s))).indicator
          (fun _ ↦ (pseudoGoldenMean n)⁻¹ ^ s * (normConstD n)⁻¹) x) =
      ((pseudoGoldenMean n)⁻¹ ^ s * invBetaCumulSum n (n - s)) * (normConstD n)⁻¹ := by
    intro s hs
    rw [Finset.mem_range] at hs
    rw [setIntegral_indicator measurableSet_Ico]
    have hinter : Set.Ico 0 1 ∩ Set.Ico 0 (invBetaCumulSum n (n - s)) =
        Set.Ico 0 (invBetaCumulSum n (n - s)) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ico]
      constructor
      · exact fun h ↦ h.2
      · intro h
        exact ⟨⟨h.1, lt_of_lt_of_le h.2 (invBetaCumulSum_le_one hn (by omega))⟩, h⟩
    rw [hinter, setIntegral_const, Measure.real, Real.volume_Ico,
      sub_zero, ENNReal.toReal_ofReal (invBetaCumulSum_nonneg hn (n - s)), smul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hD := normConstD_eq_sum hn
  change normConstD n = ∑ s ∈ Finset.range n,
    (pseudoGoldenMean n)⁻¹ ^ s * invBetaCumulSum n (n - s) at hD
  rw [← hD, mul_inv_cancel₀ (normConstD_ne_zero hn)]

/-- The invariant probability distribution $P_\beta(B) = \int_B f_\beta(x)\,dx$ on $[0, 1)$. -/
noncomputable def invariantMeasure (n : ℕ) : Measure ℝ :=
  (volume.restrict (Set.Ico 0 1)).withDensity fun x ↦ ENNReal.ofReal (invariantDensity n x)

lemma isProbabilityMeasure_invariantMeasure {n : ℕ} (hn : 2 ≤ n) :
    IsProbabilityMeasure (invariantMeasure n) := by
  refine ⟨?_⟩
  rw [invariantMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ico 0 1)] invariantDensity n :=
    Filter.Eventually.of_forall (invariantDensity_nonneg hn)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_invariantDensity hn) hnonneg,
    integral_invariantDensity hn, ENNReal.ofReal_one]

/-- The Perron–Frobenius transfer operator $T$ induced by $t(x) = \beta x - \lfloor \beta x \rfloor$
on densities supported in $[0, 1)$, as in `(2.3)` (`\eqref{fm}`) for $m = 1$. -/
noncomputable def transferOp (n : ℕ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Set.Ico 0 1 then
    (pseudoGoldenMean n)⁻¹ *
      ∑ J : AdmissibleWord n 1,
        if x ∈ Set.Ico 0 (cylinderScale J) then
          h (cylinderLeft J + (pseudoGoldenMean n)⁻¹ * x)
        else 0
  else 0

/-- The $m$-th iterate $f_m = T^m f$ of a density $f$ on $[0, 1)$ from `(2.3)` (`\eqref{fm}`) and
`(5.3)` (`\eqref{defgm}`). -/
noncomputable def iteratedDensity (n : ℕ) (f : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Set.Ico 0 1 then
    (pseudoGoldenMean n)⁻¹ ^ m *
      ∑ J : AdmissibleWord n m,
        if x ∈ Set.Ico 0 (cylinderScale J) then
          f (cylinderLeft J + (pseudoGoldenMean n)⁻¹ ^ m * x)
        else 0
  else 0

lemma iteratedDensity_def (n : ℕ) (f : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    iteratedDensity n f m x =
      if x ∈ Set.Ico 0 1 then
        (pseudoGoldenMean n)⁻¹ ^ m *
          ∑ J : AdmissibleWord n m,
            if x ∈ Set.Ico 0 (cylinderScale J) then
              f (cylinderLeft J + (pseudoGoldenMean n)⁻¹ ^ m * x)
            else 0
      else 0 := rfl

lemma iteratedDensity_one_eq_transferOp (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDensity n f 1 x = transferOp n f x := by
  simp [iteratedDensity, transferOp]

lemma iteratedDensity_nonneg {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Ico 0 1, 0 ≤ f x) (m : ℕ) (x : ℝ) :
    0 ≤ iteratedDensity n f m x := by
  dsimp [iteratedDensity]
  split_ifs with hx
  · refine mul_nonneg (pow_nonneg (inv_nonneg.mpr (pseudoGoldenMean_pos hn).le) _) ?_
    refine Finset.sum_nonneg fun J _ ↦ ?_
    split_ifs with hy
    · apply hf
      apply cylinderInterval_subset_Ico hn J
      rw [cylinderInterval_def, Set.mem_Ico]
      have hpos : 0 < (pseudoGoldenMean n)⁻¹ ^ m :=
        pow_pos (inv_pos.mpr (pseudoGoldenMean_pos hn)) _
      refine ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
    · exact le_rfl
  · exact le_rfl

lemma measurable_iteratedDensity {f : ℝ → ℝ} (hf : Measurable f) (n m : ℕ) :
    Measurable (iteratedDensity n f m) := by
  unfold iteratedDensity
  refine Measurable.ite measurableSet_Ico ?_ measurable_const
  refine Measurable.const_mul ?_ _
  refine Finset.measurable_sum _ fun J _ ↦ ?_
  refine Measurable.ite measurableSet_Ico ?_ measurable_const
  exact hf.comp (measurable_const.add (measurable_const.mul measurable_id))

private lemma measurable_betaMap_iterate (n m : ℕ) : Measurable ((betaMap n)^[m]) := by
  have h1 : Measurable (betaMap n) := by
    change Measurable (fun x : ℝ ↦ pseudoGoldenMean n * x - (⌊pseudoGoldenMean n * x⌋ : ℝ))
    have hm : Measurable (fun x : ℝ ↦ pseudoGoldenMean n * x) := measurable_const.mul measurable_id
    have hfl : Measurable (fun x : ℝ ↦ (⌊x⌋ : ℝ)) :=
      measurable_from_top.comp (Monotone.measurable fun _ _ h ↦ Int.floor_mono h)
    exact hm.sub (hfl.comp hm)
  exact h1.iterate m

private lemma measurableSet_cylinderInterval {n m : ℕ} (J : AdmissibleWord n m) :
    MeasurableSet (cylinderInterval J) := by
  rw [cylinderInterval_def]
  exact measurableSet_Ico

private lemma affine_mem_cylinderInterval_iff {n m : ℕ} (hn : 2 ≤ n)
    (J : AdmissibleWord n m) (y : ℝ) :
    y ∈ Set.Ico 0 (cylinderScale J) ↔
      cylinderLeft J + (pseudoGoldenMean n)⁻¹ ^ m * y ∈ cylinderInterval J := by
  rw [cylinderInterval_def, Set.mem_Ico, Set.mem_Ico]
  have hpos : 0 < (pseudoGoldenMean n)⁻¹ ^ m :=
    pow_pos (inv_pos.mpr (pseudoGoldenMean_pos hn)) _
  constructor
  · intro hy
    exact ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  · intro hx
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩

private lemma betaMap_iterate_affine_eq {n m : ℕ} (hn : 2 ≤ n)
    (J : AdmissibleWord n m) {y : ℝ} (hy : y ∈ Set.Ico 0 (cylinderScale J)) :
    (betaMap n)^[m] (cylinderLeft J + (pseudoGoldenMean n)⁻¹ ^ m * y) = y := by
  have hxJ := (affine_mem_cylinderInterval_iff hn J y).mp hy
  have hx01 := cylinderInterval_subset_Ico hn J hxJ
  have hpref := (prefix_eq_iff_mem_cylinderInterval hn hx01 J).mpr hxJ
  have hrem := eq_sum_betaDigit_add_rem hn hx01 m
  have hsum_eq :
      ∑ k ∈ Finset.range m, (betaDigit n (cylinderLeft J + (pseudoGoldenMean n)⁻¹ ^ m * y) k : ℝ) *
        (pseudoGoldenMean n)⁻¹ ^ (k + 1) = cylinderLeft J := by
    conv_rhs => rw [cylinderLeft_def, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [dite_eq_left hk, hpref ⟨k, hk⟩]
  rw [hsum_eq] at hrem
  have hpos : 0 < (pseudoGoldenMean n)⁻¹ ^ m :=
    pow_pos (inv_pos.mpr (pseudoGoldenMean_pos hn)) _
  nlinarith

private lemma setIntegral_affine_cylinder {n m : ℕ} (hn : 2 ≤ n)
    (J : AdmissibleWord n m) (φ : ℝ → ℝ) :
    (pseudoGoldenMean n)⁻¹ ^ m *
      ∫ y in Set.Ico 0 (cylinderScale J), φ (cylinderLeft J + (pseudoGoldenMean n)⁻¹ ^ m * y) =
    ∫ x in cylinderInterval J, φ x := by
  classical
  let c := (pseudoGoldenMean n)⁻¹ ^ m
  have hc_pos : 0 < c := pow_pos (inv_pos.mpr (pseudoGoldenMean_pos hn)) _
  have hc_ne : c ≠ 0 := hc_pos.ne'
  let ψ : ℝ → ℝ := (cylinderInterval J).indicator φ
  have hlhs_eq :
      ∫ y in Set.Ico 0 (cylinderScale J), φ (cylinderLeft J + c * y) =
        ∫ y : ℝ, ψ (cylinderLeft J + c * y) := by
    rw [← integral_indicator (E := ℝ) (s := Set.Ico 0 (cylinderScale J)) measurableSet_Ico]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp [ψ, Set.indicator]
    by_cases hy : y ∈ Set.Ico 0 (cylinderScale J)
    · have hxJ : cylinderLeft J + c * y ∈ cylinderInterval J :=
        (affine_mem_cylinderInterval_iff hn J y).mp hy
      simp only [hy, hxJ, ↓reduceIte]
    · have hxJ : cylinderLeft J + c * y ∉ cylinderInterval J :=
        fun h ↦ hy ((affine_mem_cylinderInterval_iff hn J y).mpr h)
      simp only [hy, hxJ, ↓reduceIte]
  have hrhs_eq : ∫ x in cylinderInterval J, φ x = ∫ x : ℝ, ψ x :=
    (integral_indicator (E := ℝ) (measurableSet_cylinderInterval J)).symm
  rw [hlhs_eq, hrhs_eq]
  have hshift_arg : ∀ y : ℝ, ψ (cylinderLeft J + c * y) = ψ (c * (c⁻¹ * cylinderLeft J + y)) := by
    intro y
    congr 1
    field_simp [hc_ne]
  simp_rw [hshift_arg]
  have hadd : (∫ y : ℝ, ψ (c * (c⁻¹ * cylinderLeft J + y))) = ∫ y : ℝ, ψ (c * y) :=
    integral_add_left_eq_self (fun z ↦ ψ (c * z)) (c⁻¹ * cylinderLeft J)
  have hmul : (∫ y : ℝ, ψ (c * y)) = |c⁻¹| • ∫ x : ℝ, ψ x :=
    Measure.integral_comp_mul_left ψ c
  rw [hadd, hmul, abs_inv, abs_of_pos hc_pos, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc_ne,
    one_mul]

lemma integrableOn_iteratedDensity {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico 0 1) volume) (m : ℕ) :
    IntegrableOn (iteratedDensity n f m) (Set.Ico 0 1) volume := by
  let c := (pseudoGoldenMean n)⁻¹ ^ m
  have hc_ne : c ≠ 0 := pow_ne_zero m (inv_ne_zero (pseudoGoldenMean_ne_zero hn))
  have hcongr : Set.EqOn (iteratedDensity n f m)
      (fun x ↦ ∑ J : AdmissibleWord n m,
        (Set.Ico 0 (cylinderScale J)).indicator
          (fun y ↦ c * (Set.Ico 0 1).indicator f (cylinderLeft J + c * y)) x)
      (Set.Ico 0 1) := by
    intro x hx
    dsimp [iteratedDensity]
    simp only [hx, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    by_cases hy : x ∈ Set.Ico 0 (cylinderScale J)
    · have hx01 : cylinderLeft J + c * x ∈ Set.Ico 0 1 :=
        cylinderInterval_subset_Ico hn J ((affine_mem_cylinderInterval_iff hn J x).mp hy)
      simp only [Set.indicator, hy, hx01, ↓reduceIte]
      rfl
    · simp only [Set.indicator, hy, ↓reduceIte, mul_zero]
  rw [integrableOn_congr_fun hcongr measurableSet_Ico]
  refine integrableOn_finset_sum_Ico Finset.univ fun J _ ↦ ?_
  have hf_ind : Integrable ((Set.Ico 0 1).indicator f) volume :=
    hf.integrable_indicator measurableSet_Ico
  have hcomp0 : Integrable (fun y ↦ c * (Set.Ico 0 1).indicator f (c * (c⁻¹ * cylinderLeft J + y)))
      volume :=
    ((hf_ind.comp_mul_left' hc_ne).comp_add_left (c⁻¹ * cylinderLeft J)).const_mul c
  have hcomp :
      Integrable (fun y ↦ c * (Set.Ico 0 1).indicator f (cylinderLeft J + c * y)) volume := by
    refine hcomp0.congr (Filter.Eventually.of_forall fun y ↦ ?_)
    field_simp [hc_ne]
  exact (hcomp.integrableOn.integrable_indicator
    (s := Set.Ico 0 (cylinderScale J)) measurableSet_Ico).integrableOn

/-- Equation `(2.3)` (`\eqref{fm}`): for any integrable $f$ on $[0, 1)$, the integral of $f_m$ over
any Borel set $B \subseteq [0, 1)$ equals the integral of $f$ over $(t^m)^{-1}(B) \cap [0, 1)$. -/
theorem setIntegral_iteratedDensity_eq {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico 0 1) volume) (m : ℕ) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫ x in B ∩ Set.Ico 0 1, iteratedDensity n f m x =
      ∫ x in (betaMap n)^[m] ⁻¹' B ∩ Set.Ico 0 1, f x := by
  classical
  let c := (pseudoGoldenMean n)⁻¹ ^ m
  have hc_ne : c ≠ 0 := pow_ne_zero m (inv_ne_zero (pseudoGoldenMean_ne_zero hn))
  have hcongr : Set.EqOn (iteratedDensity n f m)
      (fun x ↦ ∑ J : AdmissibleWord n m,
        (Set.Ico 0 (cylinderScale J)).indicator
          (fun y ↦ c * (Set.Ico 0 1).indicator f (cylinderLeft J + c * y)) x)
      (B ∩ Set.Ico 0 1) := by
    intro x hx
    dsimp [iteratedDensity]
    simp only [hx.2, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    by_cases hy : x ∈ Set.Ico 0 (cylinderScale J)
    · have hx01 : cylinderLeft J + c * x ∈ Set.Ico 0 1 :=
        cylinderInterval_subset_Ico hn J ((affine_mem_cylinderInterval_iff hn J x).mp hy)
      simp only [Set.indicator, hy, hx01, ↓reduceIte]
      rfl
    · simp only [Set.indicator, hy, ↓reduceIte, mul_zero]
  rw [setIntegral_congr_fun (hB.inter measurableSet_Ico) hcongr]
  rw [integral_finset_sum_Ico _ fun J _ ↦ ?_]
  swap
  · have hf_ind : Integrable ((Set.Ico 0 1).indicator f) volume :=
      hf.integrable_indicator measurableSet_Ico
    have hcomp0 :
        Integrable (fun y ↦ c * (Set.Ico 0 1).indicator f (c * (c⁻¹ * cylinderLeft J + y)))
          volume :=
      ((hf_ind.comp_mul_left' hc_ne).comp_add_left (c⁻¹ * cylinderLeft J)).const_mul c
    have hcomp : Integrable (fun y ↦ c * (Set.Ico 0 1).indicator f (cylinderLeft J + c * y))
        volume := by
      refine hcomp0.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      field_simp [hc_ne]
    exact (hcomp.integrableOn.integrable_indicator
      (s := Set.Ico 0 (cylinderScale J)) measurableSet_Ico).integrableOn.mono_set
      Set.inter_subset_right
  have hpart :
      ((betaMap n)^[m] ⁻¹' B ∩ Set.Ico 0 1) =
        ⋃ J ∈ (Finset.univ : Finset (AdmissibleWord n m)),
          ((betaMap n)^[m] ⁻¹' B ∩ cylinderInterval J) := by
    simp only [Finset.mem_univ, Set.iUnion_true]
    rw [← Set.inter_iUnion, iUnion_cylinderInterval_eq_Ico hn]
  rw [hpart, integral_finset_biUnion_Ico (Finset.univ : Finset (AdmissibleWord n m))
    (fun _ _ ↦ (measurable_betaMap_iterate n m hB).inter (measurableSet_cylinderInterval _))
    (fun J _ J' _ hne ↦ (cylinderInterval_pairwiseDisjoint hn hne).mono Set.inter_subset_right
      Set.inter_subset_right)
    (fun J _ ↦ hf.mono_set (Set.inter_subset_right.trans (cylinderInterval_subset_Ico hn J)))]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [setIntegral_indicator measurableSet_Ico]
  let fB : ℝ → ℝ := ((betaMap n)^[m] ⁻¹' B).indicator f
  have haff := setIntegral_affine_cylinder hn J fB
  have hlhs_match :
      (∫ x in (B ∩ Set.Ico 0 1) ∩ Set.Ico 0 (cylinderScale J),
        c * (Set.Ico 0 1).indicator f (cylinderLeft J + c * x)) =
      c * ∫ y in Set.Ico 0 (cylinderScale J), fB (cylinderLeft J + c * y) := by
    rw [← integral_indicator (E := ℝ) (s := (B ∩ Set.Ico 0 1) ∩ Set.Ico 0 (cylinderScale J))
        ((hB.inter measurableSet_Ico).inter measurableSet_Ico),
      ← integral_indicator (E := ℝ) (s := Set.Ico 0 (cylinderScale J)) measurableSet_Ico,
      ← integral_const_mul c
        ((Set.Ico 0 (cylinderScale J)).indicator fun y ↦ fB (cylinderLeft J + c * y))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Set.Ico 0 (cylinderScale J)
    · have hy01 : y ∈ Set.Ico 0 1 :=
        ⟨hy.1, lt_of_lt_of_le hy.2 (cylinderScale_le_one hn J)⟩
      have hx01 : cylinderLeft J + c * y ∈ Set.Ico 0 1 :=
        cylinderInterval_subset_Ico hn J ((affine_mem_cylinderInterval_iff hn J y).mp hy)
      have htm : (betaMap n)^[m] (cylinderLeft J + c * y) = y :=
        betaMap_iterate_affine_eq hn J hy
      have hmem_iff : cylinderLeft J + c * y ∈ (betaMap n)^[m] ⁻¹' B ↔ y ∈ B := by
        simp only [Set.mem_preimage, htm]
      by_cases hyB : y ∈ B
      · have hxB : cylinderLeft J + c * y ∈ (betaMap n)^[m] ⁻¹' B := hmem_iff.mpr hyB
        simp [Set.indicator, fB, hy, hy01, hyB, hx01, hxB]
      · have hxB : cylinderLeft J + c * y ∉ (betaMap n)^[m] ⁻¹' B :=
          fun h ↦ hyB (hmem_iff.mp h)
        simp [Set.indicator, fB, hy, hy01, hyB, hxB]
    · simp [Set.indicator, fB, hy]
  have hrhs_match :
      (∫ x in cylinderInterval J, fB x) =
        ∫ x in (betaMap n)^[m] ⁻¹' B ∩ cylinderInterval J, f x := by
    rw [← integral_indicator (E := ℝ) (s := cylinderInterval J) (measurableSet_cylinderInterval J),
      ← integral_indicator (E := ℝ) (s := (betaMap n)^[m] ⁻¹' B ∩ cylinderInterval J)
        ((measurable_betaMap_iterate n m hB).inter (measurableSet_cylinderInterval J))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hxJ : x ∈ cylinderInterval J
    · by_cases hxB : x ∈ (betaMap n)^[m] ⁻¹' B
      · simp [Set.indicator, fB, hxJ, hxB]
      · simp [Set.indicator, fB, hxJ, hxB]
    · simp [Set.indicator, fB, hxJ]
  rw [hlhs_match, haff, hrhs_match]

/-- Mass preservation of $T^m$: $\int_{[0, 1)} (T^m h)(x)\,dx = \int_{[0, 1)} h(x)\,dx$. -/
theorem integral_iteratedDensity_eq {n : ℕ} (hn : 2 ≤ n) {h : ℝ → ℝ}
    (hh : IntegrableOn h (Set.Ico 0 1) volume) (m : ℕ) :
    ∫ x in Set.Ico 0 1, iteratedDensity n h m x = ∫ x in Set.Ico 0 1, h x := by
  have h1 := setIntegral_iteratedDensity_eq hn hh m MeasurableSet.univ
  simpa using h1

/-- Equation `(5.9)` (`\eqref{L1est}`): $L^1([0, 1))$ contraction of $T^m$,
$\|T^m f - T^m g\|_{L^1([0, 1))} \le \|f - g\|_{L^1([0, 1))}$. -/
theorem integral_abs_iteratedDensity_sub_le {n : ℕ} (hn : 2 ≤ n) {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ico 0 1) volume) (hg : IntegrableOn g (Set.Ico 0 1) volume)
    (m : ℕ) :
    ∫ x in Set.Ico 0 1, |iteratedDensity n f m x - iteratedDensity n g m x| ≤
      ∫ x in Set.Ico 0 1, |f x - g x| := by
  have hlin : ∀ x : ℝ,
      |iteratedDensity n f m x - iteratedDensity n g m x| ≤
        iteratedDensity n (fun y ↦ |f y - g y|) m x := by
    intro x
    dsimp [iteratedDensity]
    split_ifs with hx
    · have hpos : 0 ≤ (pseudoGoldenMean n)⁻¹ ^ m :=
        pow_nonneg (inv_nonneg.mpr (pseudoGoldenMean_pos hn).le) _
      rw [← mul_sub, abs_mul, abs_of_nonneg hpos, ← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left ?_ hpos
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ ↦ ?_)
      split_ifs
      · exact le_rfl
      · simp
    · simp
  have habs_int : IntegrableOn (fun y ↦ |f y - g y|) (Set.Ico 0 1) volume := (hf.sub hg).norm
  have hiter_int :
      IntegrableOn (iteratedDensity n (fun y ↦ |f y - g y|) m) (Set.Ico 0 1) volume :=
    integrableOn_iteratedDensity hn habs_int m
  calc ∫ x in Set.Ico 0 1, |iteratedDensity n f m x - iteratedDensity n g m x|
      ≤ ∫ x in Set.Ico 0 1, iteratedDensity n (fun y ↦ |f y - g y|) m x :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hiter_int
          (Filter.Eventually.of_forall hlin)
    _ = ∫ x in Set.Ico 0 1, |f x - g x| := integral_iteratedDensity_eq hn habs_int m

/-- The total variation distance $d_{TV}(P_1, P_2) = \sup_{B \in \mathcal{B}} |P_1(B) - P_2(B)|$
between two probability distributions on $\mathbb{R}$, as defined in Section 1. -/
noncomputable def tvDistance (P₁ P₂ : Measure ℝ) : ℝ :=
  sSup { d : ℝ | ∃ B : Set ℝ, MeasurableSet B ∧ d = |P₁.real B - P₂.real B| }

/-- Bridge between the paper's total variation distance
$d_{TV}(P_1, P_2) = \sup_{B} |P_1(B) - P_2(B)|$ and Mathlib's canonical `MeasureTheory.tvDist`
($d_{TV}(P_1, P_2) = \frac{1}{2} \mathrm{tvDist}(P_1, P_2)$) for finite measures of equal total
mass. -/
theorem tvDistance_eq_half_tvDist {P₁ P₂ : Measure ℝ} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    (huniv : P₁ Set.univ = P₂ Set.univ) :
    tvDistance P₁ P₂ = (1 / 2) * tvDist P₁ P₂ := by
  let S : Set ℝ := { d : ℝ | ∃ B : Set ℝ, MeasurableSet B ∧ d = |P₁.real B - P₂.real B| }
  have hS_bdd : BddAbove S := by
    refine ⟨P₁.real Set.univ + P₂.real Set.univ, ?_⟩
    rintro d ⟨B, _, rfl⟩
    have h1 : P₁.real B ≤ P₁.real Set.univ :=
      ENNReal.toReal_mono (measure_ne_top P₁ Set.univ) (measure_mono (Set.subset_univ B))
    have h2 : P₂.real B ≤ P₂.real Set.univ :=
      ENNReal.toReal_mono (measure_ne_top P₂ Set.univ) (measure_mono (Set.subset_univ B))
    have h1_nn : 0 ≤ P₁.real B := ENNReal.toReal_nonneg
    have h2_nn : 0 ≤ P₂.real B := ENNReal.toReal_nonneg
    rw [abs_le]
    constructor <;> linarith
  have htv_nn : 0 ≤ tvDistance P₁ P₂ := by
    refine le_csSup hS_bdd ⟨∅, MeasurableSet.empty, ?_⟩
    simp
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, ⟨∅, MeasurableSet.empty, by simp⟩⟩ ?_
    rintro d ⟨B, hB, rfl⟩
    have h_one_side : ∀ {E : Set ℝ}, MeasurableSet E →
        P₁.real E - P₂.real E ≤ (1 / 2) * tvDist P₁ P₂ := by
      intro E hE
      have hsup : P₁ E - P₂ E ≤ ⨆ (A : Set ℝ) (_ : MeasurableSet A), P₁ A - P₂ A :=
        le_iSup₂_of_le E hE le_rfl
      have h2mul : 2 * (P₁ E - P₂ E) ≤ etvDist P₁ P₂ := by
        rw [etvDist_eq_two_mul_iSup_sub huniv]
        exact mul_le_mul_of_nonneg_left hsup zero_le
      by_cases hle : P₁ E ≤ P₂ E
      · have hreal_le : P₁.real E ≤ P₂.real E :=
          ENNReal.toReal_mono (measure_ne_top P₂ E) hle
        have htvd_nn : 0 ≤ tvDist P₁ P₂ := ENNReal.toReal_nonneg
        linarith
      · push Not at hle
        have hsub_toReal : (2 * (P₁ E - P₂ E)).toReal = 2 * (P₁.real E - P₂.real E) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
            ENNReal.toReal_sub_of_le hle.le (measure_ne_top P₁ E)]
          rfl
        have htoReal := ENNReal.toReal_mono (etvDist_ne_top P₁ P₂) h2mul
        rw [hsub_toReal] at htoReal
        change 2 * (P₁.real E - P₂.real E) ≤ tvDist P₁ P₂ at htoReal
        linarith
    have hB_pos := h_one_side hB
    have hBc_pos := h_one_side hB.compl
    have huniv_real : P₁.real Set.univ = P₂.real Set.univ := congrArg ENNReal.toReal huniv
    have hcompl₁ : P₁.real Bᶜ = P₁.real Set.univ - P₁.real B := by
      linarith [measureReal_add_measureReal_compl (μ := P₁) hB]
    have hcompl₂ : P₂.real Bᶜ = P₂.real Set.univ - P₂.real B := by
      linarith [measureReal_add_measureReal_compl (μ := P₂) hB]
    rw [hcompl₁, hcompl₂, huniv_real] at hBc_pos
    rw [abs_le]
    constructor <;> linarith
  · let c : ℝ≥0∞ := ENNReal.ofReal (tvDistance P₁ P₂)
    have h_ev : ∀ A : Set ℝ, MeasurableSet A → P₁ A ≤ P₂ A + c := by
      intro A hA
      have hdiff : P₁.real A - P₂.real A ≤ tvDistance P₁ P₂ :=
        (le_abs_self _).trans (le_csSup hS_bdd ⟨A, hA, rfl⟩)
      have hsum : P₁.real A ≤ P₂.real A + tvDistance P₁ P₂ := by linarith
      have hofReal := ENNReal.ofReal_le_ofReal hsum
      rw [Measure.real, Measure.real, ENNReal.ofReal_add ENNReal.toReal_nonneg htv_nn,
        ENNReal.ofReal_toReal (measure_ne_top P₁ A),
        ENNReal.ofReal_toReal (measure_ne_top P₂ A)] at hofReal
      exact hofReal
    have hetv : etvDist P₁ P₂ ≤ 2 * c := (etvDist_le_two_mul_iff huniv).mpr h_ev
    have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      ENNReal.ofReal_ne_top) hetv
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal htv_nn] at htoReal
    change tvDist P₁ P₂ ≤ 2 * tvDistance P₁ P₂ at htoReal
    linarith

/-- Equation `(5.8)` (`\eqref{Tys}`, Tsybakov's total variation identity): for two probability
distributions concentrated on $[0, 1)$ with densities $f_1, f_2 \ge 0$,
$d_{TV}(P_1, P_2) = \frac{1}{2} \int_{[0, 1)} |f_1(x) - f_2(x)|\,dx$. -/
theorem tvDistance_eq_half_integral_abs {f₁ f₂ : ℝ → ℝ}
    (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hf₁_nonneg : ∀ x ∈ Set.Ico 0 1, 0 ≤ f₁ x)
    (hf₂_nonneg : ∀ x ∈ Set.Ico 0 1, 0 ≤ f₂ x)
    (hf₁_int : IntegrableOn f₁ (Set.Ico 0 1) volume)
    (hf₂_int : IntegrableOn f₂ (Set.Ico 0 1) volume)
    (hf₁_one : ∫ x in Set.Ico 0 1, f₁ x = 1)
    (hf₂_one : ∫ x in Set.Ico 0 1, f₂ x = 1) :
    tvDistance
        ((volume.restrict (Set.Ico 0 1)).withDensity fun x ↦ ENNReal.ofReal (f₁ x))
        ((volume.restrict (Set.Ico 0 1)).withDensity fun x ↦ ENNReal.ofReal (f₂ x)) =
      (1 / 2) * ∫ x in Set.Ico 0 1, |f₁ x - f₂ x| := by
  let P₁ := (volume.restrict (Set.Ico 0 1)).withDensity fun x ↦ ENNReal.ofReal (f₁ x)
  let P₂ := (volume.restrict (Set.Ico 0 1)).withDensity fun x ↦ ENNReal.ofReal (f₂ x)
  have hIco : MeasurableSet (Set.Ico (0 : ℝ) 1) := measurableSet_Ico
  have hreal₁ : ∀ {B : Set ℝ} (_ : MeasurableSet B),
      P₁.real B = ∫ x in B ∩ Set.Ico 0 1, f₁ x := by
    intro B hB
    rw [Measure.real, withDensity_apply _ hB, Measure.restrict_restrict hB]
    have hnn : 0 ≤ᵐ[volume.restrict (B ∩ Set.Ico 0 1)] f₁ :=
      ae_restrict_of_forall_mem (hB.inter hIco) fun x hx ↦ hf₁_nonneg x hx.2
    rw [← ofReal_integral_eq_lintegral_ofReal (hf₁_int.mono_set Set.inter_subset_right) hnn,
      ENNReal.toReal_ofReal (setIntegral_nonneg (hB.inter hIco)
        fun x hx ↦ hf₁_nonneg x hx.2)]
  have hreal₂ : ∀ {B : Set ℝ} (_ : MeasurableSet B),
      P₂.real B = ∫ x in B ∩ Set.Ico 0 1, f₂ x := by
    intro B hB
    rw [Measure.real, withDensity_apply _ hB, Measure.restrict_restrict hB]
    have hnn : 0 ≤ᵐ[volume.restrict (B ∩ Set.Ico 0 1)] f₂ :=
      ae_restrict_of_forall_mem (hB.inter hIco) fun x hx ↦ hf₂_nonneg x hx.2
    rw [← ofReal_integral_eq_lintegral_ofReal (hf₂_int.mono_set Set.inter_subset_right) hnn,
      ENNReal.toReal_ofReal (setIntegral_nonneg (hB.inter hIco)
        fun x hx ↦ hf₂_nonneg x hx.2)]
  have hdiff_set : ∀ {B : Set ℝ} (hB : MeasurableSet B),
      P₁.real B - P₂.real B = ∫ x in B ∩ Set.Ico 0 1, (f₁ x - f₂ x) := by
    intro B hB
    rw [hreal₁ hB, hreal₂ hB,
      integral_sub (hf₁_int.mono_set Set.inter_subset_right)
        (hf₂_int.mono_set Set.inter_subset_right)]
  have hcompl : ∀ {B : Set ℝ} (hB : MeasurableSet B),
      P₁.real B - P₂.real B = -(P₁.real (Set.Ico 0 1 \ B) - P₂.real (Set.Ico 0 1 \ B)) := by
    intro B hB
    have hdiffB := hdiff_set hB
    have hdiffC := hdiff_set (hIco.diff hB)
    have hinterC : (Set.Ico 0 1 \ B) ∩ Set.Ico 0 1 = Set.Ico 0 1 \ B :=
      Set.inter_eq_left.mpr Set.sdiff_subset
    rw [hinterC] at hdiffC
    have hunion : (B ∩ Set.Ico 0 1) ∪ (Set.Ico 0 1 \ B) = Set.Ico 0 1 := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hdisj : Disjoint (B ∩ Set.Ico 0 1) (Set.Ico 0 1 \ B) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1.1
    have hsum_int := setIntegral_union hdisj (hIco.diff hB)
      ((hf₁_int.sub hf₂_int).mono_set Set.inter_subset_right)
      ((hf₁_int.sub hf₂_int).mono_set Set.sdiff_subset)
    change ∫ x in (B ∩ Set.Ico 0 1) ∪ (Set.Ico 0 1 \ B), (f₁ x - f₂ x) = _ at hsum_int
    rw [hunion, integral_sub hf₁_int hf₂_int, hf₁_one, hf₂_one, sub_self] at hsum_int
    dsimp only [Pi.sub_apply] at hsum_int
    linarith
  have habs_int_on : IntegrableOn (fun x ↦ |f₁ x - f₂ x|) (Set.Ico 0 1) volume :=
    (hf₁_int.sub hf₂_int).norm
  have hbound_all : ∀ {B : Set ℝ}, MeasurableSet B →
      |P₁.real B - P₂.real B| ≤ (1 / 2) * ∫ x in Set.Ico 0 1, |f₁ x - f₂ x| := by
    intro B hB
    have hb1 : |P₁.real B - P₂.real B| ≤ ∫ x in B ∩ Set.Ico 0 1, |f₁ x - f₂ x| := by
      rw [hdiff_set hB]
      exact abs_integral_le_integral_abs
    have hb2 : |P₁.real B - P₂.real B| ≤ ∫ x in Set.Ico 0 1 \ B, |f₁ x - f₂ x| := by
      rw [hcompl hB, abs_neg, hdiff_set (hIco.diff hB)]
      have hinterC : (Set.Ico 0 1 \ B) ∩ Set.Ico 0 1 = Set.Ico 0 1 \ B :=
        Set.inter_eq_left.mpr Set.sdiff_subset
      rw [hinterC]
      exact abs_integral_le_integral_abs
    have hunion : (B ∩ Set.Ico 0 1) ∪ (Set.Ico 0 1 \ B) = Set.Ico 0 1 := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hdisj : Disjoint (B ∩ Set.Ico 0 1) (Set.Ico 0 1 \ B) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1.1
    have hsum_abs := setIntegral_union hdisj (hIco.diff hB)
      (habs_int_on.mono_set Set.inter_subset_right)
      (habs_int_on.mono_set Set.sdiff_subset)
    rw [hunion] at hsum_abs
    linarith
  apply le_antisymm
  · refine csSup_le ⟨0, ⟨∅, MeasurableSet.empty, by simp⟩⟩ ?_
    rintro d ⟨B, hB, rfl⟩
    exact hbound_all hB
  · let Bpos : Set ℝ := { x ∈ Set.Ico 0 1 | f₂ x ≤ f₁ x }
    have hBpos : MeasurableSet Bpos :=
      hIco.inter (measurableSet_le hf₂_meas hf₁_meas)
    have hBpos_inter : Bpos ∩ Set.Ico 0 1 = Bpos :=
      Set.inter_eq_left.mpr fun _ hx ↦ hx.1
    have hmem : |P₁.real Bpos - P₂.real Bpos| ∈
        { d : ℝ | ∃ B : Set ℝ, MeasurableSet B ∧ d = |P₁.real B - P₂.real B| } :=
      ⟨Bpos, hBpos, rfl⟩
    have hbdd :
        BddAbove { d : ℝ | ∃ B : Set ℝ, MeasurableSet B ∧ d = |P₁.real B - P₂.real B| } := by
      refine ⟨(1 / 2) * ∫ x in Set.Ico 0 1, |f₁ x - f₂ x|, ?_⟩
      rintro d ⟨B, hB, rfl⟩
      exact hbound_all hB
    refine le_trans ?_ (le_csSup hbdd hmem)
    have hpos_int : P₁.real Bpos - P₂.real Bpos = ∫ x in Bpos, |f₁ x - f₂ x| := by
      rw [hdiff_set hBpos, hBpos_inter]
      refine setIntegral_congr_fun hBpos fun x hx ↦ ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
    have hneg_int : -(P₁.real (Set.Ico 0 1 \ Bpos) - P₂.real (Set.Ico 0 1 \ Bpos)) =
        ∫ x in Set.Ico 0 1 \ Bpos, |f₁ x - f₂ x| := by
      rw [hdiff_set (hIco.diff hBpos),
        Set.inter_eq_left.mpr Set.sdiff_subset, ← integral_neg]
      refine setIntegral_congr_fun (hIco.diff hBpos) fun x hx ↦ ?_
      have hlt : f₁ x < f₂ x := by
        by_contra hge
        push Not at hge
        exact hx.2 ⟨hx.1, hge⟩
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    have hunion : Bpos ∪ (Set.Ico 0 1 \ Bpos) = Set.Ico 0 1 := by
      ext x; simp only [Bpos, Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff]; tauto
    have hdisj : Disjoint Bpos (Set.Ico 0 1 \ Bpos) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.2 hx1
    have hsum_abs := setIntegral_union hdisj (hIco.diff hBpos)
      (habs_int_on.mono_set fun _ hx ↦ hx.1)
      (habs_int_on.mono_set Set.sdiff_subset)
    rw [hunion] at hsum_abs
    have heq_pos : P₁.real Bpos - P₂.real Bpos = (1 / 2) * ∫ x in Set.Ico 0 1, |f₁ x - f₂ x| := by
      linarith [hcompl hBpos]
    rw [heq_pos, abs_of_nonneg]
    exact mul_nonneg (by norm_num) (setIntegral_nonneg hIco fun _ _ ↦ abs_nonneg _)

end Papers.arxiv_2404_08387
