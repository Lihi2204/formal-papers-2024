module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabyasachi Chatterjee, "Minmax Trend
   Filtering: Generalizations of Total Variation Denoising via a Local Minmax/Maxmin Formula",
   arXiv:2410.03041 (v4), https://arxiv.org/abs/2410.03041. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03041.FastMinimaxCounterexamples
public import Papers.arxiv_2410_03041.SlowMinimaxRate

/-!
# Counterexamples for the Unfloored Slow Minimax Rate (`arXiv:2410.03041v4`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
single-spike total variation identity (`totalVariation_single_last`) and explicit Gaussian
counterexamples and negations for the unfloored tiny-`V` discrepancy in `thm:slow`.

## Main declarations

- **Single-spike TV helper**: `discreteDiff_single_last`, `totalVariation_single_last`.
- **Slow rate tiny-`V` helpers, counterexample, and negation**: `half_le_intervalCoeff_univ`,
  `thm_slow_tiny_V_counterexample`, `not_thm_slow_tiny_V`.

## Source correspondence

- Section 7 (`slowfast.tex:123–145`, `\label{thm:slow}`) of `arXiv:2410.03041v4`.

## Formalization notes

- Establishes an explicit Gaussian counterexample (`thm_slow_tiny_V_counterexample`) and negation
  (`not_thm_slow_tiny_V`) showing why `thm:slow` requires a variation floor of order
  `σ * log n / √n` (repaired in `SlowMinimaxRate.lean`).
-/

public section

namespace Papers.arxiv_2410_03041

open MeasureTheory ProbabilityTheory Finset Real
open scoped Topology NNReal ENNReal BigOperators

/-! ### 1. Single-Spike Total Variation Helper -/

section SpikeHelpers

/-- The `r`-th discrete difference of a single last-coordinate spike vanishes except at the last
index `n - r - 1`. -/
lemma discreteDiff_single_last :
    ∀ (r : ℕ) {n : ℕ} (hrn : r < n) (a : ℝ) (k : Fin (n - r)),
      discreteDiff r (EuclideanSpace.single ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩ a) k =
        if k.val = n - r - 1 then a else 0
  | 0, n, _, a, k => by
    simp only [discreteDiff_zero_apply, PiLp.single_apply, Fin.ext_iff, Nat.sub_zero]
  | r + 1, n, hrn, a, k => by
    rw [discreteDiff_succ_apply,
      discreteDiff_single_last r (Nat.lt_of_succ_lt hrn) a ⟨k.val + 1, by omega⟩,
      discreteDiff_single_last r (Nat.lt_of_succ_lt hrn) a ⟨k.val, by omega⟩]
    have hlt : k.val ≠ n - r - 1 := by have := k.isLt; omega
    have heq : (k.val + 1 = n - r - 1) ↔ (k.val = n - (r + 1) - 1) := by omega
    rw [ite_eq_right hlt, sub_zero]; simp only [heq]

/-- Exact `r`-th order total variation of a single last-coordinate spike. -/
lemma totalVariation_single_last {r n : ℕ} (hrn : r < n) (a : ℝ) :
    totalVariation r (EuclideanSpace.single ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩ a) =
      (n : ℝ) ^ (r - 1) * |a| := by
  rw [totalVariation_def, Finset.sum_eq_single (⟨n - r - 1, by omega⟩ : Fin (n - r))
    (fun k _ hk ↦ by
      rw [discreteDiff_single_last r hrn a, ite_eq_right (Fin.ext_iff.ne.mp hk), abs_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [discreteDiff_single_last r hrn a]; simp

end SpikeHelpers

/-! ### 2. Counterexample and Negation for Unfloored `thm:slow` -/

section SlowRateCounterexamples

/-- For `I ∈ discreteIntervals n` strictly contained in `Finset.univ`, `1 / 2 ≤ C_{I, univ}`. -/
lemma half_le_intervalCoeff_univ {n : ℕ} (hn : 0 < n) {I : Finset (Fin n)}
    (hI : I ∈ discreteIntervals n) (hne : I ≠ Finset.univ) :
    (1 / 2 : ℝ) ≤ intervalCoeff I Finset.univ := by
  have hIne : I.Nonempty := nonempty_of_mem_discreteIntervals hI
  have hJne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hj1 : ((Finset.univ : Finset (Fin n)).min' hJne).val = 0 := by
    have h0 : Finset.univ.min' hJne ≤ (⟨0, hn⟩ : Fin n) :=
      Finset.min'_le _ _ (Finset.mem_univ _)
    have h0' : (Finset.univ.min' hJne).val ≤ 0 := h0
    omega
  have hj2 : ((Finset.univ : Finset (Fin n)).max' hJne).val = n - 1 := by
    have h1 : (⟨n - 1, Nat.sub_lt hn one_pos⟩ : Fin n) ≤ Finset.univ.max' hJne :=
      Finset.le_max' _ _ (Finset.mem_univ _)
    have h1' : n - 1 ≤ (Finset.univ.max' hJne).val := h1
    have h2 : (Finset.univ.max' hJne).val < n := (Finset.univ.max' hJne).isLt
    omega
  rw [intervalCoeff_def, dite_eq_left ⟨hIne, hJne⟩]
  dsimp only
  simp only [hj1, hj2, and_self, ↓reduceIte, hne]
  split_ifs <;> norm_num

private lemma isMinmaxTrendFilter_eq_localPolyProj_univ {n d : ℕ} (hn : 0 < n) {R C_inf lam : ℝ}
    (hCinf_pos : 0 < C_inf)
    (hC_inf : ∀ {n' : ℕ} {I : Finset (Fin n')} (hI : I ∈ discreteIntervals n'),
      ∀ (z : EuclideanSpace ℝ (Fin n')) {i : Fin n'}, i ∈ I →
        |localPolyProj d I z i| ≤
          C_inf * (I.sup' (nonempty_of_mem_discreteIntervals hI) fun t ↦ |z t|))
    {y : EuclideanSpace ℝ (Fin n)} (hy : ∀ j : Fin n, |y j| ≤ 1 + R)
    (hlam : 2 * C_inf * (1 + R) * (n : ℝ) < lam) (i0 : Fin n)
    {θhat : EuclideanSpace ℝ (Fin n)} (hhat : IsMinmaxTrendFilter d lam y θhat) :
    θhat i0 = localPolyProj d Finset.univ y i0 := by
  have hR0 : 0 ≤ 1 + R := le_trans (abs_nonneg (y i0)) (hy i0)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlam_pos : 0 < lam := lt_of_le_of_lt (by positivity) hlam
  have hlam_div_gt : 2 * C_inf * (1 + R) < lam / (n : ℝ) := (lt_div_iff₀ hn_pos).mpr hlam
  have hproj_bd : ∀ {I : Finset (Fin n)} (hI : I ∈ discreteIntervals n), i0 ∈ I →
      |localPolyProj d I y i0| ≤ C_inf * (1 + R) := fun {I} hI hiI ↦
    (hC_inf hI y hiI).trans (mul_le_mul_of_nonneg_left
      (Finset.sup'_le _ _ fun j _ ↦ hy j) hCinf_pos.le)
  have hU_bd := hproj_bd (univ_mem_discreteIntervals hn) (Finset.mem_univ i0)
  have hJne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  have hj1 : ((Finset.univ : Finset (Fin n)).min' hJne).val = 0 := by
    have h0 : Finset.univ.min' hJne ≤ (⟨0, hn⟩ : Fin n) :=
      Finset.min'_le _ _ (Finset.mem_univ _)
    have h0' : (Finset.univ.min' hJne).val ≤ 0 := h0
    omega
  have hj2 : ((Finset.univ : Finset (Fin n)).max' hJne).val = n - 1 := by
    have h1 : (⟨n - 1, Nat.sub_lt hn one_pos⟩ : Fin n) ≤ Finset.univ.max' hJne :=
      Finset.le_max' _ _ (Finset.mem_univ _)
    have h1' : n - 1 ≤ (Finset.univ.max' hJne).val := h1
    have h2 : (Finset.univ.max' hJne).val < n := (Finset.univ.max' hJne).isLt
    omega
  have hcoeff_self : intervalCoeff (Finset.univ : Finset (Fin n)) Finset.univ = 0 := by
    rw [intervalCoeff_self_eq hJne]
    simp [hj1, hj2]
  have hpen_ge : ∀ {I : Finset (Fin n)}, I ∈ discreteIntervals n → I ≠ Finset.univ →
      2 * C_inf * (1 + R) ≤ 2 * lam * intervalCoeff I Finset.univ / (I.card : ℝ) := by
    intro I hI hne
    have hI_pos : (0 : ℝ) < I.card := Nat.cast_pos.mpr (card_pos_of_mem_discreteIntervals hI)
    have hI_le_n : (I.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)
    have hcoeff := half_le_intervalCoeff_univ hn hI hne
    have h1 : lam ≤ 2 * lam * intervalCoeff I Finset.univ := by nlinarith
    have h2 : lam / (n : ℝ) ≤ lam / (I.card : ℝ) :=
      div_le_div_of_nonneg_left hlam_pos.le hI_pos hI_le_n
    have h3 : lam / (I.card : ℝ) ≤ 2 * lam * intervalCoeff I Finset.univ / (I.card : ℝ) :=
      div_le_div_of_nonneg_right h1 hI_pos.le
    linarith
  have hUniv_mem : Finset.univ ∈ intervalsContaining i0 :=
    mem_intervalsContaining.mpr ⟨univ_mem_discreteIntervals hn, Finset.mem_univ i0⟩
  have hlo : localPolyProj d Finset.univ y i0 ≤ minmaxLower d lam y i0 := by
    refine le_trans ?_ (minmaxInnerMin_le_minmaxLower d lam y hUniv_mem)
    rw [minmaxInnerMin_def, dite_eq_left (Finset.mem_univ i0)]
    refine Finset.le_inf' _ _ fun I hI ↦ ?_
    obtain ⟨hI_int, hiI, _⟩ := mem_subintervalsContaining.mp hI
    rw [minmaxIntervalTerm_def]
    by_cases hEq : I = Finset.univ
    · subst hEq
      rw [hcoeff_self, mul_zero, zero_div, add_zero]
    · have hI_bd := hproj_bd hI_int hiI
      have hpen := hpen_ge hI_int hEq
      rw [one_mul]
      linarith [(abs_le.mp hI_bd).1, (abs_le.mp hU_bd).2]
  have hhi : minmaxUpper d lam y i0 ≤ localPolyProj d Finset.univ y i0 := by
    refine (minmaxUpper_le_minmaxInnerMax d lam y hUniv_mem).trans ?_
    rw [minmaxInnerMax_def, dite_eq_left (Finset.mem_univ i0)]
    refine Finset.sup'_le _ _ fun I hI ↦ ?_
    obtain ⟨hI_int, hiI, _⟩ := mem_subintervalsContaining.mp hI
    rw [minmaxIntervalTerm_def]
    by_cases hEq : I = Finset.univ
    · subst hEq
      rw [hcoeff_self, mul_zero, zero_div, add_zero]
    · have hI_bd := hproj_bd hI_int hiI
      have hpen := hpen_ge hI_int hEq
      have hneg : (-1 : ℝ) * (2 * lam) * intervalCoeff I Finset.univ / (I.card : ℝ) =
          -(2 * lam * intervalCoeff I Finset.univ / (I.card : ℝ)) := by ring
      rw [hneg]
      linarith [(abs_le.mp hI_bd).2, (abs_le.mp hU_bd).1]
  have hθ := (isMinmaxTrendFilter_iff d lam y θhat).mp hhat i0
  exact le_antisymm (hθ.2.trans hhi) (hlo.trans hθ.1)

/-- Standard Gaussian counterexample (`σ = 1`, `n = r + 1`) showing that `thm:slow` fails
for arbitrarily small positive `V` when no lower floor `c_floor * σ * log n / √n ≤ V` is
imposed. -/
theorem thm_slow_tiny_V_counterexample {r : ℕ} (hr : 1 ≤ r) {C_lam C_mse c : ℝ}
    (hClam : 0 < C_lam) (hCmse : 0 < C_mse) (hc : 0 < c) :
    ∃ (n : ℕ) (_ : 2 ≤ n) (θstar : EuclideanSpace ℝ (Fin n)), 0 < totalVariation r θstar ∧
        let V := totalVariation r θstar
        let lam := C_lam * (n : ℝ) ^ ((r : ℝ) / (2 * r + 1)) *
          V ^ (-(1 : ℝ) / (2 * r + 1)) * (1 : ℝ) ^ (1 + 1 / (2 * r + 1 : ℝ)) *
          (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * r + 1 : ℝ))
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real
            {x | ∀ θhat : EuclideanSpace ℝ (Fin n),
              IsMinmaxTrendFilter (r - 1) lam (θstar + x) θhat →
              (1 / (n : ℝ)) * ∑ i : Fin n, (θhat i - θstar i) ^ 2 ≤
                C_mse * (n : ℝ) ^ (-(2 * r : ℝ) / (2 * r + 1)) * V ^ ((2 : ℝ) / (2 * r + 1)) *
                  ((1 : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) ^ ((2 * r : ℝ) / (2 * r + 1))} <
          1 - (n : ℝ) ^ (-c) := by
  let n : ℕ := r + 1; have hn2 : 2 ≤ n := by omega
  have hrn : r < n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let pTarget : ℝ := 1 - (n : ℝ) ^ (-c)
  have hpTarget : 0 < pTarget := by
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hn1 (by linarith))
  obtain ⟨R, hR1, hbox⟩ :=
    exists_stdGaussian_box_compl_lt (by omega : 0 < n) (by linarith : 0 < pTarget / 2)
  let i0 : Fin n := ⟨0, by omega⟩
  let w : Fin n → ℝ := fun t ↦
    ((polyOnInterval n (r - 1) Finset.univ).starProjection
      (EuclideanSpace.single i0 (1 : ℝ))) t
  have hL_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      localPolyProj (r - 1) Finset.univ x i0 = ∑ t : Fin n, w t * x t :=
    fun x ↦ localPolyProj_eq_sum (r - 1) Finset.univ x i0
  have hL_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      localPolyProj (r - 1) Finset.univ x i0) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ localPolyProj (r - 1) Finset.univ x i0) =
        fun x ↦ ∑ t : Fin n, w t * x t := funext hL_eq
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun t _ ↦
      measurable_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) t).measurable
  let E : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m ↦
    {x | |localPolyProj (r - 1) Finset.univ x i0| < 1 / ((m : ℝ) + 1)}
  have hE_meas : ∀ m : ℕ, MeasurableSet (E m) := fun m ↦
    measurableSet_Iio.preimage (continuous_abs.measurable.comp hL_meas)
  have hE_anti : Antitone E := fun m₁ m₂ hm x hx ↦ lt_of_lt_of_le hx
    (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m₁ : ℝ) + 1)
      (by linarith [show (m₁ : ℝ) ≤ m₂ from Nat.cast_le.mpr hm]))
  let H0 : Set (EuclideanSpace ℝ (Fin n)) := {x | ∑ t : Fin n, w t * x t = 0}
  have hH0_real : (stdGaussian (EuclideanSpace ℝ (Fin n))).real H0 = 0 :=
    stdGaussian_hyperplane_measureReal_eq_zero (by omega : 0 < n)
      (localPolyProj_single_weight_pos (r - 1)
        (univ_mem_discreteIntervals (by omega : 0 < n)) (Finset.mem_univ i0)) 0
  have h_inter_sub : (⋂ m : ℕ, E m) ⊆ H0 := fun x hx ↦ by
    have hlt_all : ∀ m : ℕ, |localPolyProj (r - 1) Finset.univ x i0| < 1 / ((m : ℝ) + 1) :=
      fun m ↦ Set.mem_iInter.mp hx m
    have hy0 : |localPolyProj (r - 1) Finset.univ x i0| = 0 := by
      by_contra hne
      have hpos : 0 < |localPolyProj (r - 1) Finset.univ x i0| :=
        lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      exact absurd ((hlt_all m).trans hm) (lt_irrefl _)
    change ∑ t : Fin n, w t * x t = 0
    rw [← hL_eq x]
    exact abs_eq_zero.mp hy0
  have h_inter0 : (stdGaussian (EuclideanSpace ℝ (Fin n))) (⋂ m : ℕ, E m) = 0 := by
    have hreal0 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real (⋂ m : ℕ, E m) = 0 :=
      le_antisymm ((measureReal_mono h_inter_sub (measure_ne_top _ _)).trans_eq hH0_real)
        measureReal_nonneg
    rw [Measure.real_def, ENNReal.toReal_eq_zero_iff] at hreal0
    exact hreal0.resolve_right (measure_ne_top _ _)
  have h_tend :
      Filter.Tendsto (fun m ↦ (stdGaussian (EuclideanSpace ℝ (Fin n))) (E m))
        Filter.atTop (𝓝 0) := by
    rw [← h_inter0]
    exact tendsto_measure_iInter_atTop (fun m ↦ (hE_meas m).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top _ _⟩
  obtain ⟨m₀, hm₀⟩ :=
    (h_tend.eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos hpTarget))).exists
  have hE_m0 : (stdGaussian (EuclideanSpace ℝ (Fin n))).real (E m₀) < pTarget / 2 := by
    rw [Measure.real_def]
    exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hm₀).trans_eq
      (ENNReal.toReal_ofReal (half_pos hpTarget).le)
  let η : ℝ := 1 / ((m₀ : ℝ) + 1)
  have hη_pos : 0 < η := by positivity
  obtain ⟨C_inf, hCinf_pos, hC_inf⟩ := abs_localPolyProj_le_sup (r - 1)
  let A : ℝ := C_lam * (n : ℝ) ^ ((r : ℝ) / (2 * r + 1)) *
    ((n : ℝ) ^ (r - 1)) ^ (-(1 : ℝ) / (2 * r + 1)) *
    (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * r + 1 : ℝ))
  let D : ℝ := C_mse * (n : ℝ) ^ (-(2 * r : ℝ) / (2 * r + 1)) *
    ((n : ℝ) ^ (r - 1)) ^ ((2 : ℝ) / (2 * r + 1)) *
    ((Real.log (n : ℝ)) ^ 2) ^ ((2 * r : ℝ) / (2 * r + 1))
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hD_pos : 0 < D := by dsimp [D]; positivity
  let t : ℝ := min 1 (min (A / (4 * C_inf * (1 + R) * (n : ℝ)))
    (min (η / (2 * (C_inf + 1))) (Real.sqrt ((1 / (n : ℝ)) * (η / 2) ^ 2 / (D + 1)))))
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  let a : ℝ := t ^ (2 * r + 1); have ha_pos : 0 < a := pow_pos ht_pos _
  have ha_le_t : a ≤ t := pow_le_of_le_one ht_pos.le ht1 (by omega)
  let θstar : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩ a
  have hV_eq : totalVariation r θstar = (n : ℝ) ^ (r - 1) * a := by
    rw [totalVariation_single_last hrn a, abs_of_pos ha_pos]
  have hV_pos : 0 < totalVariation r θstar := by rw [hV_eq]; positivity
  let lam : ℝ := C_lam * (n : ℝ) ^ ((r : ℝ) / (2 * r + 1)) *
    (totalVariation r θstar) ^ (-(1 : ℝ) / (2 * r + 1)) * (1 : ℝ) ^ (1 + 1 / (2 * r + 1 : ℝ)) *
    (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * r + 1 : ℝ))
  have hd_ne : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
  have hlam_eq : lam = A / t := by
    have ha_rpow : a ^ (-(1 : ℝ) / (2 * r + 1)) = t⁻¹ := by
      dsimp [a]; rw [← Real.rpow_natCast t (2 * r + 1), ← Real.rpow_mul ht_pos.le,
        show ((2 * r + 1 : ℕ) : ℝ) * (-(1 : ℝ) / (2 * r + 1)) = -1 by
          push_cast; field_simp [hd_ne], Real.rpow_neg_one]
    dsimp [lam, A]
    rw [hV_eq, Real.mul_rpow (by positivity) ha_pos.le, ha_rpow, Real.one_rpow]; ring
  have hlam_nn : 0 ≤ lam := by rw [hlam_eq]; positivity
  have hD_eq : C_mse * (n : ℝ) ^ (-(2 * r : ℝ) / (2 * r + 1)) *
      (totalVariation r θstar) ^ ((2 : ℝ) / (2 * r + 1)) *
      ((1 : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) ^ ((2 * r : ℝ) / (2 * r + 1)) = D * t ^ 2 := by
    have ha_rpow : a ^ ((2 : ℝ) / (2 * r + 1)) = t ^ 2 := by
      dsimp [a]; rw [← Real.rpow_natCast t (2 * r + 1), ← Real.rpow_mul ht_pos.le,
        show ((2 * r + 1 : ℕ) : ℝ) * ((2 : ℝ) / (2 * r + 1)) = (2 : ℕ) by
          push_cast; field_simp [hd_ne], Real.rpow_natCast]
    dsimp [D]; rw [hV_eq, Real.mul_rpow (by positivity) ha_pos.le, ha_rpow, one_pow, one_mul]; ring
  have hθ0 : θstar i0 = 0 := by
    rw [PiLp.single_apply, ite_eq_right (Fin.ne_of_val_ne (by dsimp [i0, n]; omega))]
  have hlam_gt : 2 * C_inf * (1 + R) * (n : ℝ) < lam := by
    have ht_a : t ≤ A / (4 * C_inf * (1 + R) * (n : ℝ)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h1 : t * (4 * C_inf * (1 + R) * (n : ℝ)) ≤ A :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * C_inf * (1 + R) * (n : ℝ))).mp ht_a
    have h2 : 4 * C_inf * (1 + R) * (n : ℝ) ≤ A / t := (le_div_iff₀ ht_pos).mpr (by linarith)
    rw [hlam_eq]
    have hpos_rhs : 0 < C_inf * (1 + R) * (n : ℝ) := by positivity
    linarith
  have hCinf_t : C_inf * t ≤ η / 2 := by
    have ht_eta : t ≤ η / (2 * (C_inf + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h1 : t * (2 * (C_inf + 1)) ≤ η :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C_inf + 1))).mp ht_eta
    have h2 : 2 * C_inf * t ≤ 2 * (C_inf + 1) * t := by nlinarith
    linarith
  have hD_t_lt : D * t ^ 2 < (1 / (n : ℝ)) * (η / 2) ^ 2 := by
    have ht_d : t ≤ Real.sqrt ((1 / (n : ℝ)) * (η / 2) ^ 2 / (D + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsq : t ^ 2 ≤ (1 / (n : ℝ)) * (η / 2) ^ 2 / (D + 1) :=
      (pow_le_pow_left₀ ht_pos.le ht_d 2).trans_eq (Real.sq_sqrt (by positivity))
    have h1 : (D + 1) * t ^ 2 ≤ (1 / (n : ℝ)) * (η / 2) ^ 2 := by
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < D + 1)).mp hsq
      linarith
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    linarith
  have hsub : {x : EuclideanSpace ℝ (Fin n) | ∀ θhat : EuclideanSpace ℝ (Fin n),
      IsMinmaxTrendFilter (r - 1) lam (θstar + x) θhat →
      (1 / (n : ℝ)) * ∑ i : Fin n, (θhat i - θstar i) ^ 2 ≤
        C_mse * (n : ℝ) ^ (-(2 * r : ℝ) / (2 * r + 1)) *
          (totalVariation r θstar) ^ ((2 : ℝ) / (2 * r + 1)) *
          ((1 : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) ^ ((2 * r : ℝ) / (2 * r + 1))} ⊆
      {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, |x j| ≤ R}ᶜ ∪ E m₀ := by
    intro x hx
    by_contra hnot
    have hbox_x : ∀ j : Fin n, |x j| ≤ R := by_contra fun h ↦ hnot (Or.inl h)
    have hη_le : η ≤ |localPolyProj (r - 1) Finset.univ x i0| :=
      not_lt.mp fun h ↦ hnot (Or.inr h)
    have hy_bd : ∀ j : Fin n, |(θstar + x) j| ≤ 1 + R := fun j ↦ by
      rw [PiLp.add_apply]
      have hθj : |θstar j| ≤ 1 := by
        by_cases hlast : j = ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩
        · simp [θstar, hlast, abs_of_pos ha_pos, ha_le_t.trans ht1]
        · simp [θstar, hlast]
      exact (abs_add_le _ _).trans (add_le_add hθj (hbox_x j))
    obtain ⟨θhat, hhat⟩ := exists_isMinmaxTrendFilter hlam_nn (r := r - 1) (θstar + x)
    have hθhat_eq : θhat i0 = localPolyProj (r - 1) Finset.univ (θstar + x) i0 :=
      isMinmaxTrendFilter_eq_localPolyProj_univ (by omega : 0 < n) hCinf_pos hC_inf
        hy_bd hlam_gt i0 hhat
    have hθstar_proj : |localPolyProj (r - 1) Finset.univ θstar i0| ≤ η / 2 := by
      have hsup : (Finset.univ.sup' (nonempty_of_mem_discreteIntervals
          (univ_mem_discreteIntervals (by omega : 0 < n))) fun j ↦ |θstar j|) ≤ a :=
        Finset.sup'_le _ _ fun j _ ↦ by
          by_cases hlast : j = ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩
          · simp [θstar, hlast, abs_of_pos ha_pos]
          · simp [θstar, hlast, ha_pos.le]
      exact ((hC_inf (univ_mem_discreteIntervals (by omega : 0 < n)) θstar
        (Finset.mem_univ i0)).trans (mul_le_mul_of_nonneg_left hsup hCinf_pos.le)).trans
        ((mul_le_mul_of_nonneg_left ha_le_t hCinf_pos.le).trans hCinf_t)
    have hdiff_ge : η / 2 ≤ |θhat i0 - θstar i0| := by
      rw [hθhat_eq, hθ0, sub_zero, localPolyProj_add]
      have htri : |localPolyProj (r - 1) Finset.univ x i0| ≤
          |localPolyProj (r - 1) Finset.univ θstar i0 +
            localPolyProj (r - 1) Finset.univ x i0| +
            |localPolyProj (r - 1) Finset.univ θstar i0| := by
        calc |localPolyProj (r - 1) Finset.univ x i0|
            = |(localPolyProj (r - 1) Finset.univ θstar i0 +
                localPolyProj (r - 1) Finset.univ x i0) +
                (-localPolyProj (r - 1) Finset.univ θstar i0)| := by ring_nf
          _ ≤ |localPolyProj (r - 1) Finset.univ θstar i0 +
                localPolyProj (r - 1) Finset.univ x i0| +
                |-localPolyProj (r - 1) Finset.univ θstar i0| := abs_add_le _ _
          _ = _ := by rw [abs_neg]
      linarith
    have hmse_gt : D * t ^ 2 < (1 / (n : ℝ)) * ∑ i : Fin n, (θhat i - θstar i) ^ 2 := by
      have hsq1 : (η / 2) ^ 2 ≤ (θhat i0 - θstar i0) ^ 2 := by
        rw [← sq_abs (θhat i0 - θstar i0)]
        exact pow_le_pow_left₀ (by positivity) hdiff_ge 2
      have hsum := hsq1.trans (Finset.single_le_sum (f := fun i : Fin n ↦ (θhat i - θstar i) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i0))
      have hdiv : (1 / (n : ℝ)) * (η / 2) ^ 2 ≤
          (1 / (n : ℝ)) * ∑ i : Fin n, (θhat i - θstar i) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      linarith
    have hmse_le := hx θhat hhat
    rw [hD_eq] at hmse_le
    linarith
  have hle_union : (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      {x : EuclideanSpace ℝ (Fin n) | ∀ θhat : EuclideanSpace ℝ (Fin n),
        IsMinmaxTrendFilter (r - 1) lam (θstar + x) θhat →
        (1 / (n : ℝ)) * ∑ i : Fin n, (θhat i - θstar i) ^ 2 ≤
          C_mse * (n : ℝ) ^ (-(2 * r : ℝ) / (2 * r + 1)) *
            (totalVariation r θstar) ^ ((2 : ℝ) / (2 * r + 1)) *
            ((1 : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2) ^ ((2 * r : ℝ) / (2 * r + 1))} ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real
        {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, |x j| ≤ R}ᶜ +
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real (E m₀) :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  exact ⟨n, hn2, θstar, hV_pos, hle_union.trans_lt (by linarith)⟩

/-- Negation of the unfloored `thm:slow` claim (even with `1 - n^(-c)` tail and `0 < V`). -/
theorem not_thm_slow_tiny_V {r : ℕ} (hr : 1 ≤ r) :
    ¬ ∃ C_lam > 0, ∃ C_mse > 0, ∃ c > (0 : ℝ),
      ∀ {n : ℕ}, 2 ≤ n → ∀ {σ : ℝ}, 0 ≤ σ → ∀ (θstar : EuclideanSpace ℝ (Fin n)),
        let V := totalVariation r θstar; 0 < V →
        let lam := C_lam * (n : ℝ) ^ ((r : ℝ) / (2 * r + 1)) * V ^ (-(1 : ℝ) / (2 * r + 1)) *
          σ ^ (1 + 1 / (2 * r + 1 : ℝ)) * (Real.log (n : ℝ)) ^ ((1 : ℝ) / 2 + 1 / (2 * r + 1 : ℝ))
        ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {eps : Fin n → Ω → ℝ}, iIndepFun eps P →
          (∀ t s : Fin n, P.map (eps t) = P.map (eps s)) →
          (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
          1 - (n : ℝ) ^ (-c) ≤ P.real {ω | ∀ θhat : EuclideanSpace ℝ (Fin n),
            IsMinmaxTrendFilter (r - 1) lam (θstar + WithLp.toLp 2 (fun t ↦ eps t ω)) θhat →
            (1 / (n : ℝ)) * ∑ i : Fin n, (θhat i - θstar i) ^ 2 ≤
              C_mse * (n : ℝ) ^ (-(2 * r : ℝ) / (2 * r + 1)) * V ^ ((2 : ℝ) / (2 * r + 1)) *
                (σ ^ 2 * (Real.log (n : ℝ)) ^ 2) ^ ((2 * r : ℝ) / (2 * r + 1))} := by
  rintro ⟨C_lam, hClam, C_mse, hCmse, c, hc, hclaim⟩
  obtain ⟨n, hn2, θstar, hV, hlt⟩ := thm_slow_tiny_V_counterexample hr hClam hCmse hc
  have hn := hclaim hn2 zero_le_one θstar hV (stdGaussian_coord_iIndepFun n)
    (fun t s ↦ (stdGaussian_coord_hasLaw t).map_eq.trans (stdGaussian_coord_hasLaw s).map_eq.symm)
    stdGaussian_coord_hasSubgaussianMGF
  exact absurd (hn.trans_lt hlt) (lt_irrefl _)

end SlowRateCounterexamples

end Papers.arxiv_2410_03041

end
