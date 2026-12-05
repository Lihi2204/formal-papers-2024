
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

public import Papers.arxiv_2404_08387.WordConcatenation

/-!
# Uniform Convergence Rate for Iterated Lipschitz Probability Densities

This module formalizes Proposition 5.2 (`\label{gm-fbetaest}`, `\eqref{gm-fbeta}`) of
`arXiv:2404.08387`: for any Lipschitz probability density $g$ on $[0, 1)$ with Lipschitz constant
$L_g \ge 0$ and any decomposition $m = m_1 + m_2$ with $m_1 \ge n - 1$ and $m_2 \ge 2n$,
$$\|g_m - f_\beta\|_\infty \le C_1(n) \beta^{-m_1} L_g + C_2(n) (\beta^{-1} |\lambda_2|)^{m_2},$$
with constants $C_1(n), C_2(n) \ge 0$ independent of $g$, $L_g$, $m_1$, and $m_2$.

## Main declarations

* `Papers.arxiv_2404_08387.uniformSpecRateConst`: the constant $C_2(n)$ in the
  $O((\beta^{-1} |\lambda_2|)^{m_2})$ term of Proposition 5.2.
* `Papers.arxiv_2404_08387.lipschitz_iteratedDensity_sub_invariantDensity_bound`:
  Proposition 5.2 (`\label{gm-fbetaest}`, `\eqref{gm-fbeta}`).
* `Papers.arxiv_2404_08387.lipschitz_iteratedDensity_sub_invariantDensity_bound_all`: extension of
  the pointwise bound to all $x \in \mathbb{R}$.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory

namespace Papers.arxiv_2404_08387

/-- Constant $C_2(n)$ controlling the spectral remainder in Proposition 5.2. -/
noncomputable def uniformSpecRateConst {n : ℕ} (hn : 2 ≤ n) : ℝ :=
  (n : ℝ) ^ 2 * pseudoGoldenMean n * wordCountErrorConst hn * (secondRootModulus hn)⁻¹ ^ n

lemma uniformSpecRateConst_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ uniformSpecRateConst hn := by
  unfold uniformSpecRateConst
  refine mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (pseudoGoldenMean_pos hn).le)
    (wordCountErrorConst_nonneg hn)) ?_
  exact pow_nonneg (inv_nonneg.mpr (secondRootModulus_pos hn).le) n

private lemma integrableOn_of_lipschitzOn_Ico {g : ℝ → ℝ} {L_g : ℝ} (hLg : 0 ≤ L_g)
    (hg_lip : ∀ x ∈ Set.Ico 0 1, ∀ y ∈ Set.Ico 0 1, |g x - g y| ≤ L_g * |x - y|) :
    IntegrableOn g (Set.Ico 0 1) volume := by
  have hcont : ContinuousOn g (Set.Ico 0 1) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (L_g + 1), div_pos hε (by linarith), fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    have hbound := hg_lip y hy x hx
    have hle1 : L_g * |y - x| ≤ L_g * (ε / (L_g + 1)) :=
      mul_le_mul_of_nonneg_left hxy.le hLg
    have hlt2 : L_g * (ε / (L_g + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  have hmeas : MeasurableSet (Set.Ico (0 : ℝ) 1) := measurableSet_Ico
  refine Integrable.mono' (g := fun _ ↦ |g 0| + L_g)
    (integrableOn_const (hs := measure_Ico_lt_top.ne))
    (hcont.aestronglyMeasurable hmeas) ?_
  rw [ae_restrict_iff' hmeas]
  refine Filter.Eventually.of_forall fun x hx ↦ ?_
  rw [Real.norm_eq_abs]
  have h0 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hdiff := hg_lip x hx 0 h0
  rw [sub_zero, abs_of_nonneg hx.1] at hdiff
  have habs : |g x| ≤ |g 0| + |g x - g 0| := by
    have := abs_add_le (g 0) (g x - g 0)
    simpa using this
  nlinarith [hx.2]

private lemma sum_cylinderInterval_integral_eq_one {n m : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Set.Ico 0 1) volume)
    (hg_one : ∫ x in Set.Ico 0 1, g x = 1) :
    ∑ J' : AdmissibleWord n m, ∫ t in cylinderInterval J', g t = 1 := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (AdmissibleWord n m)))
      (fun J' : AdmissibleWord n m ↦ cylinderInterval J') :=
    fun J₁ _ J₂ _ hne ↦ cylinderInterval_pairwiseDisjoint hn hne
  have hunion : (⋃ J' ∈ (Finset.univ : Finset (AdmissibleWord n m)), cylinderInterval J') =
      Set.Ico 0 1 := by
    simp only [Finset.mem_univ, Set.iUnion_true]
    exact iUnion_cylinderInterval_eq_Ico hn
  have hmeas : ∀ J' ∈ (Finset.univ : Finset (AdmissibleWord n m)),
      MeasurableSet (cylinderInterval J') := fun J' _ ↦ by
    rw [cylinderInterval_def]; exact measurableSet_Ico
  have hint : ∀ J' ∈ (Finset.univ : Finset (AdmissibleWord n m)),
      IntegrableOn g (cylinderInterval J') volume := fun J' _ ↦
    hg_int.mono_set (cylinderInterval_subset_Ico hn J')
  have hsum :
      ∫ t in ⋃ J' ∈ (Finset.univ : Finset (AdmissibleWord n m)), cylinderInterval J', g t =
        ∑ J' ∈ (Finset.univ : Finset (AdmissibleWord n m)), ∫ t in cylinderInterval J', g t := by
    suffices h : ∀ S : Finset (AdmissibleWord n m),
        ∫ t in ⋃ J' ∈ S, cylinderInterval J', g t = ∑ J' ∈ S, ∫ t in cylinderInterval J', g t from
      h Finset.univ
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      have hdisj_a : Disjoint (cylinderInterval a) (⋃ i ∈ s, cylinderInterval i) := by
        rw [Set.disjoint_iUnion_right]
        intro i
        rw [Set.disjoint_iUnion_right]
        intro hi
        exact hdisj (Finset.mem_coe.mpr (Finset.mem_univ a))
          (Finset.mem_coe.mpr (Finset.mem_univ i)) (fun h ↦ ha (h ▸ hi))
      have hmeas_rest : MeasurableSet (⋃ i ∈ s, cylinderInterval i) :=
        Finset.measurableSet_biUnion s fun J' _ ↦ hmeas J' (Finset.mem_univ J')
      have hint_rest : IntegrableOn g (⋃ i ∈ s, cylinderInterval i) volume := by
        clear ih hdisj_a hmeas_rest ha a
        induction s using Finset.induction_on with
        | empty => simp
        | @insert b t hb iht =>
          rw [Finset.set_biUnion_insert]
          exact (hint b (Finset.mem_univ b)).union iht
      rw [setIntegral_union hdisj_a hmeas_rest (hint a (Finset.mem_univ a)) hint_rest, ih]
  rw [← hsum, hunion, hg_one]

/-- Proposition 5.2 (`\label{gm-fbetaest}`, `\eqref{gm-fbeta}`): for any Lipschitz probability
density $g$ on $[0, 1)$ with Lipschitz constant $L_g \ge 0$ and any $m_1 \ge n - 1$, $m_2 \ge 2n$,
$$|g_{m_1 + m_2}(x) - f_\beta(x)| \le
  C_1(n) \beta^{-m_1} L_g + C_2(n) (\beta^{-1} |\lambda_2|)^{m_2}$$
uniformly for all $x \in [0, 1)$, with $C_1(n), C_2(n) \ge 0$ independent of $g$, $L_g$, $m_1$,
and $m_2$. -/
theorem lipschitz_iteratedDensity_sub_invariantDensity_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {g : ℝ → ℝ} {L_g : ℝ},
        0 ≤ L_g →
        (∀ x ∈ Set.Ico 0 1, 0 ≤ g x) →
        (∀ x ∈ Set.Ico 0 1, ∀ y ∈ Set.Ico 0 1, |g x - g y| ≤ L_g * |x - y|) →
        (∫ x in Set.Ico 0 1, g x = 1) →
        ∀ {m₁ m₂ : ℕ}, n - 1 ≤ m₁ → 2 * n ≤ m₂ →
          ∀ x ∈ Set.Ico 0 1,
            |iteratedDensity n g (m₁ + m₂) x - invariantDensity n x| ≤
              C₁ * (pseudoGoldenMean n)⁻¹ ^ m₁ * L_g +
                C₂ * ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ m₂ := by
  classical
  refine ⟨uniformLipRateConst hn, uniformSpecRateConst hn,
    uniformLipRateConst_nonneg hn, uniformSpecRateConst_nonneg hn, ?_⟩
  intro g L_g hLg hg_nonneg hg_lip hg_one m₁ m₂ hm₁ hm₂ x hx
  have hg_int := integrableOn_of_lipschitzOn_Ico hLg hg_lip
  have hβ_pos := pseudoGoldenMean_pos hn
  have hβ_ne := pseudoGoldenMean_ne_zero hn
  have hβ_inv_pos : 0 < (pseudoGoldenMean n)⁻¹ := inv_pos.mpr hβ_pos
  have hl2_pos := secondRootModulus_pos hn
  have hl2_lt1 := secondRootModulus_lt_one hn
  let m := m₁ + m₂
  let avg : AdmissibleWord n m₁ → ℝ := fun J' ↦
    (cylinderScale J')⁻¹ * pseudoGoldenMean n ^ m₁ * ∫ t in cylinderInterval J', g t
  let approx : ℝ :=
    ∑ J : AdmissibleWord n m,
      if x ∈ Set.Ico 0 (cylinderScale J) then
        (pseudoGoldenMean n)⁻¹ ^ m * avg (wordPrefix J)
      else 0
  have hgm_eq : iteratedDensity n g m x =
      ∑ J : AdmissibleWord n m,
        if x ∈ Set.Ico 0 (cylinderScale J) then
          (pseudoGoldenMean n)⁻¹ ^ m * g (cylinderLeft J + (pseudoGoldenMean n)⁻¹ ^ m * x)
        else 0 := by
    rw [iteratedDensity_def, ite_eq_left hx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    split_ifs <;> ring
  have hlip_term : ∀ J : AdmissibleWord n m,
      |(if x ∈ Set.Ico 0 (cylinderScale J) then
          (pseudoGoldenMean n)⁻¹ ^ m * g (cylinderLeft J + (pseudoGoldenMean n)⁻¹ ^ m * x)
        else 0) -
       (if x ∈ Set.Ico 0 (cylinderScale J) then
          (pseudoGoldenMean n)⁻¹ ^ m * avg (wordPrefix J)
        else 0)| ≤
      (pseudoGoldenMean n)⁻¹ ^ m * ((pseudoGoldenMean n)⁻¹ ^ m₁ * L_g) := by
    intro J
    by_cases hxJ : x ∈ Set.Ico 0 (cylinderScale J)
    · simp only [hxJ, ↓reduceIte, ← mul_sub, abs_mul,
        abs_of_nonneg (pow_nonneg hβ_inv_pos.le m)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hβ_inv_pos.le m)
      let y := cylinderLeft J + (pseudoGoldenMean n)⁻¹ ^ m * x
      have hy_mem : y ∈ cylinderInterval J := by
        rw [cylinderInterval_def, Set.mem_Ico]
        have hp := pow_pos hβ_inv_pos m
        exact ⟨by nlinarith [hxJ.1], by nlinarith [hxJ.2]⟩
      have hy_pref : y ∈ cylinderInterval (wordPrefix J) :=
        cylinderInterval_subset_wordPrefix hn J hy_mem
      have hy01 : y ∈ Set.Ico 0 1 := cylinderInterval_subset_Ico hn (wordPrefix J) hy_pref
      let J' := wordPrefix J
      have hK_pos : 0 < cylinderScale J' := cylinderScale_pos hn J'
      have hK_le1 : cylinderScale J' ≤ 1 := cylinderScale_le_one hn J'
      have hscale_prod :
          ((cylinderScale J')⁻¹ * pseudoGoldenMean n ^ m₁) *
            (cylinderScale J' * (pseudoGoldenMean n)⁻¹ ^ m₁) = 1 := by
        calc ((cylinderScale J')⁻¹ * pseudoGoldenMean n ^ m₁) *
              (cylinderScale J' * (pseudoGoldenMean n)⁻¹ ^ m₁)
            = ((cylinderScale J')⁻¹ * cylinderScale J') *
                (pseudoGoldenMean n ^ m₁ * (pseudoGoldenMean n)⁻¹ ^ m₁) := by ring
          _ = 1 := by
              rw [inv_mul_cancel₀ hK_pos.ne', ← mul_pow, mul_inv_cancel₀ hβ_ne, one_pow, mul_one]
      have hconst_eq :
          g y = ((cylinderScale J')⁻¹ * pseudoGoldenMean n ^ m₁) *
            ∫ _t in cylinderInterval J', g y := by
        rw [setIntegral_const, Measure.real, cylinderInterval_def, Real.volume_Ico,
          add_sub_cancel_left, smul_eq_mul,
          ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hβ_inv_pos.le m₁) hK_pos.le)]
        have h1 : (pseudoGoldenMean n)⁻¹ ^ m₁ * cylinderScale J' * g y =
            (cylinderScale J' * (pseudoGoldenMean n)⁻¹ ^ m₁) * g y := by ring
        rw [h1, ← mul_assoc, hscale_prod, one_mul]
      have hsub_int :
          g y - avg J' =
            ((cylinderScale J')⁻¹ * pseudoGoldenMean n ^ m₁) *
              ∫ t in cylinderInterval J', (g y - g t) := by
        dsimp [avg]
        nth_rw 1 [hconst_eq]
        rw [← mul_sub]
        congr 1
        have h_c_int : IntegrableOn (fun _ : ℝ ↦ g y) (cylinderInterval J') volume := by
          rw [cylinderInterval_def]
          exact integrableOn_const (hs := measure_Ico_lt_top.ne)
        exact (integral_sub h_c_int (hg_int.mono_set (cylinderInterval_subset_Ico hn J'))).symm
      have hpref_int :
          IntegrableOn (fun t ↦ g y - g t) (cylinderInterval J') volume :=
        (integrableOn_const (hs := measure_Ico_lt_top.ne)).sub
          (hg_int.mono_set (cylinderInterval_subset_Ico hn J'))
      have hpt_bound :
          ∀ t ∈ cylinderInterval J', |g y - g t| ≤ (pseudoGoldenMean n)⁻¹ ^ m₁ * L_g := by
        intro t ht
        have ht01 := cylinderInterval_subset_Ico hn J' ht
        rw [cylinderInterval_def, Set.mem_Ico] at hy_pref ht
        have hdist : |y - t| ≤ (pseudoGoldenMean n)⁻¹ ^ m₁ := by
          rw [abs_le]
          have h1 : (pseudoGoldenMean n)⁻¹ ^ m₁ * cylinderScale J' ≤
              (pseudoGoldenMean n)⁻¹ ^ m₁ := by
            nlinarith [pow_nonneg hβ_inv_pos.le m₁]
          exact ⟨by linarith [hy_pref.1, ht.2], by linarith [hy_pref.2, ht.1]⟩
        calc |g y - g t|
            ≤ L_g * |y - t| := hg_lip y hy01 t ht01
          _ ≤ L_g * (pseudoGoldenMean n)⁻¹ ^ m₁ := mul_le_mul_of_nonneg_left hdist hLg
          _ = (pseudoGoldenMean n)⁻¹ ^ m₁ * L_g := by ring
      have hint_abs :
          |∫ t in cylinderInterval J', (g y - g t)| ≤
            (cylinderScale J' * (pseudoGoldenMean n)⁻¹ ^ m₁) *
              ((pseudoGoldenMean n)⁻¹ ^ m₁ * L_g) := by
        refine (abs_integral_le_integral_abs).trans ?_
        have hle := setIntegral_mono_on hpref_int.norm
          (integrableOn_const (hs := measure_Ico_lt_top.ne))
          (by rw [cylinderInterval_def]; exact measurableSet_Ico) hpt_bound
        refine hle.trans ?_
        rw [setIntegral_const, Measure.real, cylinderInterval_def, Real.volume_Ico,
          add_sub_cancel_left, smul_eq_mul,
          ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hβ_inv_pos.le m₁) hK_pos.le)]
        have : (pseudoGoldenMean n)⁻¹ ^ m₁ * cylinderScale J' =
            cylinderScale J' * (pseudoGoldenMean n)⁻¹ ^ m₁ := by ring
        rw [this]
      have hpre_nonneg : 0 ≤ (cylinderScale J')⁻¹ * pseudoGoldenMean n ^ m₁ :=
        mul_nonneg (inv_nonneg.mpr hK_pos.le) (pow_nonneg hβ_pos.le m₁)
      rw [hsub_int, abs_mul, abs_of_nonneg hpre_nonneg]
      calc ((cylinderScale J')⁻¹ * pseudoGoldenMean n ^ m₁) *
            |∫ t in cylinderInterval J', (g y - g t)|
          ≤ ((cylinderScale J')⁻¹ * pseudoGoldenMean n ^ m₁) *
              ((cylinderScale J' * (pseudoGoldenMean n)⁻¹ ^ m₁) *
                ((pseudoGoldenMean n)⁻¹ ^ m₁ * L_g)) :=
            mul_le_mul_of_nonneg_left hint_abs hpre_nonneg
        _ = (((cylinderScale J')⁻¹ * pseudoGoldenMean n ^ m₁) *
              (cylinderScale J' * (pseudoGoldenMean n)⁻¹ ^ m₁)) *
              ((pseudoGoldenMean n)⁻¹ ^ m₁ * L_g) := by ring
        _ = (pseudoGoldenMean n)⁻¹ ^ m₁ * L_g := by rw [hscale_prod, one_mul]
    · simp only [hxJ, ↓reduceIte, sub_self, abs_zero]
      exact mul_nonneg (pow_nonneg hβ_inv_pos.le m)
        (mul_nonneg (pow_nonneg hβ_inv_pos.le m₁) hLg)
  have hlip_err :
      |iteratedDensity n g m x - approx| ≤
        uniformLipRateConst hn * (pseudoGoldenMean n)⁻¹ ^ m₁ * L_g := by
    rw [hgm_eq]
    dsimp [approx]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun J _ ↦ hlip_term J).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hm_ge : n - 1 ≤ m := by omega
    have hcard_le := card_admissibleWord_mul_inv_pow_le hn hm_ge
    calc (Fintype.card (AdmissibleWord n m) : ℝ) *
          ((pseudoGoldenMean n)⁻¹ ^ m * ((pseudoGoldenMean n)⁻¹ ^ m₁ * L_g))
        = ((Fintype.card (AdmissibleWord n m) : ℝ) * (pseudoGoldenMean n)⁻¹ ^ m) *
            ((pseudoGoldenMean n)⁻¹ ^ m₁ * L_g) := by ring
      _ ≤ uniformLipRateConst hn * ((pseudoGoldenMean n)⁻¹ ^ m₁ * L_g) :=
          mul_le_mul_of_nonneg_right hcard_le
            (mul_nonneg (pow_nonneg hβ_inv_pos.le m₁) hLg)
      _ = uniformLipRateConst hn * (pseudoGoldenMean n)⁻¹ ^ m₁ * L_g := by ring
  have hfib_sum : ∀ J' : AdmissibleWord n m₁,
      (∑ J : { J : AdmissibleWord n m // wordPrefix J = J' },
        if x ∈ Set.Ico 0 (cylinderScale J.1) then (1 : ℝ) else 0) =
      ∑ k : Fin (n - trailingOnes J'),
        ∑ s : Fin n,
          (if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1)) then (1 : ℝ) else 0) *
            (wordCount n (m₂ - (k.1 + 1)) s.1 : ℝ) := by
    intro J'
    have heq := Fintype.sum_equiv (splitWordEquiv hn hm₁ hm₂ J')
      (fun J : { J : AdmissibleWord n m // wordPrefix J = J' } ↦
        if x ∈ Set.Ico 0 (cylinderScale J.1) then (1 : ℝ) else 0)
      (fun kw : Σ k : Fin (n - trailingOnes J'), AdmissibleWord n (m₂ - (k.1 + 1)) ↦
        if x ∈ Set.Ico 0 (invBetaCumulSum n (n - trailingOnes kw.2)) then (1 : ℝ) else 0)
      (fun J ↦ by
        rcases J with ⟨J, hJ⟩
        have hleft := (splitWordEquiv hn hm₁ hm₂ J').left_inv ⟨J, hJ⟩
        have htr : trailingOnes ((splitWordEquiv hn hm₁ hm₂ J') ⟨J, hJ⟩).2 = trailingOnes J := by
          have htr1 := trailingOnes_joinWord hn hm₁ hm₂ J'
            ((splitWordEquiv hn hm₁ hm₂ J') ⟨J, hJ⟩).1
            ((splitWordEquiv hn hm₁ hm₂ J') ⟨J, hJ⟩).2
          have hJ_eq : joinWord hn hm₁ hm₂ J'
              ((splitWordEquiv hn hm₁ hm₂ J') ⟨J, hJ⟩).1
              ((splitWordEquiv hn hm₁ hm₂ J') ⟨J, hJ⟩).2 = J :=
            congrArg Subtype.val hleft
          rw [hJ_eq] at htr1
          exact htr1.symm
        rw [htr, cylinderScale_eq_invBetaCumulSum])
    rw [heq, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsplit_s :
        (∑ W : AdmissibleWord n (m₂ - (k.1 + 1)),
          if x ∈ Set.Ico 0 (invBetaCumulSum n (n - trailingOnes W)) then (1 : ℝ) else 0) =
        ∑ s : Fin n,
          ∑ _W : { W : AdmissibleWord n (m₂ - (k.1 + 1)) // trailingOnes W = s.1 },
            if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1)) then (1 : ℝ) else 0 := by
      let eW : (Σ s : Fin n,
          { W : AdmissibleWord n (m₂ - (k.1 + 1)) // trailingOnes W = s.1 }) ≃
          AdmissibleWord n (m₂ - (k.1 + 1)) :=
        { toFun := fun ⟨_, W, _⟩ ↦ W
          invFun := fun W ↦ ⟨⟨trailingOnes W, trailingOnes_lt_n hn W⟩, W, rfl⟩
          left_inv := fun ⟨s, W, hW⟩ ↦ by
            rcases s with ⟨s, hs⟩
            dsimp at hW
            subst hW
            rfl
          right_inv := fun _ ↦ rfl }
      rw [← Fintype.sum_equiv eW
        (fun p ↦ if x ∈ Set.Ico 0 (invBetaCumulSum n (n - trailingOnes p.2.1)) then (1 : ℝ) else 0)
        (fun W ↦ if x ∈ Set.Ico 0 (invBetaCumulSum n (n - trailingOnes W)) then (1 : ℝ) else 0)
        (fun _ ↦ rfl), Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun W _ ↦ ?_
      rw [W.2]
    rw [hsplit_s]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [wordCount_def, mul_comm]
  have happrox_fib :
      approx =
        ∑ J' : AdmissibleWord n m₁,
          ((pseudoGoldenMean n)⁻¹ ^ m * avg J') *
            (∑ J : { J : AdmissibleWord n m // wordPrefix J = J' },
              if x ∈ Set.Ico 0 (cylinderScale J.1) then (1 : ℝ) else 0) := by
    let eAll : (Σ J' : AdmissibleWord n m₁,
        { J : AdmissibleWord n m // wordPrefix J = J' }) ≃ AdmissibleWord n m :=
      { toFun := fun ⟨_, J, _⟩ ↦ J
        invFun := fun J ↦ ⟨wordPrefix J, J, rfl⟩
        left_inv := fun ⟨J', J, hJ⟩ ↦ by subst hJ; rfl
        right_inv := fun _ ↦ rfl }
    dsimp [approx]
    rw [← Fintype.sum_equiv eAll
      (fun p ↦ if x ∈ Set.Ico 0 (cylinderScale p.2.1) then
        (pseudoGoldenMean n)⁻¹ ^ m * avg p.1 else 0)
      _
      (fun ⟨J', J, hJ⟩ ↦ by simp [eAll, hJ]), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun J' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    split_ifs <;> ring
  have hD_rel : (pseudoGoldenMean n) ^ (n - 1) * (innerVU n)⁻¹ = (normConstD n)⁻¹ := by
    have hD_def : normConstD n = (pseudoGoldenMean n)⁻¹ ^ (n - 1) * innerVU n := rfl
    rw [hD_def, mul_inv, inv_pow, inv_inv]
  have hinv_eq :
      invariantDensity n x =
        ∑ J' : AdmissibleWord n m₁,
          (∫ t in cylinderInterval J', g t) *
            ∑ s : Fin n,
              (if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1)) then
                (pseudoGoldenMean n)⁻¹ ^ s.1 * (normConstD n)⁻¹
              else 0) := by
    rw [← Finset.sum_mul, sum_cylinderInterval_integral_eq_one hn hg_int hg_one, one_mul,
      invariantDensity_eq_cumulSum hn hx,
      ← Fin.sum_univ_eq_sum_range (fun s ↦
        if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s)) then
          (pseudoGoldenMean n)⁻¹ ^ s * (normConstD n)⁻¹
        else 0)]
  have hspec_err :
      |approx - invariantDensity n x| ≤
        uniformSpecRateConst hn * ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ m₂ := by
    rw [happrox_fib, hinv_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm_J' : ∀ J' : AdmissibleWord n m₁,
        |((pseudoGoldenMean n)⁻¹ ^ m * avg J') *
            (∑ J : { J : AdmissibleWord n m // wordPrefix J = J' },
              if x ∈ Set.Ico 0 (cylinderScale J.1) then (1 : ℝ) else 0) -
          (∫ t in cylinderInterval J', g t) *
            ∑ s : Fin n,
              (if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1)) then
                (pseudoGoldenMean n)⁻¹ ^ s.1 * (normConstD n)⁻¹
              else 0)| ≤
        (∫ t in cylinderInterval J', g t) *
          (uniformSpecRateConst hn *
            ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ m₂) := by
      intro J'
      rw [hfib_sum J']
      have hK_pos := cylinderScale_pos hn J'
      have htr_lt := trailingOnes_lt_n hn J'
      have hK_sum :
          (∑ k : Fin (n - trailingOnes J'), (pseudoGoldenMean n)⁻¹ ^ (k.1 + 1)) =
            cylinderScale J' := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ (pseudoGoldenMean n)⁻¹ ^ (k + 1)), cylinderScale_def]
      have hpref_fact :
          (pseudoGoldenMean n)⁻¹ ^ m * avg J' =
            (∫ t in cylinderInterval J', g t) *
              ((cylinderScale J')⁻¹ * (pseudoGoldenMean n)⁻¹ ^ m₂) := by
        dsimp [avg, m]
        calc (pseudoGoldenMean n)⁻¹ ^ (m₁ + m₂) *
              ((cylinderScale J')⁻¹ * pseudoGoldenMean n ^ m₁ *
                ∫ t in cylinderInterval J', g t)
            = (∫ t in cylinderInterval J', g t) *
                ((cylinderScale J')⁻¹ *
                  (pseudoGoldenMean n ^ m₁ * (pseudoGoldenMean n)⁻¹ ^ m₁) *
                  (pseudoGoldenMean n)⁻¹ ^ m₂) := by
              rw [pow_add]; ring
          _ = (∫ t in cylinderInterval J', g t) *
                ((cylinderScale J')⁻¹ * (pseudoGoldenMean n)⁻¹ ^ m₂) := by
              rw [← mul_pow, mul_inv_cancel₀ hβ_ne, one_pow, mul_one]
      have hmain_id :
          ((cylinderScale J')⁻¹ * (pseudoGoldenMean n)⁻¹ ^ m₂) *
            (∑ k : Fin (n - trailingOnes J'),
              ∑ s : Fin n,
                (if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1)) then (1 : ℝ) else 0) *
                  (pseudoGoldenMean n ^ (m₂ - (k.1 + 1) + n - 1 - s.1) * (innerVU n)⁻¹)) =
          ∑ s : Fin n,
            (if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1)) then
              (pseudoGoldenMean n)⁻¹ ^ s.1 * (normConstD n)⁻¹
            else 0) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hxs : x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1))
        · simp only [hxs, ↓reduceIte, one_mul]
          have hpow_split : ∀ k : Fin (n - trailingOnes J'),
              pseudoGoldenMean n ^ (m₂ - (k.1 + 1) + n - 1 - s.1) =
                pseudoGoldenMean n ^ m₂ * (pseudoGoldenMean n)⁻¹ ^ (k.1 + 1) *
                  pseudoGoldenMean n ^ (n - 1) * (pseudoGoldenMean n)⁻¹ ^ s.1 := by
            intro k
            have hk_lt := k.2
            have hs_lt := s.2
            have hexp : m₂ - (k.1 + 1) + n - 1 - s.1 + (k.1 + 1 + s.1) = m₂ + (n - 1) := by
              omega
            have h1 : pseudoGoldenMean n ^ (m₂ - (k.1 + 1) + n - 1 - s.1) *
                pseudoGoldenMean n ^ (k.1 + 1 + s.1) =
                pseudoGoldenMean n ^ (m₂ + (n - 1)) := by
              rw [← pow_add, hexp]
            calc pseudoGoldenMean n ^ (m₂ - (k.1 + 1) + n - 1 - s.1)
                = (pseudoGoldenMean n ^ (m₂ - (k.1 + 1) + n - 1 - s.1) *
                    pseudoGoldenMean n ^ (k.1 + 1 + s.1)) *
                    (pseudoGoldenMean n)⁻¹ ^ (k.1 + 1 + s.1) := by
                  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ_ne, one_pow, mul_one]
              _ = pseudoGoldenMean n ^ (m₂ + (n - 1)) *
                    (pseudoGoldenMean n)⁻¹ ^ (k.1 + 1 + s.1) := by rw [h1]
              _ = pseudoGoldenMean n ^ m₂ * (pseudoGoldenMean n)⁻¹ ^ (k.1 + 1) *
                    pseudoGoldenMean n ^ (n - 1) * (pseudoGoldenMean n)⁻¹ ^ s.1 := by
                  rw [pow_add, pow_add]; ring
          simp_rw [hpow_split, ← Finset.sum_mul, ← Finset.mul_sum, hK_sum]
          calc (cylinderScale J')⁻¹ * (pseudoGoldenMean n)⁻¹ ^ m₂ *
                (pseudoGoldenMean n ^ m₂ * cylinderScale J' *
                  pseudoGoldenMean n ^ (n - 1) * (pseudoGoldenMean n)⁻¹ ^ s.1 * (innerVU n)⁻¹)
              = ((cylinderScale J')⁻¹ * cylinderScale J') *
                  ((pseudoGoldenMean n)⁻¹ ^ m₂ * pseudoGoldenMean n ^ m₂) *
                  (pseudoGoldenMean n)⁻¹ ^ s.1 *
                  (pseudoGoldenMean n ^ (n - 1) * (innerVU n)⁻¹) := by ring
            _ = (pseudoGoldenMean n)⁻¹ ^ s.1 * (normConstD n)⁻¹ := by
                rw [inv_mul_cancel₀ hK_pos.ne', ← mul_pow, inv_mul_cancel₀ hβ_ne,
                  one_pow, mul_one, one_mul, hD_rel]
        · simp [hxs]
      rw [hpref_fact, mul_assoc, ← mul_sub, ← hmain_id, ← mul_sub]
      have hint_nonneg : 0 ≤ ∫ t in cylinderInterval J', g t :=
        setIntegral_nonneg (by rw [cylinderInterval_def]; exact measurableSet_Ico)
          fun t ht ↦ hg_nonneg t (cylinderInterval_subset_Ico hn J' ht)
      rw [abs_mul, abs_of_nonneg hint_nonneg]
      refine mul_le_mul_of_nonneg_left ?_ hint_nonneg
      rw [abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hK_pos.le)
        (pow_nonneg hβ_inv_pos.le m₂))]
      rw [← Finset.sum_sub_distrib]
      have hK_inv_le : (cylinderScale J')⁻¹ ≤ pseudoGoldenMean n := by
        have hK_ge : (pseudoGoldenMean n)⁻¹ ≤ cylinderScale J' := by
          rw [cylinderScale_def]
          have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n - trailingOnes J' - 1),
              (pseudoGoldenMean n)⁻¹ ^ (k + 1 + 1) :=
            Finset.sum_nonneg fun _ _ ↦ pow_nonneg hβ_inv_pos.le _
          have h0_eq : (pseudoGoldenMean n)⁻¹ ^ (0 + 1) = (pseudoGoldenMean n)⁻¹ := pow_one _
          have hsub_eq : n - trailingOnes J' - 1 + 1 = n - trailingOnes J' := by omega
          rw [← hsub_eq, Finset.sum_range_succ']
          linarith
        have hinv := inv_anti₀ hβ_inv_pos hK_ge
        rwa [inv_inv] at hinv
      have hsum_err :
          |∑ k : Fin (n - trailingOnes J'),
            ((∑ s : Fin n,
                (if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1)) then (1 : ℝ) else 0) *
                  (wordCount n (m₂ - (k.1 + 1)) s.1 : ℝ)) -
              ∑ s : Fin n,
                (if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1)) then (1 : ℝ) else 0) *
                  (pseudoGoldenMean n ^ (m₂ - (k.1 + 1) + n - 1 - s.1) *
                    (innerVU n)⁻¹))| ≤
          (n : ℝ) ^ 2 * wordCountErrorConst hn *
            (secondRootModulus hn)⁻¹ ^ n * secondRootModulus hn ^ m₂ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm_k : ∀ k : Fin (n - trailingOnes J'),
            |(∑ s : Fin n,
                (if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1)) then (1 : ℝ) else 0) *
                  (wordCount n (m₂ - (k.1 + 1)) s.1 : ℝ)) -
              ∑ s : Fin n,
                (if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1)) then (1 : ℝ) else 0) *
                  (pseudoGoldenMean n ^ (m₂ - (k.1 + 1) + n - 1 - s.1) * (innerVU n)⁻¹)| ≤
            (n : ℝ) * wordCountErrorConst hn *
              (secondRootModulus hn)⁻¹ ^ n * secondRootModulus hn ^ m₂ := by
          intro k
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm_s : ∀ s : Fin n,
              |(if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1)) then (1 : ℝ) else 0) *
                  (wordCount n (m₂ - (k.1 + 1)) s.1 : ℝ) -
                (if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1)) then (1 : ℝ) else 0) *
                  (pseudoGoldenMean n ^ (m₂ - (k.1 + 1) + n - 1 - s.1) * (innerVU n)⁻¹)| ≤
              wordCountErrorConst hn *
                (secondRootModulus hn)⁻¹ ^ n * secondRootModulus hn ^ m₂ := by
            intro s
            have hk_lt := k.2
            have hm2_ge : n - 1 ≤ m₂ - (k.1 + 1) := by omega
            have hasym := wordCount_asymptotic hn hm2_ge s
            have hl2_pow :
                secondRootModulus hn ^ (m₂ - (k.1 + 1)) ≤
                  (secondRootModulus hn)⁻¹ ^ n * secondRootModulus hn ^ m₂ := by
              have hle1 : secondRootModulus hn ^ (m₂ - (k.1 + 1)) ≤
                  secondRootModulus hn ^ (m₂ - n) :=
                pow_le_pow_of_le_one hl2_pos.le hl2_lt1.le (by omega)
              calc secondRootModulus hn ^ (m₂ - (k.1 + 1))
                  ≤ secondRootModulus hn ^ (m₂ - n) := hle1
                _ = ((secondRootModulus hn)⁻¹ ^ n * secondRootModulus hn ^ n) *
                      secondRootModulus hn ^ (m₂ - n) := by
                    rw [← mul_pow, inv_mul_cancel₀ hl2_pos.ne', one_pow, one_mul]
                _ = (secondRootModulus hn)⁻¹ ^ n *
                      (secondRootModulus hn ^ n * secondRootModulus hn ^ (m₂ - n)) := by ring
                _ = (secondRootModulus hn)⁻¹ ^ n * secondRootModulus hn ^ m₂ := by
                    rw [← pow_add, Nat.add_sub_of_le (by omega : n ≤ m₂)]
            by_cases hxs : x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1))
            · simp only [hxs, ↓reduceIte, one_mul]
              calc |(wordCount n (m₂ - (k.1 + 1)) s.1 : ℝ) -
                    pseudoGoldenMean n ^ (m₂ - (k.1 + 1) + n - 1 - s.1) * (innerVU n)⁻¹|
                  ≤ wordCountErrorConst hn * secondRootModulus hn ^ (m₂ - (k.1 + 1)) := hasym
                _ ≤ wordCountErrorConst hn *
                      ((secondRootModulus hn)⁻¹ ^ n * secondRootModulus hn ^ m₂) :=
                    mul_le_mul_of_nonneg_left hl2_pow (wordCountErrorConst_nonneg hn)
                _ = wordCountErrorConst hn *
                      (secondRootModulus hn)⁻¹ ^ n * secondRootModulus hn ^ m₂ := by ring
            · simp only [hxs, ↓reduceIte, zero_mul, sub_self, abs_zero]
              exact mul_nonneg (mul_nonneg (wordCountErrorConst_nonneg hn)
                (pow_nonneg (inv_nonneg.mpr hl2_pos.le) n)) (pow_nonneg hl2_pos.le m₂)
          calc ∑ s : Fin n,
                |(if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1)) then (1 : ℝ) else 0) *
                    (wordCount n (m₂ - (k.1 + 1)) s.1 : ℝ) -
                  (if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1)) then (1 : ℝ) else 0) *
                    (pseudoGoldenMean n ^ (m₂ - (k.1 + 1) + n - 1 - s.1) * (innerVU n)⁻¹)|
              ≤ ∑ _s : Fin n,
                  (wordCountErrorConst hn *
                    (secondRootModulus hn)⁻¹ ^ n * secondRootModulus hn ^ m₂) :=
                Finset.sum_le_sum fun s _ ↦ hterm_s s
            _ = (n : ℝ) * wordCountErrorConst hn *
                  (secondRootModulus hn)⁻¹ ^ n * secondRootModulus hn ^ m₂ := by
                simp [mul_assoc]
        calc ∑ k : Fin (n - trailingOnes J'),
              |(∑ s : Fin n,
                  (if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1)) then (1 : ℝ) else 0) *
                    (wordCount n (m₂ - (k.1 + 1)) s.1 : ℝ)) -
                ∑ s : Fin n,
                  (if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1)) then (1 : ℝ) else 0) *
                    (pseudoGoldenMean n ^ (m₂ - (k.1 + 1) + n - 1 - s.1) * (innerVU n)⁻¹)|
            ≤ ∑ _k : Fin (n - trailingOnes J'),
                ((n : ℝ) * wordCountErrorConst hn *
                  (secondRootModulus hn)⁻¹ ^ n * secondRootModulus hn ^ m₂) :=
              Finset.sum_le_sum fun k _ ↦ hterm_k k
          _ = ((n - trailingOnes J' : ℕ) : ℝ) *
                ((n : ℝ) * wordCountErrorConst hn *
                  (secondRootModulus hn)⁻¹ ^ n * secondRootModulus hn ^ m₂) := by
              simp
          _ ≤ (n : ℝ) *
                ((n : ℝ) * wordCountErrorConst hn *
                  (secondRootModulus hn)⁻¹ ^ n * secondRootModulus hn ^ m₂) := by
              have hle_n : ((n - trailingOnes J' : ℕ) : ℝ) ≤ (n : ℝ) := by
                exact_mod_cast Nat.sub_le n (trailingOnes J')
              refine mul_le_mul_of_nonneg_right hle_n ?_
              exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
                (wordCountErrorConst_nonneg hn))
                (pow_nonneg (inv_nonneg.mpr hl2_pos.le) n)) (pow_nonneg hl2_pos.le m₂)
          _ = (n : ℝ) ^ 2 * wordCountErrorConst hn *
                (secondRootModulus hn)⁻¹ ^ n * secondRootModulus hn ^ m₂ := by ring
      calc (cylinderScale J')⁻¹ * (pseudoGoldenMean n)⁻¹ ^ m₂ *
            |∑ k : Fin (n - trailingOnes J'),
              ((∑ s : Fin n,
                  (if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1)) then (1 : ℝ) else 0) *
                    (wordCount n (m₂ - (k.1 + 1)) s.1 : ℝ)) -
                ∑ s : Fin n,
                  (if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1)) then (1 : ℝ) else 0) *
                    (pseudoGoldenMean n ^ (m₂ - (k.1 + 1) + n - 1 - s.1) * (innerVU n)⁻¹))|
          ≤ (pseudoGoldenMean n * (pseudoGoldenMean n)⁻¹ ^ m₂) *
              ((n : ℝ) ^ 2 * wordCountErrorConst hn *
                (secondRootModulus hn)⁻¹ ^ n * secondRootModulus hn ^ m₂) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hK_inv_le
              (pow_nonneg hβ_inv_pos.le m₂)) hsum_err (abs_nonneg _) ?_
            exact mul_nonneg hβ_pos.le (pow_nonneg hβ_inv_pos.le m₂)
        _ = uniformSpecRateConst hn * ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ m₂ := by
            dsimp [uniformSpecRateConst]
            rw [mul_pow]
            ring
    calc ∑ J' : AdmissibleWord n m₁,
          |((pseudoGoldenMean n)⁻¹ ^ m * avg J') *
              (∑ J : { J : AdmissibleWord n m // wordPrefix J = J' },
                if x ∈ Set.Ico 0 (cylinderScale J.1) then (1 : ℝ) else 0) -
            (∫ t in cylinderInterval J', g t) *
              ∑ s : Fin n,
                (if x ∈ Set.Ico 0 (invBetaCumulSum n (n - s.1)) then
                  (pseudoGoldenMean n)⁻¹ ^ s.1 * (normConstD n)⁻¹
                else 0)|
        ≤ ∑ J' : AdmissibleWord n m₁,
            (∫ t in cylinderInterval J', g t) *
              (uniformSpecRateConst hn *
                ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ m₂) :=
          Finset.sum_le_sum fun J' _ ↦ hterm_J' J'
      _ = (∑ J' : AdmissibleWord n m₁, ∫ t in cylinderInterval J', g t) *
            (uniformSpecRateConst hn *
              ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ m₂) := by
          rw [Finset.sum_mul]
      _ = uniformSpecRateConst hn *
            ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ m₂ := by
          rw [sum_cylinderInterval_integral_eq_one hn hg_int hg_one, one_mul]
  calc |iteratedDensity n g m x - invariantDensity n x|
      = |(iteratedDensity n g m x - approx) + (approx - invariantDensity n x)| := by ring_nf
    _ ≤ |iteratedDensity n g m x - approx| + |approx - invariantDensity n x| := abs_add_le _ _
    _ ≤ uniformLipRateConst hn * (pseudoGoldenMean n)⁻¹ ^ m₁ * L_g +
          uniformSpecRateConst hn * ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ m₂ :=
        add_le_add hlip_err hspec_err

/-- Corollary of Proposition 5.2 extending the pointwise bound to all $x \in \mathbb{R}$
(since both $g_m$ and $f_\beta$ vanish outside $[0, 1)$). -/
theorem lipschitz_iteratedDensity_sub_invariantDensity_bound_all {n : ℕ} (hn : 2 ≤ n) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {g : ℝ → ℝ} {L_g : ℝ},
        0 ≤ L_g →
        (∀ x ∈ Set.Ico 0 1, 0 ≤ g x) →
        (∀ x ∈ Set.Ico 0 1, ∀ y ∈ Set.Ico 0 1, |g x - g y| ≤ L_g * |x - y|) →
        (∫ x in Set.Ico 0 1, g x = 1) →
        ∀ {m₁ m₂ : ℕ}, n - 1 ≤ m₁ → 2 * n ≤ m₂ →
          ∀ x : ℝ,
            |iteratedDensity n g (m₁ + m₂) x - invariantDensity n x| ≤
              C₁ * (pseudoGoldenMean n)⁻¹ ^ m₁ * L_g +
                C₂ * ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ m₂ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ := lipschitz_iteratedDensity_sub_invariantDensity_bound hn
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro g L_g hLg hg_nn hg_lip hg_one m₁ m₂ hm₁ hm₂ x
  by_cases hx : x ∈ Set.Ico 0 1
  · exact hbound hLg hg_nn hg_lip hg_one hm₁ hm₂ x hx
  · have hgm0 : iteratedDensity n g (m₁ + m₂) x = 0 := by
      rw [iteratedDensity_def, ite_eq_right hx]
    have hfb0 : invariantDensity n x = 0 := invariantDensity_eq_zero_of_not_mem hn hx
    rw [hgm0, hfb0, sub_self, abs_zero]
    have hβ_pos := pseudoGoldenMean_pos hn
    have hl2_pos := secondRootModulus_pos hn
    exact add_nonneg
      (mul_nonneg (mul_nonneg hC₁ (pow_nonneg (inv_nonneg.mpr hβ_pos.le) _)) hLg)
      (mul_nonneg hC₂ (pow_nonneg (mul_nonneg (inv_nonneg.mpr hβ_pos.le) hl2_pos.le) _))

end Papers.arxiv_2404_08387
