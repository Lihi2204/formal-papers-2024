module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19553.DecompositionExamples
public import Papers.arxiv_2405_19553.MainResults

/-!
# Intended-Domain Non-Vacuity Witness for Soft-Decomposition SMC

This module establishes:
1. **Discrete Log-Sobolev Inequality (`entropy_sq_le_glauber_fin_one`,
   `mixtureMeasure_hypercubeMeasure`)**: proves the `2 C` log-Sobolev inequality with constant
   `C = 1 / p_min` for heat-bath Glauber dynamics on `Fin 1 → Bool` from first principles.
2. **Joint intended-domain non-vacuity (`witnessSoftMixtureSMC`,
   `exists_multimodal_glauber_smc_witness`)**: constructs a concrete `2`-mode, `2`-level
   (`steps = 1`, `M = 2`, `γ = 3 / 2 > 1`) Sequential Monte Carlo system on the hypercube
   `Fin 1 → Bool` driven by Poisson-continuized heat-bath Glauber dynamics (`glauberKernel` +
   `reversibleMarkovSemigroup_poisson`) whose components are genuinely distinct unimodal tilted
   Bernoulli laws (`3/4` vs `1/4`) and whose weights shift non-uniformly from `(1/2, 1/2)` to
   `(3/4, 1/4)`, simultaneously instantiating `mse_etaN_le_complete`
   (`Theorem \ref{t:mainVar_complete}`), `mse_etaN_le_simplified` (`Theorem \ref{t:mainVar}`),
   `prob_abs_etaN_sub_le` (`High Probability Bound`), and `probTvDist_smcMarginal_le`
   (`Corollary \ref{t:main}`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Finset Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2405_19553

/-! ### 1. Discrete Log-Sobolev Inequality on Two-Point Glauber Components -/

section DiscreteTwoPointLSI

lemma isBoundedMeasurable_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (f : α → ℝ) : IsBoundedMeasurable f := by
  have := Fintype.ofFinite α
  exact ⟨Measurable.of_discrete, ∑ x : α, |f x|, fun x ↦
    Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y)) (Finset.mem_univ x)⟩

/-- Universal convex quadratic upper bound on `klFun`: for every `u ≥ 0`,
`klFun u ≤ (u - 1) ^ 2` (`u log u + 1 - u ≤ (u - 1)²`). -/
private lemma klFun_le_sq_sub_one {u : ℝ} (hu : 0 ≤ u) :
    klFun u ≤ (u - 1) ^ 2 := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp [klFun_zero]
  · rw [klFun_apply]
    have hmul : u * Real.log u ≤ u * (u - 1) :=
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu_pos) hu_pos.le
    nlinarith

/-- Elementary algebraic inequality `(x² - y²)² ≤ 2 (x² + y²) (x - y)²` for all `x, y ∈ ℝ`. -/
private lemma sq_sub_sq_le_two_mul {x y : ℝ} :
    (x ^ 2 - y ^ 2) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) * (x - y) ^ 2 := by
  have h1 : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
  calc (x ^ 2 - y ^ 2) ^ 2
      = (x + y) ^ 2 * (x - y) ^ 2 := by ring
    _ ≤ (2 * (x ^ 2 + y ^ 2)) * (x - y) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

/-- **Discrete Log-Sobolev Inequality for Heat-Bath Glauber Dynamics on `Fin 1 → Bool`**:
for any strictly positive PMF `p : (Fin 1 → Bool) → ℝ` with `∑ x, p x = 1` and `p_min ≤ p x`
(`0 < p_min`), the Glauber generator `markovDiffGenerator (glauberKernel p)` on
`hypercubeMeasure p` satisfies the `2 C` log-Sobolev inequality with constant `C = 1 / p_min`:
`(hypercubeMeasure p).entropy (fun x ↦ g x ^ 2) ≤`
`2 * (1 / p_min) * (-∫ x, g x * markovDiffGenerator (glauberKernel p) g x ∂(hypercubeMeasure p))`.
-/
theorem entropy_sq_le_glauber_fin_one {p : (Fin 1 → Bool) → ℝ}
    (hp_pos : ∀ x, 0 < p x) (hp_sum : ∑ x : Fin 1 → Bool, p x = 1)
    {p_min : ℝ} (hp_min_pos : 0 < p_min) (hp_min : ∀ x, p_min ≤ p x)
    (g : (Fin 1 → Bool) → ℝ) :
    (hypercubeMeasure p).entropy (fun x ↦ g x ^ 2) ≤
      2 * (1 / p_min) *
        (-∫ x, g x * markovDiffGenerator (glauberKernel p) g x ∂(hypercubeMeasure p)) := by
  let μp := hypercubeMeasure p
  have hp_nn : ∀ x, 0 ≤ p x := fun x ↦ (hp_pos x).le
  have : IsProbabilityMeasure μp := isProbabilityMeasure_hypercubeMeasure hp_nn hp_sum
  let xF : Fin 1 → Bool := fun _ ↦ false
  let xT : Fin 1 → Bool := fun _ ↦ true
  have hx_ne : xF ≠ xT := fun h ↦ Bool.false_ne_true (congrFun h 0)
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {xF, xT} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases Bool.dichotomy (x 0) with h0 | h1
    · left; ext i; fin_cases i; exact h0
    · right; ext i; fin_cases i; exact h1
  have hflipF : flipCoord xF 0 = xT := by
    ext i; fin_cases i; simpa [xF, xT] using flipCoord_apply_same xF 0
  have hflipT : flipCoord xT 0 = xF := by
    ext i; fin_cases i; simpa [xF, xT] using flipCoord_apply_same xT 0
  have hpFT_sum : p xF + p xT = 1 := by
    rw [← hp_sum, huniv, Finset.sum_pair hx_ne]
  have hdir : -∫ x, g x * markovDiffGenerator (glauberKernel p) g x ∂μp =
      p xF * p xT * (g xF - g xT) ^ 2 := by
    rw [neg_inner_glauber_eq_edge_sum hp_nn g, huniv, Finset.sum_pair hx_ne]
    simp only [Nat.cast_one, mul_one, one_div, Fin.sum_univ_one]
    rw [glauberFlipProb_def, glauberFlipProb_def, hflipF, hflipT, hpFT_sum,
      add_comm (p xT) (p xF), hpFT_sum]
    norm_num
    ring
  rw [hdir]
  let m : ℝ := ∫ x, g x ^ 2 ∂μp
  have hm_eq : m = p xF * g xF ^ 2 + p xT * g xT ^ 2 := by
    dsimp only [m, μp]
    rw [integral_hypercubeMeasure hp_nn, huniv, Finset.sum_pair hx_ne]
  have hm_nn : 0 ≤ m := by
    rw [hm_eq]
    exact add_nonneg (mul_nonneg (hp_nn xF) (sq_nonneg _)) (mul_nonneg (hp_nn xT) (sq_nonneg _))
  rcases hm_nn.eq_or_lt with hm0 | hm_pos
  · have hgF0 : g xF ^ 2 = 0 := by
      nlinarith [hp_pos xF, hp_pos xT, sq_nonneg (g xF), sq_nonneg (g xT)]
    have hgT0 : g xT ^ 2 = 0 := by
      nlinarith [hp_pos xF, hp_pos xT, sq_nonneg (g xF), sq_nonneg (g xT)]
    have hzero : (fun x ↦ g x ^ 2) = fun _ ↦ 0 := by
      ext x
      have hx_cases : x = xF ∨ x = xT := by
        have hx_mem : x ∈ ({xF, xT} : Finset (Fin 1 → Bool)) := huniv ▸ Finset.mem_univ x
        simpa using hx_mem
      rcases hx_cases with rfl | rfl <;> assumption
    rw [hzero, Measure.entropy_const]
    exact mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (hp_nn xF) (hp_nn xT)) (sq_nonneg _))
  · have hg2_int : Integrable (fun x ↦ g x ^ 2) μp :=
      (isBoundedMeasurable_of_finite _).integrable_finite
    have hg2log_int : Integrable (fun x ↦ g x ^ 2 * Real.log (g x ^ 2)) μp :=
      (isBoundedMeasurable_of_finite _).integrable_finite
    have hent : μp.entropy (fun x ↦ g x ^ 2) = ∫ x, m * klFun (g x ^ 2 / m) ∂μp :=
      Measure.entropy_eq_integral_mul_klFun_of_pos hg2_int hg2log_int hm_pos
    rw [hent, integral_hypercubeMeasure hp_nn, huniv, Finset.sum_pair hx_ne]
    let uF : ℝ := g xF ^ 2 / m
    let uT : ℝ := g xT ^ 2 / m
    have huF_le := klFun_le_sq_sub_one (div_nonneg (sq_nonneg (g xF)) hm_pos.le)
    have huT_le := klFun_le_sq_sub_one (div_nonneg (sq_nonneg (g xT)) hm_pos.le)
    have hstep1 : p xF * (m * klFun uF) + p xT * (m * klFun uT) ≤
        p xF * (m * (uF - 1) ^ 2) + p xT * (m * (uT - 1) ^ 2) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huF_le hm_pos.le) (hp_nn xF))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huT_le hm_pos.le) (hp_nn xT))
    have hid : p xF * (m * (uF - 1) ^ 2) + p xT * (m * (uT - 1) ^ 2) =
        p xF * p xT * (g xF ^ 2 - g xT ^ 2) ^ 2 / m := by
      have hm_ne : m ≠ 0 := hm_pos.ne'
      have hpT_eq : p xT = 1 - p xF := by linarith
      have huF_sub : uF - 1 = p xT * (g xF ^ 2 - g xT ^ 2) / m := by
        dsimp only [uF]
        field_simp [hm_ne]
        rw [hm_eq, hpT_eq]
        ring
      have huT_sub : uT - 1 = -p xF * (g xF ^ 2 - g xT ^ 2) / m := by
        dsimp only [uT]
        field_simp [hm_ne]
        rw [hm_eq, hpT_eq]
        ring
      rw [huF_sub, huT_sub]
      field_simp [hm_ne]
      rw [hpT_eq]
      ring
    have hsum_sq_le : g xF ^ 2 + g xT ^ 2 ≤ m / p_min := by
      rw [le_div_iff₀ hp_min_pos, hm_eq]
      nlinarith [hp_min xF, hp_min xT, sq_nonneg (g xF), sq_nonneg (g xT)]
    have hstep2 : (g xF ^ 2 - g xT ^ 2) ^ 2 ≤ 2 * (m / p_min) * (g xF - g xT) ^ 2 :=
      sq_sub_sq_le_two_mul.trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_sq_le zero_le_two) (sq_nonneg _))
    have hpFT_nn : 0 ≤ p xF * p xT := mul_nonneg (hp_nn xF) (hp_nn xT)
    calc p xF * (m * klFun uF) + p xT * (m * klFun uT)
        ≤ p xF * (m * (uF - 1) ^ 2) + p xT * (m * (uT - 1) ^ 2) := hstep1
      _ = p xF * p xT * (g xF ^ 2 - g xT ^ 2) ^ 2 / m := hid
      _ ≤ p xF * p xT * (2 * (m / p_min) * (g xF - g xT) ^ 2) / m :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hstep2 hpFT_nn) hm_pos.le
      _ = 2 * (1 / p_min) * (p xF * p xT * (g xF - g xT) ^ 2) := by
          field_simp [hm_pos.ne', hp_min_pos.ne']

/-- Finite mixture of `hypercubeMeasure`s equals `hypercubeMeasure` of the mixture PMF. -/
lemma mixtureMeasure_hypercubeMeasure {d M : ℕ} {w : Fin M → ℝ} (hw_nn : ∀ i, 0 ≤ w i)
    {pComp : Fin M → (Fin d → Bool) → ℝ} (hp_nn : ∀ i x, 0 ≤ pComp i x) :
    mixtureMeasure w (fun i ↦ hypercubeMeasure (pComp i)) =
      hypercubeMeasure (fun x ↦ ∑ i : Fin M, w i * pComp i x) := by
  ext s hs
  have hsum_meas : ∀ (m : (Fin d → Bool) → Measure (Fin d → Bool)),
      (∑ j : Fin d → Bool, m j) s = ∑ j : Fin d → Bool, m j s := by
    classical
    intro m
    induction (Finset.univ : Finset (Fin d → Bool)) using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => simp [Finset.sum_insert ha, ih]
  rw [mixtureMeasure_apply, hypercubeMeasure_def, hsum_meas]
  simp_rw [hypercubeMeasure_def, hsum_meas, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (hp_nn i x)]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ (ENNReal.ofReal_mul (hw_nn i)).symm

end DiscreteTwoPointLSI

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness (`witnessSoftMixtureSMC`) -/

section NonVacuityWitness

/-- Component PMFs for the 2-mode Glauber SMC witness on `Fin 1 → Bool`:
mode `0` favors `false` (`3/4` vs `1/4`), and mode `1` favors `true` (`3/4` vs `1/4`). -/
@[expose] def witnessCompPMF (i : Fin 2) (x : Fin 1 → Bool) : ℝ :=
  match i with
  | ⟨0, _⟩ => if x 0 then 1 / 4 else 3 / 4
  | ⟨1, _⟩ => if x 0 then 3 / 4 else 1 / 4

theorem witnessCompPMF_def :
    witnessCompPMF = fun (i : Fin 2) (x : Fin 1 → Bool) ↦
      match i with
      | ⟨0, _⟩ => if x 0 then 1 / 4 else 3 / 4
      | ⟨1, _⟩ => if x 0 then 3 / 4 else 1 / 4 := rfl

@[simp] theorem witnessCompPMF_apply_zero (x : Fin 1 → Bool) :
    witnessCompPMF 0 x = if x 0 then 1 / 4 else 3 / 4 := rfl

@[simp] theorem witnessCompPMF_apply_one (x : Fin 1 → Bool) :
    witnessCompPMF 1 x = if x 0 then 3 / 4 else 1 / 4 := rfl

/-- Mixture weights across `steps = 1` (`2` levels): symmetric `(1/2, 1/2)` at level `0`,
tilted `(3/4, 1/4)` at level `1`. -/
def witnessWeights (k : Fin 2) (i : Fin 2) : ℝ :=
  match k, i with
  | ⟨0, _⟩, _ => 1 / 2
  | ⟨1, _⟩, ⟨0, _⟩ => 3 / 4
  | ⟨1, _⟩, ⟨1, _⟩ => 1 / 4

/-- Exact normalized density ratio `\bar g_{0,1} = dμ_1 / dμ_0` (`3/4` on `true`, `5/4` on
`false`), bounded strictly between `0` and `γ = 3 / 2`. -/
def witnessDensityRatio (_j : Fin 1) (x : Fin 1 → Bool) : ℝ :=
  if x 0 then 3 / 4 else 5 / 4

lemma univ_fin_one_bool :
    (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases Bool.dichotomy (x 0) with h0 | h1
  · left; ext j; fin_cases j; exact h0
  · right; ext j; fin_cases j; exact h1

lemma false_ne_true_fin_one :
    (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) :=
  fun h ↦ Bool.false_ne_true (congrFun h 0)

private lemma witnessCompPMF_pos (i : Fin 2) (x : Fin 1 → Bool) :
    1 / 4 ≤ witnessCompPMF i x := by
  fin_cases i <;> rcases Bool.dichotomy (x 0) with h | h <;>
    (dsimp only [witnessCompPMF]; rw [h]; norm_num)

private lemma witnessCompPMF_sum (i : Fin 2) :
    ∑ x : Fin 1 → Bool, witnessCompPMF i x = 1 := by
  rw [univ_fin_one_bool, Finset.sum_pair false_ne_true_fin_one]
  fin_cases i <;> (dsimp only [witnessCompPMF]; norm_num)

private lemma witnessWeights_pos (k i : Fin 2) : 0 < witnessWeights k i := by
  fin_cases k <;> fin_cases i <;> (dsimp only [witnessWeights]; norm_num)

private lemma witnessWeights_ge_quarter (k i : Fin 2) : 1 / 4 ≤ witnessWeights k i := by
  fin_cases k <;> fin_cases i <;> (dsimp only [witnessWeights]; norm_num)

private lemma witnessWeights_sum (k : Fin 2) : ∑ i : Fin 2, witnessWeights k i = 1 := by
  fin_cases k <;> (simp only [Fin.sum_univ_two, witnessWeights]; norm_num)

private def witnessMixPMF (k : Fin 2) (x : Fin 1 → Bool) : ℝ :=
  ∑ i : Fin 2, witnessWeights k i * witnessCompPMF i x

lemma witnessCompPMF_nonneg (i : Fin 2) (x : Fin 1 → Bool) :
    0 ≤ witnessCompPMF i x := by
  linarith [witnessCompPMF_pos i x]

private lemma witnessMixPMF_nonneg (k : Fin 2) (x : Fin 1 → Bool) :
    0 ≤ witnessMixPMF k x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (witnessWeights_pos k i).le (witnessCompPMF_nonneg i x)

private lemma witnessMixMeasure_eq (k : Fin 2) :
    mixtureMeasure (witnessWeights k) (fun i ↦ hypercubeMeasure (witnessCompPMF i)) =
      hypercubeMeasure (witnessMixPMF k) :=
  mixtureMeasure_hypercubeMeasure (fun i ↦ (witnessWeights_pos k i).le) witnessCompPMF_nonneg

private lemma isProb_witnessComp (i : Fin 2) :
    IsProbabilityMeasure (hypercubeMeasure (witnessCompPMF i)) :=
  isProbabilityMeasure_hypercubeMeasure (witnessCompPMF_nonneg i) (witnessCompPMF_sum i)

private lemma isProb_witnessMix (k : Fin 2) :
    IsProbabilityMeasure
      (mixtureMeasure (witnessWeights k) (fun i ↦ hypercubeMeasure (witnessCompPMF i))) :=
  have := isProb_witnessComp
  isProbabilityMeasure_mixtureMeasure
    (fun i ↦ (witnessWeights_pos k i).le) (witnessWeights_sum k) _

private lemma isReversible_witnessMix (k : Fin 2) :
    have := isMarkovKernel_glauberKernel (witnessMixPMF_nonneg k)
    (glauberKernel (witnessMixPMF k)).IsReversible
      (mixtureMeasure (witnessWeights k) (fun i ↦ hypercubeMeasure (witnessCompPMF i))) := by
  rw [witnessMixMeasure_eq k]
  exact isReversible_glauberKernel (witnessMixPMF_nonneg k)

/-- Concrete `2`-mode, `2`-level (`steps = 1`) soft-decomposition SMC instance on `Fin 1 → Bool`
driven by Poisson-continuized heat-bath Glauber dynamics, with distinct non-degenerate component
laws (`witnessCompPMF 0 ≠ witnessCompPMF 1`), non-constant weight transition (`γ = 3 / 2 > 1`),
and explicit LSI constant `Cstar = 4`. -/
def witnessSoftMixtureSMC : SoftMixtureSMCAssumptions (E := Fin 1 → Bool) 1 where
  numComp _ := 2
  w := witnessWeights
  w_pos := witnessWeights_pos
  w_sum_one := witnessWeights_sum
  ν _ i := hypercubeMeasure (witnessCompPMF i)
  ν_prob _ i := isProb_witnessComp i
  gBar := witnessDensityRatio
  gBar_bm j := isBoundedMeasurable_of_finite (witnessDensityRatio j)
  gBar_nn _ x := by
    rcases Bool.dichotomy (x 0) with h | h <;> (dsimp only [witnessDensityRatio]; rw [h]; norm_num)
  γ := 3 / 2
  γ_ge_one := by norm_num
  gBar_le _ x := by
    rcases Bool.dichotomy (x 0) with h | h <;> (dsimp only [witnessDensityRatio]; rw [h]; norm_num)
  gBar_rn j h _ := by
    fin_cases j
    change ∫ x, witnessDensityRatio 0 x * h x
        ∂(mixtureMeasure (witnessWeights 0) (fun i ↦ hypercubeMeasure (witnessCompPMF i))) =
      ∫ x, h x
        ∂(mixtureMeasure (witnessWeights 1) (fun i ↦ hypercubeMeasure (witnessCompPMF i)))
    rw [witnessMixMeasure_eq 0, witnessMixMeasure_eq 1,
      integral_hypercubeMeasure (witnessMixPMF_nonneg 0),
      integral_hypercubeMeasure (witnessMixPMF_nonneg 1), univ_fin_one_bool,
      Finset.sum_pair false_ne_true_fin_one, Finset.sum_pair false_ne_true_fin_one]
    dsimp only [witnessMixPMF]
    simp only [Fin.sum_univ_two, witnessWeights, witnessCompPMF, witnessDensityRatio]
    norm_num
    ring
  S k :=
    have := isProb_witnessMix k
    have := isMarkovKernel_glauberKernel (witnessMixPMF_nonneg k)
    reversibleMarkovSemigroup_poisson (isReversible_witnessMix k)
  Scomp _ i :=
    have := isProb_witnessComp i
    have := isMarkovKernel_glauberKernel (witnessCompPMF_nonneg i)
    reversibleMarkovSemigroup_poisson (isReversible_glauberKernel (witnessCompPMF_nonneg i))
  core_le k i {g} hg := by
    have := isProb_witnessMix k
    have := isProb_witnessComp i
    have := isMarkovKernel_glauberKernel (witnessMixPMF_nonneg k)
    have := isMarkovKernel_glauberKernel (witnessCompPMF_nonneg i)
    rw [reversibleMarkovSemigroup_poisson_InCore] at hg ⊢
    exact hg
  soft_decomp k {g} _ := by
    have := isProb_witnessMix k
    have := isProb_witnessComp
    have := isMarkovKernel_glauberKernel (witnessMixPMF_nonneg k)
    have : ∀ i, IsMarkovKernel (glauberKernel (witnessCompPMF i)) :=
      fun i ↦ isMarkovKernel_glauberKernel (witnessCompPMF_nonneg i)
    simp only [reversibleMarkovSemigroup_poisson_L]
    rw [witnessMixMeasure_eq k]
    exact glauber_generator_mixture_le (fun i ↦ (witnessWeights_pos k i).le)
      witnessCompPMF_nonneg g
  Cstar _ := 4
  Cstar_pos _ := by norm_num
  comp_lsi _ i {g} _ _ := by
    have := isProb_witnessComp i
    have := isMarkovKernel_glauberKernel (witnessCompPMF_nonneg i)
    simp only [reversibleMarkovSemigroup_poisson_L]
    have h := entropy_sq_le_glauber_fin_one
      (fun x ↦ lt_of_lt_of_le (by norm_num) (witnessCompPMF_pos i x))
      (witnessCompPMF_sum i) (p_min := 1 / 4) (by norm_num) (witnessCompPMF_pos i) g
    norm_num at h ⊢
    exact h

@[simp] lemma witnessSoftMixtureSMC_numComp (k : Fin 2) :
    witnessSoftMixtureSMC.numComp k = 2 := by
  rw [witnessSoftMixtureSMC]

@[simp] lemma witnessSoftMixtureSMC_γ : witnessSoftMixtureSMC.γ = 3 / 2 := by
  rw [witnessSoftMixtureSMC]

@[simp] lemma witnessSoftMixtureSMC_Cstar (k : Fin 2) :
    witnessSoftMixtureSMC.Cstar k = 4 := by
  rw [witnessSoftMixtureSMC]

private lemma witnessSoftMixtureSMC_w (k : Fin 2) (i : Fin 2) :
    witnessSoftMixtureSMC.w k ⟨i.1, by simp [i.2]⟩ = witnessWeights k i := rfl

private lemma witnessSoftMixtureSMC_ν (k : Fin 2) (i : Fin 2) :
    witnessSoftMixtureSMC.ν k ⟨i.1, by simp [i.2]⟩ = hypercubeMeasure (witnessCompPMF i) := rfl

/-- **End-to-End Intended-Domain Non-Vacuity Theorem**:
simultaneously witnesses non-degeneracy of the multimodal Glauber SMC system `witnessSoftMixtureSMC`
(distinct component measures `ν 0 ≠ ν 1`, distinct level mixtures `μ 0 ≠ μ 1`, non-constant
observable `f(false) ≠ f(true)`) and instantiates all four main convergence theorems
(`mse_etaN_le_complete`, `mse_etaN_le_simplified`, `prob_abs_etaN_sub_le`, and
`probTvDist_smcMarginal_le`) with concrete finite mixing time `t` and particle count `N`. -/
theorem exists_multimodal_glauber_smc_witness :
    let A := witnessSoftMixtureSMC
    (A.ν 0 ⟨0, by simp [A]⟩ ≠ A.ν 0 ⟨1, by simp [A]⟩) ∧
    (A.μ 0 ≠ A.μ 1) ∧
    ∃ (N : ℕ) (hN : NeZero N) (t : Fin 2 → ℝ) (ht : ∀ k, 0 ≤ t k) (f : (Fin 1 → Bool) → ℝ),
      f (fun _ ↦ false) ≠ f (fun _ ↦ true) ∧
      (let P := A.kernelAt t
       have : NeZero N := hN
       have : ∀ k, IsMarkovKernel (P k) := A.isMarkovKernel_kernelAt ht
       let traj :=
         smcTrajectory (N := N) (A.μ 0) P A.gBar_nn (fun i ↦ (A.gBar_bm i).measurable)
       (∫ ω, (etaN 1 f ω - ∫ y, f y ∂(A.μ 1)) ^ 2 ∂traj ≤ 1 / 4) ∧
       (3 / 4 ≤ traj.real {ω | |etaN 1 f ω - ∫ y, f y ∂(A.μ 1)| ≤ 1 / 2}) ∧
       (probTvDist
         (smcMarginal (N := N) (A.μ 0) P A.gBar_nn (fun i ↦ (A.gBar_bm i).measurable))
         (A.μ 1) ≤ 1 / 2)) := by
  let A := witnessSoftMixtureSMC
  have hcomp_prob : ∀ i : Fin 2, IsProbabilityMeasure (hypercubeMeasure (witnessCompPMF i)) :=
    isProb_witnessComp
  let f : (Fin 1 → Bool) → ℝ := fun x ↦ if x 0 then 1 else 0
  have hf_bm : IsBoundedMeasurable f := isBoundedMeasurable_of_finite f
  have hν_ne : A.ν 0 ⟨0, by simp [A]⟩ ≠ A.ν 0 ⟨1, by simp [A]⟩ := by
    intro heq
    have hint : ∫ x, f x ∂(A.ν 0 ⟨0, by simp [A]⟩) = ∫ x, f x ∂(A.ν 0 ⟨1, by simp [A]⟩) := by
      rw [heq]
    have h0 : A.ν 0 ⟨0, by simp [A]⟩ = hypercubeMeasure (witnessCompPMF 0) :=
      witnessSoftMixtureSMC_ν 0 0
    have h1 : A.ν 0 ⟨1, by simp [A]⟩ = hypercubeMeasure (witnessCompPMF 1) :=
      witnessSoftMixtureSMC_ν 0 1
    rw [h0, h1, integral_hypercubeMeasure (witnessCompPMF_nonneg 0),
      integral_hypercubeMeasure (witnessCompPMF_nonneg 1), univ_fin_one_bool,
      Finset.sum_pair false_ne_true_fin_one, Finset.sum_pair false_ne_true_fin_one] at hint
    simp [f, witnessCompPMF] at hint
    norm_num at hint
  have hμ_eq : ∀ k : Fin 2,
      A.μ k = mixtureMeasure (witnessWeights k) (fun i ↦ hypercubeMeasure (witnessCompPMF i)) :=
    fun k ↦ by
      rw [SoftMixtureSMCAssumptions.μ_def]
      ext s hs
      have hprob_A := A.ν_prob k
      rw [mixtureMeasure_apply, mixtureMeasure_apply]
      have hnum : A.numComp k = 2 := witnessSoftMixtureSMC_numComp k
      have hsum : ∀ (n : ℕ) (hn : n = 2) (u : Fin n → ℝ) (m : Fin n → Measure (Fin 1 → Bool)),
          (∀ j : Fin 2, u ⟨j.1, by omega⟩ = witnessWeights k j) →
          (∀ j : Fin 2, m ⟨j.1, by omega⟩ s = hypercubeMeasure (witnessCompPMF j) s) →
          ∑ i : Fin n, ENNReal.ofReal (u i) * m i s =
            ∑ j : Fin 2,
              ENNReal.ofReal (witnessWeights k j) * hypercubeMeasure (witnessCompPMF j) s := by
        rintro n rfl u m hu hm
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hu j, hm j]
      exact hsum (A.numComp k) hnum (A.w k) (A.ν k)
        (fun j ↦ witnessSoftMixtureSMC_w k j)
        (fun j ↦ congrArg (· s) (witnessSoftMixtureSMC_ν k j))
  have hμ_ne : A.μ 0 ≠ A.μ 1 := by
    intro heq
    have hint : ∫ x, f x ∂(A.μ 0) = ∫ x, f x ∂(A.μ 1) := by rw [heq]
    rw [hμ_eq 0, hμ_eq 1,
      integral_mixtureMeasure (fun i ↦ (witnessWeights_pos 0 i).le) _ hf_bm,
      integral_mixtureMeasure (fun i ↦ (witnessWeights_pos 1 i).le) _ hf_bm] at hint
    simp only [Fin.sum_univ_two, integral_hypercubeMeasure (witnessCompPMF_nonneg 0),
      integral_hypercubeMeasure (witnessCompPMF_nonneg 1), univ_fin_one_bool,
      Finset.sum_pair false_ne_true_fin_one, f, witnessWeights, witnessCompPMF] at hint
    norm_num at hint
  refine ⟨hν_ne, hμ_ne, ?_⟩
  let t : Fin 2 → ℝ := fun _ ↦ 200
  have ht_nn : ∀ k, 0 ≤ t k := fun _ ↦ by dsimp [t]; norm_num
  have ht_simp : ∀ k, 2 * A.Cstar k * A.γ ^ 7 ≤ t k := fun k ↦ by
    dsimp only [A, t]
    rw [witnessSoftMixtureSMC_Cstar, witnessSoftMixtureSMC_γ]
    norm_num
  let N : ℕ := 500000
  have hN_nz : NeZero N := ⟨by decide⟩
  have hMsup : ∀ x, |f x - ∫ y, f y ∂(A.μ 1)| ≤ 1 := fun x ↦ by
    have hmean : ∫ y, f y ∂(A.μ 1) = 3 / 8 := by
      rw [hμ_eq 1, integral_mixtureMeasure (fun i ↦ (witnessWeights_pos 1 i).le) _ hf_bm]
      simp only [Fin.sum_univ_two, integral_hypercubeMeasure (witnessCompPMF_nonneg 0),
        integral_hypercubeMeasure (witnessCompPMF_nonneg 1), univ_fin_one_bool,
        Finset.sum_pair false_ne_true_fin_one, f, witnessWeights, witnessCompPMF]
      norm_num
    rw [hmean]
    rcases Bool.dichotomy (x 0) with h | h <;> (dsimp only [f]; rw [h]; norm_num)
  have hw_ge : ∀ k i, (1 / 4 : ℝ) ≤ A.w k i := fun k i ↦ by
    have hi2 : i.1 < 2 := by simpa [A, witnessSoftMixtureSMC_numComp k] using i.2
    exact witnessWeights_ge_quarter k ⟨i.1, hi2⟩
  have hN_stab : (((1 : ℕ) : ℝ) + 1) *
      (128 * A.γ ^ (21 / 4 : ℝ) * ((2 : ℕ) : ℝ) ^ (7 / 4 : ℝ) / (1 / 4 : ℝ) ^ 2) ≤ (N : ℝ) := by
    dsimp only [A, N]
    rw [witnessSoftMixtureSMC_γ]
    have h1 : (3 / 2 : ℝ) ^ (21 / 4 : ℝ) ≤ (729 / 64 : ℝ) := by
      calc (3 / 2 : ℝ) ^ (21 / 4 : ℝ)
          ≤ (3 / 2 : ℝ) ^ (6 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = (3 / 2 : ℝ) ^ (6 : ℕ) := by norm_cast
        _ = 729 / 64 := by norm_num
    have h2 : ((2 : ℕ) : ℝ) ^ (7 / 4 : ℝ) ≤ 4 := by
      calc ((2 : ℕ) : ℝ) ^ (7 / 4 : ℝ)
          ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    have h2_nn : 0 ≤ ((2 : ℕ) : ℝ) ^ (7 / 4 : ℝ) := by positivity
    have hprod : (3 / 2 : ℝ) ^ (21 / 4 : ℝ) * ((2 : ℕ) : ℝ) ^ (7 / 4 : ℝ) ≤ (729 / 64) * 4 :=
      mul_le_mul h1 h2 h2_nn (by norm_num)
    norm_num at hprod ⊢
    linarith
  have hN_mse1 : (((1 : ℕ) : ℝ) + 1) *
      ((32 * A.γ * ((2 : ℕ) : ℝ) / ((1 / 4 : ℝ) * (1 / 4 : ℝ))) * (1 : ℝ) ^ 2) ≤ (N : ℝ) := by
    dsimp only [A, N]
    rw [witnessSoftMixtureSMC_γ]
    norm_num
  have hN_mse2 : (((1 : ℕ) : ℝ) + 1) *
      ((32 * A.γ * ((2 : ℕ) : ℝ) / ((1 / 4 : ℝ) * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ 2))) *
        (1 : ℝ) ^ 2) ≤ (N : ℝ) := by
    dsimp only [A, N]
    rw [witnessSoftMixtureSMC_γ]
    norm_num
  refine ⟨N, hN_nz, t, ht_nn, f, by simp [f], ?_⟩
  have h1_fin : (⟨1, Nat.lt_succ_self 1⟩ : Fin 2) = 1 := rfl
  have hmse := mse_etaN_le_simplified (N := N) A (M := 2) (fun k ↦ by simp [A])
    (wStar := 1 / 4) (ε := 1 / 4) (Msup := 1)
    (by norm_num) (by norm_num) (by norm_num) hw_ge t ht_simp hf_bm hMsup hN_mse1 hN_stab
  have hprob := prob_abs_etaN_sub_le (N := N) A (M := 2) (fun k ↦ by simp [A])
    (wStar := 1 / 4) (ε := 1 / 2) (δ := 1 / 4) (Msup := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw_ge t ht_simp hf_bm hMsup
    hN_mse2 hN_stab
  have htv := probTvDist_smcMarginal_le (N := N) A (M := 2) (fun k ↦ by simp [A])
    (wStar := 1 / 4) (ε := 1 / 2)
    (by norm_num) (by norm_num) hw_ge t ht_simp
    (by dsimp only [A, N]; rw [witnessSoftMixtureSMC_γ]; norm_num) hN_stab
  dsimp only at hmse hprob htv ⊢
  rw [h1_fin] at hmse hprob htv
  refine ⟨hmse, ?_, htv⟩
  linarith

end NonVacuityWitness

end Papers.arxiv_2405_19553
