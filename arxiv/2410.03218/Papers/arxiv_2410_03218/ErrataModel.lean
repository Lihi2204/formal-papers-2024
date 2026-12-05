module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihun Kim, Javad Lavaei, "Prevailing
   against Adversarial Noncentral Disturbances: Exact Recovery of Linear Systems with the
   $l_1$-norm Estimator", arXiv:2410.03218 (v1), https://arxiv.org/abs/2410.03218, DOI:
   https://doi.org/10.23919/ACC63710.2025.11107807. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03218.ArbitraryDisturbances

/-!
# Heavy-Corner Disturbance Model for Quantitative Rate Lower Bounds

Under Assumption 2 (`maxnorm`, `ACC.tex:281–284`), the conditional sub-Gaussian norm bound
`‖w_t‖_{ψ₂} ≤ σ_w` is imposed given `ℱ_t` rather than conditioned on `{w_t ≠ 0}`, whereas
Assumption 4 (`nondg`, `ACC.tex:306–312`) conditions on `{w_t ≠ 0}`. Consequently, for every
`p ∈ (0, 1 / 200]`, a two-dimensional (`d = 2`) i.i.d. sign-symmetric disturbance family can place
mass `(p - q) / 2` on each of `±(1, 1)` and mass `q / 4` (with `q = 2 p / log(1 / (2 p))`) on each
of the four corners `(±M, ±M)` of amplitude `M = √(log(1 / (2 p)))`, satisfying Assumptions 1–5
with uniform parameters `σ_w = 2` and `λ = √2` across all `p ∈ (0, 1 / 200]`.

## Main declarations

* `Papers.arxiv_2410_03218.perpUnitVec2d`, `Papers.arxiv_2410_03218.perpRankOneMatrix2d`:
  orthogonal unit direction `(1, -1) / √2` and rank-one matrix annihilating `span{(1, 1)}`.
* `Papers.arxiv_2410_03218.errataCounterexampleStep2d`,
  `Papers.arxiv_2410_03218.errataCounterexampleAttack2d`: two-dimensional heavy-corner
  disturbance law on `StepUniformSpace` and `UniformSeqSpace`.
* `Papers.arxiv_2410_03218.integral_comp_errataStep2d`: closed-form step expectation identity.
* `Papers.arxiv_2410_03218.errataCounterexample2d_assumptions`: joint verification of
  `IsStableMatrix`, `HasBoundedCondPsi2`, `HasProbabilisticAttack`, `IsNonDegenerateAttack`, and
  `IsSignRestrictedAttack` with `(σ_w = 2, λ = √2)`.

## Source correspondence

* Assumptions 1–5 (`stability`, `maxnorm`, `null`, `nondg`, `advnon`) in Section II of
  `ACC.tex` (arXiv:2410.03218v1).

## Formalization Notes

* Constructs the canonical `d = 2` model family used in `ErrataCounterexample.lean` to show that
  the `p`-independent zero-attack excitation constant in Lemma 3 (`as245`, `eq. (12)`) and the
  `log(1 / p)`-free `O(1 / p)` recovery thresholds in Lemma 4 (`eq. (13)`), Theorem 2 (`eq. (16)`),
  and Theorem 3 (`eq. (18)`) do not hold uniformly as `p → 0^+`; see
  `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_03218

section ErrataCounterexample

/-- Orthogonal unit vector `(1 / √2, -1 / √2)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def perpUnitVec2d : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]

/-- Nonzero `2 × 2` rank-one matrix `[[1, -1], [1, -1]]` annihilating `span{(1, 1)}`. -/
def perpRankOneMatrix2d : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), -1], ![(1 : ℝ), -1]]

/-- Unit-sphere membership of `perpUnitVec2d`. -/
lemma perpUnitVec2d_mem_sphere :
    perpUnitVec2d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  simp only [Metric.mem_sphere, dist_zero_right]
  have hsq : ‖perpUnitVec2d‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [perpUnitVec2d, Real.norm_eq_abs, sq_abs]
    change (1 / Real.sqrt 2) ^ 2 + (-(1 / Real.sqrt 2)) ^ 2 = 1
    rw [neg_sq, div_pow, one_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hnn : 0 ≤ ‖perpUnitVec2d‖ := norm_nonneg _
  nlinarith

/-- Non-vanishing of `perpRankOneMatrix2d`. -/
lemma perpRankOneMatrix2d_ne_zero : perpRankOneMatrix2d ≠ 0 := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [perpRankOneMatrix2d] at h00

/-- Every scalar multiple of `perpRankOneMatrix2d` annihilates diagonal vectors `(c, c)`. -/
lemma toEuclideanLin_smul_perpRankOneMatrix2d_of_eq (α : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = x 1) :
    Matrix.toEuclideanLin (α • perpRankOneMatrix2d) x = 0 := by
  ext i
  rw [PiLp.zero_apply]
  change dotProduct ((α • perpRankOneMatrix2d) i) x.ofLp = 0
  rw [dotProduct, Fin.sum_univ_two]
  match i with
  | 0 =>
    change (α * 1) * x 0 + (α * (-1)) * x 1 = 0
    rw [hx]; ring
  | 1 =>
    change (α * 1) * x 0 + (α * (-1)) * x 1 = 0
    rw [hx]; ring

/-- Orthogonal inner-product vanishing `⟪perpUnitVec2d, x⟫ = 0` whenever `x 0 = x 1`. -/
lemma inner_perpUnitVec2d_of_coord_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = x 1) :
    inner ℝ perpUnitVec2d x = 0 := by
  dsimp only [perpUnitVec2d]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hx]
  ring

/-- Magnitude of the projection of anti-diagonal vectors `±(a, -a)` onto `perpUnitVec2d`. -/
lemma abs_inner_perpUnitVec2d_antiDiag {a : ℝ} (ha : 0 ≤ a) :
    |inner ℝ perpUnitVec2d (WithLp.toLp 2 ![a, -a])| = Real.sqrt 2 * a ∧
      |inner ℝ perpUnitVec2d (WithLp.toLp 2 ![-a, a])| = Real.sqrt 2 * a := by
  have hrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h2_div : 2 * a / Real.sqrt 2 = Real.sqrt 2 * a := by
    field_simp [hrt_pos.ne']
    rw [Real.sq_sqrt zero_le_two]
    ring
  dsimp only [perpUnitVec2d]
  constructor
  · rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hval : a * (1 / Real.sqrt 2) + -a * -(1 / Real.sqrt 2) = 2 * a / Real.sqrt 2 := by ring
    rw [hval, h2_div, abs_of_nonneg (by positivity)]
  · rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hval : -a * (1 / Real.sqrt 2) + a * -(1 / Real.sqrt 2) = -(2 * a / Real.sqrt 2) := by
      ring
    rw [hval, abs_neg, h2_div, abs_of_nonneg (by positivity)]

/-- Single-step two-dimensional heavy-corner disturbance map parameterized by `p`: with
`L = log(1 / (2 p))`, `M = √L`, and `q = 2 p / L`, assigns mass `q / 4` to each of the four
corners `(±M, ±M)`, mass `(p - q) / 2` to each of `±(1, 1)`, and mass `1 - p` to `(0, 0)`. -/
noncomputable def errataCounterexampleStep2d (p : ℝ) (v : StepUniformSpace) :
    EuclideanSpace ℝ (Fin 2) :=
  let L := Real.log (1 / (2 * p))
  let M := Real.sqrt L
  let q := 2 * p / L
  if v 0 ≤ q / 4 then WithLp.toLp 2 ![M, M]
  else if v 0 ≤ 2 * q / 4 then WithLp.toLp 2 ![-M, -M]
  else if v 0 ≤ 3 * q / 4 then WithLp.toLp 2 ![M, -M]
  else if v 0 ≤ q then WithLp.toLp 2 ![-M, M]
  else if v 0 ≤ (p + q) / 2 then WithLp.toLp 2 ![1, 1]
  else if v 0 ≤ p then WithLp.toLp 2 ![-1, -1]
  else 0

/-- Two-dimensional i.i.d. disturbance process on `UniformSeqSpace` induced by
`errataCounterexampleStep2d p`. -/
noncomputable def errataCounterexampleAttack2d (p : ℝ) (t : ℕ) (u : UniformSeqSpace) :
    EuclideanSpace ℝ (Fin 2) :=
  errataCounterexampleStep2d p (u t)

private lemma errataCounterexampleStep2d_measurable (p : ℝ) :
    Measurable (errataCounterexampleStep2d p) := by
  have hcoord : Measurable (fun v : StepUniformSpace ↦ v 0) := measurable_pi_apply (0 : ℕ)
  refine Measurable.ite (measurableSet_Iic.preimage hcoord) measurable_const ?_
  refine Measurable.ite (measurableSet_Iic.preimage hcoord) measurable_const ?_
  refine Measurable.ite (measurableSet_Iic.preimage hcoord) measurable_const ?_
  refine Measurable.ite (measurableSet_Iic.preimage hcoord) measurable_const ?_
  refine Measurable.ite (measurableSet_Iic.preimage hcoord) measurable_const ?_
  exact Measurable.ite (measurableSet_Iic.preimage hcoord) measurable_const measurable_const

/-- Measurability of `errataCounterexampleAttack2d p t` for every `t : ℕ`. -/
lemma errataCounterexampleAttack2d_measurable (p : ℝ) (t : ℕ) :
    Measurable (errataCounterexampleAttack2d p t) :=
  (errataCounterexampleStep2d_measurable p).comp (measurable_pi_apply t)

private lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h1 : (10 / 11 : ℝ) ≤ Real.exp (-1 / 11) := by
    linarith [Real.add_one_le_exp (-1 / 11 : ℝ)]
  have h2 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    have hpow : (10 / 11 : ℝ) ^ 11 ≤ Real.exp (-1 / 11) ^ 11 :=
      pow_le_pow_left₀ (by norm_num) h1 11
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith [show (1 / 3 : ℝ) ≤ 100000000000 / 285311670611 by norm_num]
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)] at h2
  linarith [show ((1 / 3 : ℝ))⁻¹ = 3 by norm_num]

private lemma log_inv_two_p_ge_four {p : ℝ} (hp0 : 0 < p) (hp_ub : p ≤ 1 / 200) :
    4 ≤ Real.log (1 / (2 * p)) := by
  have hexp4 : Real.exp 4 ≤ 100 := by
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h4]
    exact (pow_le_pow_left₀ (Real.exp_nonneg 1) exp_one_le_three 4).trans (by norm_num)
  have h100 : 100 ≤ 1 / (2 * p) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [← Real.log_exp 4]
  exact Real.log_le_log (Real.exp_pos 4) (hexp4.trans h100)

/-- Outside the corner-attack threshold `2 p / log(1 / (2 p))`, both coordinates of
`errataCounterexampleAttack2d p k ω` coincide. -/
lemma errataCounterexampleAttack2d_coord_eq_of_gt {p : ℝ} (hp0 : 0 < p) (hp_ub : p ≤ 1 / 200)
    {k : ℕ} {ω : UniformSeqSpace} (hqk : 2 * p / Real.log (1 / (2 * p)) < ω k 0) :
    errataCounterexampleAttack2d p k ω 0 = errataCounterexampleAttack2d p k ω 1 := by
  have hL4 : 4 ≤ Real.log (1 / (2 * p)) := log_inv_two_p_ge_four hp0 hp_ub
  have hL_pos : 0 < Real.log (1 / (2 * p)) := by linarith
  have hq_pos : 0 < 2 * p / Real.log (1 / (2 * p)) := div_pos (by positivity) hL_pos
  dsimp only [errataCounterexampleAttack2d, errataCounterexampleStep2d]
  have hn1 : ¬ (ω k 0 ≤ 2 * p / Real.log (1 / (2 * p)) / 4) := by linarith
  have hn2 : ¬ (ω k 0 ≤ 2 * (2 * p / Real.log (1 / (2 * p))) / 4) := by linarith
  have hn3 : ¬ (ω k 0 ≤ 3 * (2 * p / Real.log (1 / (2 * p))) / 4) := by linarith
  have hn4 : ¬ (ω k 0 ≤ 2 * p / Real.log (1 / (2 * p))) := by linarith
  simp only [hn1, hn2, hn3, hn4, ↓reduceIte]
  split_ifs <;> simp

private lemma stepUniformMeasure_Ioc_real {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    stepUniformMeasure.real {v : StepUniformSpace | a < v 0 ∧ v 0 ≤ b} = b - a := by
  have hunion : {v : StepUniformSpace | v 0 ≤ b} =
      {v : StepUniformSpace | v 0 ≤ a} ∪ {v : StepUniformSpace | a < v 0 ∧ v 0 ≤ b} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hvb
      by_cases hva : v 0 ≤ a
      · exact Or.inl hva
      · exact Or.inr ⟨lt_of_not_ge hva, hvb⟩
    · rintro (hva | ⟨_, hvb⟩)
      · exact hva.trans hab
      · exact hvb
  have hdisj : Disjoint {v : StepUniformSpace | v 0 ≤ a}
      {v : StepUniformSpace | a < v 0 ∧ v 0 ≤ b} := by
    rw [Set.disjoint_left]
    intro v hva ⟨hgt, _⟩
    change v 0 ≤ a at hva
    linarith
  have hm2 : MeasurableSet {v : StepUniformSpace | a < v 0 ∧ v 0 ≤ b} :=
    (measurableSet_Ioi.preimage (measurable_pi_apply 0)).inter
      (measurableSet_Iic.preimage (measurable_pi_apply 0))
  have hadd := measureReal_union (μ := stepUniformMeasure) hdisj hm2
  rw [← hunion, stepUniformMeasure_coord_real_Iic 0 (ha0.trans hab) hb1,
    stepUniformMeasure_coord_real_Iic 0 ha0 (hab.trans hb1)] at hadd
  linarith

private lemma comp_errataStep2d_indicator_sum {p : ℝ} (hp0 : 0 < p) (hp_ub : p ≤ 1 / 200)
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) (v : StepUniformSpace) :
    let L := Real.log (1 / (2 * p))
    let M := Real.sqrt L
    let q := 2 * p / L
    F (errataCounterexampleStep2d p v) =
      ({z : StepUniformSpace | z 0 ≤ q / 4}).indicator
        (fun _ ↦ F (WithLp.toLp 2 ![M, M])) v +
      ({z : StepUniformSpace | q / 4 < z 0 ∧ z 0 ≤ 2 * q / 4}).indicator
        (fun _ ↦ F (WithLp.toLp 2 ![-M, -M])) v +
      ({z : StepUniformSpace | 2 * q / 4 < z 0 ∧ z 0 ≤ 3 * q / 4}).indicator
        (fun _ ↦ F (WithLp.toLp 2 ![M, -M])) v +
      ({z : StepUniformSpace | 3 * q / 4 < z 0 ∧ z 0 ≤ q}).indicator
        (fun _ ↦ F (WithLp.toLp 2 ![-M, M])) v +
      ({z : StepUniformSpace | q < z 0 ∧ z 0 ≤ (p + q) / 2}).indicator
        (fun _ ↦ F (WithLp.toLp 2 ![1, 1])) v +
      ({z : StepUniformSpace | (p + q) / 2 < z 0 ∧ z 0 ≤ p}).indicator
        (fun _ ↦ F (WithLp.toLp 2 ![-1, -1])) v +
      ({z : StepUniformSpace | p < z 0}).indicator (fun _ ↦ F 0) v := by
  intro L M q
  have hL4 : 4 ≤ L := log_inv_two_p_ge_four hp0 hp_ub
  have hL_pos : 0 < L := by linarith
  have hq_pos : 0 < q := div_pos (by positivity) hL_pos
  have hq_lt_p : q < p := by
    dsimp only [q]
    rw [div_lt_iff₀ hL_pos]
    nlinarith
  change F (if v 0 ≤ q / 4 then WithLp.toLp 2 ![M, M]
    else if v 0 ≤ 2 * q / 4 then WithLp.toLp 2 ![-M, -M]
    else if v 0 ≤ 3 * q / 4 then WithLp.toLp 2 ![M, -M]
    else if v 0 ≤ q then WithLp.toLp 2 ![-M, M]
    else if v 0 ≤ (p + q) / 2 then WithLp.toLp 2 ![1, 1]
    else if v 0 ≤ p then WithLp.toLp 2 ![-1, -1]
    else 0) = _
  by_cases h1 : v 0 ≤ q / 4
  · rw [Set.indicator_of_mem (show v ∈ {z : StepUniformSpace | z 0 ≤ q / 4} from h1),
      Set.indicator_of_notMem (show v ∉ {z | q / 4 < z 0 ∧ z 0 ≤ 2 * q / 4} from fun h ↦ by
        linarith [h.1]),
      Set.indicator_of_notMem (show v ∉ {z | 2 * q / 4 < z 0 ∧ z 0 ≤ 3 * q / 4} from fun h ↦ by
        linarith [h.1]),
      Set.indicator_of_notMem (show v ∉ {z | 3 * q / 4 < z 0 ∧ z 0 ≤ q} from fun h ↦ by
        linarith [h.1]),
      Set.indicator_of_notMem (show v ∉ {z | q < z 0 ∧ z 0 ≤ (p + q) / 2} from fun h ↦ by
        linarith [h.1]),
      Set.indicator_of_notMem (show v ∉ {z | (p + q) / 2 < z 0 ∧ z 0 ≤ p} from fun h ↦ by
        linarith [h.1]),
      Set.indicator_of_notMem (show v ∉ {z : StepUniformSpace | p < z 0} from fun h ↦ by
        change p < v 0 at h; linarith)]
    simp only [h1, ↓reduceIte, add_zero]
  · by_cases h2 : v 0 ≤ 2 * q / 4
    · rw [Set.indicator_of_notMem (show v ∉ {z : StepUniformSpace | z 0 ≤ q / 4} from h1),
        Set.indicator_of_mem (show v ∈ {z | q / 4 < z 0 ∧ z 0 ≤ 2 * q / 4} from
          ⟨lt_of_not_ge h1, h2⟩),
        Set.indicator_of_notMem (show v ∉ {z | 2 * q / 4 < z 0 ∧ z 0 ≤ 3 * q / 4} from fun h ↦ by
          linarith [h.1]),
        Set.indicator_of_notMem (show v ∉ {z | 3 * q / 4 < z 0 ∧ z 0 ≤ q} from fun h ↦ by
          linarith [h.1]),
        Set.indicator_of_notMem (show v ∉ {z | q < z 0 ∧ z 0 ≤ (p + q) / 2} from fun h ↦ by
          linarith [h.1]),
        Set.indicator_of_notMem (show v ∉ {z | (p + q) / 2 < z 0 ∧ z 0 ≤ p} from fun h ↦ by
          linarith [h.1]),
        Set.indicator_of_notMem (show v ∉ {z : StepUniformSpace | p < z 0} from fun h ↦ by
          change p < v 0 at h; linarith)]
      simp only [h1, h2, ↓reduceIte, zero_add, add_zero]
    · by_cases h3 : v 0 ≤ 3 * q / 4
      · rw [Set.indicator_of_notMem (show v ∉ {z : StepUniformSpace | z 0 ≤ q / 4} from h1),
          Set.indicator_of_notMem (show v ∉ {z | q / 4 < z 0 ∧ z 0 ≤ 2 * q / 4} from
            fun h ↦ h2 h.2),
          Set.indicator_of_mem (show v ∈ {z | 2 * q / 4 < z 0 ∧ z 0 ≤ 3 * q / 4} from
            ⟨lt_of_not_ge h2, h3⟩),
          Set.indicator_of_notMem (show v ∉ {z | 3 * q / 4 < z 0 ∧ z 0 ≤ q} from fun h ↦ by
            linarith [h.1]),
          Set.indicator_of_notMem (show v ∉ {z | q < z 0 ∧ z 0 ≤ (p + q) / 2} from fun h ↦ by
            linarith [h.1]),
          Set.indicator_of_notMem (show v ∉ {z | (p + q) / 2 < z 0 ∧ z 0 ≤ p} from fun h ↦ by
            linarith [h.1]),
          Set.indicator_of_notMem (show v ∉ {z : StepUniformSpace | p < z 0} from fun h ↦ by
            change p < v 0 at h; linarith)]
        simp only [h1, h2, h3, ↓reduceIte, zero_add, add_zero]
      · by_cases h4 : v 0 ≤ q
        · rw [Set.indicator_of_notMem (show v ∉ {z : StepUniformSpace | z 0 ≤ q / 4} from h1),
            Set.indicator_of_notMem (show v ∉ {z | q / 4 < z 0 ∧ z 0 ≤ 2 * q / 4} from
              fun h ↦ h2 h.2),
            Set.indicator_of_notMem (show v ∉ {z | 2 * q / 4 < z 0 ∧ z 0 ≤ 3 * q / 4} from
              fun h ↦ h3 h.2),
            Set.indicator_of_mem (show v ∈ {z | 3 * q / 4 < z 0 ∧ z 0 ≤ q} from
              ⟨lt_of_not_ge h3, h4⟩),
            Set.indicator_of_notMem (show v ∉ {z | q < z 0 ∧ z 0 ≤ (p + q) / 2} from fun h ↦ by
              linarith [h.1]),
            Set.indicator_of_notMem (show v ∉ {z | (p + q) / 2 < z 0 ∧ z 0 ≤ p} from fun h ↦ by
              linarith [h.1]),
            Set.indicator_of_notMem (show v ∉ {z : StepUniformSpace | p < z 0} from fun h ↦ by
              change p < v 0 at h; linarith)]
          simp only [h1, h2, h3, h4, ↓reduceIte, zero_add, add_zero]
        · by_cases h5 : v 0 ≤ (p + q) / 2
          · rw [Set.indicator_of_notMem (show v ∉ {z : StepUniformSpace | z 0 ≤ q / 4} from h1),
              Set.indicator_of_notMem (show v ∉ {z | q / 4 < z 0 ∧ z 0 ≤ 2 * q / 4} from
                fun h ↦ h2 h.2),
              Set.indicator_of_notMem (show v ∉ {z | 2 * q / 4 < z 0 ∧ z 0 ≤ 3 * q / 4} from
                fun h ↦ h3 h.2),
              Set.indicator_of_notMem (show v ∉ {z | 3 * q / 4 < z 0 ∧ z 0 ≤ q} from
                fun h ↦ h4 h.2),
              Set.indicator_of_mem (show v ∈ {z | q < z 0 ∧ z 0 ≤ (p + q) / 2} from
                ⟨lt_of_not_ge h4, h5⟩),
              Set.indicator_of_notMem (show v ∉ {z | (p + q) / 2 < z 0 ∧ z 0 ≤ p} from fun h ↦ by
                linarith [h.1]),
              Set.indicator_of_notMem (show v ∉ {z : StepUniformSpace | p < z 0} from fun h ↦ by
                change p < v 0 at h; linarith)]
            simp only [h1, h2, h3, h4, h5, ↓reduceIte, zero_add, add_zero]
          · by_cases h6 : v 0 ≤ p
            · rw [Set.indicator_of_notMem (show v ∉ {z : StepUniformSpace | z 0 ≤ q / 4} from h1),
                Set.indicator_of_notMem (show v ∉ {z | q / 4 < z 0 ∧ z 0 ≤ 2 * q / 4} from
                  fun h ↦ h2 h.2),
                Set.indicator_of_notMem (show v ∉ {z | 2 * q / 4 < z 0 ∧ z 0 ≤ 3 * q / 4} from
                  fun h ↦ h3 h.2),
                Set.indicator_of_notMem (show v ∉ {z | 3 * q / 4 < z 0 ∧ z 0 ≤ q} from
                  fun h ↦ h4 h.2),
                Set.indicator_of_notMem (show v ∉ {z | q < z 0 ∧ z 0 ≤ (p + q) / 2} from
                  fun h ↦ h5 h.2),
                Set.indicator_of_mem (show v ∈ {z | (p + q) / 2 < z 0 ∧ z 0 ≤ p} from
                  ⟨lt_of_not_ge h5, h6⟩),
                Set.indicator_of_notMem (show v ∉ {z : StepUniformSpace | p < z 0} from fun h ↦ by
                  change p < v 0 at h; linarith)]
              simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, zero_add, add_zero]
            · rw [Set.indicator_of_notMem (show v ∉ {z : StepUniformSpace | z 0 ≤ q / 4} from h1),
                Set.indicator_of_notMem (show v ∉ {z | q / 4 < z 0 ∧ z 0 ≤ 2 * q / 4} from
                  fun h ↦ h2 h.2),
                Set.indicator_of_notMem (show v ∉ {z | 2 * q / 4 < z 0 ∧ z 0 ≤ 3 * q / 4} from
                  fun h ↦ h3 h.2),
                Set.indicator_of_notMem (show v ∉ {z | 3 * q / 4 < z 0 ∧ z 0 ≤ q} from
                  fun h ↦ h4 h.2),
                Set.indicator_of_notMem (show v ∉ {z | q < z 0 ∧ z 0 ≤ (p + q) / 2} from
                  fun h ↦ h5 h.2),
                Set.indicator_of_notMem (show v ∉ {z | (p + q) / 2 < z 0 ∧ z 0 ≤ p} from
                  fun h ↦ h6 h.2),
                Set.indicator_of_mem (show v ∈ {z : StepUniformSpace | p < z 0} from
                  lt_of_not_ge h6)]
              simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, zero_add]

private lemma integral_comp_errataStep2d_of_probs {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {proj : α → StepUniformSpace} (hproj : Measurable proj)
    {p : ℝ} (hp0 : 0 < p) (hp_ub : p ≤ 1 / 200) (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hp1 : ν.real {a | (proj a) 0 ≤ (2 * p / Real.log (1 / (2 * p))) / 4} =
      (2 * p / Real.log (1 / (2 * p))) / 4)
    (hp2 : ν.real {a | (2 * p / Real.log (1 / (2 * p))) / 4 < (proj a) 0 ∧
      (proj a) 0 ≤ 2 * (2 * p / Real.log (1 / (2 * p))) / 4} =
      (2 * p / Real.log (1 / (2 * p))) / 4)
    (hp3 : ν.real {a | 2 * (2 * p / Real.log (1 / (2 * p))) / 4 < (proj a) 0 ∧
      (proj a) 0 ≤ 3 * (2 * p / Real.log (1 / (2 * p))) / 4} =
      (2 * p / Real.log (1 / (2 * p))) / 4)
    (hp4 : ν.real {a | 3 * (2 * p / Real.log (1 / (2 * p))) / 4 < (proj a) 0 ∧
      (proj a) 0 ≤ 2 * p / Real.log (1 / (2 * p))} =
      (2 * p / Real.log (1 / (2 * p))) / 4)
    (hp5 : ν.real {a | 2 * p / Real.log (1 / (2 * p)) < (proj a) 0 ∧
      (proj a) 0 ≤ (p + 2 * p / Real.log (1 / (2 * p))) / 2} =
      (p - 2 * p / Real.log (1 / (2 * p))) / 2)
    (hp6 : ν.real {a | (p + 2 * p / Real.log (1 / (2 * p))) / 2 < (proj a) 0 ∧ (proj a) 0 ≤ p} =
      (p - 2 * p / Real.log (1 / (2 * p))) / 2)
    (hp7 : ν.real {a | p < (proj a) 0} = 1 - p) :
    let L := Real.log (1 / (2 * p))
    let M := Real.sqrt L
    let q := 2 * p / L
    Measurable (fun a ↦ F (errataCounterexampleStep2d p (proj a))) ∧
      Integrable (fun a ↦ F (errataCounterexampleStep2d p (proj a))) ν ∧
      ∫ a, F (errataCounterexampleStep2d p (proj a)) ∂ν =
        (q / 4) * F (WithLp.toLp 2 ![M, M]) +
        (q / 4) * F (WithLp.toLp 2 ![-M, -M]) +
        (q / 4) * F (WithLp.toLp 2 ![M, -M]) +
        (q / 4) * F (WithLp.toLp 2 ![-M, M]) +
        ((p - q) / 2) * F (WithLp.toLp 2 ![1, 1]) +
        ((p - q) / 2) * F (WithLp.toLp 2 ![-1, -1]) +
        (1 - p) * F 0 := by
  intro L M q
  have hc0 : Measurable (fun a : α ↦ (proj a) 0) := (measurable_pi_apply 0).comp hproj
  let A1 : Set α := {a | (proj a) 0 ≤ q / 4}
  let A2 : Set α := {a | q / 4 < (proj a) 0 ∧ (proj a) 0 ≤ 2 * q / 4}
  let A3 : Set α := {a | 2 * q / 4 < (proj a) 0 ∧ (proj a) 0 ≤ 3 * q / 4}
  let A4 : Set α := {a | 3 * q / 4 < (proj a) 0 ∧ (proj a) 0 ≤ q}
  let A5 : Set α := {a | q < (proj a) 0 ∧ (proj a) 0 ≤ (p + q) / 2}
  let A6 : Set α := {a | (p + q) / 2 < (proj a) 0 ∧ (proj a) 0 ≤ p}
  let A7 : Set α := {a | p < (proj a) 0}
  have hm1 : MeasurableSet A1 := measurableSet_Iic.preimage hc0
  have hm2 : MeasurableSet A2 :=
    (measurableSet_Ioi.preimage hc0).inter (measurableSet_Iic.preimage hc0)
  have hm3 : MeasurableSet A3 :=
    (measurableSet_Ioi.preimage hc0).inter (measurableSet_Iic.preimage hc0)
  have hm4 : MeasurableSet A4 :=
    (measurableSet_Ioi.preimage hc0).inter (measurableSet_Iic.preimage hc0)
  have hm5 : MeasurableSet A5 :=
    (measurableSet_Ioi.preimage hc0).inter (measurableSet_Iic.preimage hc0)
  have hm6 : MeasurableSet A6 :=
    (measurableSet_Ioi.preimage hc0).inter (measurableSet_Iic.preimage hc0)
  have hm7 : MeasurableSet A7 := measurableSet_Ioi.preimage hc0
  let g : α → ℝ :=
    ((((((A1.indicator fun _ ↦ F (WithLp.toLp 2 ![M, M])) +
      A2.indicator fun _ ↦ F (WithLp.toLp 2 ![-M, -M])) +
      A3.indicator fun _ ↦ F (WithLp.toLp 2 ![M, -M])) +
      A4.indicator fun _ ↦ F (WithLp.toLp 2 ![-M, M])) +
      A5.indicator fun _ ↦ F (WithLp.toLp 2 ![1, 1])) +
      A6.indicator fun _ ↦ F (WithLp.toLp 2 ![-1, -1])) +
      A7.indicator fun _ ↦ F 0
  have hfeq : (fun a ↦ F (errataCounterexampleStep2d p (proj a))) = g :=
    funext fun a ↦ comp_errataStep2d_indicator_sum hp0 hp_ub F (proj a)
  rw [hfeq]
  have hi1 : Integrable (A1.indicator fun _ ↦ F (WithLp.toLp 2 ![M, M])) ν :=
    (integrable_const _).indicator hm1
  have hi2 : Integrable (A2.indicator fun _ ↦ F (WithLp.toLp 2 ![-M, -M])) ν :=
    (integrable_const _).indicator hm2
  have hi3 : Integrable (A3.indicator fun _ ↦ F (WithLp.toLp 2 ![M, -M])) ν :=
    (integrable_const _).indicator hm3
  have hi4 : Integrable (A4.indicator fun _ ↦ F (WithLp.toLp 2 ![-M, M])) ν :=
    (integrable_const _).indicator hm4
  have hi5 : Integrable (A5.indicator fun _ ↦ F (WithLp.toLp 2 ![1, 1])) ν :=
    (integrable_const _).indicator hm5
  have hi6 : Integrable (A6.indicator fun _ ↦ F (WithLp.toLp 2 ![-1, -1])) ν :=
    (integrable_const _).indicator hm6
  have hi7 : Integrable (A7.indicator fun _ ↦ F 0) ν :=
    (integrable_const _).indicator hm7
  have hg_meas : Measurable g :=
    ((((((measurable_const.indicator hm1).add (measurable_const.indicator hm2)).add
      (measurable_const.indicator hm3)).add (measurable_const.indicator hm4)).add
      (measurable_const.indicator hm5)).add (measurable_const.indicator hm6)).add
      (measurable_const.indicator hm7)
  have hg_int : Integrable g ν :=
    (((((hi1.add hi2).add hi3).add hi4).add hi5).add hi6).add hi7
  refine ⟨hg_meas, hg_int, ?_⟩
  have h12 := integral_add hi1 hi2
  have h123 := integral_add (hi1.add hi2) hi3
  have h1234 := integral_add ((hi1.add hi2).add hi3) hi4
  have h12345 := integral_add (((hi1.add hi2).add hi3).add hi4) hi5
  have h123456 := integral_add ((((hi1.add hi2).add hi3).add hi4).add hi5) hi6
  have h1234567 := integral_add (((((hi1.add hi2).add hi3).add hi4).add hi5).add hi6) hi7
  refine (h1234567.trans (congrArg₂ (· + ·)
    (h123456.trans (congrArg₂ (· + ·)
      (h12345.trans (congrArg₂ (· + ·)
        (h1234.trans (congrArg₂ (· + ·)
          (h123.trans (congrArg₂ (· + ·) h12 rfl)) rfl)) rfl)) rfl)) rfl)).trans ?_
  rw [integral_indicator_const _ hm1, integral_indicator_const _ hm2,
    integral_indicator_const _ hm3, integral_indicator_const _ hm4,
    integral_indicator_const _ hm5, integral_indicator_const _ hm6,
    integral_indicator_const _ hm7]
  simp only [smul_eq_mul, A1, A2, A3, A4, A5, A6, A7]
  rw [hp1, hp2, hp3, hp4, hp5, hp6, hp7]

/-- Expectation identity under `stepUniformMeasure` for any function composed with
`errataCounterexampleStep2d p`. -/
lemma integral_comp_errataStep2d {p : ℝ} (hp0 : 0 < p) (hp_ub : p ≤ 1 / 200)
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    let L := Real.log (1 / (2 * p))
    let M := Real.sqrt L
    let q := 2 * p / L
    Measurable (fun v ↦ F (errataCounterexampleStep2d p v)) ∧
      Integrable (fun v ↦ F (errataCounterexampleStep2d p v)) stepUniformMeasure ∧
      ∫ v, F (errataCounterexampleStep2d p v) ∂stepUniformMeasure =
        (q / 4) * F (WithLp.toLp 2 ![M, M]) +
        (q / 4) * F (WithLp.toLp 2 ![-M, -M]) +
        (q / 4) * F (WithLp.toLp 2 ![M, -M]) +
        (q / 4) * F (WithLp.toLp 2 ![-M, M]) +
        ((p - q) / 2) * F (WithLp.toLp 2 ![1, 1]) +
        ((p - q) / 2) * F (WithLp.toLp 2 ![-1, -1]) +
        (1 - p) * F 0 := by
  have hL4 : 4 ≤ Real.log (1 / (2 * p)) := log_inv_two_p_ge_four hp0 hp_ub
  have hL_pos : 0 < Real.log (1 / (2 * p)) := by linarith
  have hq_pos : 0 < 2 * p / Real.log (1 / (2 * p)) := div_pos (by positivity) hL_pos
  have hq_le : 2 * p / Real.log (1 / (2 * p)) ≤ p / 2 := by
    rw [div_le_iff₀ hL_pos]
    nlinarith
  exact integral_comp_errataStep2d_of_probs (proj := fun v ↦ v) measurable_id hp0 hp_ub F
    (stepUniformMeasure_coord_real_Iic 0 (by linarith) (by linarith))
    (by rw [stepUniformMeasure_Ioc_real (by linarith) (by linarith) (by linarith)]; ring)
    (by rw [stepUniformMeasure_Ioc_real (by linarith) (by linarith) (by linarith)]; ring)
    (by rw [stepUniformMeasure_Ioc_real (by linarith) (by linarith) (by linarith)]; ring)
    (by rw [stepUniformMeasure_Ioc_real (by linarith) (by linarith) (by linarith)]; ring)
    (by rw [stepUniformMeasure_Ioc_real (by linarith) (by linarith) (by linarith)]; ring)
    (stepUniformMeasure_coord_real_Ioi 0 (by linarith) (by linarith))

private lemma errata_condExpKernel_step_prob {p : ℝ}
    {x0 : UniformSeqSpace → EuclideanSpace ℝ (Fin 2)} (hx0 : Measurable x0)
    (hx0_const : ∃ c0, x0 = fun _ ↦ c0) (t : ℕ)
    {S : Set StepUniformSpace} (hS : MeasurableSet S) :
    let hw := errataCounterexampleAttack2d_measurable p
    ∀ᵐ u₀ ∂(uniformSeqMeasure.trim ((canonicalFiltration hx0 hw).le t)),
      (condExpKernel uniformSeqMeasure ((canonicalFiltration hx0 hw) t) u₀).real
        {u | u t ∈ S} = stepUniformMeasure.real S := by
  intro hw
  let ℱ := canonicalFiltration hx0 hw
  have hF_le : ℱ t ≤
      ⨆ k ∈ {k : ℕ | k < t},
        MeasurableSpace.comap (fun u : UniformSeqSpace ↦ u k) inferInstance := by
    refine sup_le ?_ ?_
    · obtain ⟨c0, rfl⟩ := hx0_const
      intro A hA
      rcases hA with ⟨B, _, rfl⟩
      by_cases hc : c0 ∈ B
      · have heq : (fun _ : UniformSeqSpace ↦ c0) ⁻¹' B = Set.univ := by ext; simp [hc]
        rw [heq]; exact MeasurableSet.univ
      · have heq : (fun _ : UniformSeqSpace ↦ c0) ⁻¹' B = ∅ := by ext; simp [hc]
        rw [heq]
        exact @MeasurableSet.empty UniformSeqSpace
          (⨆ k ∈ {k : ℕ | k < t},
            MeasurableSpace.comap (fun u : UniformSeqSpace ↦ u k) inferInstance)
    · refine iSup₂_le fun k hk ↦ ?_
      have hcomap :
          MeasurableSpace.comap (errataCounterexampleAttack2d p k) inferInstance ≤
            MeasurableSpace.comap (fun u : UniformSeqSpace ↦ u k) inferInstance := by
        intro A hA
        rcases hA with ⟨B, hB, rfl⟩
        exact ⟨errataCounterexampleStep2d p ⁻¹' B,
          errataCounterexampleStep2d_measurable p hB, rfl⟩
      exact hcomap.trans (le_iSup₂_of_le k hk le_rfl)
  have hfi : iIndepFun (fun k (u : UniformSeqSpace) ↦ u k) uniformSeqMeasure := by
    rw [uniformSeqMeasure_def]
    exact iIndepFun_infinitePi fun _ ↦ measurable_id
  have hdisj : Disjoint ({t} : Set ℕ) {k : ℕ | k < t} := by
    rw [Set.disjoint_left]
    intro k hk1 hk2
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq] at hk1 hk2
    omega
  have hind_disj :=
    indep_iSup_of_disjoint (fun k ↦ (measurable_pi_apply k).comap_le) hfi hdisj
  rw [iSup_singleton] at hind_disj
  have hmap_t : uniformSeqMeasure.map (fun u : UniformSeqSpace ↦ u t) = stepUniformMeasure :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stepUniformMeasure) t).map_eq
  let A_pre : Set UniformSeqSpace := {u | u t ∈ S}
  have hA_pre_comap : @MeasurableSet UniformSeqSpace
      (MeasurableSpace.comap (fun u : UniformSeqSpace ↦ u t) inferInstance) A_pre :=
    ⟨S, hS, rfl⟩
  have hA_pre_meas : MeasurableSet A_pre := hS.preimage (measurable_pi_apply t)
  have hint_prod : Integrable (A_pre.indicator fun _ ↦ (1 : ℝ)) uniformSeqMeasure :=
    (integrable_const (1 : ℝ)).indicator hA_pre_meas
  have hm_int : Measurable[ℱ t]
      (fun u₀ ↦ (condExpKernel uniformSeqMeasure (ℱ t) u₀).real A_pre) :=
    (Kernel.measurable_coe (condExpKernel uniformSeqMeasure (ℱ t)) hA_pre_meas).ennreal_toReal
  have hae_u :
      (fun u₀ ↦ (condExpKernel uniformSeqMeasure (ℱ t) u₀).real A_pre) =ᵐ[uniformSeqMeasure]
      fun _ ↦ stepUniformMeasure.real S := by
    have hkern := (condExp_indicator_ae_eq_real hx0 hw uniformSeqMeasure t hA_pre_meas).symm
    refine hkern.trans ?_
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' (ℱ.le t)
      (fun _ _ _ ↦ integrable_condExp.integrableOn)
      (fun _ _ _ ↦ (integrable_const _).integrableOn)
      (fun B hB _ ↦ ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable
      stronglyMeasurable_const.aestronglyMeasurable
    rw [setIntegral_condExp (ℱ.le t) hint_prod hB, setIntegral_indicator hA_pre_meas,
      setIntegral_const, setIntegral_const, smul_eq_mul, mul_one, smul_eq_mul, Measure.real,
      Measure.real]
    have hind_AB : uniformSeqMeasure (A_pre ∩ B) =
        uniformSeqMeasure A_pre * uniformSeqMeasure B := by
      simpa using hind_disj A_pre B (Set.mem_ofPred_eq.mpr hA_pre_comap)
        (Set.mem_ofPred_eq.mpr (hF_le B hB))
    have hmap_S : uniformSeqMeasure A_pre = stepUniformMeasure S := by
      rw [← hmap_t, Measure.map_apply (measurable_pi_apply t) hS]; rfl
    rw [Set.inter_comm, hind_AB, hmap_S, ENNReal.toReal_mul, mul_comm]
    rfl
  let Bad : Set UniformSeqSpace :=
    {u₀ | (condExpKernel uniformSeqMeasure (ℱ t) u₀).real A_pre ≠ stepUniformMeasure.real S}
  have hBad_m : @MeasurableSet UniformSeqSpace (ℱ t) Bad :=
    hm_int (measurableSet_singleton _).compl
  rw [ae_iff, trim_measurableSet_eq (ℱ.le t) hBad_m, ← ae_iff]
  exact hae_u

private lemma errata_condExpKernel_comp_all {p : ℝ} (hp0 : 0 < p) (hp_ub : p ≤ 1 / 200)
    {x0 : UniformSeqSpace → EuclideanSpace ℝ (Fin 2)} (hx0 : Measurable x0)
    (hx0_const : ∃ c0, x0 = fun _ ↦ c0) (t : ℕ) :
    let hw := errataCounterexampleAttack2d_measurable p
    let ℱ := canonicalFiltration hx0 hw
    ∀ᵐ u₀ ∂(uniformSeqMeasure.trim (ℱ.le t)),
      ∀ F : EuclideanSpace ℝ (Fin 2) → ℝ,
        Integrable (fun u ↦ F (errataCounterexampleAttack2d p t u))
          (condExpKernel uniformSeqMeasure (ℱ t) u₀) ∧
        ∫ u, F (errataCounterexampleAttack2d p t u)
          ∂(condExpKernel uniformSeqMeasure (ℱ t) u₀) =
          ∫ v, F (errataCounterexampleStep2d p v) ∂stepUniformMeasure := by
  intro hw ℱ
  let L := Real.log (1 / (2 * p))
  let q := 2 * p / L
  have hL4 : 4 ≤ L := log_inv_two_p_ge_four hp0 hp_ub
  have hL_pos : 0 < L := by linarith
  have hq_pos : 0 < q := div_pos (by positivity) hL_pos
  have hq_le : q ≤ p / 2 := by
    dsimp only [q]
    rw [div_le_iff₀ hL_pos]
    nlinarith
  have hc : Measurable (fun v : StepUniformSpace ↦ v 0) := measurable_pi_apply 0
  have he1 := errata_condExpKernel_step_prob (p := p) hx0 hx0_const t
    (S := {v | v 0 ≤ q / 4}) (measurableSet_Iic.preimage hc)
  have he2 := errata_condExpKernel_step_prob (p := p) hx0 hx0_const t
    (S := {v | q / 4 < v 0 ∧ v 0 ≤ 2 * q / 4})
    ((measurableSet_Ioi.preimage hc).inter (measurableSet_Iic.preimage hc))
  have he3 := errata_condExpKernel_step_prob (p := p) hx0 hx0_const t
    (S := {v | 2 * q / 4 < v 0 ∧ v 0 ≤ 3 * q / 4})
    ((measurableSet_Ioi.preimage hc).inter (measurableSet_Iic.preimage hc))
  have he4 := errata_condExpKernel_step_prob (p := p) hx0 hx0_const t
    (S := {v | 3 * q / 4 < v 0 ∧ v 0 ≤ q})
    ((measurableSet_Ioi.preimage hc).inter (measurableSet_Iic.preimage hc))
  have he5 := errata_condExpKernel_step_prob (p := p) hx0 hx0_const t
    (S := {v | q < v 0 ∧ v 0 ≤ (p + q) / 2})
    ((measurableSet_Ioi.preimage hc).inter (measurableSet_Iic.preimage hc))
  have he6 := errata_condExpKernel_step_prob (p := p) hx0 hx0_const t
    (S := {v | (p + q) / 2 < v 0 ∧ v 0 ≤ p})
    ((measurableSet_Ioi.preimage hc).inter (measurableSet_Iic.preimage hc))
  have he7 := errata_condExpKernel_step_prob (p := p) hx0 hx0_const t
    (S := {v | p < v 0}) (measurableSet_Ioi.preimage hc)
  filter_upwards [he1, he2, he3, he4, he5, he6, he7] with u₀ h1 h2 h3 h4 h5 h6 h7 F
  obtain ⟨_, hi_u, hint_u⟩ := integral_comp_errataStep2d_of_probs
    (ν := condExpKernel uniformSeqMeasure (ℱ t) u₀) (measurable_pi_apply t) hp0 hp_ub F
    (h1.trans (stepUniformMeasure_coord_real_Iic 0 (by linarith) (by linarith)))
    (h2.trans (by rw [stepUniformMeasure_Ioc_real (by linarith) (by linarith) (by linarith)]; ring))
    (h3.trans (by rw [stepUniformMeasure_Ioc_real (by linarith) (by linarith) (by linarith)]; ring))
    (h4.trans (by rw [stepUniformMeasure_Ioc_real (by linarith) (by linarith) (by linarith)]; ring))
    (h5.trans (by rw [stepUniformMeasure_Ioc_real (by linarith) (by linarith) (by linarith)]; ring))
    (h6.trans (by rw [stepUniformMeasure_Ioc_real (by linarith) (by linarith) (by linarith)]; ring))
    (h7.trans (stepUniformMeasure_coord_real_Ioi 0 (by linarith) (by linarith)))
  obtain ⟨_, _, hint_step⟩ := integral_comp_errataStep2d hp0 hp_ub F
  exact ⟨hi_u, hint_u.trans hint_step.symm⟩

private lemma step_psi2_exp_le_two {p : ℝ} (hp0 : 0 < p) (hp_ub : p ≤ 1 / 200)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) :
    ∫ v, Real.exp ((inner ℝ (errataCounterexampleStep2d p v) y / 2) ^ 2)
      ∂stepUniformMeasure ≤ 2 := by
  let L := Real.log (1 / (2 * p))
  let M := Real.sqrt L
  let q := 2 * p / L
  have hL4 : 4 ≤ L := log_inv_two_p_ge_four hp0 hp_ub
  have hL_pos : 0 < L := by linarith
  have hM_sq : M ^ 2 = L := Real.sq_sqrt hL_pos.le
  have hq_pos : 0 < q := div_pos (by positivity) hL_pos
  have hq_le_p : q ≤ p := by
    dsimp only [q]
    rw [div_le_iff₀ hL_pos]
    nlinarith
  have hy_sq : y 0 ^ 2 + y 1 ^ 2 ≤ 1 := by
    have h1 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hinner_sq_le : ∀ a b : ℝ,
      (inner ℝ (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) y) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    intro a b
    have hdot : inner ℝ (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) y =
        a * y 0 + b * y 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      simp [mul_comm]
    rw [hdot]
    have hcs : (a * y 0 + b * y 1) ^ 2 ≤ (a ^ 2 + b ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by
      nlinarith [sq_nonneg (a * y 1 - b * y 0)]
    calc
      (a * y 0 + b * y 1) ^ 2 ≤ (a ^ 2 + b ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := hcs
      _ ≤ (a ^ 2 + b ^ 2) * 1 := mul_le_mul_of_nonneg_left hy_sq (by positivity)
      _ = a ^ 2 + b ^ 2 := mul_one _
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
      linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have h2 : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [h2, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
    exact h1.trans (by norm_num)
  have hcorner : ∀ s1 s2 : ℝ, s1 ^ 2 = M ^ 2 → s2 ^ 2 = M ^ 2 →
      Real.exp ((inner ℝ (WithLp.toLp 2 ![s1, s2] : EuclideanSpace ℝ (Fin 2)) y / 2) ^ 2) ≤
        Real.exp (L / 2) := by
    intro s1 s2 hs1 hs2
    apply Real.exp_le_exp.mpr
    have h1 := hinner_sq_le s1 s2
    rw [div_pow]; linarith
  have hunit : ∀ s1 s2 : ℝ, s1 ^ 2 = 1 → s2 ^ 2 = 1 →
      Real.exp ((inner ℝ (WithLp.toLp 2 ![s1, s2] : EuclideanSpace ℝ (Fin 2)) y / 2) ^ 2) ≤ 2 := by
    intro s1 s2 hs1 hs2
    refine (Real.exp_le_exp.mpr ?_).trans hexp_half
    have h1 := hinner_sq_le s1 s2
    rw [div_pow]; linarith
  have hq_exp : q * Real.exp (L / 2) ≤ 1 / 2 := by
    have hsq_exp : (Real.exp (L / 2)) ^ 2 = 1 / (2 * p) := by
      rw [sq, ← Real.exp_add]
      have hadd : L / 2 + L / 2 = L := by ring
      rw [hadd]; exact Real.exp_log (by positivity)
    have hprod_sq : (q * Real.exp (L / 2)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [mul_pow, hsq_exp]
      dsimp only [q]
      have heq : (2 * p / L) ^ 2 * (1 / (2 * p)) = 2 * p / L ^ 2 := by
        field_simp [hp0.ne', hL_pos.ne']
      rw [heq, div_le_iff₀ (by positivity)]
      have hL2 : 16 ≤ L ^ 2 := by nlinarith
      nlinarith
    nlinarith [mul_nonneg hq_pos.le (Real.exp_nonneg (L / 2))]
  obtain ⟨_, _, hint_eq⟩ := integral_comp_errataStep2d hp0 hp_ub
    (fun w ↦ Real.exp ((inner ℝ w y / 2) ^ 2))
  dsimp only at hint_eq
  rw [hint_eq]
  have hc1 := hcorner M M rfl rfl
  have hc2 := hcorner (-M) (-M) (neg_sq M) (neg_sq M)
  have hc3 := hcorner M (-M) rfl (neg_sq M)
  have hc4 := hcorner (-M) M (neg_sq M) rfl
  have hu1 := hunit 1 1 (one_pow 2) (one_pow 2)
  have hu2 := hunit (-1) (-1) (by norm_num) (by norm_num)
  have hz : Real.exp ((inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) y / 2) ^ 2) = 1 := by simp
  rw [hz]
  nlinarith

private lemma errataCounterexample2d_hasBoundedCondPsi2 {p : ℝ}
    (hp0 : 0 < p) (hp_ub : p ≤ 1 / 200) :
    let x0 : UniformSeqSpace → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let hx0 : Measurable x0 := measurable_const
    let w := errataCounterexampleAttack2d p
    let hw := errataCounterexampleAttack2d_measurable p
    HasBoundedCondPsi2 (canonicalFiltration hx0 hw) x0 w 2 uniformSeqMeasure := by
  intro x0 hx0 w hw
  let ℱ := canonicalFiltration hx0 hw
  have hx0_subg : IsSubgaussianVec x0 uniformSeqMeasure := fun _ ↦ by
    change IsSubgaussian (fun _ ↦ inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) _) uniformSeqMeasure
    simp only [inner_zero_left]; exact isSubgaussian_zero
  have hx0_norm : vecPsi2Norm x0 uniformSeqMeasure ≤ 2 := by
    refine Real.sSup_le ?_ zero_le_two
    rintro r ⟨y, _, rfl⟩
    change psi2Norm (fun _ ↦ inner ℝ (0 : EuclideanSpace ℝ (Fin 2)) y) uniformSeqMeasure ≤ 2
    simp only [inner_zero_left]
    have hzero : (fun _ : UniformSeqSpace ↦ (0 : ℝ)) = 0 := rfl
    rw [hzero, psi2Norm_zero]; norm_num
  refine ⟨zero_lt_two, hx0_subg, hx0_norm, fun t ↦ ?_⟩
  filter_upwards [errata_condExpKernel_comp_all hp0 hp_ub hx0 ⟨0, rfl⟩ t] with u₀ hu₀
  set ν := condExpKernel uniformSeqMeasure (ℱ t) u₀
  have hmem2 : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ≤ 1 →
      (2 : ℝ) ∈ SubgaussianSet (fun u ↦ inner ℝ (w t u) y) ν := by
    intro y hy
    obtain ⟨hi, hint⟩ := hu₀ (fun z ↦ Real.exp ((inner ℝ z y / 2) ^ 2))
    refine ⟨zero_lt_two,
      ((continuous_id.inner (continuous_const (y := y))).measurable.comp
        (hw t)).aestronglyMeasurable,
      hi, hint.trans_le (step_psi2_exp_le_two hp0 hp_ub hy)⟩
  refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx : x = 0
    · subst hx; simp only [inner_zero_right]; exact isSubgaussian_zero
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      set u := ‖x‖⁻¹ • x
      have hu_norm : ‖u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
          inv_mul_cancel₀ hx_pos.ne']
      have hlin : (fun ω ↦ inner ℝ (w t ω) x) = fun ω ↦ ‖x‖ * inner ℝ (w t ω) u := by
        ext ω; simp only [u, inner_smul_right]; rw [mul_inv_cancel_left₀ hx_pos.ne']
      rw [hlin]
      exact isSubgaussian_const_mul ‖x‖ ⟨2, hmem2 u hu_norm⟩
  · refine Real.sSup_le ?_ zero_le_two
    rintro r ⟨y, hy, rfl⟩
    exact psi2Norm_le_of_mem (hmem2 y hy)

private lemma errataCounterexample2d_hasProbabilisticAttack {p : ℝ}
    (hp0 : 0 < p) (hp_ub : p ≤ 1 / 200) :
    let x0 : UniformSeqSpace → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let hx0 : Measurable x0 := measurable_const
    let w := errataCounterexampleAttack2d p
    let hw := errataCounterexampleAttack2d_measurable p
    HasProbabilisticAttack (canonicalFiltration hx0 hw) w p uniformSeqMeasure := by
  intro x0 hx0 w hw
  let ℱ := canonicalFiltration hx0 hw
  let L := Real.log (1 / (2 * p))
  let M := Real.sqrt L
  have hL4 : 4 ≤ L := log_inv_two_p_ge_four hp0 hp_ub
  have hM_ge_two : 2 ≤ M := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h2]; exact Real.sqrt_le_sqrt hL4
  refine ⟨hp0, by linarith, fun t ↦ ?_⟩
  filter_upwards [errata_condExpKernel_comp_all hp0 hp_ub hx0 ⟨0, rfl⟩ t] with u₀ hu₀
  let F0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ if z = 0 then 1 else 0
  obtain ⟨_, hint_u⟩ := hu₀ F0
  obtain ⟨_, _, hint_step⟩ := integral_comp_errataStep2d hp0 hp_ub F0
  dsimp only at hint_step
  have hm_z : MeasurableSet {u : UniformSeqSpace | w t u = 0} :=
    (measurableSet_singleton 0).preimage (hw t)
  have hind_eq : (fun u : UniformSeqSpace ↦ F0 (w t u)) =
      {u : UniformSeqSpace | w t u = 0}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext u; by_cases h : w t u = 0 <;> simp [F0, h]
  rw [hind_eq, integral_indicator hm_z, setIntegral_const, smul_eq_mul, mul_one] at hint_u
  have hf_ne : ∀ a b : ℝ, a ≠ 0 → F0 (WithLp.toLp 2 ![a, b]) = 0 := by
    intro a b ha
    have hne : (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun hz ↦
      ha (by simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hz)
    simp only [F0, hne, ↓reduceIte]
  have hf_zero : F0 0 = 1 := by simp only [F0, ↓reduceIte]
  have hM_ne : M ≠ 0 := by linarith
  change (condExpKernel uniformSeqMeasure (ℱ t) u₀).real {u | w t u = 0} = 1 - p
  rw [Measure.real]
  rw [← Measure.real]
  rw [hint_u, hint_step, hf_ne M M hM_ne, hf_ne (-M) (-M) (neg_ne_zero.mpr hM_ne),
    hf_ne M (-M) hM_ne, hf_ne (-M) M (neg_ne_zero.mpr hM_ne),
    hf_ne 1 1 one_ne_zero, hf_ne (-1) (-1) (by norm_num), hf_zero]
  ring

private lemma errataCounterexample2d_isNonDegenerateAttack {p : ℝ}
    (hp0 : 0 < p) (hp_ub : p ≤ 1 / 200) :
    let x0 : UniformSeqSpace → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let hx0 : Measurable x0 := measurable_const
    let w := errataCounterexampleAttack2d p
    let hw := errataCounterexampleAttack2d_measurable p
    IsNonDegenerateAttack (canonicalFiltration hx0 hw) w p (Real.sqrt 2) uniformSeqMeasure := by
  intro x0 hx0 w hw
  let ℱ := canonicalFiltration hx0 hw
  let L := Real.log (1 / (2 * p))
  let M := Real.sqrt L
  let q := 2 * p / L
  have hL4 : 4 ≤ L := log_inv_two_p_ge_four hp0 hp_ub
  have hL_pos : 0 < L := by linarith
  have hM_ge_two : 2 ≤ M := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h2]; exact Real.sqrt_le_sqrt hL4
  have hM_sq : M ^ 2 = L := Real.sq_sqrt hL_pos.le
  have hq_lt_p : q < p := by
    dsimp only [q]
    rw [div_lt_iff₀ hL_pos]
    nlinarith
  refine ⟨Real.sqrt_pos.mpr zero_lt_two, fun t x y ↦ ?_⟩
  filter_upwards [errata_condExpKernel_comp_all hp0 hp_ub hx0 ⟨0, rfl⟩ t] with u₀ hu₀
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    if z ≠ 0 then (inner ℝ y (x + z)) ^ 2 else 0
  obtain ⟨_, hint_u⟩ := hu₀ F
  obtain ⟨_, _, hintF⟩ := integral_comp_errataStep2d hp0 hp_ub F
  dsimp only at hintF
  have hm_ne : MeasurableSet {u : UniformSeqSpace | w t u ≠ 0} :=
    (measurableSet_singleton 0).compl.preimage (hw t)
  have hset_eq : ∫ u in {u | w t u ≠ 0}, (inner ℝ y (x + w t u)) ^ 2
      ∂(condExpKernel uniformSeqMeasure (ℱ t) u₀) =
      ∫ u, F (w t u) ∂(condExpKernel uniformSeqMeasure (ℱ t) u₀) := by
    rw [← integral_indicator hm_ne]
    congr 1; ext u; by_cases h : w t u ≠ 0 <;> simp [F, h]
  rw [hset_eq, hint_u, hintF]
  have hM_ne : M ≠ 0 := by linarith
  have hf_val : ∀ a b : ℝ, a ≠ 0 →
      F (WithLp.toLp 2 ![a, b]) = (inner ℝ y x + (a * y 0 + b * y 1)) ^ 2 := by
    intro a b ha
    have hne : (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun hz ↦
      ha (by simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hz)
    have hdot : inner ℝ y (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) =
        a * y 0 + b * y 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    dsimp only [F]
    split_ifs with hz
    · rw [inner_add_right, hdot]
    · exact absurd hne hz
  have hf5 : 0 ≤ F (WithLp.toLp 2 ![1, 1]) := by dsimp [F]; split_ifs <;> positivity
  have hf6 : 0 ≤ F (WithLp.toLp 2 ![-1, -1]) := by dsimp [F]; split_ifs <;> positivity
  have hf7 : F 0 = 0 := by simp [F]
  rw [hf_val M M hM_ne, hf_val (-M) (-M) (neg_ne_zero.mpr hM_ne),
    hf_val M (-M) hM_ne, hf_val (-M) M (neg_ne_zero.mpr hM_ne),
    hf7, Real.sq_sqrt zero_le_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  have hcorners : (q / 4) * (inner ℝ y x + (M * y 0 + M * y 1)) ^ 2 +
      (q / 4) * (inner ℝ y x + (-M * y 0 + -M * y 1)) ^ 2 +
      (q / 4) * (inner ℝ y x + (M * y 0 + -M * y 1)) ^ 2 +
      (q / 4) * (inner ℝ y x + (-M * y 0 + M * y 1)) ^ 2 =
      q * (inner ℝ y x) ^ 2 + q * M ^ 2 * (y 0 ^ 2 + y 1 ^ 2) := by ring
  have hqM : q * M ^ 2 = 2 * p := by
    rw [hM_sq]; dsimp only [q]; field_simp [hL_pos.ne']
  have h56 : 0 ≤ ((p - q) / 2) * F (WithLp.toLp 2 ![1, 1]) +
      ((p - q) / 2) * F (WithLp.toLp 2 ![-1, -1]) := by
    have hpq : 0 ≤ (p - q) / 2 := by linarith
    nlinarith
  calc
    p * 2 * (y 0 ^ 2 + y 1 ^ 2)
      = (q * M ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by rw [hqM]; ring
    _ ≤ q * (inner ℝ y x) ^ 2 + q * M ^ 2 * (y 0 ^ 2 + y 1 ^ 2) := by
        nlinarith [sq_nonneg (inner ℝ y x)]
    _ = (q / 4) * (inner ℝ y x + (M * y 0 + M * y 1)) ^ 2 +
          (q / 4) * (inner ℝ y x + (-M * y 0 + -M * y 1)) ^ 2 +
          (q / 4) * (inner ℝ y x + (M * y 0 + -M * y 1)) ^ 2 +
          (q / 4) * (inner ℝ y x + (-M * y 0 + M * y 1)) ^ 2 := hcorners.symm
    _ ≤ _ := by linarith

private lemma errataCounterexample2d_isSignRestrictedAttack {p : ℝ}
    (hp0 : 0 < p) (hp_ub : p ≤ 1 / 200) :
    let x0 : UniformSeqSpace → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let hx0 : Measurable x0 := measurable_const
    let w := errataCounterexampleAttack2d p
    let hw := errataCounterexampleAttack2d_measurable p
    IsSignRestrictedAttack (canonicalFiltration hx0 hw) w w
      (fun _ _ ↦ WithLp.toLp 2 ![1, 1]) uniformSeqMeasure := by
  intro x0 hx0 w hw
  let L := Real.log (1 / (2 * p))
  let M := Real.sqrt L
  have hpsi2 := errataCounterexample2d_hasBoundedCondPsi2 hp0 hp_ub
  refine ⟨fun t u ↦ ?_, fun _ _ i ↦ ?_, fun t ↦ ?_⟩
  · ext i; fin_cases i <;> simp
  · fin_cases i <;> simp
  · filter_upwards [hpsi2.2.2.2 t, errata_condExpKernel_comp_all hp0 hp_ub hx0 ⟨0, rfl⟩ t] with
      u₀ ⟨hsub, _⟩ hu₀
    refine ⟨hsub, fun i ↦ ?_⟩
    let Fpos : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ if 0 < z i then 1 else 0
    let Fneg : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ if z i < 0 then 1 else 0
    obtain ⟨_, hpos_u⟩ := hu₀ Fpos
    obtain ⟨_, hneg_u⟩ := hu₀ Fneg
    obtain ⟨_, _, hpos_s⟩ := integral_comp_errataStep2d hp0 hp_ub Fpos
    obtain ⟨_, _, hneg_s⟩ := integral_comp_errataStep2d hp0 hp_ub Fneg
    dsimp only at hpos_s hneg_s
    have hwi : Measurable (fun u ↦ w t u i) :=
      ((EuclideanSpace.proj i).continuous.measurable).comp (hw t)
    have hm_pos : MeasurableSet {u : UniformSeqSpace | 0 < w t u i} :=
      measurableSet_Ioi.preimage hwi
    have hm_neg : MeasurableSet {u : UniformSeqSpace | w t u i < 0} :=
      measurableSet_Iio.preimage hwi
    have hind_pos : (fun u : UniformSeqSpace ↦ Fpos (w t u)) =
        {u : UniformSeqSpace | 0 < w t u i}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext u; by_cases h : 0 < w t u i <;> simp [Fpos, h]
    have hind_neg : (fun u : UniformSeqSpace ↦ Fneg (w t u)) =
        {u : UniformSeqSpace | w t u i < 0}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext u; by_cases h : w t u i < 0 <;> simp [Fneg, h]
    rw [hind_pos, integral_indicator hm_pos, setIntegral_const, smul_eq_mul, mul_one] at hpos_u
    rw [hind_neg, integral_indicator hm_neg, setIntegral_const, smul_eq_mul, mul_one] at hneg_u
    have hf_pair_eq : ∀ a b : ℝ,
        Fpos (WithLp.toLp 2 ![a, b]) = Fneg (WithLp.toLp 2 ![-a, -b]) := by
      intro a b
      dsimp only [Fpos, Fneg]
      match i with
      | 0 =>
        change (if 0 < a then (1 : ℝ) else 0) = if -a < 0 then 1 else 0
        split_ifs <;> linarith
      | 1 =>
        change (if 0 < b then (1 : ℝ) else 0) = if -b < 0 then 1 else 0
        split_ifs <;> linarith
    have hf_zero_eq : Fpos 0 = Fneg 0 := by
      simp only [Fpos, Fneg, PiLp.zero_apply, lt_irrefl, ↓reduceIte]
    rw [hpos_u, hneg_u, hpos_s, hneg_s,
      hf_pair_eq M M,
      (show WithLp.toLp 2 ![-M, -M] = WithLp.toLp 2 ![(-M), (-M)] from rfl),
      hf_pair_eq (-M) (-M), neg_neg,
      hf_pair_eq M (-M),
      hf_pair_eq (-M) M, neg_neg,
      hf_pair_eq 1 1,
      (show WithLp.toLp 2 ![-1, -1] = WithLp.toLp 2 ![(-1 : ℝ), (-1 : ℝ)] from rfl),
      hf_pair_eq (-1) (-1), neg_neg,
      hf_zero_eq]
    ring

/-- For every `p ∈ (0, 1 / 200]`, the two-dimensional system `(0, 0)` driven by
`errataCounterexampleAttack2d p` on `UniformSeqSpace` jointly satisfies `IsStableMatrix`,
`HasBoundedCondPsi2`, `HasProbabilisticAttack`, `IsNonDegenerateAttack`, and
`IsSignRestrictedAttack` with uniform parameters `σ_w = 2` and `λ = √2`. -/
theorem errataCounterexample2d_assumptions {p : ℝ} (hp0 : 0 < p) (hp_ub : p ≤ 1 / 200) :
    let x0 : UniformSeqSpace → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let hx0 : Measurable x0 := measurable_const
    let w := errataCounterexampleAttack2d p
    let hw := errataCounterexampleAttack2d_measurable p
    let ℱ := canonicalFiltration hx0 hw
    IsStableMatrix (0 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      HasBoundedCondPsi2 ℱ x0 w 2 uniformSeqMeasure ∧
      HasProbabilisticAttack ℱ w p uniformSeqMeasure ∧
      IsNonDegenerateAttack ℱ w p (Real.sqrt 2) uniformSeqMeasure ∧
      IsSignRestrictedAttack ℱ w w (fun _ _ ↦ WithLp.toLp 2 ![1, 1]) uniformSeqMeasure :=
  ⟨show ‖(0 : Matrix (Fin 2) (Fin 2) ℝ)‖ < 1 by simp,
    errataCounterexample2d_hasBoundedCondPsi2 hp0 hp_ub,
    errataCounterexample2d_hasProbabilisticAttack hp0 hp_ub,
    errataCounterexample2d_isNonDegenerateAttack hp0 hp_ub,
    errataCounterexample2d_isSignRestrictedAttack hp0 hp_ub⟩

end ErrataCounterexample

end Papers.arxiv_2410_03218
