module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "On a planar random motion with asymptotically correlated components", arXiv:2408.01825,
   https://arxiv.org/abs/2408.01825. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Papers.arxiv_2408_01825.BoundaryPDE
public import Papers.arxiv_2408_01825.Process

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Papers.arxiv_2408_01825.PoissonThinningLaw
import Papers.arxiv_2408_01825.TelegraphLaw

/-!
# Section 3 Boundary Distribution, Edge Density, and Boundary Characteristic Function

Formalization of the boundary probability calculations and distributional theorems of Section 3
(together with Eq. `\label{intro:boundarymass}`) of Marchione and Orsingher,
*On a planar random motion with asymptotically correlated components* (`arXiv:2408.01825`):

* **Theorem 4 (`\label{thm:probboundary}`, Eq. `\label{boundaryprob}`)**: exact boundary side
  probabilities `ℙ(X(t) + Y(t) = ±c t) = (1 / 2) e^{-λ t (1 - p)}` and
  `ℙ(Y(t) - X(t) = c t) = ℙ(X(t) - Y(t) = c t) = (1 / 2) e^{-λ t p}`, deduced from the
  diagonal telegraph decomposition `X(t) = U(t) + V(t)`, `Y(t) = U(t) - V(t)`;
* **Whole boundary mass and open edge mass**: exact probability
  `ℙ((X(t), Y(t)) ∈ ∂S_{ct}) = e^{-λ t (1 - p)} + e^{-λ t p} - e^{-λ t}` of lying on the
  boundary square `∂S_{ct}` (accounting for the four corner atoms of total mass `e^{-λ t}`)
  and exact probability `(1 / 2) e^{-λ t (1 - p)} - (1 / 2) e^{-λ t}` of lying in the open
  top-right edge `X(t) + Y(t) = c t`, `|X(t) - Y(t)| < c t`;
* **Theorem 5 (`\label{thm:gsol}`, Eq. `\label{g}`)**: exact boundary probability density
  `boundarySideDensity lam p c η t` for the conditional distribution of `X(t) - Y(t)` on the
  open top-right edge `X(t) + Y(t) = c t`, `η ∈ (-c t, c t)`;
* **Theorem 6**: exact boundary characteristic function
  `E[e^{i α (X(t) - Y(t))} 1_{X(t) + Y(t) = c t}]` on the closed top-right edge (including the
  two corner point masses), both in removable-singularity form `boundaryChfFormula` and in the
  explicit square-root quotient form when `λ² p² - α² c² ≠ 0`.

## Main declarations

* `Papers.arxiv_2408_01825.prob_posX_add_posY_eq`,
  `Papers.arxiv_2408_01825.prob_posX_add_posY_eq_neg`,
  `Papers.arxiv_2408_01825.prob_posY_sub_posX_eq`,
  `Papers.arxiv_2408_01825.prob_posX_sub_posY_eq`: Theorem 4 (`\label{thm:probboundary}`,
  Eq. `\label{boundaryprob}`) for all four sides of `∂S_{ct}`.
* `Papers.arxiv_2408_01825.prob_pos_mem_boundarySquare`,
  `prob_topRightOpenEdge`: whole boundary probability and open top-right edge probability.
* `Papers.arxiv_2408_01825.map_pos_topRightOpenEdge`: Theorem 5 (`\label{thm:gsol}`,
  Eq. `\label{g}`) identifying `boundarySideDensity` as the Radon–Nikodym density on the open
  top-right edge.
* `Papers.arxiv_2408_01825.integral_cexp_topRightBoundary`,
  `integral_cexp_topRightBoundary_eq_div`: Theorem 6 for the boundary characteristic function on
  `X(t) + Y(t) = c t`.

## Source correspondence

* `MarchioneOrsingher_-_Arxiv.tex` (`arXiv:2408.01825`):
  - Section 1, Eq. `\label{intro:boundarymass}` (lines 109–110) and Section 3 (line 234):
    `prob_pos_mem_boundarySquare`.
  - Section 3, Theorem 4 (`\label{thm:probboundary}`, Eq. `\label{boundaryprob}`, lines 230–234):
    `prob_posX_add_posY_eq`, `prob_posX_add_posY_eq_neg`, `prob_posY_sub_posX_eq`,
    `prob_posX_sub_posY_eq`.
  - Section 3, Eq. `\label{boundaryprobsidenomass}` (line 234): `prob_topRightOpenEdge`.
  - Section 3, Theorem 5 (`\label{thm:gsol}`, Eq. `\label{g}`, lines 235–263):
    `map_pos_topRightOpenEdge`.
  - Section 3, Theorem 6 (`\label{boundarychf}`, lines 266–281):
    `integral_cexp_topRightBoundary`, `integral_cexp_topRightBoundary_eq_div`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_01825

/-! ### 1. Diagonal coordinate identities and measurability helpers -/

private lemma posX_add_posY_eq_two_mul_telegraphU (c t : ℝ) (ω : MotionSampleSpace) :
    posX c t ω + posY c t ω = 2 * telegraphU c t ω := by
  rw [posX_eq_telegraphU_add_telegraphV, posY_eq_telegraphU_sub_telegraphV]
  ring

private lemma posX_sub_posY_eq_two_mul_telegraphV (c t : ℝ) (ω : MotionSampleSpace) :
    posX c t ω - posY c t ω = 2 * telegraphV c t ω := by
  rw [posX_eq_telegraphU_add_telegraphV, posY_eq_telegraphU_sub_telegraphV]
  ring

private lemma posY_sub_posX_eq_neg_two_mul_telegraphV (c t : ℝ) (ω : MotionSampleSpace) :
    posY c t ω - posX c t ω = -(2 * telegraphV c t ω) := by
  rw [posX_eq_telegraphU_add_telegraphV, posY_eq_telegraphU_sub_telegraphV]
  ring

private lemma measurable_telegraphU (c t : ℝ) : Measurable (telegraphU c t) :=
  measurable_fst.comp (measurable_telegraphU_and_V c t)

private lemma measurable_telegraphV (c t : ℝ) : Measurable (telegraphV c t) :=
  measurable_snd.comp (measurable_telegraphU_and_V c t)

private lemma abs_add_add_abs_sub_eq_two_mul_max (u v : ℝ) :
    |u + v| + |u - v| = 2 * max |u| |v| := by
  rcases le_total |v| |u| with huv | hvu
  · rw [max_eq_left huv]
    rcases le_total 0 u with hu | hu
    · have ha : |u| = u := abs_of_nonneg hu
      rcases abs_le.mp (ha ▸ huv) with ⟨hv1, hv2⟩
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), ha]
      ring
    · have ha : |u| = -u := abs_of_nonpos hu
      rcases abs_le.mp (ha ▸ huv) with ⟨hv1, hv2⟩
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), ha]
      ring
  · rw [max_eq_right hvu]
    rcases le_total 0 v with hv | hv
    · have ha : |v| = v := abs_of_nonneg hv
      rcases abs_le.mp (ha ▸ hvu) with ⟨hu1, hu2⟩
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), ha]
      ring
    · have ha : |v| = -v := abs_of_nonpos hv
      rcases abs_le.mp (ha ▸ hvu) with ⟨hu1, hu2⟩
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), ha]
      ring

private lemma abs_telegraphU_le {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (ω : MotionSampleSpace) :
    |telegraphU c t ω| ≤ (c / 2) * t := by
  have hmem := mem_supportSquare_iff_abs_add_abs_le.mp (pos_mem_supportSquare hc ht ω)
  have hmax := abs_add_add_abs_sub_eq_two_mul_max (telegraphU c t ω) (telegraphV c t ω)
  rw [posX_eq_telegraphU_add_telegraphV, posY_eq_telegraphU_sub_telegraphV] at hmem
  have hle : 2 * max |telegraphU c t ω| |telegraphV c t ω| ≤ c * t := by linarith
  have h1 : |telegraphU c t ω| ≤ max |telegraphU c t ω| |telegraphV c t ω| := le_max_left _ _
  linarith

private lemma abs_telegraphV_le {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (ω : MotionSampleSpace) :
    |telegraphV c t ω| ≤ (c / 2) * t := by
  have hmem := mem_supportSquare_iff_abs_add_abs_le.mp (pos_mem_supportSquare hc ht ω)
  have hmax := abs_add_add_abs_sub_eq_two_mul_max (telegraphU c t ω) (telegraphV c t ω)
  rw [posX_eq_telegraphU_add_telegraphV, posY_eq_telegraphU_sub_telegraphV] at hmem
  have hle : 2 * max |telegraphU c t ω| |telegraphV c t ω| ≤ c * t := by linarith
  have h1 : |telegraphV c t ω| ≤ max |telegraphU c t ω| |telegraphV c t ω| := le_max_right _ _
  linarith

/-! ### 2. Theorem 4 (`\label{thm:probboundary}`, Eq. `\label{boundaryprob}`): side masses -/

/-- **Theorem 4 (`\label{thm:probboundary}`, Eq. `\label{boundaryprob}`)**: the probability that
`(X(t), Y(t))` lies on the closed top-right edge `X(t) + Y(t) = c t` equals
`(1 / 2) e^{-λ t (1 - p)}`. -/
theorem prob_posX_add_posY_eq {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) (ht : 0 < t) :
    motionMeasure lam p t {ω | posX c t ω + posY c t ω = c * t} =
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-lam * t * (1 - p))) := by
  have hset : {ω | posX c t ω + posY c t ω = c * t} = (telegraphU c t) ⁻¹' {(c / 2) * t} := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff,
      posX_add_posY_eq_two_mul_telegraphU]
    constructor <;> intro h <;> linarith
  rw [hset, ← Measure.map_apply (measurable_telegraphU c t) (measurableSet_singleton _),
    map_telegraphU_eq_telegraphLaw hlam hp0 hp1 hc ht,
    telegraphLaw_singleton_pos (half_pos hc) ht,
    show -(lam * (1 - p) * t) = -lam * t * (1 - p) by ring]

/-- Symmetric bottom-left edge probability:
`ℙ(X(t) + Y(t) = -c t) = (1 / 2) e^{-λ t (1 - p)}`. -/
theorem prob_posX_add_posY_eq_neg {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) (ht : 0 < t) :
    motionMeasure lam p t {ω | posX c t ω + posY c t ω = -(c * t)} =
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-lam * t * (1 - p))) := by
  have hset :
      {ω | posX c t ω + posY c t ω = -(c * t)} = (telegraphU c t) ⁻¹' {-((c / 2) * t)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff,
      posX_add_posY_eq_two_mul_telegraphU]
    constructor <;> intro h <;> linarith
  rw [hset, ← Measure.map_apply (measurable_telegraphU c t) (measurableSet_singleton _),
    map_telegraphU_eq_telegraphLaw hlam hp0 hp1 hc ht,
    telegraphLaw_singleton_neg (half_pos hc) ht,
    show -(lam * (1 - p) * t) = -lam * t * (1 - p) by ring]

/-- Top-left edge probability (Section 3, line 234):
`ℙ(Y(t) - X(t) = c t) = (1 / 2) e^{-λ t p}`. -/
theorem prob_posY_sub_posX_eq {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) (ht : 0 < t) :
    motionMeasure lam p t {ω | posY c t ω - posX c t ω = c * t} =
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-lam * t * p)) := by
  have hset :
      {ω | posY c t ω - posX c t ω = c * t} = (telegraphV c t) ⁻¹' {-((c / 2) * t)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff,
      posY_sub_posX_eq_neg_two_mul_telegraphV]
    constructor <;> intro h <;> linarith
  rw [hset, ← Measure.map_apply (measurable_telegraphV c t) (measurableSet_singleton _),
    map_telegraphV_eq_telegraphLaw hlam hp0 hp1 hc ht,
    telegraphLaw_singleton_neg (half_pos hc) ht,
    show -(lam * p * t) = -lam * t * p by ring]

/-- Bottom-right edge probability (Section 3, line 234):
`ℙ(X(t) - Y(t) = c t) = (1 / 2) e^{-λ t p}`. -/
theorem prob_posX_sub_posY_eq {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) (ht : 0 < t) :
    motionMeasure lam p t {ω | posX c t ω - posY c t ω = c * t} =
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-lam * t * p)) := by
  have hset : {ω | posX c t ω - posY c t ω = c * t} = (telegraphV c t) ⁻¹' {(c / 2) * t} := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff,
      posX_sub_posY_eq_two_mul_telegraphV]
    constructor <;> intro h <;> linarith
  rw [hset, ← Measure.map_apply (measurable_telegraphV c t) (measurableSet_singleton _),
    map_telegraphV_eq_telegraphLaw hlam hp0 hp1 hc ht,
    telegraphLaw_singleton_pos (half_pos hc) ht,
    show -(lam * p * t) = -lam * t * p by ring]

/-! ### 3. Whole boundary probability and open edge mass -/

private lemma telegraphLaw_pair_endpoint {mu v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    telegraphLaw mu v t {v * t, -(v * t)} = ENNReal.ofReal (Real.exp (-(mu * t))) := by
  have hvt : 0 < v * t := mul_pos hv ht
  have hne : (v * t : ℝ) ≠ -(v * t) := by linarith
  rw [← Set.singleton_union,
    measure_union (Set.disjoint_singleton.mpr hne) (measurableSet_singleton _),
    telegraphLaw_singleton_pos hv ht, telegraphLaw_singleton_neg hv ht, ← add_mul,
    ENNReal.add_halves, one_mul]

/-- **Whole boundary probability**: the probability that
`(X(t), Y(t))` lies on the boundary square `∂S_{ct}` equals
`e^{-λ t (1 - p)} + e^{-λ t p} - e^{-λ t}`. -/
theorem prob_pos_mem_boundarySquare {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) (ht : 0 < t) :
    motionMeasure lam p t {ω | (posX c t ω, posY c t ω) ∈ boundarySquare (c * t)} =
      ENNReal.ofReal
        (Real.exp (-lam * t * (1 - p)) + Real.exp (-lam * t * p) - Real.exp (-lam * t)) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hlamU : 0 ≤ lam * (1 - p) := mul_nonneg hlam (sub_nonneg.mpr hp1)
  have hlamV : 0 ≤ lam * p := mul_nonneg hlam hp0
  let a : ℝ := (c / 2) * t
  let A : Set (ℝ × ℝ) := ({a, -a} : Set ℝ) ×ˢ Set.univ
  let B : Set (ℝ × ℝ) := Set.univ ×ˢ ({a, -a} : Set ℝ)
  have hA_meas : MeasurableSet A :=
    ((measurableSet_singleton (-a)).insert a).prod MeasurableSet.univ
  have hB_meas : MeasurableSet B :=
    MeasurableSet.univ.prod ((measurableSet_singleton (-a)).insert a)
  have hset :
      {ω | (posX c t ω, posY c t ω) ∈ boundarySquare (c * t)} =
        (fun ω ↦ (telegraphU c t ω, telegraphV c t ω)) ⁻¹' (A ∪ B) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_union, mem_prod, mem_univ, and_true, true_and,
      mem_insert_iff, mem_singleton_iff, A, B, a, mem_boundarySquare_iff (mul_pos hc ht),
      posX_eq_telegraphU_add_telegraphV, posY_eq_telegraphU_sub_telegraphV,
      abs_add_add_abs_sub_eq_two_mul_max]
    have hU := abs_telegraphU_le hc.le ht.le ω
    have hV := abs_telegraphV_le hc.le ht.le ω
    constructor
    · intro h
      have hmax : max |telegraphU c t ω| |telegraphV c t ω| = (c / 2) * t := by linarith
      rcases le_total |telegraphV c t ω| |telegraphU c t ω| with huv | hvu
      · rw [max_eq_left huv] at hmax
        exact Or.inl (abs_eq (by positivity : 0 ≤ (c / 2) * t) |>.mp hmax)
      · rw [max_eq_right hvu] at hmax
        exact Or.inr (abs_eq (by positivity : 0 ≤ (c / 2) * t) |>.mp hmax)
    · rintro ((h | h) | (h | h))
      · have hUa : |telegraphU c t ω| = (c / 2) * t := by
          rw [h, abs_of_pos (mul_pos hc2 ht)]
        rw [max_eq_left (hUa ▸ hV), hUa]; ring
      · have hUa : |telegraphU c t ω| = (c / 2) * t := by
          rw [h, abs_neg, abs_of_pos (mul_pos hc2 ht)]
        rw [max_eq_left (hUa ▸ hV), hUa]; ring
      · have hVa : |telegraphV c t ω| = (c / 2) * t := by
          rw [h, abs_of_pos (mul_pos hc2 ht)]
        rw [max_eq_right (hVa ▸ hU), hVa]; ring
      · have hVa : |telegraphV c t ω| = (c / 2) * t := by
          rw [h, abs_neg, abs_of_pos (mul_pos hc2 ht)]
        rw [max_eq_right (hVa ▸ hU), hVa]; ring
  rw [hset, ← Measure.map_apply (measurable_telegraphU_and_V c t) (hA_meas.union hB_meas),
    map_telegraphU_and_telegraphV_eq_prod hlam hp0 hp1 hc ht]
  let μU := telegraphLaw (lam * (1 - p)) (c / 2) t
  let μV := telegraphLaw (lam * p) (c / 2) t
  have _ : IsProbabilityMeasure μU := isProbabilityMeasure_telegraphLaw hlamU hc2 ht
  have _ : IsProbabilityMeasure μV := isProbabilityMeasure_telegraphLaw hlamV hc2 ht
  have hμA : (μU.prod μV) A = ENNReal.ofReal (Real.exp (-lam * t * (1 - p))) := by
    dsimp only [A, a, μU, μV]
    rw [Measure.prod_prod, measure_univ, mul_one, telegraphLaw_pair_endpoint hc2 ht,
      show -(lam * (1 - p) * t) = -lam * t * (1 - p) by ring]
  have hμB : (μU.prod μV) B = ENNReal.ofReal (Real.exp (-lam * t * p)) := by
    dsimp only [B, a, μU, μV]
    rw [Measure.prod_prod, measure_univ, one_mul, telegraphLaw_pair_endpoint hc2 ht,
      show -(lam * p * t) = -lam * t * p by ring]
  have hAB_inter : A ∩ B = ({a, -a} : Set ℝ) ×ˢ ({a, -a} : Set ℝ) := by
    ext ⟨u, v⟩; simp [A, B]
  have hμAB : (μU.prod μV) (A ∩ B) = ENNReal.ofReal (Real.exp (-lam * t)) := by
    rw [hAB_inter, Measure.prod_prod]
    dsimp only [a, μU, μV]
    rw [telegraphLaw_pair_endpoint hc2 ht, telegraphLaw_pair_endpoint hc2 ht,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      show -(lam * (1 - p) * t) + -(lam * p * t) = -lam * t by ring]
  have hadd := measure_union_add_inter (μ := μU.prod μV) A hB_meas
  rw [hμA, hμB, hμAB] at hadd
  have hfin : ENNReal.ofReal (Real.exp (-lam * t)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have heq : (μU.prod μV) (A ∪ B) =
      ENNReal.ofReal (Real.exp (-lam * t * (1 - p))) + ENNReal.ofReal (Real.exp (-lam * t * p)) -
        ENNReal.ofReal (Real.exp (-lam * t)) := by
    rw [← hadd, ENNReal.add_sub_cancel_right hfin]
  have hle_exp : Real.exp (-lam * t) ≤
      Real.exp (-lam * t * (1 - p)) + Real.exp (-lam * t * p) := by
    have h1 : Real.exp (-lam * t) ≤ Real.exp (-lam * t * (1 - p)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith [Real.exp_pos (-lam * t * p)]
  rw [heq, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
    ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]

private lemma telegraphLaw_Ioo {mu v t : ℝ} (hmu : 0 ≤ mu) (hv : 0 < v) (ht : 0 < t) :
    telegraphLaw mu v t (Ioo (-(v * t)) (v * t)) =
      ENNReal.ofReal (1 - Real.exp (-(mu * t))) := by
  let a : ℝ := v * t
  have ha : 0 < a := mul_pos hv ht
  have hstep1 :
      telegraphLaw mu v t (Ioo (-a) a) =
        ∫⁻ u in Ioo (-a) a, ENNReal.ofReal (Real.telegraphKernel mu v t u) := by
    conv_lhs =>
      rw [← Set.univ_inter (Ioo (-a) a), ← Measure.restrict_apply MeasurableSet.univ,
        telegraphLaw_restrict_Ioo hv ht, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ]
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Ioo (-a) a
    · have hu' : |u| < a := abs_lt.mpr hu
      simp [hu, hu', a]
    · have hu' : ¬(|u| < a) := fun h ↦ hu (abs_lt.mp h)
      simp [hu, hu', a]
  have hstep2 :
      (∫⁻ u in Ioo (-a) a, ENNReal.ofReal (Real.telegraphKernel mu v t u)) =
        ∫⁻ u in Ioc (-a) a, ENNReal.ofReal (Real.telegraphKernel mu v t u) :=
    setLIntegral_congr Ioo_ae_eq_Ioc
  have hint_on : IntegrableOn (Real.telegraphKernel mu v t) (Ioc (-a) a) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -a ≤ a)).mp
      (Real.intervalIntegrable_telegraphKernel mu v t)
  have hnonneg : ∀ᵐ u ∂volume.restrict (Ioc (-a) a), 0 ≤ Real.telegraphKernel mu v t u := by
    refine ae_restrict_of_ae_eq_of_ae_restrict (Ioo_ae_eq_Ioc (μ := volume) (a := -a) (b := a)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact Real.telegraphKernel_nonneg hmu hv ht (abs_lt.mpr hu)
  rw [hstep1, hstep2, ← ofReal_integral_eq_lintegral_ofReal hint_on hnonneg,
    ← intervalIntegral.integral_of_le (by linarith : -(v * t) ≤ v * t),
    Real.integral_telegraphKernel mu hv ht]

private lemma one_half_eq_ofReal :
    (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]

/-- **Open top-right edge probability**: excluding the two
corner atoms at `(c t, 0)` and `(0, c t)`, the probability of the open top-right edge
`X(t) + Y(t) = c t`, `|X(t) - Y(t)| < c t` equals
`(1 / 2) e^{-λ t (1 - p)} - (1 / 2) e^{-λ t}`. -/
theorem prob_topRightOpenEdge {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) (ht : 0 < t) :
    motionMeasure lam p t
        {ω | posX c t ω + posY c t ω = c * t ∧ |posX c t ω - posY c t ω| < c * t} =
      ENNReal.ofReal
        ((1 / 2 : ℝ) * Real.exp (-lam * t * (1 - p)) - (1 / 2 : ℝ) * Real.exp (-lam * t)) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hlamV : 0 ≤ lam * p := mul_nonneg hlam hp0
  have _ : IsProbabilityMeasure (telegraphLaw (lam * p) (c / 2) t) :=
    isProbabilityMeasure_telegraphLaw hlamV hc2 ht
  let a : ℝ := (c / 2) * t
  have hset :
      {ω | posX c t ω + posY c t ω = c * t ∧ |posX c t ω - posY c t ω| < c * t} =
        (fun ω ↦ (telegraphU c t ω, telegraphV c t ω)) ⁻¹' ({a} ×ˢ Ioo (-a) a) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_singleton_iff, mem_Ioo,
      posX_add_posY_eq_two_mul_telegraphU, posX_sub_posY_eq_two_mul_telegraphV, abs_lt, a]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
  rw [hset, ← Measure.map_apply (measurable_telegraphU_and_V c t)
      ((measurableSet_singleton a).prod measurableSet_Ioo),
    map_telegraphU_and_telegraphV_eq_prod hlam hp0 hp1 hc ht, Measure.prod_prod]
  dsimp only [a]
  rw [telegraphLaw_singleton_pos hc2 ht, telegraphLaw_Ioo hlamV hc2 ht, one_half_eq_ofReal,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hexp :
      Real.exp (-(lam * (1 - p) * t)) * Real.exp (-(lam * p * t)) = Real.exp (-lam * t) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    (1 / 2 : ℝ) * Real.exp (-(lam * (1 - p) * t)) * (1 - Real.exp (-(lam * p * t)))
      = (1 / 2 : ℝ) * Real.exp (-(lam * (1 - p) * t)) -
          (1 / 2 : ℝ) * (Real.exp (-(lam * (1 - p) * t)) * Real.exp (-(lam * p * t))) := by ring
    _ = (1 / 2 : ℝ) * Real.exp (-lam * t * (1 - p)) - (1 / 2 : ℝ) * Real.exp (-lam * t) := by
        rw [hexp, show -(lam * (1 - p) * t) = -lam * t * (1 - p) by ring]

/-! ### 4. Theorem 5 (`\label{thm:gsol}`, Eq. `\label{g}`): boundary probability density -/

private lemma measurePreserving_two_mul_volume :
    MeasurePreserving (fun v : ℝ ↦ (2 : ℝ) * v) volume ((1 / 2 : ℝ≥0∞) • volume) := by
  have hmeas : Measurable (fun v : ℝ ↦ (2 : ℝ) * v) := measurable_const.mul measurable_id
  have hlf : IsLocallyFiniteMeasure ((1 / 2 : ℝ≥0∞) • (volume : Measure ℝ)) :=
    ⟨fun x ↦ ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), by
      rw [smul_apply, Real.volume_Ioo, smul_eq_mul]
      exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top⟩⟩
  refine ⟨hmeas, (Measure.ext_of_Ioc ((1 / 2 : ℝ≥0∞) • (volume : Measure ℝ)) _ fun a b _ ↦ ?_).symm⟩
  have hpre : (fun v : ℝ ↦ (2 : ℝ) * v) ⁻¹' Ioc a b = Ioc (a / 2) (b / 2) := by
    ext v
    simp only [mem_preimage, mem_Ioc]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [Measure.map_apply hmeas measurableSet_Ioc, hpre, smul_apply, Real.volume_Ioc,
    Real.volume_Ioc, smul_eq_mul, show b / 2 - a / 2 = (1 / 2 : ℝ) * (b - a) by ring,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), one_half_eq_ofReal]

private lemma measurable_telegraphKernel_ENNReal (mu v t : ℝ) :
    Measurable fun u : ℝ ↦ ENNReal.ofReal (Real.telegraphKernel mu v t u) := by
  have hb0 : Measurable (Real.besselI 0) := by
    simpa using (Real.continuous_besselI_natCast 0).measurable
  have hb1 : Measurable (Real.besselI 1) := by
    simpa using (Real.continuous_besselI_natCast 1).measurable
  have hrad : Measurable fun u : ℝ ↦ Real.sqrt ((v * t) ^ 2 - u ^ 2) :=
    (by fun_prop : Continuous fun u : ℝ ↦ Real.sqrt ((v * t) ^ 2 - u ^ 2)).measurable
  have harg : Measurable fun u : ℝ ↦ mu / v * Real.sqrt ((v * t) ^ 2 - u ^ 2) :=
    measurable_const.mul hrad
  have hk_meas : Measurable fun u : ℝ ↦ Real.telegraphKernel mu v t u := by
    simp_rw [Real.telegraphKernel_def]
    exact measurable_const.mul
      ((measurable_const.mul (hb0.comp harg)).add
        ((measurable_const.div hrad).mul (hb1.comp harg)))
  exact ENNReal.measurable_ofReal.comp hk_meas

/-- **Theorem 5 (`\label{thm:gsol}`, Eq. `\label{g}`)**: on the open top-right edge
`X(t) + Y(t) = c t`, `X(t) - Y(t) ∈ (-c t, c t)`, the difference coordinate `η = X(t) - Y(t)`
has exact Lebesgue density `boundarySideDensity lam p c η t`. -/
theorem map_pos_topRightOpenEdge {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc : 0 < c) (ht : 0 < t) {E : Set ℝ} (hE : MeasurableSet E) :
    motionMeasure lam p t
        {ω | posX c t ω + posY c t ω = c * t ∧
          posX c t ω - posY c t ω ∈ E ∩ Ioo (-(c * t)) (c * t)} =
      ∫⁻ η in E ∩ Ioo (-(c * t)) (c * t), ENNReal.ofReal (boundarySideDensity lam p c η t) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hlamV : 0 ≤ lam * p := mul_nonneg hlam hp0
  have _ : IsProbabilityMeasure (telegraphLaw (lam * p) (c / 2) t) :=
    isProbabilityMeasure_telegraphLaw hlamV hc2 ht
  let a : ℝ := (c / 2) * t
  let EI : Set ℝ := E ∩ Ioo (-(c * t)) (c * t)
  let S : Set ℝ := (fun v : ℝ ↦ (2 : ℝ) * v) ⁻¹' EI
  have hEI_meas : MeasurableSet EI := hE.inter measurableSet_Ioo
  have hS_meas : MeasurableSet S := hEI_meas.preimage (measurable_const.mul measurable_id)
  have hS_sub : S ⊆ Ioo (-a) a := by
    intro v hv
    rcases hv with ⟨_, hlo, hhi⟩
    dsimp only [a]
    exact ⟨by linarith, by linarith⟩
  have hset :
      {ω | posX c t ω + posY c t ω = c * t ∧ posX c t ω - posY c t ω ∈ EI} =
        (fun ω ↦ (telegraphU c t ω, telegraphV c t ω)) ⁻¹' ({a} ×ˢ S) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_singleton_iff, S,
      posX_add_posY_eq_two_mul_telegraphU, posX_sub_posY_eq_two_mul_telegraphV, a]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩
  rw [hset, ← Measure.map_apply (measurable_telegraphU_and_V c t)
      ((measurableSet_singleton a).prod hS_meas),
    map_telegraphU_and_telegraphV_eq_prod hlam hp0 hp1 hc ht, Measure.prod_prod]
  dsimp only [a]
  have hS_inter : S ∩ Ioo (-((c / 2) * t)) ((c / 2) * t) = S := Set.inter_eq_left.mpr hS_sub
  rw [telegraphLaw_singleton_pos hc2 ht, ← hS_inter, ← Measure.restrict_apply hS_meas,
    telegraphLaw_restrict_Ioo hc2 ht, withDensity_apply _ hS_meas]
  have hcongr1 :
      (∫⁻ v in S,
        if |v| < (c / 2) * t then ENNReal.ofReal (Real.telegraphKernel (lam * p) (c / 2) t v)
        else 0) =
      ∫⁻ v in S, ENNReal.ofReal (Real.telegraphKernel (lam * p) (c / 2) t ((2 * v) / 2)) := by
    refine setLIntegral_congr_fun hS_meas fun v hv ↦ ?_
    have hv_lt : |v| < (c / 2) * t := abs_lt.mpr (hS_sub hv)
    simp [hv_lt]
  rw [hcongr1]
  have hscale := measurePreserving_two_mul_volume.setLIntegral_comp_preimage hEI_meas
    ((measurable_telegraphKernel_ENNReal (lam * p) (c / 2) t).comp
      (measurable_id.div_const (2 : ℝ)))
  rw [setLIntegral_smul_measure] at hscale
  change ∫⁻ v in S, ENNReal.ofReal (Real.telegraphKernel (lam * p) (c / 2) t ((2 * v) / 2)) =
    (1 / 2 : ℝ≥0∞) * ∫⁻ η in EI, ENNReal.ofReal (Real.telegraphKernel (lam * p) (c / 2) t (η / 2))
    at hscale
  rw [hscale, ← mul_assoc]
  have hpref :
      ((1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(lam * (1 - p) * t)))) * (1 / 2 : ℝ≥0∞) =
        ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-lam * t * (1 - p))) := by
    rw [one_half_eq_ofReal, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring_nf
  rw [hpref, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun hEI_meas fun η hη ↦ ?_
  have habs : |η| < c * t := abs_lt.mpr hη.2
  have hker_nn : 0 ≤ Real.telegraphKernel (lam * p) (c / 2) t (η / 2) :=
    Real.telegraphKernel_nonneg hlamV hc2 ht (by
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith)
  rw [← ENNReal.ofReal_mul (by positivity), ← boundarySideDensity_eq_telegraphKernel hc ht habs]

/-! ### 5. Theorem 6: boundary characteristic function -/

private lemma integral_cexp_eq_charFun_scaled (μ : Measure ℝ) (alpha : ℝ) :
    (∫ v : ℝ, Complex.exp (Complex.I * alpha * (2 * v)) ∂μ) = charFun μ (2 * alpha) := by
  rw [charFun_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  congr 1
  push_cast
  ring

/-- **Theorem 6 (`\label{boundarychf}`, removable-singularity form)**: the boundary characteristic
function `E[e^{i α (X(t) - Y(t))} 1_{X(t) + Y(t) = c t}]` on the closed top-right edge equals
`boundaryChfFormula lam p c alpha t` for all frequencies `alpha : ℝ`. -/
theorem integral_cexp_topRightBoundary {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hc : 0 < c) (ht : 0 < t) (alpha : ℝ) :
    ∫ ω in {ω | posX c t ω + posY c t ω = c * t},
        Complex.exp (Complex.I * alpha * (posX c t ω - posY c t ω))
      ∂(motionMeasure lam p t) =
      boundaryChfFormula lam p c alpha t := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hlamU : 0 ≤ lam * (1 - p) := mul_nonneg hlam (sub_nonneg.mpr hp1)
  have hlamV : 0 ≤ lam * p := mul_nonneg hlam hp0
  let a : ℝ := (c / 2) * t
  let g : ℝ × ℝ → ℂ := fun q ↦ Complex.exp (Complex.I * alpha * (2 * q.2))
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hset :
      {ω | posX c t ω + posY c t ω = c * t} =
        (fun ω ↦ (telegraphU c t ω, telegraphV c t ω)) ⁻¹' ({a} ×ˢ Set.univ) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_singleton_iff, mem_univ, and_true,
      posX_add_posY_eq_two_mul_telegraphU, a]
    constructor <;> intro h <;> linarith
  have hcomp :
      (∫ ω in (fun ω ↦ (telegraphU c t ω, telegraphV c t ω)) ⁻¹' ({a} ×ˢ Set.univ),
          Complex.exp (Complex.I * alpha * (posX c t ω - posY c t ω)) ∂(motionMeasure lam p t)) =
        ∫ ω in (fun ω ↦ (telegraphU c t ω, telegraphV c t ω)) ⁻¹' ({a} ×ˢ Set.univ),
          g (telegraphU c t ω, telegraphV c t ω) ∂(motionMeasure lam p t) := by
    refine setIntegral_congr_fun ((measurableSet_singleton a).prod MeasurableSet.univ |>.preimage
      (measurable_telegraphU_and_V c t)) fun ω _ ↦ ?_
    dsimp only [g]
    congr 2
    exact_mod_cast posX_sub_posY_eq_two_mul_telegraphV c t ω
  rw [hset, hcomp, ← setIntegral_map ((measurableSet_singleton a).prod MeasurableSet.univ)
      hg_cont.aestronglyMeasurable (measurable_telegraphU_and_V c t).aemeasurable,
    map_telegraphU_and_telegraphV_eq_prod hlam hp0 hp1 hc ht]
  let μU := telegraphLaw (lam * (1 - p)) (c / 2) t
  let μV := telegraphLaw (lam * p) (c / 2) t
  have _ : IsProbabilityMeasure μU := isProbabilityMeasure_telegraphLaw hlamU hc2 ht
  have _ : IsProbabilityMeasure μV := isProbabilityMeasure_telegraphLaw hlamV hc2 ht
  have _ : IsFiniteMeasure (μU.restrict {a}) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_lt_top μU {a}
  have hres : (μU.prod μV).restrict ({a} ×ˢ Set.univ) = (μU.restrict {a}).prod μV := by
    refine (Measure.prod_eq (μ := μU.restrict {a}) (ν := μV) fun S T hS hT ↦ ?_).symm
    rw [Measure.restrict_apply (hS.prod hT), Set.prod_inter_prod, Set.inter_univ,
      Measure.prod_prod, Measure.restrict_apply hS]
  have hg_int : Integrable g ((μU.restrict {a}).prod μV) := by
    refine Integrable.of_bound hg_cont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [g]
    rw [show Complex.I * (alpha : ℂ) * (2 * (q.2 : ℂ)) =
      ((alpha * (2 * q.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hres, MeasureTheory.integral_prod g hg_int]
  dsimp only [g]
  simp_rw [MeasureTheory.integral_const]
  rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    integral_cexp_eq_charFun_scaled]
  dsimp only [a, μU, μV]
  rw [telegraphLaw_singleton_pos hc2 ht, charFun_telegraphLaw hlamV hc2 ht (2 * alpha)]
  have htoReal :
      ((1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(lam * (1 - p) * t)))).toReal =
        (1 / 2 : ℝ) * Real.exp (-lam * t * (1 - p)) := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      show -(lam * (1 - p) * t) = -lam * t * (1 - p) by ring]
    norm_num
  rw [htoReal, Complex.real_smul]
  have harg :
      Complex.sqrt (((lam * p : ℝ) : ℂ) ^ 2 - (((2 * alpha : ℝ) : ℂ) * ((c / 2 : ℝ) : ℂ)) ^ 2) =
        Complex.sqrt (((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2) := by
    congr 1; push_cast; ring
  have hexp :
      (((1 / 2 : ℝ) * Real.exp (-lam * t * (1 - p)) : ℝ) : ℂ) *
          Complex.exp (-((lam * p : ℝ) : ℂ) * t) =
        (1 / 2 : ℂ) * Complex.exp (-(lam : ℂ) * t) := by
    push_cast
    rw [mul_assoc (1 / 2 : ℂ), ← Complex.exp_add]
    congr 2; ring
  rw [harg, boundaryChfFormula_def, ← mul_assoc, hexp]
  congr 2; push_cast; ring

/-- **Theorem 6 (`\label{boundarychf}`, explicit quotient form)**: whenever
`λ² p² - α² c² ≠ 0`, `E[e^{i α (X(t) - Y(t))} 1_{X(t) + Y(t) = c t}]` equals the explicit
square-root quotient formula of Section 3. -/
theorem integral_cexp_topRightBoundary_eq_div {lam p c t : ℝ} (hlam : 0 ≤ lam) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hc : 0 < c) (ht : 0 < t) {alpha : ℝ}
    (hR : ((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2 ≠ 0) :
    ∫ ω in {ω | posX c t ω + posY c t ω = c * t},
        Complex.exp (Complex.I * alpha * (posX c t ω - posY c t ω))
      ∂(motionMeasure lam p t) =
      (Complex.exp (-(lam : ℂ) * t) / 4) *
        ((1 + (lam : ℂ) * p / Complex.sqrt (((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2)) *
            Complex.exp (t * Complex.sqrt (((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2)) +
          (1 - (lam : ℂ) * p / Complex.sqrt (((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2)) *
            Complex.exp (-t * Complex.sqrt (((lam : ℂ) * p) ^ 2 - ((alpha : ℂ) * c) ^ 2))) := by
  rw [integral_cexp_topRightBoundary hlam hp0 hp1 hc ht alpha, boundaryChfFormula_eq_div hR t]

end Papers.arxiv_2408_01825

end
