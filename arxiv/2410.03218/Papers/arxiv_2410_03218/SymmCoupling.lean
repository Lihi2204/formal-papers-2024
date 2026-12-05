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

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2410_03218.CoveringRecovery

/-!
# Symmetrizing $\epsilon$-Coupling for Noncentral Disturbances

This module implements the symmetrizing coupling construction from Section V-C (`eqs. vtvt`,
`ntfinal`) of Kim and Lavaei (2025). Given a disturbance process $(w_t)_{t \ge 0}$ satisfying
Assumptions 1–4 with attack probability $0 < p < 1/2$, we construct on the product probability
space $\Omega \times ([0,1]^{\mathbb{N}})^{\mathbb{N}}$ a family of sign-balanced
$\epsilon$-perturbations $w_t^{(\epsilon)}$ ($\epsilon \in (0, \sigma_w / \sqrt{d}]$) that leave
nonzero attacks $w_t \neq 0$ unchanged and insert auxiliary attacks of coordinate magnitude
$\epsilon$ at idle times $w_t = 0$ with conditional probability $p / (1 - p)$ and coordinate sign
probabilities $\theta_t^i = \frac{p + q_{t,-}^i - q_{t,+}^i}{2p} \in [0, 1]$.

## Main declarations

* `Papers.arxiv_2410_03218.symmAttackVec`: the symmetrized disturbance process $w_t^{(\epsilon)}$.
* `Papers.arxiv_2410_03218.symmAttackVec_assumptions`: proof that $w_t^{(\epsilon)}$ satisfies
  Assumptions 2–5 with parameters $(2p, 2\sigma_w, \lambda / \sqrt{2})$ whenever
  $0 < \epsilon \le \sigma_w / \sqrt{d}$.

## Source correspondence

* Section V-C (`eqs. vtvt`, `ntfinal`) in `ACC.tex`
  (arXiv:2410.03218v1).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2410_03218

section UniformProductSpace

/-- Base uniform probability measure on `ℝ` supported on `[0, 1]`. -/
noncomputable def unitUniformMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

instance : IsProbabilityMeasure unitUniformMeasure where
  measure_univ := by
    simp [unitUniformMeasure, Real.volume_Icc]

/-- Single-step auxiliary space `ℕ → ℝ` of i.i.d. `Uniform[0, 1]` random variables. -/
abbrev StepUniformSpace := ℕ → ℝ

/-- Product probability measure on `StepUniformSpace` (`ℕ → ℝ`). -/
noncomputable def stepUniformMeasure : Measure StepUniformSpace :=
  Measure.infinitePi fun _ : ℕ ↦ unitUniformMeasure

instance : IsProbabilityMeasure stepUniformMeasure := by
  dsimp only [stepUniformMeasure]
  infer_instance

/-- Trajectory auxiliary space `ℕ → StepUniformSpace` (`ℕ → ℕ → ℝ`). -/
abbrev UniformSeqSpace := ℕ → StepUniformSpace

/-- Product probability measure across time steps `t : ℕ`. -/
noncomputable def uniformSeqMeasure : Measure UniformSeqSpace :=
  Measure.infinitePi fun _ : ℕ ↦ stepUniformMeasure

lemma uniformSeqMeasure_def :
    uniformSeqMeasure = Measure.infinitePi fun _ : ℕ ↦ stepUniformMeasure := rfl

instance : IsProbabilityMeasure uniformSeqMeasure := by
  dsimp only [uniformSeqMeasure]
  infer_instance

lemma unitUniformMeasure_real_Iic {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    unitUniformMeasure.real (Set.Iic a) = a := by
  have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Iic a = Set.Icc 0 a := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    constructor
    · rintro ⟨⟨hx0, _⟩, hxa⟩
      exact ⟨hx0, hxa⟩
    · rintro ⟨hx0, hxa⟩
      exact ⟨⟨hx0, hxa.trans ha1⟩, hxa⟩
  rw [unitUniformMeasure, Measure.real, Measure.restrict_apply measurableSet_Iic,
    Set.inter_comm, hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ha0]

lemma unitUniformMeasure_real_Ioi {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    unitUniformMeasure.real (Set.Ioi a) = 1 - a := by
  have hcompl : Set.Ioi a = (Set.Iic a)ᶜ := by
    ext x
    simp only [Set.mem_Ioi, Set.mem_compl_iff, Set.mem_Iic, not_le]
  have hsum := measureReal_add_measureReal_compl
    (μ := unitUniformMeasure) (s := Set.Iic a) measurableSet_Iic
  rw [probReal_univ, unitUniformMeasure_real_Iic ha0 ha1] at hsum
  rw [hcompl]
  linarith

lemma stepUniformMeasure_coord_real_Iic (n : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    stepUniformMeasure.real {v : StepUniformSpace | v n ≤ a} = a := by
  have hmap : stepUniformMeasure.map (fun v : StepUniformSpace ↦ v n) = unitUniformMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ unitUniformMeasure) n
  have hpre : (fun v : StepUniformSpace ↦ v n) ⁻¹' Set.Iic a =
      {v : StepUniformSpace | v n ≤ a} := rfl
  rw [← hpre, Measure.real, ← Measure.map_apply (measurable_pi_apply n) measurableSet_Iic, hmap]
  exact unitUniformMeasure_real_Iic ha0 ha1

lemma stepUniformMeasure_coord_real_Ioi (n : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    stepUniformMeasure.real {v : StepUniformSpace | a < v n} = 1 - a := by
  have hcompl : {v : StepUniformSpace | a < v n} = {v : StepUniformSpace | v n ≤ a}ᶜ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  have hm : MeasurableSet {v : StepUniformSpace | v n ≤ a} :=
    measurableSet_Iic.preimage (measurable_pi_apply n)
  have hsum := measureReal_add_measureReal_compl (μ := stepUniformMeasure) (s := _) hm
  rw [probReal_univ, stepUniformMeasure_coord_real_Iic n ha0 ha1] at hsum
  rw [hcompl]
  linarith

lemma stepUniformMeasure_two_coords_real_Iic {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    stepUniformMeasure.real {v : StepUniformSpace | v n₁ ≤ a ∧ v n₂ ≤ b} = a * b := by
  have hmap : stepUniformMeasure.map (fun v : StepUniformSpace ↦ (v n₁, v n₂)) =
      unitUniformMeasure.prod unitUniformMeasure :=
    Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ unitUniformMeasure) hne
  have hpre : (fun v : StepUniformSpace ↦ (v n₁, v n₂)) ⁻¹' (Set.Iic a ×ˢ Set.Iic b) =
      {v : StepUniformSpace | v n₁ ≤ a ∧ v n₂ ≤ b} := rfl
  have hm_pair : Measurable (fun v : StepUniformSpace ↦ (v n₁, v n₂)) :=
    (measurable_pi_apply n₁).prodMk (measurable_pi_apply n₂)
  rw [← hpre, Measure.real,
    ← Measure.map_apply hm_pair (measurableSet_Iic.prod measurableSet_Iic),
    hmap, Measure.prod_prod, ENNReal.toReal_mul]
  exact congrArg₂ (· * ·)
    (unitUniformMeasure_real_Iic ha0 ha1) (unitUniformMeasure_real_Iic hb0 hb1)

lemma stepUniformMeasure_two_coords_real_Iic_Ioi {n₁ n₂ : ℕ} (hne : n₁ ≠ n₂)
    {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    stepUniformMeasure.real {v : StepUniformSpace | v n₁ ≤ a ∧ b < v n₂} = a * (1 - b) := by
  have hunion : {v : StepUniformSpace | v n₁ ≤ a} =
      {v : StepUniformSpace | v n₁ ≤ a ∧ v n₂ ≤ b} ∪
        {v : StepUniformSpace | v n₁ ≤ a ∧ b < v n₂} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro h1
      by_cases h2 : v n₂ ≤ b
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, lt_of_not_ge h2⟩
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
  have hdisj : Disjoint {v : StepUniformSpace | v n₁ ≤ a ∧ v n₂ ≤ b}
      {v : StepUniformSpace | v n₁ ≤ a ∧ b < v n₂} := by
    rw [Set.disjoint_left]
    intro v ⟨_, h2⟩ ⟨_, h2'⟩
    linarith
  have hm2 : MeasurableSet {v : StepUniformSpace | v n₁ ≤ a ∧ b < v n₂} :=
    (measurableSet_Iic.preimage (measurable_pi_apply n₁)).inter
      (measurableSet_Ioi.preimage (measurable_pi_apply n₂))
  have hadd := measureReal_union (μ := stepUniformMeasure) hdisj hm2
  rw [← hunion, stepUniformMeasure_coord_real_Iic n₁ ha0 ha1,
    stepUniformMeasure_two_coords_real_Iic hne ha0 ha1 hb0 hb1] at hadd
  linarith

/-- Measurable splitting of `UniformSeqSpace` (`ℕ → StepUniformSpace`) at coordinate `t : ℕ`. -/
private def splitUniformAt (t : ℕ) :
    UniformSeqSpace ≃ᵐ StepUniformSpace × ({s : ℕ // s ≠ t} → StepUniformSpace) where
  toFun u := (u t, fun s ↦ u s.1)
  invFun p s := if h : s = t then p.1 else p.2 ⟨s, h⟩
  left_inv u := by
    ext s
    by_cases h : s = t
    · subst h; simp
    · simp [h]
  right_inv p := by
    ext
    · simp
    · rename_i x y
      simp [x.2]
  measurable_toFun :=
    (measurable_pi_apply t).prodMk (Measurable.of_eval fun s ↦ measurable_pi_apply s.1)
  measurable_invFun := by
    refine Measurable.of_eval fun s ↦ ?_
    by_cases h : s = t
    · subst h
      simpa using measurable_fst
    · have hm : Measurable
          (fun p : StepUniformSpace × ({s : ℕ // s ≠ t} → StepUniformSpace) ↦ p.2 ⟨s, h⟩) :=
        (measurable_pi_apply (⟨s, h⟩ : {s : ℕ // s ≠ t})).comp measurable_snd
      simpa [h] using hm

private noncomputable def otherStepsMeasure (t : ℕ) :
    Measure ({s : ℕ // s ≠ t} → StepUniformSpace) :=
  Measure.infinitePi fun _ : {s : ℕ // s ≠ t} ↦ stepUniformMeasure

private instance (t : ℕ) : IsProbabilityMeasure (otherStepsMeasure t) := by
  dsimp only [otherStepsMeasure]
  infer_instance

private lemma measurePreserving_splitUniformAt (t : ℕ) :
    MeasurePreserving (splitUniformAt t) uniformSeqMeasure
      (stepUniformMeasure.prod (otherStepsMeasure t)) := by
  refine MeasurePreserving.symm (splitUniformAt t).symm ?_
  refine ⟨(splitUniformAt t).symm.measurable, ?_⟩
  rw [uniformSeqMeasure]
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ stepUniformMeasure) fun s T hT ↦ ?_
  have hpre : (splitUniformAt t).symm ⁻¹' ((s : Set ℕ).pi T) =
      (if t ∈ s then T t else Set.univ) ×ˢ
        ({i : {k : ℕ // k ≠ t} | i.1 ∈ s}).pi (fun i ↦ T i.1) := by
    ext ⟨vt, vrest⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
      splitUniformAt]
    constructor
    · intro hall
      refine ⟨?_, fun i hi ↦ ?_⟩
      · split_ifs with ht
        · simpa using hall t ht
        · exact Set.mem_univ _
      · simpa [i.2] using hall i.1 hi
    · rintro ⟨h1, h2⟩ k hk
      by_cases hkt : k = t
      · subst hkt
        simpa [hk] using h1
      · simpa [hkt] using h2 ⟨k, hkt⟩ hk
  have hcoe : ({i : {k : ℕ // k ≠ t} | i.1 ∈ s} : Set {k : ℕ // k ≠ t}) =
      ((s.subtype (· ≠ t) : Finset {k : ℕ // k ≠ t}) : Set {k : ℕ // k ≠ t}) := by
    ext i; simp
  have hm_rest : MeasurableSet (({i : {k : ℕ // k ≠ t} | i.1 ∈ s}).pi (fun i ↦ T i.1)) := by
    rw [hcoe]
    exact MeasurableSet.pi (s.subtype (· ≠ t)).countable_toSet fun i _ ↦ hT i.1
  rw [Measure.map_apply (splitUniformAt t).symm.measurable
    (.pi s.countable_toSet fun i _ ↦ hT i), hpre, Measure.prod_prod, hcoe,
    otherStepsMeasure, Measure.infinitePi_pi _ fun i _ ↦ hT i.1]
  have hprod_sub : ∏ i ∈ s.subtype (· ≠ t), stepUniformMeasure (T i.1) =
      ∏ k ∈ s.erase t, stepUniformMeasure (T k) := by
    refine Finset.prod_bij (fun (i : {k // k ≠ t}) _ ↦ i.1)
      (fun i hi ↦ Finset.mem_erase.mpr ⟨i.2, Finset.mem_subtype.mp hi⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).1⟩,
        Finset.mem_subtype.mpr (Finset.mem_erase.mp hk).2, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hprod_sub]
  by_cases ht : t ∈ s
  · simp only [ht, ↓reduceIte]
    exact Finset.mul_prod_erase s (fun k ↦ stepUniformMeasure (T k)) ht
  · simp only [ht, ↓reduceIte, measure_univ, one_mul, Finset.erase_eq_of_notMem ht]

end UniformProductSpace

section SymmetrizingCoupling

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {d : ℕ}

/-- Conditional positive-sign attack probability `q_{t,+}^i(ω) = ℙ(w_t^i > 0 | ℱ_t)(ω)`. -/
noncomputable def condSignProbPos
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℕ) (i : Fin d) (ω : Ω) : ℝ :=
  (condExpKernel μ ((canonicalFiltration hx0 hw) t) ω).real {ω' | 0 < w t ω' i}

lemma condSignProbPos_def
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℕ) (i : Fin d) (ω : Ω) :
    condSignProbPos hx0 hw μ t i ω =
      (condExpKernel μ ((canonicalFiltration hx0 hw) t) ω).real {ω' | 0 < w t ω' i} := rfl

/-- Conditional negative-sign attack probability `q_{t,-}^i(ω) = ℙ(w_t^i < 0 | ℱ_t)(ω)`. -/
noncomputable def condSignProbNeg
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℕ) (i : Fin d) (ω : Ω) : ℝ :=
  (condExpKernel μ ((canonicalFiltration hx0 hw) t) ω).real {ω' | w t ω' i < 0}

lemma condSignProbNeg_def
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℕ) (i : Fin d) (ω : Ω) :
    condSignProbNeg hx0 hw μ t i ω =
      (condExpKernel μ ((canonicalFiltration hx0 hw) t) ω).real {ω' | w t ω' i < 0} := rfl

/-- Sign-balancing threshold `θ_t^i(ω) = (p + q_{t,-}^i(ω) - q_{t,+}^i(ω)) / (2p) ∈ [0, 1]`. -/
noncomputable def balancingThreshold
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (p : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℕ) (i : Fin d) (ω : Ω) : ℝ :=
  min 1 (max 0
    ((p + condSignProbNeg hx0 hw μ t i ω - condSignProbPos hx0 hw μ t i ω) / (2 * p)))

private lemma condSignProbPos_measurable
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℕ) (i : Fin d) :
    Measurable[(canonicalFiltration hx0 hw) t] (condSignProbPos hx0 hw μ t i) := by
  have hset : MeasurableSet {ω' | 0 < w t ω' i} :=
    measurableSet_Ioi.preimage (((EuclideanSpace.proj i).continuous.measurable).comp (hw t))
  exact
    (Kernel.measurable_coe (condExpKernel μ ((canonicalFiltration hx0 hw) t)) hset).ennreal_toReal

private lemma condSignProbNeg_measurable
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℕ) (i : Fin d) :
    Measurable[(canonicalFiltration hx0 hw) t] (condSignProbNeg hx0 hw μ t i) := by
  have hset : MeasurableSet {ω' | w t ω' i < 0} :=
    measurableSet_Iio.preimage (((EuclideanSpace.proj i).continuous.measurable).comp (hw t))
  exact
    (Kernel.measurable_coe (condExpKernel μ ((canonicalFiltration hx0 hw) t)) hset).ennreal_toReal

lemma balancingThreshold_measurable
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (p : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℕ) (i : Fin d) :
    Measurable[(canonicalFiltration hx0 hw) t] (balancingThreshold hx0 hw p μ t i) := by
  have hp := condSignProbPos_measurable hx0 hw μ t i
  have hn := condSignProbNeg_measurable hx0 hw μ t i
  exact measurable_const.min (measurable_const.max
    (((measurable_const.add hn).sub hp).div_const (2 * p)))

lemma balancingThreshold_mem_Icc (p : ℝ) (t : ℕ) (i : Fin d)
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ω : Ω) :
    0 ≤ balancingThreshold hx0 hw p μ t i ω ∧ balancingThreshold hx0 hw p μ t i ω ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma balancingThreshold_eq_of_bounds {p qPos qNeg : ℝ} (hp0 : 0 < p)
    (hpos0 : 0 ≤ qPos) (hneg0 : 0 ≤ qNeg) (hsum : qPos + qNeg ≤ p) :
    min 1 (max 0 ((p + qNeg - qPos) / (2 * p))) = (p + qNeg - qPos) / (2 * p) := by
  have hge0 : 0 ≤ (p + qNeg - qPos) / (2 * p) :=
    div_nonneg (by linarith) (by positivity)
  have hle1 : (p + qNeg - qPos) / (2 * p) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  rw [max_eq_right hge0, min_eq_right hle1]

/-- Symmetrizing `ε`-coupled disturbance `w_t^{(ε)}` (`eq. vtvt`) driven by `u t`. -/
noncomputable def symmAttackVec
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (p : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : ℝ) (t : ℕ) (ωu : Ω × UniformSeqSpace) : EuclideanSpace ℝ (Fin d) :=
  by
    classical
    exact if w t ωu.1 ≠ 0 then w t ωu.1
      else if ωu.2 t 0 ≤ p / (1 - p) then
        WithLp.toLp 2 fun i : Fin d ↦
          if ωu.2 t (i.1 + 1) ≤ balancingThreshold hx0 hw p μ t i ωu.1 then ε else -ε
      else 0

lemma symmAttackVec_of_ne_zero
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (p : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : ℝ) (t : ℕ) {ωu : Ω × UniformSeqSpace} (hw_ne : w t ωu.1 ≠ 0) :
    symmAttackVec hx0 hw p μ ε t ωu = w t ωu.1 := by
  classical
  simp [symmAttackVec, hw_ne]

lemma symmAttackVec_of_eq_zero
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (p : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : ℝ) (t : ℕ) {ωu : Ω × UniformSeqSpace} (hw_eq : w t ωu.1 = 0) :
    symmAttackVec hx0 hw p μ ε t ωu =
      if ωu.2 t 0 ≤ p / (1 - p) then
        WithLp.toLp 2 fun i : Fin d ↦
          if ωu.2 t (i.1 + 1) ≤ balancingThreshold hx0 hw p μ t i ωu.1 then ε else -ε
      else 0 := by
  classical
  simp [symmAttackVec, hw_eq]

lemma norm_symmAttackVec_sub_le
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (p : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) (t : ℕ) (ωu : Ω × UniformSeqSpace) :
    ‖symmAttackVec hx0 hw p μ ε t ωu - w t ωu.1‖ ≤ Real.sqrt (d : ℝ) * ε := by
  by_cases hw0 : w t ωu.1 = 0
  · rw [symmAttackVec_of_eq_zero hx0 hw p μ ε t hw0, hw0, sub_zero]
    split_ifs with hu0
    · rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin d,
          ‖(if ωu.2 t (i.1 + 1) ≤ balancingThreshold hx0 hw p μ t i ωu.1 then ε else -ε)‖ ^ 2 =
            (d : ℝ) * ε ^ 2 := by
        have hterm : ∀ i : Fin d,
            ‖(if ωu.2 t (i.1 + 1) ≤ balancingThreshold hx0 hw p μ t i ωu.1 then ε else -ε)‖ ^ 2 =
              ε ^ 2 := by
          intro i
          split_ifs <;> simp [Real.norm_eq_abs, sq_abs]
        simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hε.le]
    · simp only [norm_zero]
      positivity
  · rw [symmAttackVec_of_ne_zero hx0 hw p μ ε t hw0, sub_self, norm_zero]
    positivity

/-- Augmented filtration `𝒢_t` generated by `ℱ_t` on `Ω` and `u s` for `s < t`. -/
noncomputable def augFiltration
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t)) :
    Filtration ℕ (inferInstance : MeasurableSpace (Ω × UniformSeqSpace)) where
  seq t := ((canonicalFiltration hx0 hw) t).comap Prod.fst ⊔
    ⨆ (s : ℕ) (_ : s < t),
      MeasurableSpace.comap (fun ωu : Ω × UniformSeqSpace ↦ ωu.2 s) inferInstance
  mono' _ _ hij :=
    sup_le
      (le_sup_of_le_left (MeasurableSpace.comap_mono ((canonicalFiltration hx0 hw).mono hij)))
      (le_sup_of_le_right (iSup₂_mono' fun s hs ↦ ⟨s, lt_of_lt_of_le hs hij, le_rfl⟩))
  le' t :=
    sup_le
      ((MeasurableSpace.comap_mono ((canonicalFiltration hx0 hw).le t)).trans
        measurable_fst.comap_le)
      (iSup₂_le fun s _ ↦ ((measurable_pi_apply s).comp measurable_snd).comap_le)

lemma symmAttackVec_measurable
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (p : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : ℝ) (t : ℕ) :
    Measurable (symmAttackVec hx0 hw p μ ε t) := by
  classical
  have hw_t : Measurable (fun ωu : Ω × UniformSeqSpace ↦ w t ωu.1) :=
    (hw t).comp measurable_fst
  have hu0 : Measurable (fun ωu : Ω × UniformSeqSpace ↦ ωu.2 t 0) :=
    (measurable_pi_apply 0).comp ((measurable_pi_apply t).comp measurable_snd)
  have hvec : Measurable (fun ωu : Ω × UniformSeqSpace ↦
      (WithLp.toLp 2 fun i : Fin d ↦
        if ωu.2 t (i.1 + 1) ≤ balancingThreshold hx0 hw p μ t i ωu.1 then ε else -ε :
        EuclideanSpace ℝ (Fin d))) := by
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ ?_)
    have hui : Measurable (fun ωu : Ω × UniformSeqSpace ↦ ωu.2 t (i.1 + 1)) :=
      (measurable_pi_apply (i.1 + 1)).comp ((measurable_pi_apply t).comp measurable_snd)
    have hθi : Measurable (fun ωu : Ω × UniformSeqSpace ↦
        balancingThreshold hx0 hw p μ t i ωu.1) :=
      ((balancingThreshold_measurable hx0 hw p μ t i).mono
        ((canonicalFiltration hx0 hw).le t) le_rfl).comp measurable_fst
    exact Measurable.ite (measurableSet_le hui hθi) measurable_const measurable_const
  exact Measurable.ite
    ((measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).compl.preimage hw_t)
    hw_t
    (Measurable.ite (measurableSet_Iic.preimage hu0) hvec measurable_const)

lemma symmAttackVec_measurable_augFiltration
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (p : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ε : ℝ) (t : ℕ) :
    Measurable[(augFiltration hx0 hw) (t + 1)] (symmAttackVec hx0 hw p μ ε t) := by
  classical
  let ℱ := canonicalFiltration hx0 hw
  let 𝒢 := augFiltration hx0 hw
  have hfst_m : @Measurable (Ω × UniformSeqSpace) Ω (𝒢 (t + 1)) (ℱ (t + 1)) Prod.fst :=
    fun s hs ↦ (@le_sup_left (MeasurableSpace (Ω × UniformSeqSpace)) _ _ _) _ ⟨s, hs, rfl⟩
  have hwt_F : Measurable[ℱ (t + 1)] (w t) :=
    (comap_measurable (w t)).mono
      (le_sup_of_le_right (le_iSup₂_of_le t (Nat.lt_succ_self t) le_rfl)) le_rfl
  have hw_t : Measurable[𝒢 (t + 1)] (fun ωu : Ω × UniformSeqSpace ↦ w t ωu.1) :=
    hwt_F.comp hfst_m
  have hblock : Measurable[𝒢 (t + 1)] (fun ωu : Ω × UniformSeqSpace ↦ ωu.2 t) :=
    (comap_measurable (fun ωu : Ω × UniformSeqSpace ↦ ωu.2 t)).mono
      (le_sup_of_le_right (le_iSup₂_of_le t (Nat.lt_succ_self t) le_rfl)) le_rfl
  have hu0 : Measurable[𝒢 (t + 1)] (fun ωu : Ω × UniformSeqSpace ↦ ωu.2 t 0) :=
    (measurable_pi_apply 0).comp hblock
  have hvec : Measurable[𝒢 (t + 1)] (fun ωu : Ω × UniformSeqSpace ↦
      (WithLp.toLp 2 fun i : Fin d ↦
        if ωu.2 t (i.1 + 1) ≤ balancingThreshold hx0 hw p μ t i ωu.1 then ε else -ε :
        EuclideanSpace ℝ (Fin d))) := by
    refine (WithLp.measurable_toLp 2 _).comp
      ((@measurable_pi_iff (Ω × UniformSeqSpace) (Fin d) (fun _ ↦ ℝ) (𝒢 (t + 1)) _).mpr fun i ↦ ?_)
    have hui : Measurable[𝒢 (t + 1)] (fun ωu : Ω × UniformSeqSpace ↦ ωu.2 t (i.1 + 1)) :=
      (measurable_pi_apply (i.1 + 1)).comp hblock
    have hθi : Measurable[𝒢 (t + 1)]
        (fun ωu : Ω × UniformSeqSpace ↦ balancingThreshold hx0 hw p μ t i ωu.1) :=
      ((balancingThreshold_measurable hx0 hw p μ t i).mono (ℱ.mono (Nat.le_succ t)) le_rfl).comp
        hfst_m
    have hle_set : MeasurableSet[𝒢 (t + 1)]
        {ωu : Ω × UniformSeqSpace | ωu.2 t (i.1 + 1) ≤ balancingThreshold hx0 hw p μ t i ωu.1} := by
      have hpre :
          {ωu : Ω × UniformSeqSpace | ωu.2 t (i.1 + 1) ≤ balancingThreshold hx0 hw p μ t i ωu.1} =
            (fun ωu : Ω × UniformSeqSpace ↦
              balancingThreshold hx0 hw p μ t i ωu.1 - ωu.2 t (i.1 + 1)) ⁻¹' Set.Ici 0 := by
        ext ωu; simp [sub_nonneg]
      rw [hpre]
      exact (hθi.sub hui) measurableSet_Ici
    exact Measurable.ite hle_set measurable_const measurable_const
  exact Measurable.ite
    ((measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d))).compl.preimage hw_t)
    hw_t
    (Measurable.ite (measurableSet_Iic.preimage hu0) hvec measurable_const)

lemma canonicalFiltration_le_augFiltration
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (p : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (ε : ℝ) (t : ℕ) :
    (canonicalFiltration (hx0.comp measurable_fst)
      (symmAttackVec_measurable hx0 hw p μ ε)) t ≤ (augFiltration hx0 hw) t := by
  let ℱ := canonicalFiltration hx0 hw
  let 𝒢 := augFiltration hx0 hw
  have hfst_m : @Measurable (Ω × UniformSeqSpace) Ω (𝒢 t) (ℱ t) Prod.fst :=
    fun s hs ↦ (@le_sup_left (MeasurableSpace (Ω × UniformSeqSpace)) _ _ _) _ ⟨s, hs, rfl⟩
  refine sup_le ?_ (iSup₂_le fun k hk ↦ ?_)
  · have hx0_0 : Measurable[ℱ 0] x0 := (comap_measurable x0).mono le_sup_left le_rfl
    have hx0_t : Measurable[𝒢 t] (fun ωu : Ω × UniformSeqSpace ↦ x0 ωu.1) :=
      (hx0_0.mono (ℱ.mono (Nat.zero_le t)) le_rfl).comp hfst_m
    exact hx0_t.comap_le
  · have hwk : Measurable[𝒢 (k + 1)] (symmAttackVec hx0 hw p μ ε k) :=
      symmAttackVec_measurable_augFiltration hx0 hw p μ ε k
    exact (hwk.mono (𝒢.mono (Nat.succ_le_of_lt hk)) le_rfl).comap_le

omit [StandardBorelSpace Ω] in
lemma setIntegral_augFiltration_eq_inner
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℕ)
    {Ψ : Ω → StepUniformSpace → ℝ}
    (hΨ_int : Integrable (fun ωu : Ω × UniformSeqSpace ↦ Ψ ωu.1 (ωu.2 t))
      (μ.prod uniformSeqMeasure))
    {A : Set (Ω × UniformSeqSpace)} (hA : MeasurableSet[(augFiltration hx0 hw) t] A) :
    ∫ ωu in A, Ψ ωu.1 (ωu.2 t) ∂(μ.prod uniformSeqMeasure) =
      ∫ ωu in A, (∫ v : StepUniformSpace, Ψ ωu.1 v ∂stepUniformMeasure)
        ∂(μ.prod uniformSeqMeasure) := by
  let ℱ := canonicalFiltration hx0 hw
  let OtherSpace := {s : ℕ // s ≠ t} → StepUniformSpace
  let φ : Ω × UniformSeqSpace → Ω × OtherSpace :=
    fun ωu ↦ (ωu.1, fun s ↦ ωu.2 s.1)
  have hA_pull : ∃ A₀ : Set (Ω × OtherSpace),
      MeasurableSet[(ℱ t).prod inferInstance] A₀ ∧ A = φ ⁻¹' A₀ := by
    let m₀ : MeasurableSpace (Ω × UniformSeqSpace) :=
      MeasurableSpace.comap φ ((ℱ t).prod inferInstance)
    have hle : (augFiltration hx0 hw) t ≤ m₀ := by
      refine sup_le ?_ (iSup₂_le fun s hs ↦ ?_)
      · have hfst : @Measurable (Ω × OtherSpace) Ω ((ℱ t).prod inferInstance) (ℱ t) Prod.fst :=
          @measurable_fst _ _ (ℱ t) _
        have hcomp : (Prod.fst : Ω × UniformSeqSpace → Ω) = Prod.fst ∘ φ := rfl
        rw [hcomp]
        exact (hfst.comp (comap_measurable φ)).comap_le
      · have hst : s ≠ t := Nat.ne_of_lt hs
        have hsnd : @Measurable (Ω × OtherSpace) StepUniformSpace ((ℱ t).prod inferInstance) _
            (fun p ↦ p.2 ⟨s, hst⟩) :=
          (measurable_pi_apply (⟨s, hst⟩ : {s : ℕ // s ≠ t})).comp
            (@measurable_snd _ _ (ℱ t) _)
        have hcomp : (fun ωu : Ω × UniformSeqSpace ↦ ωu.2 s) = (fun p ↦ p.2 ⟨s, hst⟩) ∘ φ := rfl
        rw [hcomp]
        exact (hsnd.comp (comap_measurable φ)).comap_le
    obtain ⟨A₀, hA₀_m, hA₀_eq⟩ := hle A hA
    exact ⟨A₀, hA₀_m, hA₀_eq.symm⟩
  obtain ⟨A₀, hA₀_m, hA_eq⟩ := hA_pull
  have hA₀_ambient : MeasurableSet A₀ :=
    MeasurableSpace.prod_mono (ℱ.le t) le_rfl A₀ hA₀_m
  let e : Ω × UniformSeqSpace ≃ᵐ (Ω × OtherSpace) × StepUniformSpace :=
    { toFun := fun ωu ↦ ((ωu.1, fun s ↦ ωu.2 s.1), ωu.2 t)
      invFun := fun p ↦ (p.1.1, fun s ↦ if h : s = t then p.2 else p.1.2 ⟨s, h⟩)
      left_inv := fun ⟨ω, u⟩ ↦ by
        ext
        · rfl
        · rename_i s k
          by_cases h : s = t
          · subst h; simp
          · simp [h]
      right_inv := fun ⟨⟨ω, u_other⟩, v⟩ ↦ by
        ext
        · rfl
        · rename_i x k
          simp [x.2]
        · simp
      measurable_toFun :=
        (measurable_fst.prodMk (Measurable.of_eval fun s ↦
          (measurable_pi_apply s.1).comp measurable_snd)).prodMk
          ((measurable_pi_apply t).comp measurable_snd)
      measurable_invFun := by
        refine measurable_fst.fst.prodMk (Measurable.of_eval fun s ↦ ?_)
        by_cases h : s = t
        · subst h; simpa using measurable_snd
        · have hm : Measurable
              (fun p : (Ω × OtherSpace) × StepUniformSpace ↦ p.1.2 ⟨s, h⟩) :=
            (measurable_pi_apply (⟨s, h⟩ : {s : ℕ // s ≠ t})).comp measurable_fst.snd
          simpa [h] using hm }
  have hemp : MeasurePreserving e (μ.prod uniformSeqMeasure)
      ((μ.prod (otherStepsMeasure t)).prod stepUniformMeasure) := by
    refine ⟨e.measurable, (Measure.prod_eq fun A₁ A₂ hA₁ hA₂ ↦ ?_).symm⟩
    have hpre_rect : e ⁻¹' (A₁ ×ˢ A₂) =
        {ωu : Ω × UniformSeqSpace | (ωu.1, fun s ↦ ωu.2 s.1) ∈ A₁ ∧ ωu.2 t ∈ A₂} := rfl
    rw [Measure.map_apply e.measurable (hA₁.prod hA₂), hpre_rect,
      Measure.prod_apply (hpre_rect ▸ e.measurable (hA₁.prod hA₂))]
    have hslice : ∀ ω : Ω,
        uniformSeqMeasure (Prod.mk ω ⁻¹'
          {ωu : Ω × UniformSeqSpace | (ωu.1, fun s ↦ ωu.2 s.1) ∈ A₁ ∧ ωu.2 t ∈ A₂}) =
          stepUniformMeasure A₂ * otherStepsMeasure t (Prod.mk ω ⁻¹' A₁) := by
      intro ω
      have hset_eq : (Prod.mk ω ⁻¹'
          {ωu : Ω × UniformSeqSpace | (ωu.1, fun s ↦ ωu.2 s.1) ∈ A₁ ∧ ωu.2 t ∈ A₂}) =
          (splitUniformAt t) ⁻¹' (A₂ ×ˢ (Prod.mk ω ⁻¹' A₁)) := by
        ext u; simp [splitUniformAt, and_comm]
      have hm_slice : MeasurableSet (Prod.mk ω ⁻¹' A₁) :=
        measurable_prodMk_left hA₁
      rw [hset_eq, ← Measure.map_apply (splitUniformAt t).measurable (hA₂.prod hm_slice),
        (measurePreserving_splitUniformAt t).map_eq, Measure.prod_prod]
    simp_rw [hslice]
    rw [lintegral_const_mul (stepUniformMeasure A₂) (measurable_measure_prodMk_left hA₁),
      Measure.prod_apply hA₁, mul_comm]
  have hpre_A : e ⁻¹' (A₀ ×ˢ Set.univ) = A := by
    ext ⟨ω, u⟩
    simp [e, hA_eq, φ]
  have hΨ_int_e : Integrable (fun p : (Ω × OtherSpace) × StepUniformSpace ↦ Ψ p.1.1 p.2)
      ((μ.prod (otherStepsMeasure t)).prod stepUniformMeasure) := by
    rw [← hemp.integrable_comp_emb e.measurableEmbedding]
    exact hΨ_int
  have hinner_int : Integrable (fun p₁ : Ω × OtherSpace ↦
      ∫ v : StepUniformSpace, Ψ p₁.1 v ∂stepUniformMeasure) (μ.prod (otherStepsMeasure t)) :=
    hΨ_int_e.integral_prod_left
  have hmap_fst' :
      ((μ.prod (otherStepsMeasure t)).prod stepUniformMeasure).map
        (Prod.fst : (Ω × OtherSpace) × StepUniformSpace → Ω × OtherSpace) =
        μ.prod (otherStepsMeasure t) := by
    simp [Measure.map_fst_prod]
  have hrhs_int_e : Integrable (fun p : (Ω × OtherSpace) × StepUniformSpace ↦
      ∫ v : StepUniformSpace, Ψ p.1.1 v ∂stepUniformMeasure)
      ((μ.prod (otherStepsMeasure t)).prod stepUniformMeasure) :=
    (hmap_fst' ▸ hinner_int).comp_measurable
      (measurable_fst :
        Measurable (Prod.fst : (Ω × OtherSpace) × StepUniformSpace → Ω × OtherSpace))
  have hlhs : ∫ ωu in A, Ψ ωu.1 (ωu.2 t) ∂(μ.prod uniformSeqMeasure) =
      ∫ p₁ in A₀, (∫ v : StepUniformSpace, Ψ p₁.1 v ∂stepUniformMeasure)
        ∂(μ.prod (otherStepsMeasure t)) := by
    rw [← hpre_A]
    have hemb := hemp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : (Ω × OtherSpace) × StepUniformSpace ↦ Ψ p.1.1 p.2) (A₀ ×ˢ Set.univ)
    dsimp [e] at hemb ⊢
    rw [hemb, setIntegral_prod _ (hΨ_int_e.integrableOn)]
    refine setIntegral_congr_fun hA₀_ambient fun p₁ _ ↦ ?_
    simp [Measure.restrict_univ]
  have hrhs : ∫ ωu in A, (∫ v : StepUniformSpace, Ψ ωu.1 v ∂stepUniformMeasure)
        ∂(μ.prod uniformSeqMeasure) =
      ∫ p₁ in A₀, (∫ v : StepUniformSpace, Ψ p₁.1 v ∂stepUniformMeasure)
        ∂(μ.prod (otherStepsMeasure t)) := by
    rw [← hpre_A]
    have hemb := hemp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : (Ω × OtherSpace) × StepUniformSpace ↦
        ∫ v : StepUniformSpace, Ψ p.1.1 v ∂stepUniformMeasure) (A₀ ×ˢ Set.univ)
    dsimp [e] at hemb ⊢
    rw [hemb, setIntegral_prod _ (hrhs_int_e.integrableOn)]
    refine setIntegral_congr_fun hA₀_ambient fun p₁ _ ↦ ?_
    simp [Measure.restrict_univ]
  rw [hlhs, hrhs]

omit [StandardBorelSpace Ω] in
lemma setIntegral_augFiltration_fst_le
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℕ)
    {g₁ g₂ : Ω → ℝ} (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    (hce : μ[g₁ | (canonicalFiltration hx0 hw) t] ≤ᵐ[μ] μ[g₂ | (canonicalFiltration hx0 hw) t])
    {A : Set (Ω × UniformSeqSpace)} (hA : MeasurableSet[(augFiltration hx0 hw) t] A) :
    ∫ ωu in A, g₁ ωu.1 ∂(μ.prod uniformSeqMeasure) ≤
      ∫ ωu in A, g₂ ωu.1 ∂(μ.prod uniformSeqMeasure) := by
  let ℱ := canonicalFiltration hx0 hw
  have hA_prod : MeasurableSet[(ℱ t).prod inferInstance] A := by
    have hle : (augFiltration hx0 hw) t ≤ (ℱ t).prod inferInstance := by
      refine sup_le ?_ (iSup₂_le fun s _ ↦ ?_)
      · exact (@measurable_fst Ω UniformSeqSpace (ℱ t) inferInstance).comap_le
      · exact ((measurable_pi_apply s).comp (@measurable_snd _ _ (ℱ t) _)).comap_le
    exact hle A hA
  have hA_amb : MeasurableSet A :=
    MeasurableSpace.prod_mono (ℱ.le t) le_rfl A hA_prod
  have hmap_fst :
      (μ.prod uniformSeqMeasure).map (Prod.fst : Ω × UniformSeqSpace → Ω) = μ := by
    simp [Measure.map_fst_prod]
  have h1_int :
      Integrable (fun ωu : Ω × UniformSeqSpace ↦ g₁ ωu.1) (μ.prod uniformSeqMeasure) :=
    (hmap_fst ▸ hg₁).comp_measurable
      (measurable_fst : Measurable (Prod.fst : Ω × UniformSeqSpace → Ω))
  have h2_int :
      Integrable (fun ωu : Ω × UniformSeqSpace ↦ g₂ ωu.1) (μ.prod uniformSeqMeasure) :=
    (hmap_fst ▸ hg₂).comp_measurable
      (measurable_fst : Measurable (Prod.fst : Ω × UniformSeqSpace → Ω))
  rw [← integral_indicator hA_amb, ← integral_indicator hA_amb,
    integral_prod_symm _ (h1_int.indicator hA_amb),
    integral_prod_symm _ (h2_int.indicator hA_amb)]
  refine integral_mono
    (h1_int.indicator hA_amb).integral_prod_right
    (h2_int.indicator hA_amb).integral_prod_right fun u ↦ ?_
  have hslice : MeasurableSet[ℱ t] ((fun ω : Ω ↦ (ω, u)) ⁻¹' A) :=
    @measurable_prodMk_right _ _ (ℱ t) _ u A hA_prod
  have hslice_amb : MeasurableSet ((fun ω : Ω ↦ (ω, u)) ⁻¹' A) := ℱ.le t _ hslice
  have hind1 : (fun ω ↦ A.indicator (fun ωu : Ω × UniformSeqSpace ↦ g₁ ωu.1) (ω, u)) =
      ((fun ω : Ω ↦ (ω, u)) ⁻¹' A).indicator g₁ := by
    ext ω; rfl
  have hind2 : (fun ω ↦ A.indicator (fun ωu : Ω × UniformSeqSpace ↦ g₂ ωu.1) (ω, u)) =
      ((fun ω : Ω ↦ (ω, u)) ⁻¹' A).indicator g₂ := by
    ext ω; rfl
  rw [hind1, hind2, integral_indicator hslice_amb, integral_indicator hslice_amb,
    ← setIntegral_condExp (ℱ.le t) hg₁ hslice, ← setIntegral_condExp (ℱ.le t) hg₂ hslice]
  exact setIntegral_mono_ae integrable_condExp.integrableOn integrable_condExp.integrableOn hce

omit [StandardBorelSpace Ω] in
lemma setIntegral_augFiltration_fst_eq
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℕ)
    {g₁ g₂ : Ω → ℝ} (hg₁ : Integrable g₁ μ) (hg₂ : Integrable g₂ μ)
    (hce : μ[g₁ | (canonicalFiltration hx0 hw) t] =ᵐ[μ] μ[g₂ | (canonicalFiltration hx0 hw) t])
    {A : Set (Ω × UniformSeqSpace)} (hA : MeasurableSet[(augFiltration hx0 hw) t] A) :
    ∫ ωu in A, g₁ ωu.1 ∂(μ.prod uniformSeqMeasure) =
      ∫ ωu in A, g₂ ωu.1 ∂(μ.prod uniformSeqMeasure) :=
  le_antisymm
    (setIntegral_augFiltration_fst_le hx0 hw μ t hg₁ hg₂ hce.le hA)
    (setIntegral_augFiltration_fst_le hx0 hw μ t hg₂ hg₁ hce.symm.le hA)

lemma ae_le_of_forall_setIntegral_le_prob {α : Type*} (m₀ : MeasurableSpace α)
    {m : MeasurableSpace α} (hm : m ≤ m₀) {ν : @Measure α m₀}
    {f g : α → ℝ} (hf_m : Measurable[m] f) (hg_m : Measurable[m] g)
    (hf_int : Integrable f ν) (hg_int : Integrable g ν)
    (hle : ∀ s, MeasurableSet[m] s → ∫ x in s, f x ∂ν ≤ ∫ x in s, g x ∂ν) :
    f ≤ᵐ[ν] g := by
  let S : Set α := {x | g x < f x}
  have hS_m : @MeasurableSet α m S := by
    have hpre : S = (fun x ↦ f x - g x) ⁻¹' Set.Ioi 0 := by
      ext x; simp [S]
    rw [hpre]
    exact (hf_m.sub hg_m) measurableSet_Ioi
  have hS_amb : @MeasurableSet α m₀ S := hm S hS_m
  have hdiff_int : Integrable (fun x ↦ f x - g x) ν := hf_int.sub hg_int
  have hnonneg : 0 ≤ᵐ[ν.restrict S] (fun x ↦ f x - g x) := by
    change ∀ᵐ x ∂(ν.restrict S), 0 ≤ f x - g x
    rw [ae_restrict_iff' hS_amb]
    filter_upwards with x hx
    simp only [S, Set.mem_ofPred_eq] at hx
    linarith
  have hint_le : ∫ x in S, (f x - g x) ∂ν ≤ 0 := by
    rw [integral_sub hf_int.integrableOn hg_int.integrableOn]
    linarith [hle S hS_m]
  have hint_zero : ∫ x in S, (f x - g x) ∂ν = 0 :=
    le_antisymm hint_le (integral_nonneg_of_ae hnonneg)
  have hae_zero : (fun x ↦ f x - g x) =ᵐ[ν.restrict S] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hdiff_int.integrableOn).mp hint_zero
  change ∀ᵐ x ∂(ν.restrict S), f x - g x = 0 at hae_zero
  rw [ae_restrict_iff' hS_amb] at hae_zero
  filter_upwards [hae_zero] with x hx
  by_cases hxS : x ∈ S
  · linarith [hx hxS]
  · simp only [S, Set.mem_ofPred_eq, not_lt] at hxS
    exact hxS

lemma condExpKernel_integral_le_of_augFiltration
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (p : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] (ε : ℝ) (t : ℕ)
    {f₁ f₂ : Ω × UniformSeqSpace → ℝ}
    (hf₁_m : Measurable f₁) (hf₂_m : Measurable f₂)
    (hf₁ : Integrable f₁ (μ.prod uniformSeqMeasure))
    (hf₂ : Integrable f₂ (μ.prod uniformSeqMeasure))
    (hle : ∀ A, MeasurableSet[(augFiltration hx0 hw) t] A →
      ∫ ωu in A, f₁ ωu ∂(μ.prod uniformSeqMeasure) ≤
        ∫ ωu in A, f₂ ωu ∂(μ.prod uniformSeqMeasure)) :
    ∀ᵐ ω₀ ∂((μ.prod uniformSeqMeasure).trim
        ((canonicalFiltration (hx0.comp measurable_fst)
          (symmAttackVec_measurable hx0 hw p μ ε)).le t)),
      ∫ ωu, f₁ ωu ∂(condExpKernel (μ.prod uniformSeqMeasure)
        ((canonicalFiltration (hx0.comp measurable_fst)
          (symmAttackVec_measurable hx0 hw p μ ε)) t) ω₀) ≤
      ∫ ωu, f₂ ωu ∂(condExpKernel (μ.prod uniformSeqMeasure)
        ((canonicalFiltration (hx0.comp measurable_fst)
          (symmAttackVec_measurable hx0 hw p μ ε)) t) ω₀) := by
  let μ' := μ.prod uniformSeqMeasure
  let 𝒢 := augFiltration hx0 hw
  let ℱ' := canonicalFiltration (hx0.comp measurable_fst)
    (symmAttackVec_measurable hx0 hw p μ ε)
  have hce_G : μ'[f₁ | 𝒢 t] ≤ᵐ[μ'] μ'[f₂ | 𝒢 t] := by
    refine ae_le_of_forall_setIntegral_le_prob inferInstance (𝒢.le t)
      (stronglyMeasurable_condExp (m := 𝒢 t) (μ := μ') (f := f₁)).measurable
      (stronglyMeasurable_condExp (m := 𝒢 t) (μ := μ') (f := f₂)).measurable
      integrable_condExp integrable_condExp fun s hs ↦ ?_
    rw [setIntegral_condExp (𝒢.le t) hf₁ hs, setIntegral_condExp (𝒢.le t) hf₂ hs]
    exact hle s hs
  have hF_le_G : ℱ' t ≤ 𝒢 t := canonicalFiltration_le_augFiltration hx0 hw p μ ε t
  have htower₁ : μ'[f₁ | ℱ' t] =ᵐ[μ'] μ'[μ'[f₁ | 𝒢 t] | ℱ' t] :=
    (condExp_condExp_of_le hF_le_G (𝒢.le t)).symm
  have htower₂ : μ'[f₂ | ℱ' t] =ᵐ[μ'] μ'[μ'[f₂ | 𝒢 t] | ℱ' t] :=
    (condExp_condExp_of_le hF_le_G (𝒢.le t)).symm
  have hce_F : μ'[f₁ | ℱ' t] ≤ᵐ[μ'] μ'[f₂ | ℱ' t] :=
    htower₁.le.trans
      ((condExp_mono integrable_condExp integrable_condExp hce_G).trans htower₂.symm.le)
  have hk₁ := condExp_ae_eq_integral_condExpKernel (ℱ'.le t) hf₁
  have hk₂ := condExp_ae_eq_integral_condExpKernel (ℱ'.le t) hf₂
  have hae_μ' :
      (fun ω₀ ↦ ∫ ωu, f₁ ωu ∂(condExpKernel μ' (ℱ' t) ω₀)) ≤ᵐ[μ']
        (fun ω₀ ↦ ∫ ωu, f₂ ωu ∂(condExpKernel μ' (ℱ' t) ω₀)) := by
    filter_upwards [hce_F, hk₁, hk₂] with ω₀ h1 h2 h3
    linarith
  have hg₁_m :
      Measurable[ℱ' t] (fun ω₀ ↦ ∫ ωu, f₁ ωu ∂(condExpKernel μ' (ℱ' t) ω₀)) :=
    (hf₁_m.stronglyMeasurable.integral_condExpKernel (μ := μ') (m := ℱ' t)).measurable
  have hg₂_m :
      Measurable[ℱ' t] (fun ω₀ ↦ ∫ ωu, f₂ ωu ∂(condExpKernel μ' (ℱ' t) ω₀)) :=
    (hf₂_m.stronglyMeasurable.integral_condExpKernel (μ := μ') (m := ℱ' t)).measurable
  let Bad : Set (Ω × UniformSeqSpace) :=
    {ω₀ | ¬ (∫ ωu, f₁ ωu ∂(condExpKernel μ' (ℱ' t) ω₀) ≤
      ∫ ωu, f₂ ωu ∂(condExpKernel μ' (ℱ' t) ω₀))}
  have hBad_m : @MeasurableSet (Ω × UniformSeqSpace) (ℱ' t) Bad := by
    have hpre : Bad = (fun ω₀ ↦ (∫ ωu, f₂ ωu ∂(condExpKernel μ' (ℱ' t) ω₀)) -
        (∫ ωu, f₁ ωu ∂(condExpKernel μ' (ℱ' t) ω₀))) ⁻¹' Set.Iio 0 := by
      ext ω₀; simp [Bad]
    rw [hpre]
    exact (hg₂_m.sub hg₁_m) measurableSet_Iio
  change ∀ᵐ ω₀ ∂(μ'.trim (ℱ'.le t)),
    ∫ ωu, f₁ ωu ∂(condExpKernel μ' (ℱ' t) ω₀) ≤ ∫ ωu, f₂ ωu ∂(condExpKernel μ' (ℱ' t) ω₀)
  rw [ae_iff, trim_measurableSet_eq (ℱ'.le t) hBad_m, ← ae_iff]
  exact hae_μ'

lemma condExp_indicator_ae_eq_real
    {x0 : Ω → EuclideanSpace ℝ (Fin d)} (hx0 : Measurable x0)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hw : ∀ t, Measurable (w t))
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t : ℕ)
    {E : Set Ω} (hE : MeasurableSet E) :
    μ[E.indicator (fun _ ↦ (1 : ℝ)) | (canonicalFiltration hx0 hw) t] =ᵐ[μ]
      fun ω₀ ↦ (condExpKernel μ ((canonicalFiltration hx0 hw) t) ω₀).real E := by
  let ℱ := canonicalFiltration hx0 hw
  have hk := condExp_ae_eq_integral_condExpKernel (ℱ.le t)
    (((integrable_const (1 : ℝ) : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ).indicator hE))
  filter_upwards [hk] with ω₀ hω₀
  rw [hω₀, integral_indicator hE, setIntegral_const, Measure.real, smul_eq_mul, mul_one]

end SymmetrizingCoupling

end Papers.arxiv_2410_03218
