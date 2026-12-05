module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cecilia De Vita, Julián Fernández Bonder,
   Pablo Groisman, "The energy landscape of the Kuramoto model in random geometric graphs in a
   circle", arXiv:2402.06744, https://arxiv.org/abs/2402.06744, DOI:
   https://doi.org/10.1137/24m1642111. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2402_06744.ContinuumLimit

import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Sampled Energy Variance and Poissonized Neighbor-Sum Covariance Bounds

Finite-`n` variance bounds for `sampleKuramotoEnergy`, moments of the Poissonized single-vertex
neighbor sums `poissonVertexSum`, and the uniform `O(ε_n)` off-diagonal covariance decay bound for
De Vita, Fernández Bonder, and Groisman, *The energy landscape of the Kuramoto model in random
geometric graphs in a circle* (`arXiv:2402.06744`), under standard Lean axioms.

## Main declarations

- `variance_sum_range_le`, `sampleKuramotoEnergy_eq_offDiag_sum`, `memLp_sampleKuramotoEnergy`,
  `variance_sampleKuramotoEnergy_le`.
- `measurable_poissonVertexSum`, `memLp_poissonVertexSum`, `integrable_poissonVertexSum`,
  `integral_poissonVertexSum`, `tendsto_integral_poissonVertexSum`,
  `integral_sq_poissonVertexSum_le`, `eventually_integral_sq_poissonVertexSum_le`.
- `abs_covariance_poissonVertexSum_le`, `eventually_abs_covariance_poissonVertexSum_le`.

## Source correspondence

- `main_arxiv.tex`, lines 464–529.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_06744

open Filter MeasureTheory ProbabilityTheory Set Finset ODE
open scoped ENNReal NNReal Topology ProbabilityTheory

local notation "Circle2Pi" => AddCircle (2 * Real.pi)

/-! ### 1. Multi-point Haar expectations and single-vertex star moments -/

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ} (hf : MeasurePreserving f μ ν)
    (hg : Measurable g) : ∫ a, g (f a) ∂μ = ∫ b, g b ∂ν :=
  (integral_map hf.measurable.aemeasurable
    (by rw [hf.map_eq]; exact hg.aestronglyMeasurable)).symm.trans (by rw [hf.map_eq])

private lemma integrable_of_measurable_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (h0 : ∀ ω, 0 ≤ f ω)
    (hC : ∀ ω, f ω ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (h0 ω)]; exact hC ω)

private lemma measurePreserving_eval_pair_infiniteCircleMeasure {a b : ℕ} (hab : a ≠ b) :
    MeasurePreserving (fun x : ℕ → Circle2Pi ↦ (x a, x b)) infiniteCircleMeasure
      ((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle) := by
  refine ⟨(measurable_pi_apply a).prodMk (measurable_pi_apply b), ?_⟩
  rw [infiniteCircleMeasure_def]; exact Measure.infinitePi_map_eval_prod hab

private lemma measurePreserving_eval_triple_infiniteCircleMeasure {a b c : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    MeasurePreserving (fun x : ℕ → Circle2Pi ↦ (x a, x b, x c)) infiniteCircleMeasure
      ((AddCircle.haarAddCircle : Measure Circle2Pi).prod
        ((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle)) := by
  let μ : Measure Circle2Pi := AddCircle.haarAddCircle
  let M := max a (max b c) + 1
  let emb : Fin 3 ↪ Fin M := ⟨![⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff]⟩
  have h1 : MeasurePreserving
      (TauCeti.finThreeArrow ∘ fun ω : Fin M → Circle2Pi ↦ fun i ↦ ω (emb i))
      (circleSampleMeasure M) (μ.prod (μ.prod μ)) := by
    rw [circleSampleMeasure_def, uniformSampleMeasure_def]
    exact (TauCeti.measurePreserving_finThreeArrow μ).comp
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin M ↦ μ) emb)
  exact (h1.congr (by fun_prop) (ae_of_all _ fun _ ↦ TauCeti.finThreeArrow_apply _)).comp
    (measurePreserving_prefix_infiniteCircleMeasure M)

private lemma measurePreserving_eval_quad_infiniteCircleMeasure {a b c d : ℕ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    MeasurePreserving (fun x : ℕ → Circle2Pi ↦ ((x a, x b), (x c, x d))) infiniteCircleMeasure
      (((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle).prod
        ((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle)) := by
  let μ : Measure Circle2Pi := AddCircle.haarAddCircle
  let M := max (max a b) (max c d) + 1
  let emb : Fin 4 ↪ Fin M := ⟨![⟨a, by omega⟩, ⟨c, by omega⟩, ⟨b, by omega⟩, ⟨d, by omega⟩],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [Fin.ext_iff, Ne.symm]⟩
  have h1 : MeasurePreserving
      (TauCeti.finFourArrowPairPair ∘ fun ω : Fin M → Circle2Pi ↦ fun i ↦ ω (emb i))
      (circleSampleMeasure M) ((μ.prod μ).prod (μ.prod μ)) := by
    rw [circleSampleMeasure_def, uniformSampleMeasure_def]
    exact (TauCeti.measurePreserving_finFourArrowPairPair μ).comp
      (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin M ↦ μ) emb)
  exact (h1.congr (by fun_prop) (ae_of_all _ fun _ ↦ TauCeti.finFourArrowPairPair_apply _)).comp
    (measurePreserving_prefix_infiniteCircleMeasure M)

private lemma integrable_edgeTerm_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (r : ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) {f₁ g₁ f₂ g₂ : Ω → Circle2Pi}
    (hf₁ : Measurable f₁) (hg₁ : Measurable g₁) (hf₂ : Measurable f₂) (hg₂ : Measurable g₂) :
    Integrable (fun ω ↦ edgeTerm r u (f₁ ω) (g₁ ω) * edgeTerm r u (f₂ ω) (g₂ ω)) μ :=
  integrable_of_measurable_le
    ((measurable_edgeTerm_comp r hu hf₁ hg₁).mul (measurable_edgeTerm_comp r hu hf₂ hg₂)) 4
    (fun _ ↦ mul_nonneg (edgeTerm_nonneg _ _ _ _) (edgeTerm_nonneg _ _ _ _)) fun ω ↦ by
      nlinarith [edgeTerm_nonneg r u (f₁ ω) (g₁ ω), edgeTerm_nonneg r u (f₂ ω) (g₂ ω),
        edgeTerm_le_two r u (f₁ ω) (g₁ ω), edgeTerm_le_two r u (f₂ ω) (g₂ ω)]

private lemma integral_wedge_infiniteCircleMeasure_le {r : ℝ} (hr : r ∈ Set.Ioc 0 Real.pi)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0))
    {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∫ x, edgeTerm r u (x a) (x b) * edgeTerm r u (x a) (x c) ∂infiniteCircleMeasure ≤
      derivSqSup u ^ 2 * r ^ 6 / (4 * Real.pi ^ 2) := by
  let μ : Measure Circle2Pi := AddCircle.haarAddCircle
  have hm := measurable_edgeTerm_comp r hu.continuousOn measurable_fst measurable_snd
  have hm3 : Measurable (fun t : Circle2Pi × Circle2Pi × Circle2Pi ↦
      edgeTerm r u t.1 t.2.1 * edgeTerm r u t.1 t.2.2) :=
    (hm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hint : Integrable (fun t : Circle2Pi × Circle2Pi × Circle2Pi ↦
      edgeTerm r u t.1 t.2.1 * edgeTerm r u t.1 t.2.2) (μ.prod (μ.prod μ)) :=
    integrable_edgeTerm_mul r hu.continuousOn measurable_fst
      (measurable_fst.comp measurable_snd) measurable_fst (measurable_snd.comp measurable_snd)
  rw [integral_comp_measurePreserving (measurePreserving_eval_triple_infiniteCircleMeasure hab hac
    hbc) hm3, integral_prod _ hint]
  refine (integral_mono hint.integral_prod_left (integrable_const _) fun x ↦ ?_).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])
  dsimp only
  rw [integral_prod_mul (μ := μ) (ν := μ) (fun y ↦ edgeTerm r u x y) (fun z ↦ edgeTerm r u x z)]
  exact (mul_self_le_mul_self (integral_nonneg fun y ↦ edgeTerm_nonneg r u x y)
    (integral_edgeTerm_right_le hr hu hper x)).trans_eq (by ring)

private def starVertexG (n : ℕ) (r : ℝ) (u : ℝ → ℝ) (c : ℕ) (S : ℕ → Finset ℕ)
    (q : ℕ × (ℕ → Circle2Pi)) : ℝ :=
  (Real.pi / ((n : ℝ) * r ^ 3)) * ∑ m ∈ S q.1, edgeTerm r u (q.2 c) (q.2 m)

private abbrev activeVertexG (n : ℕ) (r : ℝ) (u : ℝ → ℝ) (i : ℕ) :=
  starVertexG n r u i fun k ↦ (Finset.range k).erase i

private abbrev fallbackVertexG (n : ℕ) (r : ℝ) (u : ℝ → ℝ) :=
  starVertexG n r u 0 fun k ↦ (Finset.range k).image (· + 1)

private lemma poissonVertexSum_eq_ite_active_fallback (n : ℕ) (r : ℝ) (u : ℝ → ℝ) (i : ℕ)
    (p : PoissonCircleSpace) :
    poissonVertexSum n r u i p =
      if i < p.1.1 then activeVertexG n r u i p.1 else fallbackVertexG n r u (p.2 i) := by
  rw [poissonVertexSum_def]; dsimp only [activeVertexG, fallbackVertexG, starVertexG]
  simp_rw [← edgeTerm_def]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ add_left_injective 1 h)]

private lemma measurable_starVertexG (n : ℕ) (r : ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) (c : ℕ) (S : ℕ → Finset ℕ) :
    Measurable (starVertexG n r u c S) :=
  measurable_from_prod_countable_right fun k ↦ measurable_const.mul
    (Finset.measurable_sum (S k) fun m _ ↦
      measurable_edgeTerm_comp r hu (measurable_pi_apply c) (measurable_pi_apply m))

private lemma integral_starVertexG_slice (n : ℕ) (r : ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) {c : ℕ} {S : ℕ → Finset ℕ}
    (hc : ∀ k, c ∉ S k) (k : ℕ) :
    ∫ x, starVertexG n r u c S (k, x) ∂infiniteCircleMeasure =
      (Real.pi / ((n : ℝ) * r ^ 3)) * (#(S k) : ℝ) *
        ∫ q : Circle2Pi × Circle2Pi, edgeTerm r u q.1 q.2
          ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle) := by
  dsimp only [starVertexG]
  have hm_int : ∀ m ∈ S k,
      Integrable (fun x : ℕ → Circle2Pi ↦ edgeTerm r u (x c) (x m)) infiniteCircleMeasure :=
    fun m _ ↦ integrable_of_measurable_le
      (measurable_edgeTerm_comp r hu (measurable_pi_apply c) (measurable_pi_apply m)) 2
      (fun x ↦ edgeTerm_nonneg r u (x c) (x m)) (fun x ↦ edgeTerm_le_two r u (x c) (x m))
  rw [integral_const_mul, integral_finsetSum (S k) hm_int, Finset.sum_congr rfl fun m hm ↦
    integral_comp_measurePreserving
      (measurePreserving_eval_pair_infiniteCircleMeasure fun h : c = m ↦ hc k (h ▸ hm))
      (measurable_edgeTerm_comp r hu measurable_fst measurable_snd),
    Finset.sum_const, nsmul_eq_mul, mul_assoc]

private lemma integral_sq_star_edgeTerm_le {r : ℝ} (hr : r ∈ Set.Ioc 0 Real.pi) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) {c : ℕ} {S : Finset ℕ} (hc : c ∉ S) :
    ∫ x : ℕ → Circle2Pi, (∑ m ∈ S, edgeTerm r u (x c) (x m)) ^ 2 ∂infiniteCircleMeasure ≤
      (#S : ℝ) * (derivSqSup u ^ 2 * r ^ 5 / (4 * Real.pi)) +
        ((#S : ℝ) ^ 2 - (#S : ℝ)) * (derivSqSup u ^ 2 * r ^ 6 / (4 * Real.pi ^ 2)) := by
  let B₂ : ℝ := derivSqSup u ^ 2 * r ^ 5 / (4 * Real.pi)
  let B₃ : ℝ := derivSqSup u ^ 2 * r ^ 6 / (4 * Real.pi ^ 2)
  have hm_et := measurable_edgeTerm_comp r hu.continuousOn measurable_fst measurable_snd
  have hEE_int : ∀ m m' : ℕ, Integrable
      (fun x : ℕ → Circle2Pi ↦ edgeTerm r u (x c) (x m) * edgeTerm r u (x c) (x m'))
      infiniteCircleMeasure := fun m m' ↦
    integrable_edgeTerm_mul r hu.continuousOn (measurable_pi_apply c) (measurable_pi_apply m)
      (measurable_pi_apply c) (measurable_pi_apply m')
  have hexp : (fun x : ℕ → Circle2Pi ↦ (∑ m ∈ S, edgeTerm r u (x c) (x m)) ^ 2) =
      fun x ↦ ∑ m ∈ S, ∑ m' ∈ S, edgeTerm r u (x c) (x m) * edgeTerm r u (x c) (x m') := by
    ext x; rw [sq, Finset.sum_mul_sum]
  rw [hexp, integral_finsetSum S fun m _ ↦ integrable_finsetSum S fun m' _ ↦ hEE_int m m']
  have hrow : ∀ m ∈ S, (∫ x, (∑ m' ∈ S, edgeTerm r u (x c) (x m) * edgeTerm r u (x c) (x m'))
      ∂infiniteCircleMeasure) ≤ B₂ + ((#S - 1 : ℕ) : ℝ) * B₃ := fun m hm ↦ by
    rw [integral_finsetSum S fun m' _ ↦ hEE_int m m', ← Finset.sum_erase_add S _ hm]
    have hdiag : ∫ x, edgeTerm r u (x c) (x m) * edgeTerm r u (x c) (x m) ∂infiniteCircleMeasure ≤
        B₂ := by
      simp_rw [← sq]
      have heval := integral_comp_measurePreserving
        (measurePreserving_eval_pair_infiniteCircleMeasure fun h : c = m ↦ hc (h ▸ hm))
        (hm_et.pow_const 2)
      dsimp only at heval; exact heval ▸ integral_sq_edgeTerm_prod_le hr hu hper
    have hoff : ∑ m' ∈ S.erase m,
        ∫ x, edgeTerm r u (x c) (x m) * edgeTerm r u (x c) (x m') ∂infiniteCircleMeasure ≤
        ((#S - 1 : ℕ) : ℝ) * B₃ :=
      (Finset.sum_le_sum fun m' hm' ↦ integral_wedge_infiniteCircleMeasure_le hr hu hper
        (fun h : c = m ↦ hc (h ▸ hm)) (fun h : c = m' ↦ hc (h ▸ Finset.mem_of_mem_erase hm'))
        (Finset.ne_of_mem_erase hm').symm).trans_eq
        (by rw [Finset.sum_const, Finset.card_erase_of_mem hm, nsmul_eq_mul])
    linarith
  refine (Finset.sum_le_sum hrow).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hnat_sub : (#S : ℝ) * ((#S - 1 : ℕ) : ℝ) = (#S : ℝ) ^ 2 - (#S : ℝ) := by
    rcases Nat.eq_zero_or_pos #S with h0 | hpos <;>
      [simp [h0]; (rw [Nat.cast_sub hpos]; simp; ring)]
  linear_combination B₃ * hnat_sub

private def poissonWeight (i n k : ℕ) : ℝ :=
  if i < k then ((k - 1 : ℕ) : ℝ) / (n : ℝ) else 1

private lemma alphaPair_sq_le {r : ℝ} (hr : r ∈ Set.Ioc 0 Real.pi) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) :
    ((Real.pi / r ^ 3) * ∫ q : Circle2Pi × Circle2Pi, edgeTerm r u q.1 q.2
      ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle)) ^ 2 ≤
      (1 / 4) * (derivSqSup u) ^ 2 := by
  have hr_pos : 0 < r := hr.1
  have hnn : 0 ≤ (Real.pi / r ^ 3) * ∫ q : Circle2Pi × Circle2Pi, edgeTerm r u q.1 q.2
      ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle) :=
    mul_nonneg (by positivity) (integral_nonneg fun q ↦ edgeTerm_nonneg r u q.1 q.2)
  have hle : (Real.pi / r ^ 3) * ∫ q : Circle2Pi × Circle2Pi, edgeTerm r u q.1 q.2
      ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle) ≤
      (1 / 2) * derivSqSup u := by
    calc _ ≤ (Real.pi / r ^ 3) * (derivSqSup u * r ^ 3 / (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left (integral_edgeTerm_prod_le hr hu hper) (by positivity)
      _ = (1 / 2) * derivSqSup u := by field_simp [hr_pos.ne', Real.pi_ne_zero]
  exact (pow_le_pow_left₀ hnn hle 2).trans_eq (by ring)

private lemma abs_integral_activeVertexG_mul_sub_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : r ∈ Set.Ioc 0 Real.pi) {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) {i j k : ℕ} (hij : i ≠ j)
    (hik : i < k) (hjk : j < k) :
    |(∫ x, activeVertexG n r u i (k, x) * activeVertexG n r u j (k, x) ∂infiniteCircleMeasure) -
      poissonWeight i n k * poissonWeight j n k *
        ((Real.pi / r ^ 3) * ∫ q : Circle2Pi × Circle2Pi, edgeTerm r u q.1 q.2
          ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle)) ^ 2| ≤
      (derivSqSup u) ^ 2 *
        (Real.pi / (4 * (n : ℝ) ^ 2 * r) + 3 * (k : ℝ) / (4 * (n : ℝ) ^ 2)) := by
  classical
  let μ : Measure Circle2Pi := AddCircle.haarAddCircle
  let I_pair : ℝ := ∫ q : Circle2Pi × Circle2Pi, edgeTerm r u q.1 q.2 ∂(μ.prod μ)
  let α : ℝ := (Real.pi / r ^ 3) * I_pair
  let pref : ℝ := Real.pi / ((n : ℝ) * r ^ 3)
  let B₂ : ℝ := derivSqSup u ^ 2 * r ^ 5 / (4 * Real.pi)
  let B₃ : ℝ := derivSqSup u ^ 2 * r ^ 6 / (4 * Real.pi ^ 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_pos : 0 < r := hr.1
  have hm_et := measurable_edgeTerm_comp r hu.continuousOn measurable_fst measurable_snd
  let R := ((Finset.range k).erase i).erase j
  let g : ℕ → ℕ → ℝ := fun a b ↦
    ∫ x, edgeTerm r u (x i) (x a) * edgeTerm r u (x j) (x b) ∂infiniteCircleMeasure
  have hg_int : ∀ a b, Integrable
      (fun x : ℕ → Circle2Pi ↦ edgeTerm r u (x i) (x a) * edgeTerm r u (x j) (x b))
      infiniteCircleMeasure := fun a b ↦
    integrable_edgeTerm_mul r hu.continuousOn (measurable_pi_apply i) (measurable_pi_apply a)
      (measurable_pi_apply j) (measurable_pi_apply b)
  have hj_Si : j ∈ (Finset.range k).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_range.mpr hjk⟩
  have hi_Sj : i ∈ (Finset.range k).erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_range.mpr hik⟩
  have hSi : (Finset.range k).erase i = insert j R := (Finset.insert_erase hj_Si).symm
  have hSj : (Finset.range k).erase j = insert i R := by
    rw [← Finset.insert_erase hi_Sj, Finset.erase_right_comm]
  have hj_not_R : j ∉ R := Finset.notMem_erase j _
  have hi_not_R : i ∉ R := fun h ↦ (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h)) rfl
  have hdisj_g : ∀ a ∈ R, ∀ b ∈ R.erase a, g a b = I_pair ^ 2 := fun a haR b hbRa ↦ by
    have hbR := Finset.mem_of_mem_erase hbRa
    have hmp := measurePreserving_eval_quad_infiniteCircleMeasure
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase haR)).symm hij
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hbR)).symm (Finset.ne_of_mem_erase haR)
      (Finset.ne_of_mem_erase hbRa).symm (Finset.ne_of_mem_erase hbR).symm
    have heval := integral_comp_measurePreserving hmp
      ((hm_et.comp measurable_fst).mul (hm_et.comp measurable_snd) :
        Measurable fun z : (Circle2Pi × Circle2Pi) × (Circle2Pi × Circle2Pi) ↦
          edgeTerm r u z.1.1 z.1.2 * edgeTerm r u z.2.1 z.2.2)
    dsimp only [Function.comp_def, Pi.mul_apply, g] at heval ⊢
    rw [heval, integral_prod_mul (μ := μ.prod μ) (ν := μ.prod μ)
      (fun q : Circle2Pi × Circle2Pi ↦ edgeTerm r u q.1 q.2)
      (fun q : Circle2Pi × Circle2Pi ↦ edgeTerm r u q.1 q.2), ← sq]
  set W : ℝ := g j i + (∑ b ∈ R, g j b) + ∑ a ∈ R, (g a i + g a a)
  have hprod_expand : ∫ x, activeVertexG n r u i (k, x) * activeVertexG n r u j (k, x)
      ∂infiniteCircleMeasure = pref ^ 2 * (W + (#R : ℝ) * ((#R - 1 : ℕ) : ℝ) * I_pair ^ 2) := by
    have hexp : (fun x ↦ activeVertexG n r u i (k, x) * activeVertexG n r u j (k, x)) =
        fun x ↦ pref ^ 2 * ∑ a ∈ (Finset.range k).erase i, ∑ b ∈ (Finset.range k).erase j,
          edgeTerm r u (x i) (x a) * edgeTerm r u (x j) (x b) := by
      ext x; dsimp only [activeVertexG, starVertexG, pref]
      rw [mul_mul_mul_comm, ← sq, Finset.sum_mul_sum]
    rw [hexp, integral_const_mul,
      integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hg_int a b]
    simp_rw [integral_finsetSum _ fun b _ ↦ hg_int _ b]
    congr 1
    rw [hSi, hSj, Finset.sum_insert hj_not_R, Finset.sum_insert hi_not_R]
    have hinner_R : ∀ a ∈ R, (∑ b ∈ insert i R, g a b) =
        (g a i + g a a) + ((#R - 1 : ℕ) : ℝ) * I_pair ^ 2 := fun a haR ↦ by
      rw [Finset.sum_insert hi_not_R, ← Finset.add_sum_erase R _ haR,
        Finset.sum_congr rfl (hdisj_g a haR), Finset.sum_const, Finset.card_erase_of_mem haR,
        nsmul_eq_mul, add_assoc]
    rw [Finset.sum_congr rfl hinner_R, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp only [W]; ring
  have hg_nn : ∀ a b, 0 ≤ g a b := fun a b ↦
    integral_nonneg fun _ ↦ mul_nonneg (edgeTerm_nonneg _ _ _ _) (edgeTerm_nonneg _ _ _ _)
  have hW_nn : 0 ≤ W := add_nonneg (add_nonneg (hg_nn j i) (Finset.sum_nonneg fun b _ ↦ hg_nn j b))
    (Finset.sum_nonneg fun a _ ↦ add_nonneg (hg_nn a i) (hg_nn a a))
  have hg_ji : g j i ≤ B₂ := by
    dsimp only [g]
    simp_rw [show ∀ x : ℕ → Circle2Pi, edgeTerm r u (x i) (x j) * edgeTerm r u (x j) (x i) =
      (edgeTerm r u (x i) (x j)) ^ 2 from fun x ↦ by rw [edgeTerm_symm r u (x j) (x i), ← sq]]
    have heval := integral_comp_measurePreserving
      (measurePreserving_eval_pair_infiniteCircleMeasure hij) (hm_et.pow_const 2)
    dsimp only at heval; exact heval ▸ integral_sq_edgeTerm_prod_le hr hu hper
  have hg_jb : ∀ b ∈ R, g j b ≤ B₃ := fun b hbR ↦ by
    dsimp only [g]
    simp_rw [show ∀ x : ℕ → Circle2Pi, edgeTerm r u (x i) (x j) * edgeTerm r u (x j) (x b) =
      edgeTerm r u (x j) (x i) * edgeTerm r u (x j) (x b) from
      fun x ↦ by rw [edgeTerm_symm r u (x i) (x j)]]
    exact integral_wedge_infiniteCircleMeasure_le hr hu hper hij.symm
      (Finset.ne_of_mem_erase hbR).symm
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hbR)).symm
  have hg_ai : ∀ a ∈ R, g a i ≤ B₃ := fun a haR ↦ by
    dsimp only [g]
    simp_rw [show ∀ x : ℕ → Circle2Pi, edgeTerm r u (x i) (x a) * edgeTerm r u (x j) (x i) =
      edgeTerm r u (x i) (x a) * edgeTerm r u (x i) (x j) from
      fun x ↦ by rw [edgeTerm_symm r u (x j) (x i)]]
    exact integral_wedge_infiniteCircleMeasure_le hr hu hper
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase haR)).symm hij (Finset.ne_of_mem_erase haR)
  have hg_aa : ∀ a ∈ R, g a a ≤ B₃ := fun a haR ↦ by
    dsimp only [g]
    simp_rw [show ∀ x : ℕ → Circle2Pi, edgeTerm r u (x i) (x a) * edgeTerm r u (x j) (x a) =
      edgeTerm r u (x a) (x i) * edgeTerm r u (x a) (x j) from
      fun x ↦ by rw [edgeTerm_symm r u (x i) (x a), edgeTerm_symm r u (x j) (x a)]]
    exact integral_wedge_infiniteCircleMeasure_le hr hu hper
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase haR)) (Finset.ne_of_mem_erase haR) hij
  have hcard_R_eq : #R = k - 2 := by
    rw [Finset.card_erase_of_mem hj_Si, Finset.card_erase_of_mem (Finset.mem_range.mpr hik),
      Finset.card_range]
    omega
  have hW_le : W ≤ B₂ + 3 * (k : ℝ) * B₃ := by
    have hcardR_le : (#R : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard_R_eq.trans_le (Nat.sub_le k 2)
    have hs1 : ∑ b ∈ R, g j b ≤ (#R : ℝ) * B₃ :=
      (Finset.sum_le_sum hg_jb).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hs2 : ∑ a ∈ R, (g a i + g a a) ≤ (#R : ℝ) * (2 * B₃) :=
      (Finset.sum_le_sum fun a ha ↦ add_le_add (hg_ai a ha) (hg_aa a ha)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
    have hB₃_nn : 0 ≤ B₃ := by positivity
    dsimp only [W]; nlinarith
  have hk2_ge : 2 ≤ k := by omega
  have hcnt_diff : (((k - 1 : ℕ) : ℝ) ^ 2 - (#R : ℝ) * ((#R - 1 : ℕ) : ℝ)) = 3 * (k : ℝ) - 5 := by
    rw [hcard_R_eq]
    rcases eq_or_lt_of_le hk2_ge with rfl | hk3
    · norm_num
    · rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hk2_ge,
        show k - 2 - 1 = k - 3 from rfl, Nat.cast_sub hk3]
      push_cast; ring
  set X : ℝ := pref ^ 2 * W
  set Y : ℝ := ((3 * (k : ℝ) - 5) / (n : ℝ) ^ 2) * α ^ 2
  set A : ℝ := (derivSqSup u) ^ 2 *
    (Real.pi / (4 * (n : ℝ) ^ 2 * r) + 3 * (k : ℝ) / (4 * (n : ℝ) ^ 2))
  have hlhs_eq : (∫ x, activeVertexG n r u i (k, x) * activeVertexG n r u j (k, x)
      ∂infiniteCircleMeasure) - poissonWeight i n k * poissonWeight j n k * α ^ 2 = X - Y := by
    have hw_prod : poissonWeight i n k * poissonWeight j n k * α ^ 2 =
        (((k - 1 : ℕ) : ℝ) ^ 2 / (n : ℝ) ^ 2) * α ^ 2 := by
      dsimp only [poissonWeight]; simp only [hik, hjk, ↓reduceIte]; ring
    have hpref_α : pref ^ 2 * ((#R : ℝ) * ((#R - 1 : ℕ) : ℝ) * I_pair ^ 2) =
        (((#R : ℝ) * ((#R - 1 : ℕ) : ℝ)) / (n : ℝ) ^ 2) * α ^ 2 := by
      dsimp only [pref, α]; rw [div_pow, mul_pow]; ring
    rw [hprod_expand, mul_add, hpref_α, hw_prod]; dsimp only [X, Y]; rw [← hcnt_diff]; ring
  have hX_nn : 0 ≤ X := mul_nonneg (sq_nonneg _) hW_nn
  have hY_nn : 0 ≤ Y := mul_nonneg (div_nonneg (by
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2_ge
    linarith) (sq_nonneg _)) (sq_nonneg _)
  have hX_le : X ≤ A := (mul_le_mul_of_nonneg_left hW_le (sq_nonneg _)).trans_eq
    (by dsimp only [pref, B₂, B₃, A]; field_simp [hn_pos.ne', hr_pos.ne', Real.pi_ne_zero])
  have hY_le : Y ≤ A := by
    have h1 : Y ≤ (3 * (k : ℝ) / (n : ℝ) ^ 2) * ((1 / 4) * (derivSqSup u) ^ 2) :=
      mul_le_mul (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
        (alphaPair_sq_le hr hu hper) (sq_nonneg _) (by positivity)
    have h2 : 0 ≤ (derivSqSup u) ^ 2 * (Real.pi / (4 * (n : ℝ) ^ 2 * r)) := by positivity
    dsimp only [A]
    linarith [show (3 * (k : ℝ) / (n : ℝ) ^ 2) * ((1 / 4) * (derivSqSup u) ^ 2) =
      (derivSqSup u) ^ 2 * (3 * (k : ℝ) / (4 * (n : ℝ) ^ 2)) by ring]
  change |(∫ x, activeVertexG n r u i (k, x) * activeVertexG n r u j (k, x)
      ∂infiniteCircleMeasure) - poissonWeight i n k * poissonWeight j n k * α ^ 2| ≤ A
  rw [hlhs_eq, abs_le]; exact ⟨by linarith, by linarith⟩

/-! ### 2. Sampled Kuramoto energy `MemLp` and finite-`n` variance bound -/

/-- Finite-range sum variance bound from second moments and off-diagonal covariances. -/
theorem variance_sum_range_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {n : ℕ} {D C : ℝ} (hC : 0 ≤ C)
    (hLp : ∀ i < n, MemLp (X i) 2 μ) (hdiag : ∀ i < n, ∫ ω, (X i ω) ^ 2 ∂μ ≤ D)
    (hoff : ∀ i < n, ∀ j < n, i ≠ j → cov[X i, X j; μ] ≤ C) :
    Var[∑ i ∈ Finset.range n, X i; μ] ≤ (n : ℝ) * D + (n : ℝ) ^ 2 * C := by
  rw [variance_sum' fun i hi ↦ hLp i (Finset.mem_range.mp hi)]
  have hrow : ∀ i ∈ Finset.range n, (∑ j ∈ Finset.range n, cov[X i, X j; μ]) ≤ D + (n : ℝ) * C :=
    fun i hi ↦ by
      have hin := Finset.mem_range.mp hi
      rw [← Finset.add_sum_erase (Finset.range n) _ hi, covariance_self (hLp i hin).aemeasurable]
      have hd := (variance_le_expectation_sq (hLp i hin).aestronglyMeasurable).trans (hdiag i hin)
      have ho : ∑ j ∈ (Finset.range n).erase i, cov[X i, X j; μ] ≤ (n : ℝ) * C := by
        refine ((Finset.sum_le_sum fun j hj ↦ hoff i hin _
          (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
          (Finset.ne_of_mem_erase hj).symm).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])).trans (mul_le_mul_of_nonneg_right ?_ hC)
        exact_mod_cast (Finset.card_le_card (Finset.erase_subset i _)).trans (by simp)
      exact add_le_add hd ho
  exact ((Finset.sum_le_sum hrow).trans_eq
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])).trans_eq (by ring)

/-- Off-diagonal Finset sum representation of `sampleKuramotoEnergy`. -/
theorem sampleKuramotoEnergy_eq_offDiag_sum (n : ℕ) (r : ℝ) (u : ℝ → ℝ)
    (ω : Fin n → Circle2Pi) :
    sampleKuramotoEnergy n r u ω =
      (kuramotoScale n r / 2) *
        ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, edgeTerm r u (ω p.1) (ω p.2) := by
  classical
  have hoff : (Finset.univ : Finset (Fin n)).offDiag =
      ((Finset.univ : Finset (Fin n)) ×ˢ Finset.univ).filter (fun p ↦ p.1 ≠ p.2) := by ext; simp
  rw [sampleKuramotoEnergy_def, kuramotoEnergy_def]; congr 1
  rw [hoff, Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    by_cases hij : i = j <;> simp [openGeometricGraph_adj, hij, edgeTerm_def, sampledPhaseVec_apply]

/-- `sampleKuramotoEnergy n r u` belongs to `L^2(circleSampleMeasure n)` for continuous `u`. -/
theorem memLp_sampleKuramotoEnergy (n : ℕ) (r : ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) :
    MemLp (sampleKuramotoEnergy n r u) 2 (circleSampleMeasure n) := by
  refine MemLp.of_bound (measurable_sampleKuramotoEnergy n r hu).aestronglyMeasurable
    (|kuramotoScale n r| * (n : ℝ) ^ 2) (ae_of_all _ fun ω ↦ ?_)
  rw [sampleKuramotoEnergy_eq_offDiag_sum, Real.norm_eq_abs, abs_mul, abs_div,
    abs_of_pos (two_pos : (0 : ℝ) < 2),
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ edgeTerm_nonneg r u _ _)]
  have hsum_le : ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, edgeTerm r u (ω p.1) (ω p.2) ≤
      2 * (n : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum fun _ _ ↦ edgeTerm_le_two r u _ _).trans ?_
    rw [Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : ((n * n - n : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast (show n * n - n ≤ n ^ 2 by rw [sq]; exact Nat.sub_le _ _)
    linarith
  nlinarith [abs_nonneg (kuramotoScale n r)]

/-- **Explicit finite-`n` variance bound on `sampleKuramotoEnergy`**
under `circleSampleMeasure n`. -/
theorem variance_sampleKuramotoEnergy_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : r ∈ Set.Ioc 0 Real.pi) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) :
    Var[sampleKuramotoEnergy n r u; circleSampleMeasure n] ≤
      derivSqSup u ^ 2 * (Real.pi / (8 * (n : ℝ) ^ 2 * r) + 1 / (4 * (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_pos : 0 < r := hr.1
  let V : ℕ → (ℕ → Circle2Pi) → ℝ := fun i x ↦ activeVertexG n r u i (n, x)
  have hV_Lp : ∀ i < n, MemLp (V i) 2 infiniteCircleMeasure := fun i _ ↦ by
    have hm : Measurable (V i) :=
      (measurable_starVertexG n r hu.continuousOn i _).comp (measurable_const.prodMk measurable_id)
    refine MemLp.of_bound hm.aestronglyMeasurable (2 * |Real.pi / ((n : ℝ) * r ^ 3)| * (n : ℝ))
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [V, activeVertexG, starVertexG]
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ edgeTerm_nonneg r u _ _)]
    have hs : ∑ m ∈ (Finset.range n).erase i, edgeTerm r u (x i) (x m) ≤ 2 * (n : ℝ) :=
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _) fun _ _ _ ↦
        edgeTerm_nonneg r u _ _).trans (Finset.sum_le_sum fun _ _ ↦
          edgeTerm_le_two r u _ _)).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)
    nlinarith [abs_nonneg (Real.pi / ((n : ℝ) * r ^ 3))]
  have hsample_eq : (fun x : ℕ → Circle2Pi ↦ sampleKuramotoEnergy n r u (fun i : Fin n ↦ x i.val)) =
      fun x ↦ (1 / (2 * (n : ℝ))) * (∑ i ∈ Finset.range n, V i) x := by
    ext x; rw [Finset.sum_apply, sampleKuramotoEnergy_def, kuramotoEnergy_def, kuramotoScale_def]
    dsimp only [V, activeVertexG, starVertexG]; rw [← Finset.mul_sum]
    rw [show Real.pi / ((n : ℝ) ^ 2 * r ^ 3) / 2 =
        (1 / (2 * (n : ℝ))) * (Real.pi / ((n : ℝ) * r ^ 3)) by field_simp [hn_pos.ne', hr_pos.ne'],
      mul_assoc, ← Fin.sum_univ_eq_sum_range]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
    let rowFn : ℕ → ℝ := fun m ↦ if i.val ≠ m ∧ dist (x i.val) (x m) < r then
      1 - Real.cos (u (angleRep (x m)) - u (angleRep (x i.val))) else 0
    have hrow_eq : (∑ j : Fin n, if (openGeometricGraph (fun k : Fin n ↦ x k.val) r).Adj i j then
        1 - Real.cos ((sampledPhaseVec u fun k : Fin n ↦ x k.val).ofLp j -
          (sampledPhaseVec u fun k : Fin n ↦ x k.val).ofLp i) else 0) =
        ∑ j : Fin n, rowFn j.val := Finset.sum_congr rfl fun j _ ↦ by
      simp [rowFn, openGeometricGraph_adj, Fin.ext_iff, sampledPhaseVec_apply]
    rw [hrow_eq, Fin.sum_univ_eq_sum_range rowFn,
      ← Finset.sum_erase_add (Finset.range n) _ (Finset.mem_range.mpr i.isLt),
      show rowFn i.val = 0 by simp [rowFn], add_zero]
    exact Finset.sum_congr rfl fun m hm ↦ by
      simp [rowFn, (Finset.ne_of_mem_erase hm).symm, edgeTerm_def]
  have hmp := measurePreserving_prefix_infiniteCircleMeasure n
  have hm_sk := measurable_sampleKuramotoEnergy n r hu.continuousOn
  have hvar_pull : Var[sampleKuramotoEnergy n r u; circleSampleMeasure n] =
      Var[fun x : ℕ → Circle2Pi ↦ (1 / (2 * (n : ℝ))) * (∑ i ∈ Finset.range n, V i) x;
        infiniteCircleMeasure] := by
    have hLp_pull : MemLp (fun x : ℕ → Circle2Pi ↦
        sampleKuramotoEnergy n r u (fun i : Fin n ↦ x i.val)) 2 infiniteCircleMeasure :=
      (memLp_sampleKuramotoEnergy n r hu.continuousOn).comp_measurePreserving hmp
    rw [variance_eq_sub (memLp_sampleKuramotoEnergy n r hu.continuousOn), ← hsample_eq,
      variance_eq_sub hLp_pull]
    have h1 := integral_comp_measurePreserving hmp (hm_sk.pow_const 2)
    have h2 := integral_comp_measurePreserving hmp hm_sk
    dsimp only [Pi.pow_apply] at h1 ⊢; rw [h1, h2]
  rw [hvar_pull, variance_const_mul]
  refine (mul_le_mul_of_nonneg_left (variance_sum_range_le
    (D := derivSqSup u ^ 2 * (Real.pi / (4 * (n : ℝ) * r) + 1 / 4))
    (C := derivSqSup u ^ 2 * (Real.pi / (4 * (n : ℝ) ^ 2 * r) + 3 / (4 * (n : ℝ))))
    (by positivity) hV_Lp (fun i _ ↦ ?_) (fun i hin j hjn hij ↦ ?_)) (sq_nonneg _)).trans_eq
    (by field_simp [hn_pos.ne', hr_pos.ne']; ring)
  · have heq : (fun x : ℕ → Circle2Pi ↦ (V i x) ^ 2) = fun x ↦ (Real.pi / ((n : ℝ) * r ^ 3)) ^ 2 *
        (∑ m ∈ (Finset.range n).erase i, edgeTerm r u (x i) (x m)) ^ 2 := by
      ext x; dsimp only [V, activeVertexG, starVertexG]; ring
    rw [heq, integral_const_mul]
    let S := (Finset.range n).erase i
    have hS_le : (#S : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.erase_subset i _)).trans (by simp)
    have hS2_le : (#S : ℝ) ^ 2 - (#S : ℝ) ≤ (n : ℝ) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ (#S : ℝ) from Nat.cast_nonneg _,
        pow_le_pow_left₀ (Nat.cast_nonneg _) hS_le 2]
    exact (mul_le_mul_of_nonneg_left ((integral_sq_star_edgeTerm_le hr hu hper
      (Finset.notMem_erase i _)).trans (add_le_add
        (mul_le_mul_of_nonneg_right hS_le (by positivity))
        (mul_le_mul_of_nonneg_right hS2_le (by positivity)))) (sq_nonneg _)).trans_eq
      (by field_simp [hn_pos.ne', hr_pos.ne', Real.pi_ne_zero])
  · rw [covariance_eq_sub (hV_Lp i hin) (hV_Lp j hjn)]
    let I_pair := ∫ q : Circle2Pi × Circle2Pi, edgeTerm r u q.1 q.2
      ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle)
    have hslice : ∀ m < n, infiniteCircleMeasure[V m] = poissonWeight m n n *
        ((Real.pi / r ^ 3) * I_pair) := fun m hmn ↦ by
      dsimp only [V, activeVertexG, poissonWeight]; simp only [hmn, ↓reduceIte]
      rw [integral_starVertexG_slice n r hu.continuousOn (fun k ↦ Finset.notMem_erase m _) n,
        Finset.card_erase_of_mem (Finset.mem_range.mpr hmn), Finset.card_range]
      dsimp only [I_pair]; field_simp [hn_pos.ne', hr_pos.ne']
    rw [hslice i hin, hslice j hjn, show poissonWeight i n n * ((Real.pi / r ^ 3) * I_pair) *
        (poissonWeight j n n * ((Real.pi / r ^ 3) * I_pair)) =
        poissonWeight i n n * poissonWeight j n n * ((Real.pi / r ^ 3) * I_pair) ^ 2 by ring]
    exact (le_abs_self _).trans ((abs_integral_activeVertexG_mul_sub_le hn hr hu hper hij hin
      hjn).trans_eq (by field_simp [hn_pos.ne', hr_pos.ne']))

/-! ### 3. Single-vertex Poisson sum ($Z_i^n$) moments and uniform covariance decay -/

private lemma integrable_and_integral_quadratic_poissonMeasure (n : ℕ) (a b c : ℝ) :
    Integrable (fun k : ℕ ↦ a * (k : ℝ) ^ 2 + b * (k : ℝ) + c) (poissonMeasure (n : ℝ≥0)) ∧
      ∫ k : ℕ, (a * (k : ℝ) ^ 2 + b * (k : ℝ) + c) ∂poissonMeasure (n : ℝ≥0) =
        a * ((n : ℝ) ^ 2 + (n : ℝ)) + b * (n : ℝ) + c := by
  let ν := poissonMeasure (n : ℝ≥0)
  have hk2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν := by
    simpa [Real.rpow_two] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (n : ℝ≥0) (p := 2) (by norm_num)
  have hk1 : Integrable (fun k : ℕ ↦ (k : ℝ)) ν := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure (n : ℝ≥0) zero_le_one
  have hm2 : ∫ k : ℕ, (k : ℝ) ^ 2 ∂ν = (n : ℝ) ^ 2 + (n : ℝ) := by
    have h := TauCeti.Probability.integral_sq_map_cast_poissonMeasure (n : ℝ≥0)
    rwa [integral_map Measurable.of_discrete.aemeasurable (by fun_prop)] at h
  have h12 : Integrable (fun k : ℕ ↦ a * (k : ℝ) ^ 2 + b * (k : ℝ)) ν :=
    (hk2.const_mul a).add (hk1.const_mul b)
  refine ⟨h12.add (integrable_const c), ?_⟩
  have heq1 := integral_add h12 (integrable_const c)
  have heq2 := integral_add (hk2.const_mul a) (hk1.const_mul b)
  rw [integral_const_mul, integral_const_mul, hm2,
    TauCeti.Probability.integral_natCast_poissonMeasure (n : ℝ≥0), NNReal.coe_natCast] at heq2
  rw [heq2, integral_const, probReal_univ, one_smul] at heq1; exact heq1.trans (by ring)

private def singlePoissonCircleLaw (n : ℕ) : Measure (ℕ × (ℕ → Circle2Pi)) :=
  (poissonMeasure (n : ℝ≥0)).prod infiniteCircleMeasure

private instance instIsProbabilityMeasureSinglePoissonCircleLaw (n : ℕ) :
    IsProbabilityMeasure (singlePoissonCircleLaw n) := by
  dsimp only [singlePoissonCircleLaw]; infer_instance

private lemma measurePreserving_projSingle (n i : ℕ) :
    MeasurePreserving (fun p : PoissonCircleSpace ↦ (p.1, p.2 i))
      (poissonProcessMeasure n) ((singlePoissonCircleLaw n).prod (singlePoissonCircleLaw n)) := by
  rw [poissonProcessMeasure_def]
  exact (MeasurePreserving.id (singlePoissonCircleLaw n)).prod
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ singlePoissonCircleLaw n) i)

private lemma measurePreserving_projPair (n : ℕ) {i j : ℕ} (hij : i ≠ j) :
    MeasurePreserving (fun p : PoissonCircleSpace ↦ (p.1, (p.2 i, p.2 j)))
      (poissonProcessMeasure n)
      ((singlePoissonCircleLaw n).prod
        ((singlePoissonCircleLaw n).prod (singlePoissonCircleLaw n))) := by
  rw [poissonProcessMeasure_def]
  exact (MeasurePreserving.id (singlePoissonCircleLaw n)).prod
    ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), Measure.infinitePi_map_eval_prod hij⟩

private lemma memLp_starVertexG (n : ℕ) (r : ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) (c : ℕ) {S : ℕ → Finset ℕ}
    (hcard : ∀ k, #(S k) ≤ k) : MemLp (starVertexG n r u c S) 2 (singlePoissonCircleLaw n) := by
  let C := 2 * |Real.pi / ((n : ℝ) * r ^ 3)|
  have hm := measurable_starVertexG n r hu c S
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine ((integrable_and_integral_quadratic_poissonMeasure n (C ^ 2) 0 0).1.comp_fst
    infiniteCircleMeasure).mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  have hbd : |starVertexG n r u c S q| ≤ C * (q.1 : ℝ) := by
    dsimp only [starVertexG, C]
    rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ edgeTerm_nonneg r u _ _)]
    have hcard_R : (#(S q.1) : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hcard q.1
    have hs : ∑ m ∈ S q.1, edgeTerm r u (q.2 c) (q.2 m) ≤ 2 * (q.1 : ℝ) :=
      (Finset.sum_le_sum fun _ _ ↦ edgeTerm_le_two r u _ _).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]; linarith)
    nlinarith [abs_nonneg (Real.pi / ((n : ℝ) * r ^ 3))]
  exact (pow_le_pow_left₀ (abs_nonneg _) hbd 2).trans_eq (by ring)

private lemma card_erase_range_le (i k : ℕ) : #((Finset.range k).erase i) ≤ k :=
  (Finset.card_le_card (Finset.erase_subset i _)).trans (by simp)

private lemma card_image_succ_range (k : ℕ) : #((Finset.range k).image (· + 1)) = k := by
  rw [Finset.card_image_of_injective _ (add_left_injective 1), Finset.card_range]

/-- Measurability of `poissonVertexSum n r u i` when `u` is continuous on `[0, 2 * π]`. -/
theorem measurable_poissonVertexSum (n : ℕ) (r : ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) (i : ℕ) :
    Measurable (poissonVertexSum n r u i) := by
  rw [funext (poissonVertexSum_eq_ite_active_fallback n r u i)]
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst))
    ((measurable_starVertexG n r hu i _).comp measurable_fst)
    ((measurable_starVertexG n r hu 0 _).comp ((measurable_pi_apply i).comp measurable_snd))

/-- `poissonVertexSum n r u i` belongs to `L^2(poissonProcessMeasure n)` for continuous `u`. -/
theorem memLp_poissonVertexSum (n : ℕ) (r : ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) (i : ℕ) :
    MemLp (poissonVertexSum n r u i) 2 (poissonProcessMeasure n) := by
  have hm := measurable_poissonVertexSum n r hu i
  have hact := (memLp_starVertexG n r hu i (card_erase_range_le i)).comp_measurePreserving
    (measurePreserving_fst.comp (measurePreserving_projSingle n i))
  have hfb := (memLp_starVertexG n r hu 0
    (fun k ↦ (card_image_succ_range k).le)).comp_measurePreserving
    (measurePreserving_snd.comp (measurePreserving_projSingle n i))
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine (hact.integrable_sq.add hfb.integrable_sq).mono' (hm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), poissonVertexSum_eq_ite_active_fallback]
  split_ifs <;> [exact le_add_of_nonneg_right (sq_nonneg _);
    exact le_add_of_nonneg_left (sq_nonneg _)]

/-- `poissonVertexSum n r u i` is integrable under `poissonProcessMeasure n` for continuous `u`. -/
theorem integrable_poissonVertexSum (n : ℕ) (r : ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) (i : ℕ) :
    Integrable (poissonVertexSum n r u i) (poissonProcessMeasure n) :=
  (memLp_poissonVertexSum n r hu i).integrable one_le_two

private lemma integral_fallbackVertexG {n : ℕ} (hn : n ≠ 0) (r : ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) :
    ∫ q, fallbackVertexG n r u q ∂singlePoissonCircleLaw n =
      (Real.pi / r ^ 3) * ∫ q : Circle2Pi × Circle2Pi, edgeTerm r u q.1 q.2
        ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle) := by
  let I_pair := ∫ q : Circle2Pi × Circle2Pi, edgeTerm r u q.1 q.2
    ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle)
  have hint := (memLp_starVertexG n r hu 0 (fun k ↦ (card_image_succ_range k).le)).integrable
    one_le_two
  dsimp only [singlePoissonCircleLaw] at hint ⊢; rw [integral_prod _ hint]
  have hslice : ∀ k : ℕ, ∫ x, fallbackVertexG n r u (k, x) ∂infiniteCircleMeasure =
      (Real.pi / ((n : ℝ) * r ^ 3)) * ((k : ℝ) * I_pair) := fun k ↦ by
    rw [integral_starVertexG_slice n r hu (fun k ↦ by simp) k, card_image_succ_range, mul_assoc]
  simp_rw [hslice]
  rw [integral_const_mul, integral_mul_const,
    TauCeti.Probability.integral_natCast_poissonMeasure (n : ℝ≥0)]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  by_cases hr : r = 0
  · simp [hr]
  · change (Real.pi / ((n : ℝ) * r ^ 3)) * ((n : ℝ) * I_pair) = (Real.pi / r ^ 3) * I_pair
    field_simp [hnR, hr]

/-- Exact expectation of `poissonVertexSum n r u i` under `poissonProcessMeasure n` (`n ≠ 0`). -/
theorem integral_poissonVertexSum {n : ℕ} (hn : n ≠ 0) (r : ℝ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Set.Icc 0 (2 * Real.pi))) (i : ℕ) :
    ∫ p, poissonVertexSum n r u i p ∂poissonProcessMeasure n =
      (∫ k : ℕ, (if i < k then ((k - 1 : ℕ) : ℝ) / (n : ℝ) else 1)
        ∂poissonMeasure (n : ℝ≥0)) *
        ((Real.pi / r ^ 3) * ∫ q : Circle2Pi × Circle2Pi,
          (if dist q.1 q.2 < r then 1 - Real.cos (u (angleRep q.2) - u (angleRep q.1)) else 0)
          ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) := by
  simp_rw [← edgeTerm_def]
  let ν := singlePoissonCircleLaw n
  let I_pair : ℝ := ∫ q : Circle2Pi × Circle2Pi, edgeTerm r u q.1 q.2
    ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle)
  let α : ℝ := (Real.pi / r ^ 3) * I_pair
  let F : (ℕ × (ℕ → Circle2Pi)) × (ℕ × (ℕ → Circle2Pi)) → ℝ :=
    fun z ↦ if i < z.1.1 then activeVertexG n r u i z.1 else fallbackVertexG n r u z.2
  have hF_meas : Measurable F :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst))
      ((measurable_starVertexG n r hu i _).comp measurable_fst)
      ((measurable_starVertexG n r hu 0 _).comp measurable_snd)
  have hmp := measurePreserving_projSingle n i
  have hF_int : Integrable F (ν.prod ν) := by
    rw [← hmp.map_eq]
    refine (integrable_map_measure hF_meas.aestronglyMeasurable hmp.measurable.aemeasurable).mpr
      ((integrable_poissonVertexSum n r hu i).congr (ae_of_all _ fun p ↦ ?_))
    dsimp only [Function.comp_def, F]; rw [poissonVertexSum_eq_ite_active_fallback]
  rw [show ∫ p, poissonVertexSum n r u i p ∂poissonProcessMeasure n = ∫ z, F z ∂(ν.prod ν) by
      simp_rw [poissonVertexSum_eq_ite_active_fallback]
      exact integral_comp_measurePreserving hmp hF_meas,
    integral_prod _ hF_int]
  have hinner : ∀ q₁ : ℕ × (ℕ → Circle2Pi),
      ∫ q₂, F (q₁, q₂) ∂ν = if i < q₁.1 then activeVertexG n r u i q₁ else α := fun q₁ ↦ by
    by_cases hik : i < q₁.1 <;> simp [F, hik, ν, integral_fallbackVertexG hn r hu, α, I_pair]
  have hG_int : Integrable (fun q₁ : ℕ × (ℕ → Circle2Pi) ↦
      if i < q₁.1 then activeVertexG n r u i q₁ else α) ν :=
    hF_int.integral_prod_left.congr (ae_of_all _ hinner)
  simp_rw [hinner]; dsimp only [ν, singlePoissonCircleLaw] at hG_int ⊢
  rw [integral_prod _ hG_int]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hslice_k : ∀ k : ℕ, ∫ x, (if i < k then activeVertexG n r u i (k, x) else α)
      ∂infiniteCircleMeasure =
      (if i < k then ((k - 1 : ℕ) : ℝ) / (n : ℝ) else 1) * α := fun k ↦ by
    by_cases hik : i < k
    · simp only [hik, ↓reduceIte]
      rw [integral_starVertexG_slice n r hu (fun m ↦ Finset.notMem_erase i _) k,
        Finset.card_erase_of_mem (Finset.mem_range.mpr hik), Finset.card_range]
      by_cases hr : r = 0 <;> [simp [hr, α]; (dsimp only [α, I_pair]; field_simp [hnR, hr])]
    · simp [hik]
  simp_rw [hslice_k, integral_mul_const]; rfl

private lemma sq_poissonWeight_sub_one_le {n : ℕ} (hn : 1 ≤ n) (i k : ℕ) :
    (poissonWeight i n k - 1) ^ 2 ≤ (2 * ((k : ℝ) - (n : ℝ)) ^ 2 + 2) / (n : ℝ) ^ 2 := by
  dsimp only [poissonWeight]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  split_ifs with hik
  · rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one,
      show ((k : ℝ) - 1) / (n : ℝ) - 1 = (((k : ℝ) - (n : ℝ)) - 1) / (n : ℝ) by
        field_simp [hn_pos.ne']; ring, div_pow]
    exact div_le_div_of_nonneg_right
      (by nlinarith [sq_nonneg (((k : ℝ) - (n : ℝ)) + 1)]) (sq_nonneg _)
  · rw [sub_self, zero_pow two_ne_zero]; positivity

private lemma memLp_poissonWeight (i n : ℕ) :
    MemLp (poissonWeight i n) 2 (poissonMeasure (n : ℝ≥0)) := by
  by_cases hn : n = 0
  · subst hn
    refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun k ↦ ?_)
    dsimp only [poissonWeight]; split_ifs <;> simp
  · have hquad := (integrable_and_integral_quadratic_poissonMeasure n
      (2 / (n : ℝ) ^ 2) (-4 / (n : ℝ)) (2 + 2 / (n : ℝ) ^ 2)).1
    have hsub : MemLp (fun k : ℕ ↦ poissonWeight i n k - 1) 2 (poissonMeasure (n : ℝ≥0)) := by
      rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable]
      refine hquad.mono' Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun k ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine (sq_poissonWeight_sub_one_le (Nat.one_le_iff_ne_zero.mpr hn) i k).trans_eq ?_
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn; field_simp [hnR]; ring
    rw [show poissonWeight i n = (fun k : ℕ ↦ poissonWeight i n k - 1) + fun _ ↦ 1 by ext k; simp]
    exact hsub.add (memLp_const 1)

private lemma integral_sq_poissonWeight_sub_one_le {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    ∫ k : ℕ, (poissonWeight i n k - 1) ^ 2 ∂poissonMeasure (n : ℝ≥0) ≤ 4 / (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  obtain ⟨hQ_int, hQ_val⟩ := integrable_and_integral_quadratic_poissonMeasure n
    (2 / (n : ℝ) ^ 2) (-4 / (n : ℝ)) (2 + 2 / (n : ℝ) ^ 2)
  calc ∫ k : ℕ, (poissonWeight i n k - 1) ^ 2 ∂poissonMeasure (n : ℝ≥0)
      ≤ ∫ k : ℕ, (2 / (n : ℝ) ^ 2 * (k : ℝ) ^ 2 + (-4 / (n : ℝ)) * (k : ℝ) +
          (2 + 2 / (n : ℝ) ^ 2)) ∂poissonMeasure (n : ℝ≥0) :=
        integral_mono ((memLp_poissonWeight i n).sub (memLp_const 1)).integrable_sq hQ_int
          fun k ↦ (sq_poissonWeight_sub_one_le hn i k).trans_eq (by field_simp [hn_pos.ne']; ring)
    _ = (2 * (n : ℝ) + 2) / (n : ℝ) ^ 2 := by rw [hQ_val]; field_simp [hn_pos.ne']; ring
    _ ≤ 4 / (n : ℝ) := by rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith

private lemma tendsto_integral_poissonWeight_one (i : ℕ) :
    Tendsto (fun n : ℕ ↦ ∫ k : ℕ, poissonWeight i n k ∂poissonMeasure (n : ℝ≥0))
      atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  refine ⟨max 1 (Nat.ceil (8 / ε ^ 2) + 1), fun n hn ↦ ?_⟩
  let ν := poissonMeasure (n : ℝ≥0)
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hn_gt : 8 / ε ^ 2 < (n : ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast (Nat.lt_of_succ_le (le_of_max_le_right hn)))
  have hw_int : Integrable (fun k : ℕ ↦ poissonWeight i n k - 1) ν :=
    ((memLp_poissonWeight i n).integrable one_le_two).sub (integrable_const 1)
  have hw_sq : Integrable (fun k : ℕ ↦ (poissonWeight i n k - 1) ^ 2) ν :=
    ((memLp_poissonWeight i n).sub (memLp_const 1)).integrable_sq
  rw [Real.dist_eq, ← show (∫ _k : ℕ, (1 : ℝ) ∂ν) = 1 by simp,
    ← integral_sub ((memLp_poissonWeight i n).integrable one_le_two) (integrable_const 1)]
  calc |∫ k : ℕ, (poissonWeight i n k - 1) ∂ν|
      ≤ ∫ k : ℕ, |poissonWeight i n k - 1| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ k : ℕ, (ε⁻¹ * (poissonWeight i n k - 1) ^ 2 + ε / 4) ∂ν :=
        integral_mono hw_int.norm ((hw_sq.const_mul ε⁻¹).add (integrable_const (ε / 4))) fun k ↦ by
          have h1 : ε⁻¹ * |poissonWeight i n k - 1| -
              ε⁻¹ ^ 2 * (poissonWeight i n k - 1) ^ 2 - 1 / 4 ≤ 0 := by
            nlinarith [sq_nonneg (ε⁻¹ * |poissonWeight i n k - 1| - 1 / 2),
              sq_abs (poissonWeight i n k - 1)]
          nlinarith [mul_le_mul_of_nonneg_left h1 hε.le, mul_inv_cancel₀ hε.ne']
    _ = ε⁻¹ * (∫ k : ℕ, (poissonWeight i n k - 1) ^ 2 ∂ν) + ε / 4 := by
        have heq := integral_add (hw_sq.const_mul ε⁻¹) (integrable_const (ε / 4))
        rw [integral_const_mul, integral_const, probReal_univ, one_smul] at heq; exact heq
    _ ≤ ε⁻¹ * (4 / (n : ℝ)) + ε / 4 := by gcongr; exact integral_sq_poissonWeight_sub_one_le hn1 i
    _ < ε := by
        have hlt : 4 / (n : ℝ) < ε ^ 2 / 2 := by
          rw [div_lt_div_iff₀ (by positivity) two_pos]
          have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hn_gt; linarith
        have hmul : ε⁻¹ * (ε ^ 2 / 2) = ε / 2 := by field_simp [hε.ne']
        nlinarith [mul_lt_mul_of_pos_left hlt (inv_pos.mpr hε)]

/-- **Continuum expectation limit of `poissonVertexSum`**: for fixed `i : ℕ`, the expectation of
`poissonVertexSum n (ε n) u i` converges to `(1 / (12 * π)) * ∫_0^{2π} (deriv u x) ^ 2 dx`. -/
theorem tendsto_integral_poissonVertexSum {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) (i : ℕ) :
    Tendsto (fun n : ℕ ↦ ∫ p, poissonVertexSum n (ε n) u i p ∂poissonProcessMeasure n) atTop
      (𝓝 ((1 / (12 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), (deriv u x) ^ 2)) := by
  have hε_gt0 : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ε
      (tendsto_zero_of_regime hε_sq) ((eventually_pos_of_regime hε_log).mono fun _ h ↦ h)
  have hprod := (tendsto_integral_poissonWeight_one i).mul
    ((tendsto_mul_integral_one_sub_cos_nhdsGT_zero_deriv hu hper).comp hε_gt0)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact (integral_poissonVertexSum (by omega) (ε n) (hu.of_le one_le_two).continuousOn i).symm

private lemma integral_sq_starVertexG_le (n : ℕ) {r : ℝ} (hr : r ∈ Set.Ioc 0 Real.pi) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) {c : ℕ} {S : ℕ → Finset ℕ}
    (hc : ∀ k, c ∉ S k) (hcard : ∀ k, #(S k) ≤ k) :
    ∫ q, (starVertexG n r u c S q) ^ 2 ∂singlePoissonCircleLaw n ≤
      (Real.pi / ((n : ℝ) * r ^ 3)) ^ 2 *
        ((n : ℝ) * (derivSqSup u ^ 2 * r ^ 5 / (4 * Real.pi)) +
          (n : ℝ) ^ 2 * (derivSqSup u ^ 2 * r ^ 6 / (4 * Real.pi ^ 2))) := by
  let B₂ : ℝ := derivSqSup u ^ 2 * r ^ 5 / (4 * Real.pi)
  let B₃ : ℝ := derivSqSup u ^ 2 * r ^ 6 / (4 * Real.pi ^ 2)
  have hB₂_nn : 0 ≤ B₂ := by have := hr.1; positivity
  have hB₃_nn : 0 ≤ B₃ := by have := hr.1; positivity
  obtain ⟨hpoly_int, hpoly_raw⟩ := integrable_and_integral_quadratic_poissonMeasure n B₃ (B₂ - B₃) 0
  have hint := (memLp_starVertexG n r hu.continuousOn c hcard).integrable_sq
  dsimp only [singlePoissonCircleLaw] at hint ⊢; rw [integral_prod _ hint]
  refine (integral_mono hint.integral_prod_left
    (hpoly_int.const_mul ((Real.pi / ((n : ℝ) * r ^ 3)) ^ 2)) fun k ↦ ?_).trans_eq
    (by rw [integral_const_mul, hpoly_raw]; ring)
  have heq : (fun x : ℕ → Circle2Pi ↦ (starVertexG n r u c S (k, x)) ^ 2) =
      fun x ↦ (Real.pi / ((n : ℝ) * r ^ 3)) ^ 2 * (∑ m ∈ S k, edgeTerm r u (x c) (x m)) ^ 2 := by
    ext x; dsimp only [starVertexG]; ring
  rw [heq, integral_const_mul]
  refine mul_le_mul_of_nonneg_left ((integral_sq_star_edgeTerm_le hr hu hper (hc k)).trans ?_)
    (sq_nonneg _)
  have hab : (#(S k) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard k
  have hsq : (#(S k) : ℝ) ^ 2 - (#(S k) : ℝ) ≤ (k : ℝ) ^ 2 - (k : ℝ) := by
    rcases eq_or_lt_of_le (hcard k) with heq' | hlt
    · rw [heq']
    · have h1 : (1 : ℝ) ≤ (#(S k) : ℝ) + (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ #(S k) + k)
      nlinarith
  nlinarith

/-- **Uniform finite-`n` second-moment bound on `poissonVertexSum`** when `π ≤ n * r`. -/
theorem integral_sq_poissonVertexSum_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : r ∈ Set.Ioc 0 Real.pi) (hnr : Real.pi ≤ (n : ℝ) * r) {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) (i : ℕ) :
    ∫ p, (poissonVertexSum n r u i p) ^ 2 ∂poissonProcessMeasure n ≤ (derivSqSup u) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_pos : 0 < r := hr.1
  let ga : PoissonCircleSpace → ℝ := fun p ↦ (activeVertexG n r u i p.1) ^ 2
  let gf : PoissonCircleSpace → ℝ := fun p ↦ (fallbackVertexG n r u (p.2 i)) ^ 2
  have hact_mp := measurePreserving_fst.comp (measurePreserving_projSingle n i)
  have hfb_mp := measurePreserving_snd.comp (measurePreserving_projSingle n i)
  have hga_int : Integrable ga (poissonProcessMeasure n) :=
    ((memLp_starVertexG n r hu.continuousOn i (card_erase_range_le i)).comp_measurePreserving
      hact_mp).integrable_sq
  have hgf_int : Integrable gf (poissonProcessMeasure n) :=
    ((memLp_starVertexG n r hu.continuousOn 0
      (fun k ↦ (card_image_succ_range k).le)).comp_measurePreserving hfb_mp).integrable_sq
  have hga_eq := integral_comp_measurePreserving hact_mp
    ((measurable_starVertexG n r hu.continuousOn i fun k ↦ (Finset.range k).erase i).pow_const 2)
  have hgf_eq := integral_comp_measurePreserving hfb_mp
    ((measurable_starVertexG n r hu.continuousOn 0
      fun k ↦ (Finset.range k).image (· + 1)).pow_const 2)
  have hbd_act := integral_sq_starVertexG_le n hr hu hper (fun k ↦ Finset.notMem_erase i _)
    (card_erase_range_le i)
  have hbd_fb := integral_sq_starVertexG_le (c := 0) n hr hu hper (fun k ↦ by simp)
    (fun k ↦ (card_image_succ_range k).le)
  have hmono : ∫ p, (poissonVertexSum n r u i p) ^ 2 ∂poissonProcessMeasure n ≤
      (∫ p, ga p ∂poissonProcessMeasure n) + ∫ p, gf p ∂poissonProcessMeasure n := by
    rw [← integral_add hga_int hgf_int]
    refine integral_mono (memLp_poissonVertexSum n r hu.continuousOn i).integrable_sq
      (hga_int.add hgf_int) fun p ↦ ?_
    dsimp only [Pi.pow_apply, Pi.add_apply, ga, gf]; rw [poissonVertexSum_eq_ite_active_fallback]
    split_ifs <;> [exact le_add_of_nonneg_right (sq_nonneg _);
      exact le_add_of_nonneg_left (sq_nonneg _)]
  have htot : (∫ p, ga p ∂poissonProcessMeasure n) + (∫ p, gf p ∂poissonProcessMeasure n) ≤
      (derivSqSup u) ^ 2 * ((Real.pi + (n : ℝ) * r) / (2 * (n : ℝ) * r)) := by
    calc (∫ p, ga p ∂poissonProcessMeasure n) + (∫ p, gf p ∂poissonProcessMeasure n)
        = (∫ q, (activeVertexG n r u i q) ^ 2 ∂singlePoissonCircleLaw n) +
            ∫ q, (fallbackVertexG n r u q) ^ 2 ∂singlePoissonCircleLaw n := by
            dsimp only [ga, gf] at hga_eq hgf_eq ⊢; rw [← hga_eq, ← hgf_eq]; rfl
      _ ≤ _ := (add_le_add hbd_act hbd_fb).trans_eq
            (by field_simp [hn_pos.ne', hr_pos.ne', Real.pi_ne_zero]; ring)
  have hfrac : (Real.pi + (n : ℝ) * r) / (2 * (n : ℝ) * r) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  nlinarith [hmono.trans htot, sq_nonneg (derivSqSup u)]

/-- **Asymptotic uniform second-moment bound on `poissonVertexSum`** across all `i : ℕ`. -/
theorem eventually_integral_sq_poissonVertexSum_le {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ,
      ∫ p, (poissonVertexSum n (ε n) u i p) ^ 2 ∂poissonProcessMeasure n ≤ (derivSqSup u) ^ 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_pos_of_regime hε_log,
    (tendsto_zero_of_regime hε_sq).eventually (gt_mem_nhds Real.pi_pos),
    (tendsto_mul_atTop_of_regime hε_log).eventually_ge_atTop Real.pi] with n hn hpos hlt hnr i
  exact integral_sq_poissonVertexSum_le hn ⟨hpos, hlt.le⟩ hnr hu hper i

/-- **Explicit finite-`n` covariance bound on `poissonVertexSum`** for `i ≠ j`. -/
theorem abs_covariance_poissonVertexSum_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : r ∈ Set.Ioc 0 Real.pi) {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) {i j : ℕ} (hij : i ≠ j) :
    |cov[poissonVertexSum n r u i, poissonVertexSum n r u j; poissonProcessMeasure n]| ≤
      (derivSqSup u) ^ 2 * (Real.pi / (4 * (n : ℝ) ^ 2 * r) + 7 / (4 * (n : ℝ))) := by
  let ν₁ := singlePoissonCircleLaw n
  let νP := poissonMeasure (n : ℝ≥0)
  let I_pair : ℝ := ∫ q : Circle2Pi × Circle2Pi, edgeTerm r u q.1 q.2
    ∂((AddCircle.haarAddCircle : Measure Circle2Pi).prod AddCircle.haarAddCircle)
  let α : ℝ := (Real.pi / r ^ 3) * I_pair
  have hn_ne : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_pos : 0 < r := hr.1
  have hZi_Lp := memLp_poissonVertexSum n r hu.continuousOn i
  have hZj_Lp := memLp_poissonVertexSum n r hu.continuousOn j
  let F : (ℕ × (ℕ → Circle2Pi)) × ((ℕ × (ℕ → Circle2Pi)) × (ℕ × (ℕ → Circle2Pi))) → ℝ :=
    fun z ↦ (if i < z.1.1 then activeVertexG n r u i z.1 else fallbackVertexG n r u z.2.1) *
      (if j < z.1.1 then activeVertexG n r u j z.1 else fallbackVertexG n r u z.2.2)
  have hF_meas : Measurable F :=
    (Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst))
      ((measurable_starVertexG n r hu.continuousOn i _).comp measurable_fst)
      ((measurable_starVertexG n r hu.continuousOn 0 _).comp
        (measurable_fst.comp measurable_snd))).mul
    (Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst))
      ((measurable_starVertexG n r hu.continuousOn j _).comp measurable_fst)
      ((measurable_starVertexG n r hu.continuousOn 0 _).comp
        (measurable_snd.comp measurable_snd)))
  have hmp := measurePreserving_projPair n hij
  have hF_int : Integrable F (ν₁.prod (ν₁.prod ν₁)) := by
    rw [← hmp.map_eq]
    refine (integrable_map_measure hF_meas.aestronglyMeasurable hmp.measurable.aemeasurable).mpr
      ((hZi_Lp.integrable_mul hZj_Lp).congr (ae_of_all _ fun p ↦ ?_))
    dsimp only [Pi.mul_apply, Function.comp_def, F]
    rw [poissonVertexSum_eq_ite_active_fallback, poissonVertexSum_eq_ite_active_fallback]
  have hEZiZj_F : ∫ p, (poissonVertexSum n r u i * poissonVertexSum n r u j) p
      ∂poissonProcessMeasure n = ∫ z, F z ∂(ν₁.prod (ν₁.prod ν₁)) := by
    rw [show poissonVertexSum n r u i * poissonVertexSum n r u j = fun p ↦ F (p.1, (p.2 i, p.2 j))
      by ext p; dsimp only [Pi.mul_apply, F]; rw [poissonVertexSum_eq_ite_active_fallback,
        poissonVertexSum_eq_ite_active_fallback]]
    exact integral_comp_measurePreserving hmp hF_meas
  let G : ℕ × (ℕ → Circle2Pi) → ℝ := fun q₁ ↦
    (if i < q₁.1 then activeVertexG n r u i q₁ else α) *
      (if j < q₁.1 then activeVertexG n r u j q₁ else α)
  have hinner : ∀ q₁ : ℕ × (ℕ → Circle2Pi), ∫ q₂₃, F (q₁, q₂₃) ∂(ν₁.prod ν₁) = G q₁ := fun q₁ ↦ by
    have hfb_val : ∫ q, fallbackVertexG n r u q ∂ν₁ = α :=
      integral_fallbackVertexG hn_ne r hu.continuousOn
    by_cases hi : i < q₁.1 <;> by_cases hj : j < q₁.1
    · simp [F, G, hi, hj, ν₁]
    · simp [F, G, hi, hj, integral_prod_mul (μ := ν₁) (ν := ν₁)
        (fun _ ↦ activeVertexG n r u i q₁) (fallbackVertexG n r u), hfb_val, ν₁]
    · simp [F, G, hi, hj, integral_prod_mul (μ := ν₁) (ν := ν₁)
        (fallbackVertexG n r u) (fun _ ↦ activeVertexG n r u j q₁), hfb_val, ν₁]
    · simp [F, G, hi, hj, integral_prod_mul (μ := ν₁) (ν := ν₁)
        (fallbackVertexG n r u) (fallbackVertexG n r u), hfb_val]
  have hG_int : Integrable G ν₁ := hF_int.integral_prod_left.congr (ae_of_all _ hinner)
  have hEZiZj_G : ∫ z, F z ∂(ν₁.prod (ν₁.prod ν₁)) =
      ∫ k : ℕ, (∫ x, G (k, x) ∂infiniteCircleMeasure) ∂νP := by
    rw [integral_prod _ hF_int]; simp_rw [hinner]
    dsimp only [ν₁, singlePoissonCircleLaw] at hG_int ⊢; exact integral_prod _ hG_int
  let H : ℕ → ℝ := fun k ↦ ∫ x, G (k, x) ∂infiniteCircleMeasure
  have hH_int : Integrable H νP := by
    dsimp only [ν₁, singlePoissonCircleLaw] at hG_int; exact hG_int.integral_prod_left
  have hw_mul_int : Integrable (fun k : ℕ ↦ poissonWeight i n k * poissonWeight j n k * α ^ 2) νP :=
    ((memLp_poissonWeight i n).integrable_mul (memLp_poissonWeight j n)).mul_const (α ^ 2)
  have hact_slice : ∀ {m k : ℕ}, m < k →
      ∫ x, activeVertexG n r u m (k, x) ∂infiniteCircleMeasure = poissonWeight m n k * α :=
    fun {m k} hmk ↦ by
      dsimp only [poissonWeight]; simp only [hmk, ↓reduceIte]
      rw [integral_starVertexG_slice n r hu.continuousOn (fun t ↦ Finset.notMem_erase m _) k,
        Finset.card_erase_of_mem (Finset.mem_range.mpr hmk), Finset.card_range]
      dsimp only [α, I_pair]; field_simp [hn_pos.ne', hr_pos.ne']
  have hH_diff_pt : ∀ k : ℕ, |H k - poissonWeight i n k * poissonWeight j n k * α ^ 2| ≤
      (derivSqSup u) ^ 2 *
        (Real.pi / (4 * (n : ℝ) ^ 2 * r) + 3 * (k : ℝ) / (4 * (n : ℝ) ^ 2)) := fun k ↦ by
    by_cases hi : i < k <;> by_cases hj : j < k
    · dsimp only [H, G]; simp only [hi, hj, ↓reduceIte]
      exact abs_integral_activeVertexG_mul_sub_le hn hr hu hper hij hi hj
    · have h0 : H k = poissonWeight i n k * poissonWeight j n k * α ^ 2 := by
        dsimp only [H, G]; simp only [hi, hj, ↓reduceIte, integral_mul_const, hact_slice hi]
        dsimp only [poissonWeight]; simp only [hj, ↓reduceIte]; ring
      rw [h0, sub_self, abs_zero]; positivity
    · have h0 : H k = poissonWeight i n k * poissonWeight j n k * α ^ 2 := by
        dsimp only [H, G]; simp only [hi, hj, ↓reduceIte, integral_const_mul, hact_slice hj]
        dsimp only [poissonWeight]; simp only [hi, ↓reduceIte]; ring
      rw [h0, sub_self, abs_zero]; positivity
    · have h0 : H k = poissonWeight i n k * poissonWeight j n k * α ^ 2 := by
        dsimp only [H, G, poissonWeight]; simp [hi, hj, sq]
      rw [h0, sub_self, abs_zero]; positivity
  obtain ⟨hlin_int, hlin_val⟩ := integrable_and_integral_quadratic_poissonMeasure n 0
    ((derivSqSup u) ^ 2 * (3 / (4 * (n : ℝ) ^ 2)))
    ((derivSqSup u) ^ 2 * (Real.pi / (4 * (n : ℝ) ^ 2 * r)))
  have hpiece1 : |(∫ k : ℕ, H k ∂νP) -
      (∫ k : ℕ, poissonWeight i n k * poissonWeight j n k ∂νP) * α ^ 2| ≤
      (derivSqSup u) ^ 2 * (Real.pi / (4 * (n : ℝ) ^ 2 * r) + 3 / (4 * (n : ℝ))) := by
    rw [← integral_mul_const, ← integral_sub hH_int hw_mul_int]
    refine abs_integral_le_integral_abs.trans ((integral_mono (hH_int.sub hw_mul_int).norm hlin_int
      fun k ↦ (hH_diff_pt k).trans_eq (by ring)).trans (le_of_eq ?_))
    rw [hlin_val]; field_simp [hn_pos.ne', hr_pos.ne']; ring
  have hcov_w : |cov[poissonWeight i n, poissonWeight j n; νP]| ≤ 4 / (n : ℝ) := by
    have hv : ∀ m : ℕ, Var[poissonWeight m n; νP] ≤ 4 / (n : ℝ) := fun m ↦ by
      rw [← variance_sub_const (memLp_poissonWeight m n).aestronglyMeasurable 1]
      exact (variance_le_expectation_sq
        ((memLp_poissonWeight m n).sub (memLp_const 1)).aestronglyMeasurable).trans
        (integral_sq_poissonWeight_sub_one_le hn m)
    exact (abs_covariance_le_sqrt_variance_mul (memLp_poissonWeight i n)
      (memLp_poissonWeight j n)).trans ((mul_le_mul (Real.sqrt_le_sqrt (hv i))
        (Real.sqrt_le_sqrt (hv j)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt (by positivity)))
  have hpiece2 : |cov[poissonWeight i n, poissonWeight j n; νP] * α ^ 2| ≤
      (derivSqSup u) ^ 2 / (n : ℝ) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg α)]
    exact (mul_le_mul hcov_w (alphaPair_sq_le hr hu hper) (sq_nonneg α)
      (by positivity)).trans_eq (by ring)
  have hEm : ∀ m : ℕ, (poissonProcessMeasure n)[poissonVertexSum n r u m] =
      νP[poissonWeight m n] * α := fun m ↦ by
    have h := integral_poissonVertexSum hn_ne r hu.continuousOn m
    simp_rw [← edgeTerm_def] at h; exact h
  rw [covariance_eq_sub hZi_Lp hZj_Lp, hEZiZj_F, hEZiZj_G, hEm i, hEm j, show
      (∫ k : ℕ, H k ∂νP) - νP[poissonWeight i n] * α * (νP[poissonWeight j n] * α) =
        ((∫ k : ℕ, H k ∂νP) - (∫ k : ℕ, poissonWeight i n k * poissonWeight j n k ∂νP) * α ^ 2) +
          cov[poissonWeight i n, poissonWeight j n; νP] * α ^ 2 by
    rw [covariance_eq_sub (memLp_poissonWeight i n) (memLp_poissonWeight j n)]
    dsimp only [Pi.mul_apply]; ring]
  exact (abs_add_le _ _).trans ((add_le_add hpiece1 hpiece2).trans_eq (by ring))

/-- **Lemma 3.2**: uniform asymptotic covariance bound on
`poissonVertexSum`. -/
theorem eventually_abs_covariance_poissonVertexSum_le {ε : ℕ → ℝ}
    (hε_sq : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 2) atTop (𝓝 0))
    (hε_log : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n / Real.log (n : ℝ)) atTop atTop)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Set.Icc 0 (2 * Real.pi)))
    (hper : Circle.exp (u (2 * Real.pi)) = Circle.exp (u 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ ⦃i j : ℕ⦄, i ≠ j →
      |cov[poissonVertexSum n (ε n) u i, poissonVertexSum n (ε n) u j;
        poissonProcessMeasure n]| ≤ 4 * (derivSqSup u) ^ 2 * ε n / Real.pi := by
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_pos_of_regime hε_log,
    (tendsto_zero_of_regime hε_sq).eventually (gt_mem_nhds Real.pi_pos),
    (tendsto_mul_atTop_of_regime hε_log).eventually_ge_atTop Real.pi] with n hn hpos hlt hnr i j hij
  refine (abs_covariance_poissonVertexSum_le hn ⟨hpos, hlt.le⟩ hu hper hij).trans ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 : Real.pi / (4 * (n : ℝ) ^ 2 * ε n) ≤ ε n / (4 * Real.pi) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [pow_le_pow_left₀ Real.pi_pos.le hnr 2,
      show 4 * ((n : ℝ) * ε n) ^ 2 = ε n * (4 * (n : ℝ) ^ 2 * ε n) by ring,
      show Real.pi * (4 * Real.pi) = 4 * Real.pi ^ 2 by ring]
  have h2 : 7 / (4 * (n : ℝ)) ≤ 7 * ε n / (4 * Real.pi) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hsum : Real.pi / (4 * (n : ℝ) ^ 2 * ε n) + 7 / (4 * (n : ℝ)) ≤ 4 * ε n / Real.pi := by
    have h_en : 0 ≤ ε n / Real.pi := div_nonneg hpos.le Real.pi_pos.le
    have h12 : Real.pi / (4 * (n : ℝ) ^ 2 * ε n) + 7 / (4 * (n : ℝ)) ≤ 2 * (ε n / Real.pi) :=
      (add_le_add h1 h2).trans_eq (by field_simp [Real.pi_ne_zero]; ring)
    linarith [show 4 * ε n / Real.pi = 4 * (ε n / Real.pi) by ring]
  exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq (by ring)


end Papers.arxiv_2402_06744
